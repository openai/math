import OAI.Geometry.Skein.Lee.FilteredComplex

/-!
Triangular differentials present extensions of complexes. An invertible differential block allows
the corresponding summands to be cancelled.
-/

namespace OAI.Geometry.Skein.Lee.Complexes.GradedSum

open Function Fintype Sum Classical Matching
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A] [Finite B]
variable (M N P : GradedSum A B)

def directSum : GradedSum A B :=
  { Vertex := M.Vertex ⊕ N.Vertex, resolution := Sum.elim M.resolution N.resolution, h := Sum.elim M.h N.h, q := Sum.elim M.q N.q }

def directSumEquiv : M.State ⊕ N.State ≃ (directSum M N).State :=
  Equiv.ofBijective (Sum.elim (fun ⟨c, t⟩ => ⟨inl c, t⟩) (fun ⟨c, t⟩ => ⟨inr c, t⟩)) ⟨by
    rintro (⟨i,x⟩|⟨i,x⟩) (⟨j,y⟩|⟨j,y⟩) t
    all_goals simp only [Sum.elim_inl, Sum.elim_inr] at t
    all_goals cases t <;> rfl,by rintro ⟨a|b,t⟩; exacts [⟨inl (⟨a,t⟩:M.State), rfl⟩,⟨inr (⟨b,t⟩:N.State),rfl⟩]⟩

variable {M N P} {Q X Y : GradedSum A B}

variable (M N P)

structure Biproduct where
  i : Maps M P
  p : Maps P M
  j : Maps N P
  q : Maps P N
  i_filtered : i ∈ GradedSum.filteredMaps M P 0 0
  p_filtered : p ∈ GradedSum.filteredMaps P M 0 0
  j_filtered : j ∈ GradedSum.filteredMaps N P 0 0
  q_filtered : q ∈ GradedSum.filteredMaps P N 0 0
  pi : p*i = 1
  pj : p*j = 0
  qi : q*i = 0
  qj : q*j = 1
  total : i*p+j*q = 1

structure Summand where
 stateEmbedding : M.State ↪ N.State
 vertexEmbedding : M.Vertex ↪ N.Vertex
 preserves : ∀ i, ColoringEquiv (M.resolution i) (N.resolution (vertexEmbedding i))
 stateEmbedding_apply i v : stateEmbedding ⟨i, v⟩ = ⟨vertexEmbedding i, (preserves i).val v⟩
 degree i : M.h i = N.h (vertexEmbedding i) ∧ M.q i = N.q (vertexEmbedding i)

namespace Summand
open WeightedEmbedding
variable {M N} (f : Summand M N)

def lift : Maps M N := matrix f.stateEmbedding (fun _ => 1)

def proj : Maps N M := f.lift.transpose

lemma proj_incl : f.proj*f.lift = 1 := by
  ext i j; rw [lift, mul_matrix]; change f.lift _ i*1 = _; unfold lift; rw [matrix_comp]; simp [Matrix.one_apply, f.stateEmbedding.injective.eq_iff]

omit [Fintype A] [Finite B] in
private lemma unique {i : N.Vertex} {j} (b : (N.resolution i).State) (c : (M.resolution j).State) :
    f.stateEmbedding ⟨j, c⟩ = ⟨i, b⟩ → f.vertexEmbedding j = i :=
  fun h => by rw [f.stateEmbedding_apply] at h; exact (Sigma.mk.inj h).1

lemma incl_filtered : f.lift ∈ GradedSum.filteredMaps M N 0 0 := by
  have i {j i} (k:f.vertexEmbedding i≠j) : row f.lift j i=0 := by ext w t; exact (matrix_comp f.stateEmbedding (fun _=>1) _ _).trans (ite_eq_right (fun h=>k (f.unique w t h)))
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun x y p => i
      (fun t => p (t ▸ (by simpa using (f.degree y).1.symm : N.h _ = 0+M.h y))), fun j k => ?_⟩
  by_cases a : f.vertexEmbedding k = j; swap; · rw [i a]; exact Submodule.zero_mem _
  subst j
  let e : (M.resolution k).State≃(N.resolution (f.vertexEmbedding k)).State := (f.preserves k).val
  rw [(f.degree k).2, zero_add, sub_self]
  convert GradedEquiv.sizes _ _ (f.preserves k) using 1
  ext x y; change matrix f.stateEmbedding (fun _ => 1) ⟨_, x⟩ ⟨_, y⟩ = matrix e.toEmbedding (fun _ => 1) x y
  rw [matrix_comp, matrix_comp, f.stateEmbedding_apply]; congr 1; apply propext; erw [Sigma.mk.inj_iff]; constructor
  · intro t; exact eq_of_heq t.2
  · intro x; exact ⟨rfl, heq_of_eq x⟩

lemma proj_filtered : f.proj ∈ GradedSum.filteredMaps N M 0 0 := by
  have i {j i} (k:f.vertexEmbedding i≠j) : row f.proj i j=0 := by ext v w; exact (matrix_comp f.stateEmbedding (fun _=>1) _ _).trans (ite_eq_right fun h=>k (f.unique w v h))
  refine GradedSum.mem_filteredMaps_iff.mpr ⟨fun x y p => i
      (fun t => p (t ▸ (by simpa using (f.degree x).1 : M.h x = 0+N.h _))), fun x y => ?_⟩
  by_cases a : f.vertexEmbedding x = y; swap; · rw [i a]; exact Submodule.zero_mem _
  subst y; rw [(f.degree x).2, zero_add, sub_self]
  let e : (M.resolution x).State≃(N.resolution (f.vertexEmbedding x)).State := (f.preserves x).val
  convert GradedEquiv.sizes _ _ (f.preserves x).symm using 1
  ext u v; change matrix f.stateEmbedding (fun _ => 1) ⟨_, v⟩ ⟨_, u⟩ = matrix e.symm.toEmbedding (fun _ => 1) u v; rw [matrix_comp, matrix_comp, f.stateEmbedding_apply]; congr 1; apply propext; erw [Sigma.mk.inj_iff]; constructor
  · intro t; exact (Equiv.symm_apply_eq _).mpr (eq_of_heq t.2).symm
  intro t; exact ⟨rfl, heq_of_eq ((Equiv.symm_apply_eq e).mp t).symm⟩

end Summand
end

end OAI.Geometry.Skein.Lee.Complexes.GradedSum

namespace OAI.Geometry.Skein.Lee.Complexes.GradedSum

open Matching WeightedEmbedding Function Classical Equiv Fintype
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A][Finite B] {M N P : GradedSum A B}
namespace Summand
variable (f : Summand M P) (g : Summand N P)

private lemma separate (d : ∀ x y, f.stateEmbedding x ≠ g.stateEmbedding y) :
    f.proj*g.lift = 0 := by
  ext x y; unfold Summand.lift; rw [mul_matrix]; change matrix f.stateEmbedding (fun _ => 1) (g.stateEmbedding y) x * _ = _ ; rw [matrix_comp, ite_eq_right (d x y), zero_mul]; rfl

private lemma self_id (b x) : (f.lift*f.proj) (f.stateEmbedding b) x = f.lift x b := by
  unfold Summand.lift; rw [matrix_mul, one_mul];rfl

private lemma projector_apply_zero (x y) (k : ∀ p, f.stateEmbedding p ≠ x) :
    (f.lift*f.proj) x y = 0 := by
  rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _; unfold lift;rw [matrix_comp, ite_eq_right (k _), zero_mul]

def toBiproduct (d : ∀ x y, f.stateEmbedding x ≠ g.stateEmbedding y)
    (u : ∀ x, x ∈ Set.range f.stateEmbedding ∨ x ∈ Set.range g.stateEmbedding) :
    Biproduct M N P where
 i := f.lift
 p := f.proj
 j := g.lift
 q := g.proj
 i_filtered := f.incl_filtered
 p_filtered := f.proj_filtered
 j_filtered := g.incl_filtered
 q_filtered := g.proj_filtered
 pi := f.proj_incl
 qj := g.proj_incl
 pj := f.separate g d
 qi := g.separate f (fun x y => Ne.symm (d y x))
 total := by
   ext x y; rw [Matrix.add_apply]; rcases u x with ⟨x,rfl⟩|⟨x,rfl⟩
   · rw [self_id, g.projector_apply_zero _ _ (fun i => Ne.symm (d x i)), add_zero]; simp [lift, matrix_comp, Matrix.one_apply]
   rw [g.self_id, f.projector_apply_zero _ _ (fun u => d u x), zero_add];simp [lift, matrix_comp, Matrix.one_apply]

end Summand
open Sum

def leftPart (M N : GradedSum A B) : Summand M (directSum M N) where
 stateEmbedding := Function.Embedding.trans (f := Function.Embedding.inl) ((directSumEquiv _ _).toEmbedding)
 vertexEmbedding := Function.Embedding.inl
 preserves _ := ColoringEquiv.refl _
 stateEmbedding_apply _ _ := rfl
 degree _ := ⟨rfl, rfl⟩

def rightPart (M N : GradedSum A B) : Summand N (directSum M N) where
 stateEmbedding := Function.Embedding.trans (f := Function.Embedding.inr) ((directSumEquiv _ _).toEmbedding)
 vertexEmbedding := Function.Embedding.inr
 preserves _ := ColoringEquiv.refl _
 stateEmbedding_apply _ _ := rfl
 degree _ := ⟨rfl, rfl⟩

def joined (M N : GradedSum A B) : Biproduct M N (directSum M N) :=
  Summand.toBiproduct (leftPart M N) (rightPart M N)
 (fun x y h=>Sum.inl_ne_inr ((directSumEquiv M N).injective h)) (fun x=> by obtain ⟨t|t,rfl⟩ := (directSumEquiv M N).surjective x; exacts [Or.inl ⟨t,rfl⟩,Or.inr ⟨t,rfl⟩])

end

end OAI.Geometry.Skein.Lee.Complexes.GradedSum

namespace OAI.Geometry.Skein.Lee.Complexes

open Matching GradedSum Function Fintype Classical
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type} [Fintype A][Finite B]
namespace GradedSum.Biproduct
variable {M N K P Q X Y T R : GradedSum A B} (x : Biproduct M N K)

lemma ext_proj {u v : GradedSum.Maps P K} (e : x.p*u = x.p*v) (g : x.q*u = x.q*v) : u = v := by
  calc
    _ = (x.i*x.p+x.j*x.q)*u := by rw [x.total];simp
    _ = (x.i*x.p+x.j*x.q)*v := by rw [Matrix.add_mul, Matrix.add_mul]; simp_rw [Matrix.mul_assoc,e,g]
    _ = _ := by rw [x.total];simp

lemma ext_incl {u v : GradedSum.Maps K P} (e : u*x.i = v*x.i) (g : u*x.j = v*x.j) : u = v := by
  calc
    _ = u*(x.i*x.p+x.j*x.q) := by rw [x.total];simp
    _ = v*(x.i*x.p+x.j*x.q) := by rw [Matrix.mul_add, Matrix.mul_add]; simp_rw [← Matrix.mul_assoc,e,g]
    _ = _ := by rw [x.total];simp

variable (y : Biproduct T P Q) (z : Biproduct X Y R)
attribute [local simp] GradedSum.Biproduct.pi GradedSum.Biproduct.qj GradedSum.Biproduct.qi
  GradedSum.Biproduct.pj
-- Calculate upper triangular maps.
abbrev upper (l : Maps M T) (r : Maps N P) (p : Maps M P) : Maps K Q :=
  y.i*(l*x.p)+ y.j*(r*x.q+p*x.p)

@[simp] lemma up_i (l r p) : x.upper y l r p*x.i = y.i*l+y.j*p := by
  simp only [upper]; simp [Matrix.add_mul, Matrix.mul_assoc]

@[simp] lemma up_j (l r p) : x.upper y l r p*x.j = y.j*r := by
  simp [upper, Matrix.add_mul, Matrix.mul_assoc]

@[simp] lemma p_up (l r p) : y.p*x.upper y l r p = l*x.p := by
  simp [upper, Matrix.mul_add, ← Matrix.mul_assoc]

@[simp] lemma q_up (l r p) : y.q*x.upper y l r p = r*x.q+p*x.p := by
  simp [upper, Matrix.mul_add, ← Matrix.mul_assoc]

lemma upper_filtered {h b l r p} (i : l ∈ GradedSum.filteredMaps M T h b)
    (g : r ∈ GradedSum.filteredMaps N P h b) (w : p ∈ GradedSum.filteredMaps M P h b) :
    x.upper y l r p ∈ GradedSum.filteredMaps K Q h b := by
  apply Submodule.add_mem
  · simpa using mul_filtered y.i_filtered (mul_filtered i x.p_filtered)
  simpa using mul_filtered y.j_filtered (Submodule.add_mem _ (mul_filtered g x.q_filtered)
      (mul_filtered w x.p_filtered))

lemma up_mul (l r p g f v) : y.upper z l r p*x.upper y g f v = x.upper z (l*g) (r*f) (p*g+r*v) := by
  apply z.ext_proj
  · rw [← Matrix.mul_assoc, y.p_up, x.p_up, Matrix.mul_assoc, x.p_up, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, y.q_up, x.q_up, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (p : _), x.q_up, x.p_up]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel

lemma up_zero : x.upper y 0 0 0 = 0 := by simp [upper]

lemma upper_identity : x.upper x 1 1 0 = 1 := by simp [upper, x.total]

lemma up_add (l r p f g w) : x.upper y (l+f) (r+g) (p+w) = x.upper y l r p+x.upper y f g w := by
  simp only [upper, Matrix.add_mul, Matrix.mul_add]; abel

lemma up_sub (l r p f g w) : x.upper y (l-f) (r-g) (p-w) = x.upper y l r p-x.upper y f g w := by
  simp only [upper, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add]; abel

lemma up_smul (c : ℂ) (l r p) : x.upper y (c•l) (c•r) (c•p) = c•x.upper y l r p := by
  simp only [upper, Matrix.smul_mul, Matrix.mul_smul, ←smul_add]

end GradedSum.Biproduct
namespace ChainComplex
variable {M N P : ChainComplex A B} {f : M.Matrices N}

structure Extension (P : ChainComplex A B) {M N : ChainComplex A B}
    (f : Matrices M N) extends GradedSum.Biproduct M.gradedSum N.gradedSum P.gradedSum where
  map_mem : f ∈ M.Hom N 1 0
  differential_eq : P.d = toBiproduct.upper toBiproduct M.d N.d f

namespace Extension
variable (x : Extension P f)

@[simp] lemma i_step : P.d*x.i = x.i*M.d+x.j*f := x.differential_eq ▸ x.toBiproduct.up_i ..

@[simp] lemma j_step : P.d*x.j = x.j*N.d := x.differential_eq ▸ x.toBiproduct.up_j ..

@[simp] lemma step_q : x.q*P.d = N.d*x.q+f*x.p := x.differential_eq ▸ x.toBiproduct.q_up ..

protected lemma j_mem_hom : x.j ∈ Hom N P 0 0 :=
  (mem_hom_iff ..).mpr ⟨x.toBiproduct.j_filtered, by rw [homDifferential_apply, x.j_step];simp⟩

end Extension
end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Fintype GradedSum Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A] [Finite B] {M N T U P Q : ChainComplex A B}
  {f : M.Matrices N} {g : P.Matrices Q} {h q : ℤ}
namespace Extension
variable (w : Extension T f) (p : Extension U g)
attribute [local simp] GradedSum.Biproduct.pj GradedSum.Biproduct.qi GradedSum.Biproduct.qj
  GradedSum.Biproduct.pi
lemma differential_upper (a : M.Matrices P) (b : N.Matrices Q) (c : M.Matrices Q) (h) :
    homDifferential T U h (w.toBiproduct.upper p.toBiproduct a b c) =
      w.toBiproduct.upper p.toBiproduct (homDifferential M P h a) (homDifferential N Q h b)
      (homDifferential M Q h c+ g*a- χ h •(b*f)) := by
  rw [homDifferential_apply, w.differential_eq, p.differential_eq, GradedSum.Biproduct.up_mul,
      GradedSum.Biproduct.up_mul, ← GradedSum.Biproduct.up_smul, ← GradedSum.Biproduct.up_sub,
      homDifferential_apply, homDifferential_apply, homDifferential_apply, smul_add]
  congr 1; abel

lemma exists_upper_block (a : M.Matrices P) (b : N.Matrices Q) (i : a ∈ Hom M P h q)
    (l : b ∈ Hom N Q h q) (m : Homotopic M Q (h+1) q (χ h •(b*f)) (g*a)) :
    ∃ c, (w.toBiproduct.upper p.toBiproduct a b c) ∈ T.Hom U h q := by
  obtain ⟨c, u, t⟩ := m; rw [add_sub_cancel_right] at u t; refine ⟨c, (mem_hom_iff ..).mpr ⟨w.toBiproduct.upper_filtered p.toBiproduct ((mem_hom_iff ..).mp i).1 ((mem_hom_iff ..).mp l).1 u, ?_⟩⟩
  rw [differential_upper w p a b c h, ((mem_hom_iff ..).mp i).2, ((mem_hom_iff ..).mp l).2, ← t,
      sub_add_cancel, sub_self, GradedSum.Biproduct.up_zero]

end Extension
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Classical GradedSum
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A][Finite B] {M N P T : ChainComplex A B}
-- Keep homogeneity only on what's needed.
structure Cancellation (T M N P : ChainComplex A B) where
  i : M.Matrices T
  p : T.Matrices M
  j : N.Matrices T
  q : T.Matrices N
  lift : P.Matrices T
  lower : T.Matrices P
  i_filtered : i ∈ M.filteredMaps T 0 0
  q_filtered : q ∈ T.filteredMaps N 0 0
  lift_filtered : lift ∈ P.filteredMaps T 0 0
  lower_filtered : lower ∈ T.filteredMaps P 0 0
  qi : q*i = 0
  li : lower*i = 0
  ql : q*lift = 0
  ll : lower*lift = 1
  sum_eq_id : i*p+j*q+lift*lower = 1

namespace Cancellation
variable (w : Cancellation T M N P)
local notation "l" => w.lift
local notation "r" => w.lower
local notation "u" => w.i
local notation "p" => w.p
local notation "v" => w.j
local notation "q" => w.q
local notation "D" => T.d
-- Strict inverse of vertical raw entry.
lemma remove (x : N.Matrices M) (g : x ∈ ChainComplex.filteredMaps N M (-1) 0) (s : x*(q*(D*u)) = 1)
    (t : (q*D*u)*x = 1)
    (f : P.d = r*D*l - r*D*u*x*q*D*l) : Nonempty (HomotopyEquiv T P 0 0) := by
  let y := u*x*q
  have h : y∈ T.filteredMaps T (-1) 0 := by simpa [y] using mul_filtered (mul_filtered w.i_filtered g) w.q_filtered
  have yu : y*u=0 := by simp [y,Matrix.mul_assoc,w.qi]
  have yr : y*l=0 := by simp [y,Matrix.mul_assoc,w.ql]
  have ry : r*y=0 := by simp [y,← Matrix.mul_assoc,w.li]
  have qy : q*y=0 := by simp [y,← Matrix.mul_assoc,w.qi]
  have ay : y*y=0 := by change y*(u*x*q)=0; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,yu];simp
  have dy : y*D*u=u := by simp [y,Matrix.mul_assoc,s]
  have kd : q*D*y=q := by rw [show y=u*x*q from rfl]; simp_rw [← Matrix.mul_assoc,t,Matrix.one_mul]
  have ds : y*D*y = y := by
    change u*x*q * D*y = u*x*q; rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc q D y, kd]
  let b := (1 : T.Matrices T)-T.homDifferential T (-1) y
  have i : b ∈ T.Hom T 0 0 := by
    apply Submodule.sub_mem _ one_mem_hom; refine (mem_hom_iff ..).mpr ⟨?_,?_⟩ <;> first | simpa using homDifferential_filtered T T _ 0 h| simpa using T.homDifferential_sq_zero T (-1) y
  have h₀:b=1-D*y-y*D := by simp only [b,homDifferential_apply,χ_neg,χ_one,neg_smul,one_smul]; abel
  have j : b*D = D*b := by
    apply Eq.symm; apply sub_eq_zero.mp; simpa only [homDifferential_apply, χ_zero, one_smul] using ((mem_hom_iff ..).mp i).2
  have k : b*u=0 := by rw [h₀,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc, yu, dy];simp
  have o : q*b=0 := by rw [h₀, Matrix.mul_sub,Matrix.mul_sub, ← Matrix.mul_assoc q D,kd,← Matrix.mul_assoc q y,qy]; simp
  have m : b*b = b := by
    have f : y*b=0:=by change u*x*q*b=_;rw [Matrix.mul_assoc,o];simp
    conv => lhs; lhs; rw [h₀]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc D y, f, Matrix.mul_assoc y D, ←j, ← Matrix.mul_assoc, f];simp
  have pl : r*b*l = 1 := by
    rw [h₀, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, w.ll,
        ← Matrix.mul_assoc r y, ry]
    simp [Matrix.mul_assoc, yr]
  have crossing : b*l*r*b = b := by
    calc _ = b*(u*p+v*q+l*r)*b := by
             simp only [Matrix.mul_add, Matrix.add_mul]
             rw [← Matrix.mul_assoc b u, k, ← Matrix.mul_assoc b v q, Matrix.mul_assoc (b*v) q b, o,
                 Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, zero_add,
                 ← Matrix.mul_assoc]
         _= b := by rw [w.sum_eq_id];simp [m]
  have f₀ : r*(b*(D*l)) = P.d := by
    rw [h₀, f]; simp only [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc, ry, y, Matrix.one_mul, Matrix.zero_mul];simp
  have i₀ := (mem_hom_iff ..).mp i |>.1
  have iL : b*l∈Hom P T 0 0 := (mem_hom_iff ..).mpr ⟨by simpa only [add_zero] using mul_filtered i₀ w.lift_filtered, sub_eq_zero.mpr (by
    rw [χ_zero, one_smul]; rw [← f₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, crossing, ←j, Matrix.mul_assoc]
  )⟩
  have iR : r*b∈Hom T P 0 0 := (mem_hom_iff ..).mpr ⟨by simpa only [add_zero] using mul_filtered w.lower_filtered i₀, sub_eq_zero.mpr (by
    rw [χ_zero, one_smul, ← f₀]; rw [← Matrix.mul_assoc b D l, j];
    have e := congrArg (fun k : T.Matrices T => r*(D*k)) crossing; simpa only [Matrix.mul_assoc, j] using e)⟩
  refine ⟨⟨_, _, iR, by simpa using iL, ?_, ?_⟩⟩
  · rw [← Matrix.mul_assoc, crossing]; exact Homotopic.symm ⟨y, by simpa using h, by unfold b; simp⟩
  rw [← Matrix.mul_assoc, Matrix.mul_assoc r b b, m, pl]; apply Homotopic.refl

end Cancellation
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Classical GradedSum ChainComplex
open scoped BigOperators Matrix
noncomputable section
variable (A B C D : Type) [Fintype A][Finite B][Fintype C][Finite D]

structure ComplexFunctor where
 obj (M : ChainComplex A B) : ChainComplex C D
 map (M N : ChainComplex A B) (h : ℤ) : Matrices M N →ₗ[ℂ] Matrices (obj M) (obj N)
 preservesFiltration {M N f h q} : f ∈ M.filteredMaps N h q→ map M N h f ∈ ChainComplex.filteredMaps (obj M) (obj N) h q
 map_diff {M N f h q} (i : f ∈ M.filteredMaps N h q) : map M N (h+1) (M.homDifferential N h f) = homDifferential (obj M) (obj N) h (map M N h f)
 compose {M N K f g h j q r} (i : f ∈ M.filteredMaps N h q) (u : g ∈ N.filteredMaps K j r) : map M K (j+h) (g*f) = map N K j g*map M N h f
 one (M : ChainComplex A B) : map M M 0 1 = 1

variable {A B C D}
namespace ComplexFunctor
variable (Z : ComplexFunctor A B C D) {M N K : ChainComplex A B}

lemma map_mem_hom {h q f} (i : f ∈ M.Hom N h q) : Z.map M N h f ∈ Hom (Z.obj M) (Z.obj N) h q := by
  rw [mem_hom_iff] at *; exact ⟨Z.preservesFiltration i.1, by rw [←Z.map_diff i.1, i.2, _root_.map_zero]⟩

lemma map_mul {h q f g} (i : M.Homotopic N h q f g) :
    Homotopic (Z.obj M) (Z.obj N) h q (Z.map M N h f) (Z.map M N h g) := by
  obtain ⟨u, v, p⟩ := i; refine ⟨_, Z.preservesFiltration v, ?_⟩; rw [←map_sub, p, ←Z.map_diff v]; simp

lemma map_zero {h q f g} (u : f ∈ M.filteredMaps N 0 h) (t : g ∈ N.filteredMaps K 0 q) :
    Z.map N K 0 g * Z.map M N 0 f = Z.map M K 0 (g*f) := by
  simpa only [zero_add] using (Z.compose u t).symm

def toHomotopyEquiv {h q} (f : M.HomotopyEquiv N h q) : HomotopyEquiv (Z.obj M) (Z.obj N) h q where
  forward := Z.map M N h f.forward
  inverse := Z.map N M (-h) f.inverse
  forward_mem := Z.map_mem_hom f.forward_mem
  inverse_mem := Z.map_mem_hom f.inverse_mem
  left_inv:= by rw [← Z.compose (((mem_hom_iff ..).mp f.forward_mem).1) (((mem_hom_iff ..).mp f.inverse_mem).1), neg_add_cancel, ← Z.one]; exact Z.map_mul f.left_inv
  right_inv:= by rw [← Z.compose (((mem_hom_iff ..).mp f.inverse_mem).1) (((mem_hom_iff ..).mp f.forward_mem).1), add_neg_cancel, ← Z.one]; exact Z.map_mul f.right_inv
attribute [local simp] GradedSum.Biproduct.up_j GradedSum.Biproduct.up_i

def toBiproduct (w : Biproduct M.gradedSum N.gradedSum K.gradedSum) :
    Biproduct (Z.obj M).gradedSum (Z.obj N).gradedSum (Z.obj K).gradedSum where
 i := Z.map M K 0 w.i
 j := Z.map N K 0 w.j
 p := Z.map K M 0 w.p
 q := Z.map K N 0 w.q
 i_filtered := Z.preservesFiltration w.i_filtered
 p_filtered := Z.preservesFiltration w.p_filtered
 j_filtered := Z.preservesFiltration w.j_filtered
 q_filtered := Z.preservesFiltration w.q_filtered
 pi:=by rw [Z.map_zero (M:=M) (K:=M) (N:=K) w.i_filtered w.p_filtered, w.pi, Z.one]
 pj:= by convert (Z.map_zero (M:=N) (K:=M) (N:=K) w.j_filtered w.p_filtered).trans ?_ using 0; rw [w.pj,_root_.map_zero]
 qi:= by convert (Z.map_zero (M:=M) (K:=N) (N:=K) w.i_filtered w.q_filtered).trans ?_ using 0; rw [w.qi,_root_.map_zero]
 qj:= by rw [Z.map_zero (M:=N) (K:=N) (N:=K) w.j_filtered w.q_filtered,w.qj,Z.one]
 total:=by rw [Z.map_zero (M:=K) (K:=K) (N:=M) w.p_filtered w.i_filtered,Z.map_zero (M:=K) (K:=K) (N:=N) w.q_filtered w.j_filtered,← map_add,w.total,Z.one]

variable {f : M.Matrices N} (w : Extension K f)

def mapExtension : Extension (Z.obj K) (Z.map M N 1 f) := {
  toBiproduct := Z.toBiproduct (M := M) (N := N) (K := K) w.toBiproduct
  map_mem := Z.map_mem_hom w.map_mem
  differential_eq := by
    set t := Z.toBiproduct (M := M) (N := N) (K := K) w.toBiproduct
    apply t.ext_incl
    · rw [GradedSum.Biproduct.up_i]; have i := Z.map_diff (M := M) (N := K) w.i_filtered; simp only [zero_add] at i
      have v := Z.compose (((mem_hom_iff ..).mp w.map_mem).1) (N := N) (K := K) w.j_filtered
      simp only [zero_add] at v; rw [homDifferential_apply, χ_zero, one_smul, Extension.i_step w, add_comm (w.i*_), add_sub_cancel_right, v] at i; rw [homDifferential_apply, χ_zero, one_smul] at i
      exact sub_eq_iff_eq_add'.mp i.symm
    rw [GradedSum.Biproduct.up_j]; have i := ((mem_hom_iff ..).mp (Z.map_mem_hom w.j_mem_hom)).2; rw [homDifferential_apply, χ_zero, one_smul, sub_eq_zero] at i; exact i }

end ComplexFunctor
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Classical GradedSum ChainComplex
open scoped BigOperators Matrix
noncomputable section
variable {A B C D E F : Type} [Fintype A][Finite B][Fintype C][Finite D][Fintype E][Finite F]
namespace TensorOperation
variable (Z : TensorOperation A B C D E F)

def left (M : ChainComplex A B) : ComplexFunctor C D E F where
 obj x := Z.tensorComplex M x
 map x y h := Z.mapPair h _ _ _ _ (1 : M.Matrices M)
 preservesFiltration {x y f h k} i := by
   have x := (Z.tensor_filtered (one_filtered (F := M.gradedSum)) i); simp only [zero_add] at x; exact x
 map_diff {x y f h k} i := by
   have e := Z.homDifferential_tensor (one_filtered (F := M.gradedSum)) i (M := M) (N := M) (X := x) (Y := y); simp only [zero_add] at e
   rw [((mem_hom_iff ..).mp (ChainComplex.one_mem_hom (M := M))).2, Z.tensor_zero_left, zero_add,
       χ_zero, one_smul] at e
   exact e.symm
 compose {x y p f g h j q r} i u := by
   have x := (Z.interchange (one_filtered (F := M.gradedSum)) i (one_filtered (F := M.gradedSum)) u).symm ; simp only [mul_zero, χ_zero, one_smul, one_mul] at x; exact x
 one x := Z.tensor_id M.gradedSum x.gradedSum

def right (N : ChainComplex C D) : ComplexFunctor A B E F where
 obj x := Z.tensorComplex x N
 map x y _ := (Z.mapPair 0 _ _ _ _).flip (1 : N.Matrices N)
 preservesFiltration {x y f h k} i := by
   have x := (Z.tensor_filtered i (one_filtered (F := N.gradedSum))); simp only [add_zero] at x; exact x
 map_diff {x y f h k} i := by
   have e := Z.homDifferential_tensor (M := x) (N := y) (X := N) (Y := N) i (one_filtered (F := N.gradedSum)); rw [add_zero, ((mem_hom_iff ..).mp (ChainComplex.one_mem_hom (M := N))).2, Z.tensor_zero_right, smul_zero, add_zero] at e; exact e.symm
 compose {x y p f g h j q r} i u := by
   have x := (Z.interchange i (one_filtered (F := N.gradedSum)) u (one_filtered (F := N.gradedSum))).symm; simp only [zero_mul, χ_zero, one_smul, one_mul, add_zero] at x; exact x
 one x := Z.tensor_id x.gradedSum N.gradedSum

end TensorOperation
namespace MatchingOperation

def toComplexFunctor (U : MatchingOperation A B C D) : ComplexFunctor A B C D where
 obj x := U.mapComplex x
 map _x _y _ := U.mapMatrix _ _
 preservesFiltration := U.map_filtered
 map_diff := fun i => U.map_differential i
 compose := fun i j => U.mapMatrix_mul (mem_filteredMaps_iff.mp i).filtered (mem_filteredMaps_iff.mp j).filtered
 one _x := U.id _

end MatchingOperation
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Function GradedSum ChainComplex Matching Fintype Classical
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type} [Fintype A][Finite B]

namespace ChainComplex
variable (M : ChainComplex A B) (h q : ℤ)

namespace HomotopyEquiv
variable {M N : ChainComplex A B} {h q} (e : HomotopyEquiv M N h q)

def rescale (k : ℂ) (i : k ≠ 0) : HomotopyEquiv M N h q := {
 forward := k • e.forward
 inverse := k⁻¹ • e.inverse
 forward_mem := Submodule.smul_mem _ _ e.forward_mem
 inverse_mem := Submodule.smul_mem _ _ e.inverse_mem
 left_inv:= by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul, inv_mul_cancel₀ i,one_smul]; exact e.left_inv
 right_inv:= by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul, mul_inv_cancel₀ i,one_smul]; exact e.right_inv }

end HomotopyEquiv
end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes
