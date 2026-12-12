import OAI.Geometry.Skein.Lee.SimpleMaps

/-!
Splitting off a circle gives complementary projections. Cancellation in a complex of resolutions
reduces the bigon.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Classical Matching GradedSum ChainComplex
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type}[Fintype A][Finite B]
namespace ChainComplex.SingleTerm
variable {M N P : ChainComplex A B} {x y : Matching A B} {s : A ≃ B} {h a b c : ℤ}
variable (w : SingleTerm M x h a) (v : SingleTerm P y h b) (p : SingleTerm N y h c)
  (u : Components x s Unit) (d : ThroughMatching y s)

private abbrev constantColor (b : Bool) : Colors Unit := fun _ => b

@[simp] private lemma degree_constantColor (b : Bool) : degree (constantColor b) = dotDegree b := by
  simp [degree, constantColor]

def splitCircle (l : b = a-1) (g : c = a+1) : Biproduct P.gradedSum N.gradedSum M.gradedSum := by
  let z := ThroughMatching.loopMatrix y u (constantColor false)
  let x' := ThroughMatching.loopMatrix y u (constantColor true)
  have i : z∈ Matching.filteredMaps y x (-1) := by have h := ThroughMatching.loopMatrix_filtered (M:=y) d u (constantColor false); rwa [degree_constantColor] at h
  have j : x'∈Matching.filteredMaps y x 1 := by have h:= ThroughMatching.loopMatrix_filtered d u (constantColor true); rwa [degree_constantColor] at h
  refine {
    i := v.extendMatrix w z
    p := w.extendMatrix v x'.transpose
    j := p.extendMatrix w x'
    q := w.extendMatrix p z.transpose
    i_filtered := ((ChainComplex.mem_hom_iff ..).mp ((v.mem_hom_iff w (by omega : h = 0+h) (by omega : (-1 : ℤ) = 0+b-a) _).mpr (v.restrict_extend w z |>.symm ▸ i))).1
    p_filtered := ((ChainComplex.mem_hom_iff ..).mp ((w.mem_hom_iff v (by omega : h = 0+h) (by omega : (1 : ℤ) = 0+a-b) _).mpr ((w.restrict_extend v _).symm ▸ (transpose_filtered j)))).1
    j_filtered := ((ChainComplex.mem_hom_iff ..).mp ((p.mem_hom_iff w (by omega : h = 0+h) (by omega : (1 : ℤ) = 0+c-a) _).mpr ((p.restrict_extend w _).symm ▸ j))).1
    q_filtered := ((ChainComplex.mem_hom_iff ..).mp ((w.mem_hom_iff p (by omega : h = 0+h) (by omega : (-1 : ℤ) = 0+a-c) _).mpr ((w.restrict_extend p _).symm ▸ transpose_filtered i))).1
    pi := v.injective_restrict v ?_
    qj := p.injective_restrict p ?_
    pj := p.injective_restrict v ?_
    qi := v.injective_restrict p ?_
    total := w.injective_restrict w ?_ }
  all_goals try rw [restrict_mul (p := w)]
  any_goals simp only [restrict_one, restrict_zero, post_add, restrict_extend]
  · have h := ThroughMatching.loopMatrix_orthogonal d u (constantColor false) (constantColor false); rw [ite_eq_left rfl] at h; exact h
  · have h := ThroughMatching.loopMatrix_orthogonal d u (constantColor false) (constantColor true); rw [ite_eq_right (show constantColor false ≠ constantColor true from constantColor_ne_complement false)] at h; exact h
  · have h := ThroughMatching.loopMatrix_orthogonal d u (constantColor true) (constantColor false); rw [ite_eq_right (show constantColor true ≠ constantColor false from constantColor_ne_complement true)] at h; exact h
  · have h := ThroughMatching.loopMatrix_orthogonal d u (constantColor true) (constantColor true); rw [ite_eq_left rfl] at h; exact h
  let E : Bool≃ Colors Unit :=
    Equiv.ofBijective constantColor ⟨fun a b h => congrFun h (),
        fun a => ⟨a (), funext fun ⟨⟩ => rfl⟩⟩
  have h := ThroughMatching.sum_loopMatrix d u; rw [← E.sum_comp, Fintype.sum_bool] at h
  rw [restrict_mul (p := v), restrict_mul (p := p), restrict_extend, restrict_extend, restrict_extend, restrict_extend, add_comm]; rw [show ThroughMatching.complement (E true) = constantColor false from (by funext i; change (!true) = false; rfl), show ThroughMatching.complement (E false) = constantColor true from (by funext i; change (!false) = true; rfl), show E true = constantColor true from rfl, show E false = constantColor false from rfl] at h; exact h
where
 constantColor_ne_complement (i : Bool) : constantColor i≠ constantColor (!i) := fun t=>by have t : i= !i:=congrFun t (); cases i<;>contradiction
end ChainComplex.SingleTerm
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes

open Function Classical Matching ChainComplex GradedSum
open scoped BigOperators Matrix
noncomputable section
variable {A B : Type}[Fintype A][Finite B] {M N K P : ChainComplex A B}
  {x y z : Matching A B} {s : A≃ B} {h r c q b : ℤ}
namespace ChainComplex

structure HasFilteredInverse (M N : ChainComplex A B) (f : M.Matrices N) (i : ℤ) : Prop where
 exists_inverse : ∃ l ∈ ChainComplex.filteredMaps N M i 0, f*l = 1 ∧ l*f = 1

namespace SingleTerm
-- Choose a row with exactly one nonzero entry.
def HasSingletonRow (M N : ChainComplex A B) (f : M.Matrices N) :=
  ∃ u v, f u v ≠ 0 ∧ ∀ w, v ≠ w→ f u w = 0

def HasSingletonColumn (M N : ChainComplex A B) (f : M.Matrices N) :=
  ∃ u v, f u v ≠ 0 ∧ ∀w, u ≠ w→f w v = 0

variable (w : SingleTerm M x h q) (p : SingleTerm P y h r) (d : SingleTerm N z c b)
  (u : Components x s Unit) (g : ThroughMatching y s) (t : ThroughMatching z s)

include p g in
lemma one_ne_zero : (1 : P.Matrices P) ≠ 0 := fun e => by
  let i := p.stateEquiv (g.extend (fun _ => true)); have a := congrFun (congrFun e i) i; simp at a

include w p u g d t
lemma invertible_precomp (v : P.Matrices M) (k : v ∈ ChainComplex.filteredMaps P M 0 0) (a : v ≠ 0)
    (i : c = 1+h) (l : r = q-1) (s' : b = r) (f : M.Matrices N) (o : f ∈ Hom M N 1 0)
    (e : HasSingletonRow M N f) :
    HasFilteredInverse P N (f*v) (-1) := by
  have f' : f*v∈ Hom P N 1 0 := by simpa only [add_zero] using mul_mem_hom o (p.concentrated.mem_hom w.concentrated k)
  obtain ⟨j, l'⟩ : ∃ j : N.Matrices P, j ∈ Hom N P (-(1 : ℤ)) (-0) ∧ (f*v)*j = 1 ∧ j*(f*v) = 1 := by
    apply p.exists_inverse d i (by rw [s', zero_add]) (Components.ofLoopEquiv g t (Equiv.refl _))
      (CircleCoordinates.diagonalCoordinates g t (by simp)) f'
    obtain ⟨x, y, J, H⟩ := e
    obtain ⟨x, rfl⟩ := d.stateEquiv.surjective x; obtain ⟨y, rfl⟩ := w.stateEquiv.surjective y
    let a' := g.extend y.L
    have W :=
      p.restrict_entry_ne_zero w (by rw [zero_add]) (by omega : -(1 : ℤ) = 0+r-q)
        (CircleCoordinates.diagonalCoordinates g u (by simp))
        (p.concentrated.mem_hom w.concentrated k) a a' y ((Components.aligned g u).mpr
          (g.left_extend y.L))
    intro V; apply mul_ne_zero J W; rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun z : M.gradedSum.State => f (d.stateEquiv x) z*v z (p.stateEquiv a')) (w.stateEquiv y)]; exacts [congrFun (congrFun V (d.stateEquiv x)) _, fun i _ t => mul_eq_zero_of_left (H i (Ne.symm t)) _, by simp]
  exact ⟨⟨j, (by rw [neg_zero] at l'; exact ((ChainComplex.mem_hom_iff ..).mp l'.1).1), l'.2⟩⟩

lemma invertible_postcomp (v : M.Matrices P) (k : v ∈ ChainComplex.filteredMaps M P 0 0) (a : v ≠ 0)
    (i : h = 1+c) (l : r = q+1) (s' : b = r) (f : N.Matrices M) (o : f ∈ Hom N M 1 0)
    (e : HasSingletonColumn N M f) :
    HasFilteredInverse N P (v*f) (-1) := by
  have f' : v*f∈ Hom N P 1 0 := by simpa only [zero_add] using mul_mem_hom (w.concentrated.mem_hom p.concentrated k) o
  obtain ⟨z, l'⟩ : ∃ z : P.Matrices N, z ∈ Hom P N (-(1 : ℤ)) (-0) ∧ (v*f)*z = 1 ∧ z*(v*f) = 1 := by
    apply d.exists_inverse p i (by rw [s', zero_add]) (Components.ofLoopEquiv t g (Equiv.refl _))
      (CircleCoordinates.diagonalCoordinates t g (by simp)) f'
    obtain ⟨x, y, J, H⟩ := e
    obtain ⟨x, rfl⟩ := w.stateEquiv.surjective x; obtain ⟨y, rfl⟩ := d.stateEquiv.surjective y
    let b' := g.extend x.L
    have W :=
      w.restrict_entry_ne_zero p (by rw [zero_add]) (by omega : -(1 : ℤ) = 0+q-r)
        (CircleCoordinates.diagonalCoordinates u g (by simp))
        (w.concentrated.mem_hom p.concentrated k) a x b' ((Components.aligned u g).mpr
          (g.left_extend _).symm)
    intro T; apply mul_ne_zero W J; rw [← Finset.sum_eq_single (s := Finset.univ) (f := fun a => v (p.stateEquiv b') a*f a (d.stateEquiv y)) (w.stateEquiv x)]
    · exact congrFun (congrFun T (p.stateEquiv b')) _
    · exact fun c _ u => mul_eq_zero_of_right _ (H c (Ne.symm u))
    simp
  exact ⟨⟨z, (by rw [neg_zero] at l'; exact ((ChainComplex.mem_hom_iff ..).mp l'.1).1), l'.2⟩⟩

end SingleTerm
end ChainComplex
end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Fintype Classical Matching GradedSum
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type}[Fintype A][Finite B] {M N P X Y : ChainComplex A B} {f : M.Matrices N}
namespace Extension
variable (u : Extension P f) {h : ℤ}

attribute [local simp] Biproduct.qi Biproduct.pj Biproduct.qj Biproduct.pi Biproduct.total
include u in
lemma removeFirst (z : Biproduct X.gradedSum Y.gradedSum M.gradedSum) (_a : X.Concentrated h)
    (b : Y.Concentrated h)
    (e : HasFilteredInverse X N (f*z.i) (-1)) : Nonempty (HomotopyEquiv P Y 0 0) := by
  obtain ⟨x, g, t, k⟩ := e.exists_inverse
  let V : Cancellation P X N Y := {
    i := u.i*z.i, j := u.j, p := z.p*u.p, q := u.q, lift := u.i*z.j, lower := z.q*u.p
    i_filtered:= by simpa only [add_zero] using mul_filtered u.i_filtered z.i_filtered
    q_filtered := u.q_filtered
    lift_filtered:= by simpa only [add_zero] using mul_filtered u.i_filtered z.j_filtered
    lower_filtered:=by simpa only [add_zero] using mul_filtered z.q_filtered u.p_filtered
    qi:= by simp [← Matrix.mul_assoc]
    li:= by rw [Matrix.mul_assoc z.q, ← Matrix.mul_assoc u.p]; simp
    ql:= by simp [← Matrix.mul_assoc]
    ll:=by rw [Matrix.mul_assoc z.q, ← Matrix.mul_assoc u.p]; simp
    sum_eq_id := by
      rw [add_right_comm, Matrix.mul_assoc u.i, Matrix.mul_assoc u.i z.j, ←Matrix.mul_add, ← Matrix.mul_assoc z.i, ← Matrix.mul_assoc z.j, ← Matrix.add_mul]; simp }
  have U : V.q * P.d * V.i = f*z.i := by
    change u.q*P.d*(u.i*z.i) = _; rw [u.step_q, Matrix.add_mul]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc u.q u.i z.i, ← Matrix.mul_assoc u.p u.i z.i]
  apply V.remove x g
  · rw [← Matrix.mul_assoc V.q, U]; exact k
  · rw [U];exact t
  have w : V.lower*P.d*V.lift ∈ ChainComplex.filteredMaps Y Y (0+1+0) (0+0+0) :=
    mul_filtered (mul_filtered V.lower_filtered P.d_filtered) V.lift_filtered
  have i := b.eq_zero b (by omega) w
  have l :=
    mul_filtered (mul_filtered (mul_filtered (mul_filtered
            (mul_filtered (mul_filtered V.lower_filtered P.d_filtered) V.i_filtered) g)
          V.q_filtered) P.d_filtered) V.lift_filtered
  rw [b.d_eq_zero, i, b.eq_zero b (by omega) l, sub_zero]

include u in
lemma removeLast (z : Biproduct X.gradedSum Y.gradedSum N.gradedSum) (a : X.Concentrated h)
    (_b : Y.Concentrated h)
    (e : HasFilteredInverse M Y (z.q*f) (-1)) : Nonempty (HomotopyEquiv P X 0 0) := by
  obtain ⟨x, g, t, k⟩ := e.exists_inverse
  let V : Cancellation P M Y X := {
    i := u.i, p := u.p, j := u.j*z.j, q := z.q*u.q, lift := u.j*z.i, lower := z.p*u.q
    i_filtered := u.i_filtered
    q_filtered:=by simpa only [add_zero] using mul_filtered z.q_filtered u.q_filtered
    lift_filtered:= by simpa only [add_zero] using mul_filtered u.j_filtered z.i_filtered
    lower_filtered:= by simpa only [add_zero] using mul_filtered z.p_filtered u.q_filtered
    qi:=by simp [Matrix.mul_assoc]
    li:=by simp [Matrix.mul_assoc]
    ql:=by rw [Matrix.mul_assoc z.q,← Matrix.mul_assoc u.q]; simp
    ll:=by rw [Matrix.mul_assoc z.p,← Matrix.mul_assoc u.q]; simp
    sum_eq_id:=by rw [add_assoc,Matrix.mul_assoc u.j z.j,Matrix.mul_assoc u.j z.i,← Matrix.mul_add, ← Matrix.mul_assoc z.j,← Matrix.mul_assoc z.i, ← Matrix.add_mul,add_comm (z.j*_)];simp }
  have l : V.q*P.d*V.i=z.q*f := by change (z.q*u.q)*P.d*u.i=_; rw [Matrix.mul_assoc z.q u.q P.d, u.step_q]; simp [Matrix.mul_assoc, Matrix.mul_add,Matrix.add_mul]
  apply V.remove x g
  · rw [← Matrix.mul_assoc V.q, l]; exact k
  · rw [l]; exact t
  have w := mul_filtered (mul_filtered V.lower_filtered P.d_filtered) V.lift_filtered
  have j :=
    mul_filtered (mul_filtered (mul_filtered (mul_filtered
            (mul_filtered (mul_filtered V.lower_filtered P.d_filtered) V.i_filtered) g)
          V.q_filtered) P.d_filtered) V.lift_filtered
  rw [a.d_eq_zero, a.eq_zero a (by omega) w, a.eq_zero a (by omega) j, sub_zero]

end Extension
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

namespace OAI.Geometry.Skein.Lee.Complexes.GradedSum

open Function Classical Matching GradedSum
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type}[Fintype A][Finite B]

structure Retract (M N : GradedSum A B) where
  incl : M.Maps N
  proj : N.Maps M
  incl_filtered : incl ∈ M.filteredMaps N 0 0
  proj_filtered : proj ∈ N.filteredMaps M 0 0
  proj_incl : proj*incl = 1

namespace Retract
variable {M N T P X Y Q : GradedSum A B} (v : Retract M T) (p : Retract N T) (g : Retract T P)

def projector := v.incl*v.proj

structure Orthogonal (v : Retract M T) (p : Retract N T) : Prop where
  left : v.proj*p.incl = 0
  right : p.proj*v.incl = 0

lemma Orthogonal.symm {v : Retract M T} {p : Retract N T} (i : Orthogonal v p) : Orthogonal p v :=
  ⟨i.right, i.left⟩

def comp : Retract M P :=
  ⟨g.incl*v.incl,
      v.proj*g.proj, by simpa only [add_zero] using mul_filtered g.incl_filtered v.incl_filtered, by simpa only [add_zero] using mul_filtered v.proj_filtered g.proj_filtered, by rw [Matrix.mul_assoc v.proj, ← Matrix.mul_assoc g.proj, g.proj_incl, Matrix.one_mul]; exact v.proj_incl⟩

lemma orthogonal_comp (i : Orthogonal v p) : Orthogonal (v.comp g) (p.comp g) := by
  constructor
  all_goals simp only [comp]; rw [Matrix.mul_assoc,← Matrix.mul_assoc g.proj,g.proj_incl]; first | simpa using i.left | simpa using i.right

lemma Orthogonal.pass_left {v : Retract M T} {p : Retract N T} (i : Orthogonal v p)
    (x : Retract X M) :
    Orthogonal (x.comp v) p :=
  ⟨by change (_*v.proj)*p.incl = 0; rw [Matrix.mul_assoc, i.left, Matrix.mul_zero], by change p.proj*(v.incl*x.incl) = 0; rw [← Matrix.mul_assoc, i.right, Matrix.zero_mul]⟩

variable (z : Biproduct M N P)

def ofOrthogonal (t : Orthogonal v p) : Retract P T where
 incl := v.incl*z.p+p.incl*z.q
 proj := z.i*v.proj+z.j*p.proj
 incl_filtered:= by simpa only [add_zero] using Submodule.add_mem _ (mul_filtered v.incl_filtered z.p_filtered) (mul_filtered p.incl_filtered z.q_filtered)
 proj_filtered:= by simpa only [add_zero] using Submodule.add_mem _ (mul_filtered z.i_filtered v.proj_filtered) (mul_filtered z.j_filtered p.proj_filtered)
 proj_incl:=by rw [Matrix.mul_add,Matrix.add_mul, Matrix.add_mul]; simp [Matrix.mul_assoc,← Matrix.mul_assoc v.proj,← Matrix.mul_assoc p.proj,t.left,t.right,v.proj_incl,p.proj_incl,z.total]

theorem Orthogonal.wedge_left {v : Retract M T} {p : Retract N T} (x : Retract X T)
    (i : Orthogonal v p) (u : Orthogonal v x) (e : Orthogonal p x) :
    Orthogonal (ofOrthogonal v p z i) x := by
  constructor <;> simp only [ofOrthogonal] <;> simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc x.proj, u.left, u.right, e.left, e.right]

lemma projector_ofOrthogonal (t : Orthogonal v p) :
    (v.ofOrthogonal p z t).projector = v.projector+p.projector := by
  simp only [projector, ofOrthogonal]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul];simp [Matrix.mul_assoc, ← Matrix.mul_assoc z.p, ← Matrix.mul_assoc z.q, z.pi, z.pj, z.qi, z.qj]

end Retract
namespace Biproduct
variable {M N P T : GradedSum A B} (k : Biproduct M N P)

protected abbrev left : Retract M P := ⟨k.i, k.p, k.i_filtered, k.p_filtered, k.pi⟩

protected abbrev right : Retract N P := ⟨k.j, k.q, k.j_filtered, k.q_filtered, k.qj⟩

lemma orthogonal : Retract.Orthogonal k.left k.right := ⟨k.pj, k.qi⟩

lemma projector_comp (t : Retract P T) :
    (k.left.comp t).projector+(k.right.comp t).projector = t.projector :=
  calc _ = t.incl*(k.i*k.p+k.j*k.q)*t.proj := by simp [Retract.comp,Retract.projector,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
       _=_ := by rw [k.total]; simp [Retract.projector]

end Biproduct
end

end OAI.Geometry.Skein.Lee.Complexes.GradedSum

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

open Function Fintype Classical GradedSum
open scoped Matrix BigOperators
noncomputable section
variable {A B : Type}[Fintype A][Finite B]
namespace CancellationCriterion

abbrev SplitInclusion (T M : ChainComplex A B) := Retract M.gradedSum T.gradedSum

variable {M N T X Y P : ChainComplex A B} {h : ℤ} (a : M.Concentrated (h-1))
  (b : N.Concentrated (h+1)) (t : X.Concentrated h) (v : Y.Concentrated h) (f : P.Concentrated h)
variable (i : SplitInclusion T M) (j : SplitInclusion T N) (x : SplitInclusion T X)
  (y : SplitInclusion T Y) (p : SplitInclusion T P)

private lemma orthogonal (u : SplitInclusion T M) (v : SplitInclusion T N) {h k}
    (g : M.Concentrated h) (w : N.Concentrated k) (d : h ≠ k) :
    Retract.Orthogonal u v :=
  ⟨w.eq_zero g (by omega) (mul_filtered u.proj_filtered v.incl_filtered),
      g.eq_zero w (by omega) (mul_filtered v.proj_filtered u.incl_filtered)⟩
local notation "D" => T.d
include a b t v f
-- Entry signs arbitrary already included.
lemma exists_equiv (u : Retract.Orthogonal x y) (r : Retract.Orthogonal x p)
    (k : Retract.Orthogonal y p) (c : i.projector+j.projector+x.projector+y.projector+p.projector =
      1)
    (l : HasFilteredInverse M Y (y.proj*T.d*i.incl) (-1)) (g : HasFilteredInverse X N
        (j.proj*T.d*x.incl) (-1)) : Nonempty (HomotopyEquiv T P 0 0) := by
  let Q := zeroDifferential (GradedSum.directSum M.gradedSum X.gradedSum); let R := zeroDifferential (GradedSum.directSum Y.gradedSum N.gradedSum)
  let e : Biproduct M.gradedSum X.gradedSum Q.gradedSum := GradedSum.joined ..; let d : Biproduct Y.gradedSum N.gradedSum R.gradedSum := GradedSum.joined ..
  have τ := orthogonal i x a t (by omega); have σ := orthogonal y j v b (by omega)
  let U := Retract.ofOrthogonal i x e τ; let V := Retract.ofOrthogonal y j d σ
  have m : Retract.Orthogonal U V :=
    Retract.Orthogonal.wedge_left e V τ (Retract.Orthogonal.symm
        (Retract.Orthogonal.wedge_left d i σ (orthogonal y i v a (by omega))
          (orthogonal j i b a (by omega))))
    (Retract.Orthogonal.symm (Retract.Orthogonal.wedge_left d x σ u.symm (orthogonal j x b t (by omega))))
  let F : Cancellation T Q R P := {
    i := U.incl, p := U.proj, j := V.incl, q := V.proj, lift := p.incl, lower := p.proj
    i_filtered := U.incl_filtered, q_filtered := V.proj_filtered, lift_filtered := p.incl_filtered, lower_filtered := p.proj_filtered
    qi := m.right, ll := p.proj_incl
    li := (Retract.Orthogonal.wedge_left e p τ (orthogonal i p a f (by omega)) r).right
    ql := (Retract.Orthogonal.wedge_left d p σ k (orthogonal j p b f (by omega))).left
    sum_eq_id:= by change U.projector+V.projector+p.projector=_;rw [Retract.projector_ofOrthogonal, Retract.projector_ofOrthogonal]; convert c using 1; abel }
  have q : F.q*T.d*F.i = e.upper d (y.proj*T.d*i.incl) (j.proj*T.d*x.incl) 0 := by
    have qx :=
      a.eq_zero b (by omega) (mul_filtered (mul_filtered j.proj_filtered T.d_filtered)
          i.incl_filtered)
    have jy :=
      t.eq_zero v (by omega) (mul_filtered (mul_filtered y.proj_filtered T.d_filtered)
          x.incl_filtered)
    change (Retract.ofOrthogonal y j d σ).proj*D*(Retract.ofOrthogonal i x e τ).incl = _
    simp only [Retract.ofOrthogonal, Matrix.mul_add, Matrix.add_mul, GradedSum.Biproduct.upper, Matrix.zero_mul, add_zero];
    simp_rw [←Matrix.mul_assoc]
    have E : d.i*y.proj*D*x.incl=0 := by rw [Matrix.mul_assoc d.i _ _,Matrix.mul_assoc d.i _ _,jy,Matrix.mul_zero]
    have J : d.j*j.proj*D*i.incl=0:= by rw [Matrix.mul_assoc d.j _ _,Matrix.mul_assoc d.j _ _,qx,Matrix.mul_zero]
    rw [E, J, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add]
  obtain ⟨l₀, h₁, p₁, q₁⟩ := l.exists_inverse; obtain ⟨g₀, h₂, p₂, q₂⟩ := g.exists_inverse
  set z := d.upper e l₀ g₀ 0
  have h : z ∈ ChainComplex.filteredMaps R Q (-1) 0 := d.upper_filtered e h₁ h₂ (by simp)
  apply F.remove z h
  · rw [← Matrix.mul_assoc F.q, q]; unfold z; rw [GradedSum.Biproduct.up_mul, q₁, q₂]; simp [GradedSum.Biproduct.upper_identity]
  · rw [q]; unfold z; rw [GradedSum.Biproduct.up_mul, p₁, p₂]; simp [GradedSum.Biproduct.upper_identity]
  have w := mul_filtered (mul_filtered F.lower_filtered T.d_filtered) F.lift_filtered
  have i :=
    mul_filtered (mul_filtered (mul_filtered (mul_filtered
            (mul_filtered (mul_filtered F.lower_filtered T.d_filtered) F.i_filtered) h)
          F.q_filtered) T.d_filtered) F.lift_filtered
  rw [f.d_eq_zero, f.eq_zero f (by omega) w, f.eq_zero f (by omega) i, sub_zero]

end CancellationCriterion
end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex

/-!
## Resolving at a retained crossing

Convert a combinatorial coordinate condition to a `Extension`.
-/

namespace OAI.Geometry.Skein.Lee.Complexes

noncomputable section

open scoped Matrix Classical

variable {A B : Type} [Fintype A][Finite B]

namespace GradedSum.Summand
variable {M N P Q : GradedSum A B}

open WeightedEmbedding

lemma block_apply (u : Summand M N) (v : Summand P Q) (f : N.Maps Q) (a b) :
    ((v.proj*f)*u.lift) a b = f (v.stateEmbedding a) (u.stateEmbedding b) := by
  rw [lift, mul_matrix, mul_one, Matrix.mul_apply, Finset.sum_eq_single (v.stateEmbedding a)]
  · change matrix v.stateEmbedding (fun _ => 1) (v.stateEmbedding a) a * _ = _
    rw [matrix_apply, one_mul]
  · intro x _ h
    change matrix v.stateEmbedding (fun _ => 1) x a * _ = _
    rw [matrix_comp, ite_eq_right (Ne.symm h), zero_mul]
  simp

def toRetract (u : Summand M N) : Retract M N :=
  ⟨u.lift, u.proj, u.incl_filtered, u.proj_filtered, u.proj_incl⟩

end GradedSum.Summand

namespace ChainComplex
open GradedSum

structure TriangularSplitting (M N T : ChainComplex A B) where
  L : Summand M.gradedSum T.gradedSum
  R : Summand N.gradedSum T.gradedSum
  disjoint (x y) : L.stateEmbedding x ≠ R.stateEmbedding y
  cover (z) : z ∈ Set.range L.stateEmbedding ∨ z ∈ Set.range R.stateEmbedding
  left_differential (x y) : T.d (L.stateEmbedding x) (L.stateEmbedding y) = M.d x y
  right_differential (x y) : T.d (R.stateEmbedding x) (R.stateEmbedding y) = N.d x y
  upper_zero (x y) : T.d (L.stateEmbedding x) (R.stateEmbedding y) = 0

variable {M N T : ChainComplex A B} (s : TriangularSplitting M N T)
namespace TriangularSplitting

def bridge : Matrices M N := Matrix.of fun y x => T.d (s.R.stateEmbedding y) (s.L.stateEmbedding x)

abbrev biproduct : Biproduct M.gradedSum N.gradedSum T.gradedSum :=
  s.L.toBiproduct s.R s.disjoint s.cover

lemma differential_left : s.biproduct.p * T.d * s.biproduct.i = M.d := Matrix.ext fun x y =>
  (Summand.block_apply ..).trans (s.left_differential x y)

lemma differential_right : s.biproduct.q * T.d * s.biproduct.j = N.d := Matrix.ext fun x y =>
  (Summand.block_apply ..).trans (s.right_differential x y)

lemma differential_upper_zero : s.biproduct.p * T.d * s.biproduct.j = 0 := Matrix.ext fun x y =>
  (Summand.block_apply ..).trans (s.upper_zero x y)

lemma differential_bridge : s.biproduct.q * T.d * s.biproduct.i = s.bridge := Matrix.ext fun _ _ =>
  Summand.block_apply ..

attribute [local simp] Biproduct.pi Biproduct.qi Biproduct.qj Biproduct.pj

lemma proj_left_d : s.biproduct.p*T.d = M.d*s.biproduct.p := by
  apply s.biproduct.ext_incl
  · rw [differential_left]; simp [Matrix.mul_assoc]
  rw [differential_upper_zero]; simp [Matrix.mul_assoc]

lemma proj_right_d : s.biproduct.q*T.d = N.d*s.biproduct.q+s.bridge*s.biproduct.p := by
  apply s.biproduct.ext_incl
  · rw [differential_bridge]; simp [Matrix.add_mul, Matrix.mul_assoc]
  rw [differential_right]; simp [Matrix.add_mul, Matrix.mul_assoc]

def extension : Extension T s.bridge where
  toBiproduct := s.biproduct
  map_mem := by
    have w : (N.d*s.bridge + s.bridge*M.d) = 0 := by
      have h : s.biproduct.q*T.d*T.d*s.biproduct.i = 0 := by rw [Matrix.mul_assoc s.biproduct.q,T.d_sq_zero]; simp
      rwa [s.proj_right_d, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc N.d,
        Matrix.mul_assoc s.bridge, Matrix.mul_assoc N.d,
        Matrix.mul_assoc s.bridge, s.differential_left, s.differential_bridge] at h
    refine (mem_hom_iff ..).mpr ⟨?_, by simpa [homDifferential_apply] using w⟩
    rw [← s.differential_bridge]
    exact mul_filtered (mul_filtered s.biproduct.q_filtered T.d_filtered) s.biproduct.i_filtered
  differential_eq := s.biproduct.ext_proj ((s.biproduct.p_up ..).symm ▸ s.proj_left_d)
    ((s.biproduct.q_up ..).symm ▸ s.proj_right_d)

end TriangularSplitting
end ChainComplex

end

end OAI.Geometry.Skein.Lee.Complexes

namespace OAI.Geometry.Skein.Lee.Complexes.ChainComplex

noncomputable section

open scoped Matrix Classical
open GradedSum Matching
variable {A B : Type} [Fintype A][Finite B]

namespace Vertex
variable {T : ChainComplex A B}

abbrev Index (T : ChainComplex A B) := T.gradedSum.Vertex

abbrev shape (i : Index T) := T.gradedSum.resolution i

abbrev h (i : Index T) := T.gradedSum.h i

abbrev q (i : Index T) := T.gradedSum.q i

abbrev differentialBlock (i j : Index T) := GradedSum.row T.d j i

variable {i : Index T}

def HasSingletonColumn (i j : Index T) :=
  ∃ b c, differentialBlock i j c b ≠ 0 ∧ ∀ c', c ≠ c' → differentialBlock i j c' b = 0

def HasSingletonRow (j k : Index T) :=
  ∃ b c, differentialBlock j k c b ≠ 0 ∧ ∀ b', b ≠ b' → differentialBlock j k c b' = 0

abbrev term (i : Index T) := shifted (shape i) (h i) (q i)

abbrev singleTerm (i : Index T) := SingleTerm.shiftedTerm (shape i) (h i) (q i)

def inclusion (i : Index T) : Summand (term i).gradedSum T.gradedSum where
  stateEmbedding := ⟨fun x => ⟨i, x.snd⟩, fun _ _ h => Sigma.ext rfl (Sigma.mk.inj h).2⟩
  vertexEmbedding := ⟨fun _ => i, fun _ _ _ => rfl⟩
  preserves _ := ColoringEquiv.refl _
  stateEmbedding_apply _ _ := rfl
  degree _ := ⟨rfl, rfl⟩

lemma range (i : Index T) (x : T.States) (v : x.1 = i) :
    x ∈ Set.range (inclusion i).stateEmbedding := by
  rcases x with ⟨i, s⟩; cases v
  exact ⟨⟨(), s⟩, rfl⟩

lemma disjoint {i j : Index T} (h : i ≠ j) (x y) :
    (inclusion i).stateEmbedding x ≠ (inclusion j).stateEmbedding y :=
  fun g => h (congrArg Sigma.fst g)

def termDifferential (i j : Index T) : (term i).Matrices (term j) :=
  Matrix.of fun x y => differentialBlock i j x.snd y.snd

lemma termDifferential_eq (i j : Index T) :
    (inclusion j).proj * T.d * (inclusion i).lift = termDifferential i j :=
  Matrix.ext fun _ _ => Summand.block_apply ..

lemma termDifferential_mem_hom (i j : Index T) :
    termDifferential i j ∈ Hom (term i) (term j) 1 0 := by
  rw [← termDifferential_eq]
  exact (singleTerm i).concentrated.mem_hom (singleTerm j).concentrated
    (mul_filtered (mul_filtered (inclusion j).proj_filtered T.d_filtered) (inclusion i).incl_filtered)

lemma HasSingletonColumn.in_ {i j : Index T} (v : HasSingletonColumn i j) :
    SingleTerm.HasSingletonColumn (term i) (term j) (termDifferential i j) := by
  obtain ⟨b, c, u, e⟩ := v
  exact ⟨⟨(), c⟩, ⟨(), b⟩, u, fun s h => e _ (fun x => h (Sigma.ext rfl (heq_of_eq x)))⟩

lemma HasSingletonRow.out {i j : Index T} (v : HasSingletonRow i j) :
    SingleTerm.HasSingletonRow (term i) (term j) (termDifferential i j) := by
  obtain ⟨b, c, u, e⟩ := v
  exact ⟨⟨(), c⟩, ⟨(), b⟩, u, fun s h => e _ (fun x => h (Sigma.ext rfl (heq_of_eq x)))⟩

variable {π : A ≃ B} {i j : Index T}

abbrev lower (π : A ≃ B) (i : Index T) := shifted (through π) (h i) (q i - 1)

abbrev higher (π : A ≃ B) (i : Index T) := shifted (through π) (h i) (q i + 1)

abbrev throughComponents (π : A ≃ B) : ThroughMatching (through π) π :=
  Components.throughComponents ..

def splitCircle (w : Components (shape j) π Unit) :
    Biproduct (lower π j).gradedSum (higher π j).gradedSum (term j).gradedSum :=
  (singleTerm j).splitCircle (SingleTerm.shiftedTerm _ _ _) (SingleTerm.shiftedTerm _ _ _) w
    (throughComponents _) rfl rfl

lemma on_entry (e : HasSingletonColumn i j)
    (a : h i = h j - 1) (b : q i = q j + 1)
    (v : ThroughMatching (shape i) π) (w : Components (shape j) π Unit) :
    HasFilteredInverse (term i) (higher π j) ((splitCircle w).q * termDifferential i j) (-1) := by
  refine (singleTerm j).invertible_postcomp (SingleTerm.shiftedTerm (through π) (h j) (q j+1))
    (singleTerm i)
    w (throughComponents _) v _ (splitCircle w).q_filtered ?_ (by omega) rfl b _ (termDifferential_mem_hom i j)
    (HasSingletonColumn.in_ e)
  intro E
  exact (SingleTerm.shiftedTerm _ _ _).one_ne_zero (throughComponents _) (by
    rw [← (splitCircle w).qj, E, Matrix.zero_mul])

lemma on_leaving (e : HasSingletonRow j i)
    (a : h i = h j + 1) (b : q i = q j - 1)
    (v : ThroughMatching (shape i) π) (w : Components (shape j) π Unit) :
    HasFilteredInverse (lower π j) (term i) (termDifferential j i * (splitCircle w).i) (-1) := by
  refine (singleTerm j).invertible_precomp (SingleTerm.shiftedTerm (through π) (h j) (q j-1))
    (singleTerm i)
    w (throughComponents _) v _ (splitCircle w).i_filtered ?_ (by omega) rfl b _ (termDifferential_mem_hom j i)
    (HasSingletonRow.out e)
  intro E
  exact (SingleTerm.shiftedTerm _ _ _).one_ne_zero (throughComponents _) (by
    rw [← (splitCircle w).pi, E, Matrix.mul_zero])

def divide (both : ∀ k, k = i ∨ k = j) (up : h i < h j) :
    TriangularSplitting (term i) (term j) T where
  L := inclusion i
  R := inclusion j
  disjoint := disjoint (ne_of_apply_ne h (LT.lt.ne up))
  cover z := (both z.1).imp (range _ _) (range _ _)
  left_differential x y := by
    by_cases g : T.d ((inclusion i).stateEmbedding x) ((inclusion i).stateEmbedding y) = 0
    · exact g
    have w := (GradedSum.preserves T.d_filtered g).height
    change h i = 1 + h i at w
    omega
  right_differential x y := by
    by_cases g : T.d ((inclusion j).stateEmbedding x) ((inclusion j).stateEmbedding y) = 0
    · exact g
    have w := (GradedSum.preserves T.d_filtered g).height
    change h j = 1 + h j at w
    omega
  upper_zero x y := by
    by_contra g
    have w := (GradedSum.preserves T.d_filtered g).height
    change h i = 1 + h j at w
    omega

end Vertex

open Vertex

section Curl
variable {T : ChainComplex A B} {π : A ≃ B} {i j : Index T}
/-- First Reidemeister test, loop appears in j. -/
theorem positive_curl
    (both : ∀ k, k = i ∨ k = j)
    (v : ThroughMatching (shape i) π) (w : Components (shape j) π Unit)
    (a : h i = h j - 1) (b : q i = q j + 1)
    (e : HasSingletonColumn i j) : Nonempty (HomotopyEquiv T (lower π j) 0 0) :=
  (divide both (by omega)).extension.removeLast (splitCircle w)
    (Concentrated.shifted _ _ _) (Concentrated.shifted _ _ _) (on_entry e a b v w)

/-- First Reidemeister test, loop appears in i. -/
theorem negative_curl
    (both : ∀ k, k = i ∨ k = j)
    (v : ThroughMatching (shape j) π) (w : Components (shape i) π Unit)
    (a : h j = h i + 1) (b : q j = q i - 1)
    (e : HasSingletonRow i j) : Nonempty (HomotopyEquiv T (higher π i) 0 0) :=
  (divide both (by omega)).extension.removeFirst (splitCircle w)
    (Concentrated.shifted _ _ _) (Concentrated.shifted _ _ _) (on_leaving e a b v w)

end Curl

namespace Vertex
open GradedSum.Retract
variable {T : ChainComplex A B} {i j : Index T}

abbrev retract (i : Index T) := (inclusion i).toRetract

lemma orthogonal (u : i ≠ j) : Orthogonal (retract i) (retract j) := by
  have g (i j : Index T) (d : i ≠ j) : (retract i).proj*(retract j).incl = 0 := by
    change (retract i).proj * (WeightedEmbedding.matrix (inclusion j).stateEmbedding (fun _ => 1)) =
      _
    ext x y
    rw [WeightedEmbedding.mul_matrix]
    change WeightedEmbedding.matrix (inclusion i).stateEmbedding (fun _ => 1) _ _ * _ = _
    rw [WeightedEmbedding.matrix_comp, ite_eq_right (disjoint d x y), zero_mul]
    rfl
  exact ⟨g _ _ u, g _ _ u.symm⟩

lemma projector_apply (i : Index T) (x y) :
    (retract i).projector x y = if x = y ∧ x.fst = i then 1 else 0 := by
  by_cases v : x.1 = i
  · obtain ⟨x, rfl⟩ := range i x v
    unfold projector
    change (WeightedEmbedding.matrix (inclusion i).stateEmbedding (fun _ => 1) * _ :
        T.Matrices T) _ _ = _
    rw [WeightedEmbedding.matrix_mul, one_mul]
    change WeightedEmbedding.matrix (inclusion i).stateEmbedding (fun _ => 1) y x = _
    simp [WeightedEmbedding.matrix_comp, v]
  · simp only [v, and_false, ↓reduceIte]
    refine (Matrix.mul_apply).trans (Finset.sum_eq_zero fun u _ => ?_)
    change WeightedEmbedding.matrix (inclusion i).stateEmbedding (fun _ => 1) x u*_ = 0
    rw [WeightedEmbedding.matrix_comp, ite_eq_right, zero_mul]
    exact fun h => v (congrArg Sigma.fst h.symm)

lemma projector_sum_four {i j k l : Index T}
    (u : k ≠ l) (e : h i = h k -1) (f : h j = h k+1) (g : h l = h k)
    (r : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l) :
    (retract i).projector+(retract j).projector+(retract k).projector+(retract l).projector =
      1 := by
  have w : i ≠ j := ne_of_apply_ne h (by omega)
  have n : i ≠ k := ne_of_apply_ne h (by omega)
  have a : i ≠ l := ne_of_apply_ne h (by omega)
  have d : j ≠ k := ne_of_apply_ne h (by omega)
  have b : j ≠ l := ne_of_apply_ne h (by omega)
  ext x y
  simp_rw [Matrix.one_apply, Matrix.add_apply, projector_apply]
  by_cases v : x = y
  · simp only [v, true_and,↓reduceIte]
    rcases r y.fst with t|t|t|t
    all_goals rw [t]
    all_goals simp_all only [u.symm, n.symm, d.symm, w.symm, b.symm, a.symm, ↓reduceIte, add_zero, zero_add]
  simp [v]

end Vertex

variable {T : ChainComplex A B} {π : A≃B} {i j k l : Index T}

lemma bigon (u : k ≠ l)
    (r : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l)
    (v : ThroughMatching (shape i) π) (w : Components (shape k) π Unit)
      (t : ThroughMatching (shape j) π)
    (a : h i = h k - 1) (b : q i = q k+1)
    (c : h j = h k+1) (d : q j = q k-1)
    (f : h l = h k)
    (e : HasSingletonColumn i k) (e' : HasSingletonRow k j) :
    Nonempty (HomotopyEquiv T (term l) 0 0) := by
  let z := splitCircle w
  have Y := Vertex.orthogonal u
  apply CancellationCriterion.exists_equiv (T := T)
    (a ▸ (singleTerm i).concentrated)
    (show (term j).Concentrated (h k+1) by rw [←c]; exact (singleTerm j).concentrated)
    (Concentrated.shifted _ _ _) (Concentrated.shifted _ _ _)
    (show (term l).Concentrated (h k) by rw [←f]; exact (singleTerm l).concentrated)
    (retract i) (retract j)
    (z.left.comp (retract k)) (z.right.comp (retract k)) (retract l)
    (z.left.orthogonal_comp z.right (retract k) z.orthogonal)
    (Y.pass_left _) (Y.pass_left _)
  · rw [add_assoc ((retract i).projector+_), z.projector_comp]
    exact projector_sum_four u a c f r
  · have h := on_entry e a b v w
    rw [← termDifferential_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
    exact h
  · have h := on_leaving e' c d t w
    rw [← termDifferential_eq, Matrix.mul_assoc] at h
    exact h

end

end OAI.Geometry.Skein.Lee.Complexes.ChainComplex
