module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.CategoryTheory.Preadditive.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.DirectSum
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-! Scalar residues at the finite set of simple zeros. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P5.Joint

namespace Slide
open Filter Topology TopologicalSpace

variable {U : Opens ℂ}

def hol (U : Opens ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f U}
  add_mem' := AnalyticOnNhd.add
  neg_mem' := AnalyticOnNhd.neg
  mul_mem' := AnalyticOnNhd.mul
  zero_mem' := analyticOnNhd_const
  one_mem' := analyticOnNhd_const

namespace hol
variable {x : ℂ}

def point (x : ℂ) : hol U →+* ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def con : ℂ →+* hol U where
  toFun x := ⟨_, analyticOnNhd_const (v := x)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def var : hol U := ⟨_,analyticOnNhd_id⟩

@[simp] lemma point_con (x c : ℂ) : point (U := U) x (con c) = c := rfl
@[simp] lemma point_var (x : ℂ) : point (U := U) x var = x := rfl

lemma an (f : hol U) : AnalyticOnNhd ℂ f.val U := f.prop

def ds (f : hol U) (h : x ∈ U) : hol U :=
  ⟨dslope f.val x,
    ((Complex.differentiableOn_dslope (U.isOpen.mem_nhds h)).mpr
      (an f).differentiableOn).analyticOnNhd U.isOpen⟩

lemma linear (f : hol U) (h : x ∈ U) :
    (var - con x) * ds f h = f - con (point x f) :=
  Subtype.ext (funext fun z => sub_smul_dslope f.val x z)

def Simple (f : hol U) : Prop :=
  ∀ x ∈ U, point x f = 0 → deriv f.val x ≠ 0

lemma linear_zero {f : hol U} (h : x ∈ U) (hf : point x f = 0) :
    (var - con x) * ds f h = f := by rw [linear,hf,map_zero,sub_zero]

end hol

open hol _root_.CategoryTheory CategoryTheory Limits Preadditive

attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Preadditive C]
variable {O A : C} {κ : Type*} [Fintype κ]

/-- Explicit cokernel frame via residues (coordinates in A). -/
structure Residues (d : O ⟶ O) (ev : κ → (O ⟶ A)) where
  kill k : d ≫ ev k = 0
  lift : κ → (A ⟶ O)
  self k : lift k ≫ ev k = 𝟙 A
  off {k j} : k ≠ j → lift k ≫ ev j = 0
  mono : Mono d
  remainder : ∃ q : O ⟶ O, q ≫ d = 𝟙 _ - ∑ k, ev k ≫ lift k

lemma Residues.span {d : O ⟶ O} {ev : κ → (O ⟶ A)} (r : Residues d ev)
    {Y} (g : O ⟶ Y) (hg : d ≫ g = 0) : ∑ k, ev k ≫ r.lift k ≫ g = g := by
  obtain ⟨q,h⟩ := r.remainder
  replace h := h.symm =≫ g
  rw [Category.assoc,hg,comp_zero,sub_comp,sum_comp,Category.id_comp,sub_eq_zero] at h
  simpa only [Category.assoc] using h.symm

structure Zeros (f : hol U) (a : κ → ℂ) : Prop where
  simple : Simple f
  inj : Function.Injective a
  mem (k) : a k ∈ U
  zero (k) : point (a k) f = 0
  all x : x ∈ U → point x f = 0 → ∃ k, a k = x

structure ReadsZero (θ : hol U →+* End O)
    (x : ℂ) (e : O ⟶ A) (c : A ⟶ O) : Prop where
  kill : (θ (var - con x)).coeHom ≫ e = 0
  const : c ≫ e = 𝟙 A
  mono : Mono (θ (var - con x)).coeHom
  division (h : End O) : h.coeHom ≫ e = 0 → θ (var - con x) ∣ h

variable {θ : hol U →+* End O} {c : A ⟶ O}

lemma ReadsZero.read {x : ℂ} {e : O ⟶ A} (r : ReadsZero θ x e c)
    (hx : x ∈ U) (g : hol U) : (θ g).coeHom ≫ e = (θ (con (point x g))).coeHom ≫ e := by
  rw [← sub_eq_zero, ← sub_comp, ← End.coeHom_sub, ← map_sub, ← linear g hx, map_mul, End.coeHom_mul,
    Category.assoc, r.kill, comp_zero]

variable {f : hol U} {a : κ → ℂ} {ev : κ → (O ⟶ A)}

namespace Zeros

open scoped Classical

abbrev Q (a : κ → ℂ) : hol U := ∏ k, (var - con (a k))

section

variable {R S : Type*} [CommRing R] [Ring S]

private lemma combine (j : R →+* S) {x y : R} (h : IsCoprime x y)
    (g : S) (hx : j x ∣ g) (hy : j y ∣ g) :
    j (x*y) ∣ g := by
  obtain ⟨c,d,h⟩ := h
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨j c * w + j d * v, ?_⟩
  rw [mul_add,← mul_assoc,← map_mul,show x*y*c = c*x*y by ring,
    ← mul_assoc _ _ v,← map_mul,show x*y*d = d*y*x by ring,
    map_mul,map_mul j (d*y),mul_assoc,mul_assoc _ _ v,← hw,← hv,← add_mul,← map_add,
    h,map_one,one_mul]

/-- Division by Q by combining divisions by single linear factors.
Used for both f and the germ interpolation remainder. -/
lemma divide (z : Zeros f a) (j : hol U →+* S) (g : S)
    (h : ∀ k, j (var - con (a k)) ∣ g) : j (Q a) ∣ g := by
  suffices ∀ s : Finset κ, j (∏ k ∈ s, (var - con (a k))) ∣ g by exact this _
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hn ih =>
    rw [Finset.prod_insert hn]
    refine combine _ (IsCoprime.prod_right (fun i hi => ?_)) _ (h k) ih
    have ne := sub_ne_zero.mpr (z.inj.ne (show i ≠ k from ne_of_mem_of_not_mem hi hn))
    refine ⟨con (a i - a k)⁻¹, -con (a i - a k)⁻¹, ?_⟩
    rw [neg_mul,← sub_eq_add_neg,← mul_sub,sub_sub_sub_cancel_left,← map_sub,
      ← map_mul,inv_mul_cancel₀ ne,map_one]

end

lemma Q_zero (a : κ → ℂ) (k : κ) : point (U := U) (a k) (Q a) = 0 := by
  rw [Q,map_prod,Finset.prod_eq_zero (Finset.mem_univ k) (by simp)]

/-- Unit times Q on U. (Here functions have values on the whole plane;
the unit condition is only imposed on U.) -/
lemma factor (z : Zeros f a) : ∃ u, f = Q a * u ∧ ∀ x ∈ U, point x u ≠ 0 := by
  obtain ⟨u,h⟩ := z.divide (RingHom.id _) f (fun k =>
    ⟨_,(linear_zero (z.mem k) (z.zero k)).symm⟩)
  change f = Q a * u at h
  refine ⟨u,h,fun x hx hu => ?_⟩
  have t : point x f = 0 := by rw [h,map_mul,hu,mul_zero]
  apply z.simple x hx t
  obtain ⟨k,rfl⟩ := z.all _ hx t
  rw [h]
  refine ((an (Q a) _ hx).differentiableAt.hasDerivAt.mul
    (an u _ hx).differentiableAt.hasDerivAt).deriv.trans ?_
  change _ * point (a k) u + point (U := U) (a k) (Q a) * _ = 0
  rw [hu,mul_zero,Q_zero,zero_mul,add_zero]

section
variable (z : Zeros f a) (r : ∀ k, ReadsZero θ (a k) (ev k) c)

def basis (a : κ → ℂ) (k : κ) : hol U :=
  ∏ j ∈ Finset.univ.erase k, (var - con (a j)) * con (a k - a j)⁻¹

include z in
lemma basis_at (k l : κ) :
    point (U := U) (a l) (basis a k) = if k = l then 1 else 0 := by
  rw [basis,map_prod]
  split
  · subst l
    refine Finset.prod_eq_one (fun j hj => ?_)
    simp [mul_inv_cancel₀ (sub_ne_zero.mpr (z.inj.ne (Finset.ne_of_mem_erase hj).symm))]
  · rename_i h
    exact Finset.prod_eq_zero (by simp [Ne.symm h] : l ∈ Finset.univ.erase k)
      (by simp)

include z r

lemma eval (k l : κ) :
    (c ≫ (θ (basis a k)).coeHom) ≫ ev l = if k = l then 𝟙 A else 0 := by
  rw [Category.assoc,(r l).read (z.mem l),z.basis_at k l]
  split
  · rw [map_one,map_one,End.coeHom_one,Category.id_comp,(r l).const]
  · rw [map_zero,map_zero,End.coeHom_zero,zero_comp,comp_zero]

omit z in
lemma mono : Mono (θ (Q a)).coeHom := by
  suffices ∀ s : Finset κ, Mono (θ (∏ k ∈ s, (var - con (a k)))).coeHom by exact this _
  intro s
  induction s using Finset.induction with
  | empty => simp; infer_instance
  | @insert k s hn ih =>
    have := (r k).mono
    rw [Finset.prod_insert hn,map_mul,End.coeHom_mul]
    infer_instance

end

/-- Scalar SES with interpolation and division after interpolation. -/
def polynomial (z : Zeros f a) (r : ∀ k, ReadsZero θ (a k) (ev k) c) :
    Residues (θ (Q a)).coeHom ev where
  kill k := by
    rw [(r k).read (z.mem k),Q_zero,map_zero,map_zero,End.coeHom_zero,zero_comp]
  lift k := c ≫ (θ (basis a k)).coeHom
  self k := (z.eval r k k).trans (_root_.ite_eq_left rfl)
  off h := (z.eval r ..).trans (_root_.ite_eq_right h)
  mono := mono r
  remainder := by
    let g := End.coeEnd (𝟙 O - ∑ k, ev k ≫ c ≫ (θ (basis a k)).coeHom)
    have d (l) : g.coeHom ≫ ev l = 0 := by
      unfold g
      rw [End.coeHom_coeEnd,sub_comp,sum_comp,Category.id_comp]
      simp only [Category.assoc (ev _), z.eval r]
      simp [apply_ite]
    obtain ⟨h,hh⟩ := z.divide θ g (fun k => (r k).division g (d k))
    exact ⟨h,congrArg End.coeHom hh.symm⟩

def residues (z : Zeros f a) (r : ∀ k, ReadsZero θ (a k) (ev k) c)
    (ext : ∀ f g : hol U, Set.EqOn f.val g.val U → θ f = θ g) :
    Residues (θ f).coeHom ev := by
  classical
  let u := z.factor.choose
  have p : f = Q a * u := z.factor.choose_spec.1
  let i : hol U := ⟨u.val⁻¹,(an u).inv z.factor.choose_spec.2⟩
  have h : θ u * θ i = 1 := by
    rw [← map_mul,← map_one θ]
    exact ext _ _ (fun x hx => mul_inv_cancel₀ (z.factor.choose_spec.2 x hx))
  have hi : IsUnit (θ u) := isUnit_iff_exists.mpr
    ⟨_,h,by rw [← map_mul,mul_comm,map_mul,h]⟩
  let m := z.polynomial r
  refine ⟨fun k => ?_,m.lift,m.self,m.off,?_,?_⟩
  · rw [(r k).read (z.mem k),z.zero,map_zero,map_zero,End.coeHom_zero,zero_comp]
  · have := m.mono
    have := (End.isUnit_iff _).mp hi
    rw [p,map_mul,End.coeHom_mul]
    infer_instance
  · obtain ⟨q,g⟩ := m.remainder
    refine ⟨q ≫ (θ i).coeHom, ?_⟩
    rw [Category.assoc,← End.coeHom_mul]
    have t : θ f * θ i = θ (Q a) := by rw [p,map_mul,mul_assoc,h,mul_one]
    rwa [t]

end Zeros

def zeros (f : ℂ → ℂ) (s : Set ℂ) := s ∩ {x | f x = 0}

section
variable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hd : ∀ x, f x = 0 → deriv f x ≠ 0)
include hf hd

lemma zeros_finite {s : Set ℂ} (hs : IsCompact s) : (zeros f s).Finite := by
  refine (hs.inter_right (isClosed_eq hf.continuous continuous_const)).finite ?_
  refine isDiscrete_iff_nhdsNE.mpr (fun x hx => ?_)
  rw [inf_principal_eq_bot]
  exact mem_of_superset ((hf x).hasDerivAt.eventually_ne (c := 0) (hd x hx.2))
    (fun _ h t => h t.2)

lemma zeros_cover (s : Set ℂ) :
    ∃ U : Opens ℂ, s ⊆ U ∧ Zeros (U := U) ⟨f,hf.differentiableOn.analyticOnNhd U.isOpen⟩
      (Subtype.val : zeros f s → ℂ) := by
  let t := {x | f x = 0 → x ∈ s}
  have h : s ⊆ interior t := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    by_cases e : f x = 0
    · filter_upwards [eventually_nhdsWithin_iff.mp ((hf x).hasDerivAt.eventually_ne
        (c := 0) (hd x e))] with y hy ey
      by_cases l : y = x
      · exact l ▸ hx
      exact (hy l ey).elim
    · filter_upwards [hf.continuous.continuousAt.eventually_ne e] with y hy ey using (hy ey).elim
  exact ⟨⟨_,isOpen_interior⟩,h,fun x _ => hd x,Subtype.val_injective,
    fun k => h k.prop.1,fun k => k.prop.2,
    fun x hx e => ⟨⟨x,interior_subset (s := t) hx e,e⟩,rfl⟩⟩

end
end Slide
end BSD.P5.Joint


end
end

/-! Cokernel coordinates for a family of spectral projectors. -/

@[expose] public section
noncomputable section

namespace BSD.P5.Joint

namespace Slide

open _root_.CategoryTheory CategoryTheory Limits Preadditive SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C] {O A H : C}
variable {I : Type} [Fintype I]

/-- Decomposition of H into summands of A. -/
structure Seats (H : C) (e : I → (A ⟶ A)) where
  proj (i : I) : H ⟶ A
  incl (i : I) : A ⟶ H
  total : ∑ i, proj i ≫ incl i = 𝟙 H
  self i : incl i ≫ proj i = e i
  off {i j} : i ≠ j → incl i ≫ proj j = 0

namespace Seats
variable {e : I → (A ⟶ A)} (s : Seats H e)

/-- The rank of a diagonal action. -/
lemma rank (L : Len C ℝ≥0∞) {b : H ⟶ H} (c : I → (A ⟶ A))
    (h : ∀ i, b ≫ s.proj i = s.proj i ≫ c i) :
    L.rk b = ∑ i, L.rk (e i ≫ c i) := by
  have heq : biproduct.lift s.proj ≫ biproduct.desc s.incl = 𝟙 H :=
    biproduct.lift_desc.trans s.total
  have : Mono _ := mono_of_mono_fac heq
  have : Epi _ := epi_of_epi_fac heq
  rw [← L.rk_biproduct_map, ← L.rk_comp_mono b (biproduct.lift s.proj),
    ← L.rk_epi_comp (biproduct.desc s.incl)]
  congr 1
  refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
  rw [biproduct.ι_desc_assoc, Category.assoc, Category.assoc, biproduct.lift_π,
    h j, ← Category.assoc, biproduct.ι_map, Category.assoc (e i ≫ _)]
  by_cases t : i = j
  · subst j
    rw [s.self,biproduct.ι_π_self,Category.comp_id]
  · rw [s.off t,zero_comp,biproduct.ι_π_ne _ t,comp_zero]

end Seats

variable {κ : I → Type} [∀ i, Fintype (κ i)]

/-- Reduction to scalar residues. -/
structure Charting (d : O ⟶ O) (e : I → (A ⟶ A)) (κ : I → Type) [∀ i, Fintype (κ i)] where
  diagonal : I → (O ⟶ O)
  to_ : I → (O ⟶ O)
  fro : I → (O ⟶ O)
  sq_to i : d ≫ to_ i = to_ i ≫ diagonal i
  sq_fro i : diagonal i ≫ fro i = fro i ≫ d
  total : ∑ i, to_ i ≫ fro i = 𝟙 O
  off {i j} : i ≠ j → fro i ≫ to_ j = 0
  ev : ∀ i, κ i → (O ⟶ A)
  diag i k : fro i ≫ to_ i ≫ ev i k = ev i k ≫ e i
  residues (i : I) : Residues (diagonal i) (ev i)

namespace Charting

variable {d : O ⟶ O} {e : I → (A ⟶ A)} {q : O ⟶ H}
variable (c : Charting d e κ) (s : IsSES d q)

include c in
lemma mono : Mono d := by
  constructor
  intro T x y h
  have eq (i) : x ≫ c.to_ i = y ≫ c.to_ i := by
    have : Mono (c.diagonal i) := (c.residues i).mono
    rw [← cancel_mono (c.diagonal i), Category.assoc, Category.assoc, ← c.sq_to,
      ← Category.assoc, ← Category.assoc, h]
  rw [← Category.comp_id x, ← Category.comp_id y, ← c.total,
    comp_sum, comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc,eq,Category.assoc]


/-- Evaluation after applying the inverse nilpotent translation. -/
def seat (ik : Sigma κ) : O ⟶ A :=
  c.to_ ik.1 ≫ c.ev ik.1 ik.2

lemma kill (ik : Sigma κ) : d ≫ c.seat ik = 0 := by
  rw [seat, ← Category.assoc, c.sq_to, Category.assoc, (c.residues _).kill, comp_zero]

def seats (s : IsSES d q) : Seats H (fun ik : Sigma κ => e ik.1) where
  proj ik := s.desc _ (c.kill ik)
  incl ik := (c.residues ik.1).lift ik.2 ≫ c.fro ik.1 ≫ q
  self := by
    rintro ⟨i,k⟩
    rw [Category.assoc,Category.assoc,s.g_desc,seat,c.diag,
      ← Category.assoc,(c.residues i).self,Category.id_comp]
  off := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    rw [Category.assoc,Category.assoc,s.g_desc,seat]
    by_cases eij : i = j
    · subst j
      rw [c.diag,← Category.assoc,(c.residues i).off (by intro e; change k = l at e; subst l; contradiction),zero_comp]
    · rw [← Category.assoc (c.fro _),c.off eij,zero_comp,comp_zero]
  total := by
    have := s.epi
    rw [← cancel_epi q,Fintype.sum_sigma, comp_sum, Category.comp_id]
    conv_rhs => rw [← Category.id_comp q,← c.total,sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comp_sum, s.g_desc_assoc, seat, Category.assoc]
    rw [← comp_sum,(c.residues i).span]
    rw [← Category.assoc,c.sq_fro,Category.assoc,s.zero,comp_zero]

@[reassoc]
lemma proj (ik : Sigma κ) : q ≫ (c.seats s).proj ik = c.seat ik :=
  s.g_desc _ _

end Charting
end Slide
end BSD.P5.Joint

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
