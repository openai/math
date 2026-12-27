module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveLaws

/-!
# Operations on curves

Derived API: degree, order, base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped PowerSeries

namespace BSD.Common
variable {K F : Type} [Field K] [Field F]
variable {X Y : Sch K} [X.IsCurve] [Y.IsCurve]

namespace Sch

attribute [instance] param_nonempty infinite_points

@[instance_reducible]
def Param.bc {x : X.pts K} (p : X.Param x) (i : K →+* F) :
    (X.bc i).Param (X.bcPoint i x) where
  arc := X.bcArc i p.arc
  center := by rw [center_bcArc, p.center]
  nondeg := by
    obtain ⟨t,ht⟩ := p.exists_bc i
    rw [← ht]
    exact t.nondeg

@[simp] theorem Param.arc_bc {x : X.pts K} (p : X.Param x) (i : K →+* F) :
    (p.bc i).arc = X.bcArc i p.arc := rfl

end Sch

namespace LineBundle
variable {L M : LineBundle X}

attribute [instance] finite_sections

def basisBC (i : K →+* F) {ι : Type} (b : Module.Basis ι K L.Section) :
    Module.Basis ι F (L.bc i).Section :=
  (exists_basis_bc i b).choose

@[simp] theorem basisBC_apply (i : K →+* F) {ι : Type}
    (b : Module.Basis ι K L.Section) (j : ι) :
    basisBC i b j = (b j).bc i :=
  (exists_basis_bc i b).choose_spec j

theorem finrank_bc (L : LineBundle X) (i : K →+* F) :
    Module.finrank F (L.bc i).Section = Module.finrank K L.Section := by
  rw [Module.finrank_eq_card_basis (basisBC i (Module.finBasis K L.Section))]
  simp

theorem degree_one : (1 : LineBundle X).degree = 0 := by
  have h := (Iso.lid (1 : LineBundle X)).degree_eq
  rw [degree_mul] at h
  linarith

theorem degree_pow (L : LineBundle X) (n : ℕ) : (L^n).degree = n * L.degree := by
  induction n with
  | zero => simp [pow_zero, degree_one]
  | succ n ih => simp [pow_succ, degree_mul, ih, add_mul]

theorem taylor_injective (L : LineBundle X) {x : X.pts K} (p : X.Param x)
    (e : (L.fiber p.arc).Frame) : Function.Injective (L.taylor p.arc e) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra h
  exact s.order_ne_top h x (by rw [s.order_param p e, hs, PowerSeries.order_zero])

namespace Section

theorem order_eq_top (s : L.Section) (x : X.pts K) : s.order x = ⊤ ↔ s = 0 :=
  ⟨fun h => of_not_not fun hs => order_ne_top hs x h, by rintro rfl; simp⟩

theorem order_bc (s : L.Section) (i : K →+* F) (x : X.pts K) :
    (s.bc i).order (X.bcPoint i x) = s.order x := by
  let p : X.Param x := Classical.ofNonempty
  let e : (L.fiber p.arc).Frame := Classical.ofNonempty
  rw [s.order_param p e, (s.bc i).order_param (p.bc i) (bcFrame i e)]
  change (((L.bc i).taylor (X.bcArc i p.arc) _) _).order = _
  rw [taylor_bc i p.arc, PowerSeries.order_eq]
  simpa using (PowerSeries.order_eq.mp (rfl : (L.taylor p.arc e s).order = _))

theorem order_mul (s : L.Section) (t : M.Section) (x : X.pts K) :
    (s.mul t).order x = s.order x + t.order x := by
  let p : X.Param x := Classical.ofNonempty
  let e : (L.fiber p.arc).Frame := Classical.ofNonempty
  let d : (M.fiber p.arc).Frame := Classical.ofNonempty
  rw [(s.mul t).order_param p (e.mul d), s.order_param p e, t.order_param p d,
    ← PowerSeries.order_mul]
  exact congrArg _ (e.coord_mul d (s.app _) (t.app _))

theorem order_pow (s : L.Section) (n : ℕ) (x : X.pts K) :
    (s.pow n).order x = n * s.order x := by
  induction n with
  | zero => simpa using! order_one x
  | succ n ih =>
    change ((s.pow n).mul s).order x = _
    rw [order_mul, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

theorem order_gmul {m n : ℕ} (s : (L^m).Section) (t : (L^n).Section) (x : X.pts K) :
    (s.gmul t).order x = s.order x + t.order x := by
  rw [gmul, Iso.order_sections, order_mul]

end Section

theorem span_bc (L : LineBundle X) (i : K →+* F) :
    Submodule.span F (Set.range (fun s : L.Section => s.bc i)) = ⊤ := by
  rw [eq_top_iff, ← (basisBC i (Module.finBasis K L.Section)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨_,(basisBC_apply ..).symm⟩

theorem repr_bc (i : K →+* F) {ι : Type} (b : Module.Basis ι K L.Section)
    (s : L.Section) (j : ι) :
    (basisBC i b).repr (s.bc i) j = i (b.repr s j) := by

  classical
  have h : s ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction h using Submodule.span_induction with
  | zero =>
    change (basisBC i b).repr 0 j = _
    simp
  | add s t _ _ hs ht =>
    change (basisBC i b).repr (s.bc i + t.bc i) j = _
    simp [hs,ht]
  | smul r s _ hs =>
    change (basisBC i b).repr (i r • s.bc i) j = _
    simp [hs]
  | mem s hs =>
    obtain ⟨k,rfl⟩ := hs
    rw [← basisBC_apply, (basisBC i b).repr_self, b.repr_self]
    simp [Finsupp.single_apply]

theorem bcSection_injective (L : LineBundle X) (i : K →+* F) :
    Function.Injective (L.bcSection i) := by
  intro s t (h : s.bc i = t.bc i)
  apply (Module.finBasis K L.Section).ext_elem
  intro j
  exact i.injective (by rw [← repr_bc, ← repr_bc, h])

@[simp] theorem Section.bc_eq_zero (s : L.Section) (i : K →+* F) :
    s.bc i = 0 ↔ s = 0 := by
  change L.bcSection i s = L.bcSection i 0 ↔ _
  exact (L.bcSection_injective i).eq_iff

theorem Section.mul_eq_zero (s : L.Section) (t : M.Section) :
    s.mul t = 0 ↔ s = 0 ∨ t = 0 := by
  let i := algebraMap K (AlgebraicClosure K)
  let x : (X.bc i).pts (AlgebraicClosure K) := Classical.ofNonempty
  rw [← Section.bc_eq_zero _ i, ← s.bc_eq_zero i, ← t.bc_eq_zero i]
  change (s.bc i).mul (t.bc i) = 0 ↔ _
  rw [← Section.order_eq_top _ x, Section.order_mul, ENat.add_eq_top,
    Section.order_eq_top, Section.order_eq_top]

theorem Section.gmul_eq_zero {m n : ℕ} (s : (L^m).Section) (t : (L^n).Section) :
    s.gmul t = 0 ↔ s = 0 ∨ t = 0 := by
  simp [Section.gmul, Section.mul_eq_zero]

end LineBundle

variable [IsAlgClosed K]

theorem Sch.bcPoint_injective (i : K →+* F) : Function.Injective (X.bcPoint i) := by
  classical
  intro x y h
  obtain ⟨L,s,hs,he⟩ := LineBundle.exists_section_with_zeros (Finsupp.single x 1)
  have hh : s.order x = s.order y := by
    rw [← s.order_bc i, ← s.order_bc i y, h]
  by_contra hne
  rw [s.order_eq_zeros hs, s.order_eq_zeros hs, he] at hh
  simp [hne] at hh

namespace LineBundle
variable {L : LineBundle X}

private theorem eq_of_sum {α : Type*} (a b : α →₀ ℕ)
    (he : a.sum (fun _ n => n) = b.sum (fun _ n => n)) (h : ∀ x, a x ≤ b x) : a = b := by
  classical
  ext x
  let s := insert x (a.support ∪ b.support)
  have ha : a.support ⊆ s := fun _ ha => Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
  have hb : b.support ⊆ s := fun _ hb => Finset.mem_insert_of_mem (Finset.mem_union_right _ hb)
  rw [a.sum_of_support_subset ha _ (fun _ _ => rfl),
    b.sum_of_support_subset hb _ (fun _ _ => rfl)] at he
  exact (Finset.sum_eq_sum_iff_of_le (fun x _ => h x)).mp he x (Finset.mem_insert_self ..)

theorem Section.zeros_bc [IsAlgClosed F] {s : L.Section} (hs : s ≠ 0) (i : K →+* F) :
    (s.bc i).zeros = s.zeros.mapDomain (X.bcPoint i) := by
  have hs' : s.bc i ≠ 0 := by simpa using hs
  have h := L.degree_bc i
  rw [Section.degree_eq_zeroCount hs', Section.degree_eq_zeroCount hs, Int.ofNat_inj] at h
  symm
  apply eq_of_sum
  · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact h.symm
  intro y
  by_cases hy : y ∈ Set.range (X.bcPoint i)
  · obtain ⟨x,rfl⟩ := hy
    rw [Finsupp.mapDomain_apply_of_injective (Sch.bcPoint_injective i)]
    have e := s.order_bc i x
    rw [order_eq_zeros hs', order_eq_zeros hs, Nat.cast_inj] at e
    exact e.ge
  · rw [_root_.Finsupp.mapDomain_of_notMem_range _ _ hy]
    exact Nat.zero_le _

theorem Section.of_bc_zero [IsAlgClosed F] {s : L.Section} (hs : s ≠ 0) (i : K →+* F)
    {y : (X.bc i).pts F} (hy : (s.bc i).app y = 0) :
    ∃ x : X.pts K, s.app x = 0 ∧ X.bcPoint i x = y := by
  have e := Section.one_le_order_iff.mpr hy
  by_cases h : y ∈ Set.range (X.bcPoint i)
  · obtain ⟨x,rfl⟩ := h
    rw [order_bc, one_le_order_iff] at e
    exact ⟨x,e,rfl⟩
  · rw [order_eq_zeros (by simpa using hs : s.bc i ≠ 0), zeros_bc hs,
      _root_.Finsupp.mapDomain_of_notMem_range _ _ h, Nat.cast_zero] at e
    exact (not_le_of_gt (by decide) e).elim

theorem Section.exists_zero (s : L.Section) (h : 0 < L.degree) :
    ∃ x : X.pts K, s.app x = 0 := by
  by_cases hs : s = 0
  · subst s; exact ⟨Classical.ofNonempty, rfl⟩
  by_contra! he
  have : s.zeros = 0 := by
    ext x
    have hx := Section.order_eq_zero.mpr (he x)
    rw [order_eq_zeros hs] at hx
    simpa using hx
  rw [degree_eq_zeroCount hs, zeroCount, this] at h
  simp at h

theorem exists_single (x : X.pts K) :
    ∃ (L : LineBundle X) (s : L.Section), s ≠ 0 ∧ L.degree = 1 ∧
      s.order x = 1 ∧ (∀ y, s.app y = 0 ↔ y = x) := by
  classical
  obtain ⟨L,s,hs,e⟩ := exists_section_with_zeros (Finsupp.single x 1)
  refine ⟨L,s,hs, ?_, ?_, ?_⟩
  · simp [s.degree_eq_zeroCount hs, Section.zeroCount, e]
  · simp [s.order_eq_zeros hs,e]
  · intro y
    rw [← Section.one_le_order_iff, s.order_eq_zeros hs, e]
    by_cases h : x = y <;> simp [h, Ne.symm]

end LineBundle

namespace Sch.NatHom

theorem curve_surjective {f : X ⟶ Y} (h : 0 < f.curveDegree) :
    Function.Surjective (f.onPts K) := by
  intro y
  obtain ⟨L,s,_,e,_,hy⟩ := LineBundle.exists_single y
  obtain ⟨x,hx⟩ := (s.pull f).exists_zero (by rw [L.degree_pull,e,mul_one]; exact_mod_cast h)
  exact ⟨x,(hy _).mp hx⟩

end Sch.NatHom

namespace LineBundle.Section

theorem exists_nonzero {L : LineBundle X} {s : L.Section} (hs : s ≠ 0) :
    ∃ x : X.pts K, s.app x ≠ 0 := by
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset s.zeros.support
  refine ⟨x, order_eq_zero.mp ?_⟩
  rw [order_eq_zeros hs, Finsupp.notMem_support_iff.mp hx, Nat.cast_zero]

theorem ext_points {L : LineBundle X} {s t : L.Section}
    (h : ∀ x : X.pts K, s.app x = t.app x) : s = t := by
  by_contra he
  obtain ⟨x,hx⟩ := exists_nonzero (sub_ne_zero.mpr he)
  exact hx (by rw [sub_app, h, sub_self])

theorem pull_ne_zero {L : LineBundle Y} {s : L.Section} (hs : s ≠ 0)
    {f : X ⟶ Y} (hf : 0 < f.curveDegree) : s.pull f ≠ 0 := by
  obtain ⟨y,hy⟩ := exists_nonzero hs
  obtain ⟨x,rfl⟩ := f.curve_surjective hf y
  exact fun he => hy (congrArg (fun u : (L.pull f).Section => u.app x) he)

end LineBundle.Section

namespace Sch.NatHom

theorem ramification_ne_top {f : X ⟶ Y} (h : 0 < f.curveDegree) (x : X.pts K) :
    f.ramification x ≠ ⊤ := by
  obtain ⟨L,s,hs,_,e,_⟩ := LineBundle.exists_single (f.onPts K x)
  rw [← one_mul (f.ramification x), ← e, ← s.order_pull]
  exact LineBundle.Section.order_ne_top (s.pull_ne_zero hs h) x

theorem fiber_formula {f : X ⟶ Y} (h : 0 < f.curveDegree) (y : Y.pts K) :
    ∃ S : Finset (X.pts K), (∀ x, x ∈ S ↔ f.onPts K x = y) ∧
      ∑ x ∈ S, f.ramification x = ↑f.curveDegree := by
  obtain ⟨L,s,hs,deg,e,hy⟩ := LineBundle.exists_single y
  have ht := s.pull_ne_zero hs h
  have mem x : x ∈ (s.pull f).zeros.support ↔ f.onPts K x = y := by
    rw [Finsupp.mem_support_iff, ← hy]
    change _ ↔ (s.pull f).app x = 0
    rw [← LineBundle.Section.one_le_order_iff, (s.pull f).order_eq_zeros ht]
    simp [Order.one_le_iff_ne_zero]
  refine ⟨_,mem,?_⟩
  have d := (s.pull f).degree_eq_zeroCount ht
  rw [LineBundle.degree_pull, deg, mul_one, Int.ofNat_inj] at d
  rw [d, LineBundle.Section.zeroCount, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (s.pull f).order_eq_zeros ht, s.order_pull, (mem x).mp hx, e, one_mul]

theorem finite_fiber {f : X ⟶ Y} (h : 0 < f.curveDegree) (y : Y.pts K) :
    {x | f.onPts K x = y}.Finite := by
  obtain ⟨S,hS,_⟩ := f.fiber_formula h y
  exact S.finite_toSet.subset fun x => (hS x).mpr

end Sch.NatHom
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
