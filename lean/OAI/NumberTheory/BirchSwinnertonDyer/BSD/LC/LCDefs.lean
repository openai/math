module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Locally constant functions

Integration of finite-valued locally constant functions against a finitely additive
clopen measure. The application is the extension of a clopen projector action by
linearity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TopologicalSpace

namespace BSD.LC

variable {X Y R M : Type*} [TopologicalSpace X]

/-! ## Indicators -/

/-- A constant times the indicator of a clopen. -/
def indicator [Zero Y] (s : Clopens X) (y : Y) : LocallyConstant X Y :=
  (LocallyConstant.const X y).indicator s.isClopen

lemma indicator_apply [Zero Y] (s : Clopens X) (y : Y) (x : X) [Decidable (x ∈ s)] :
    indicator s y x = if x ∈ s then y else 0 := by
  unfold indicator
  rw [LocallyConstant.indicator_apply_eq_if]
  by_cases h : x ∈ s <;> simp [h]

lemma indicator_of_mem [Zero Y] {s : Clopens X} {x : X} (h : x ∈ s) (y : Y) :
    indicator s y x = y := by
  classical
  rw [indicator_apply, _root_.ite_eq_left h]

lemma indicator_of_notMem [Zero Y] {s : Clopens X} {x : X} (h : x ∉ s) (y : Y) :
    indicator s y x = 0 := by
  classical
  rw [indicator_apply, _root_.ite_eq_right h]

@[simp] lemma indicator_bot [Zero Y] (y : Y) :
    indicator (⊥ : Clopens X) y = 0 :=
  LocallyConstant.ext fun _ => indicator_of_notMem id _

@[simp] lemma indicator_top [Zero Y] (y : Y) :
    indicator (⊤ : Clopens X) y = LocallyConstant.const X y :=
  LocallyConstant.ext fun x => indicator_of_mem (s := ⊤) (x := x) trivial _

@[simp] lemma indicator_zero [Zero Y] (s : Clopens X) :
    indicator s (0 : Y) = 0 := by
  classical
  ext
  rw [indicator_apply, ite_self]; rfl

lemma indicator_add [AddZeroClass Y] (s : Clopens X) (y z : Y) :
    indicator s (y + z) = indicator s y + indicator s z := by
  classical
  ext x
  by_cases h : x ∈ s <;> simp [indicator_apply, h]

lemma indicator_smul [Zero Y] [SMulZeroClass R Y] (s : Clopens X) (r : R) (y : Y) :
    indicator s (r • y) = r • indicator s y := by
  classical
  ext x
  by_cases h : x ∈ s <;> simp [indicator_apply, h]

lemma indicator_mul_indicator [MulZeroClass Y] (s t : Clopens X) (y z : Y) :
    indicator s y * indicator t z = indicator (s ⊓ t) (y * z) := by
  classical
  ext x
  have : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp [indicator_apply, this, hs, ht]

lemma smul_indicator_one [MulZeroOneClass R] (s : Clopens X) (r : R) :
    r • indicator s (1 : R) = indicator s r := by
  rw [← indicator_smul, smul_eq_mul, mul_one]

lemma indicator_sup [AddZeroClass Y] {s t : Clopens X} (h : Disjoint s t) (y : Y) :
    indicator (s ⊔ t) y = indicator s y + indicator t y := by
  classical
  ext x
  have : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t := Iff.rfl
  by_cases hs : x ∈ s
  · have ht : x ∉ t := (Clopens.coe_disjoint.mpr h).notMem_of_mem_left hs
    simp [indicator_apply, this, hs, ht]
  · simp [indicator_apply, this, hs]

/-- The fiber over `y`, as a clopen. -/
def fiber (f : LocallyConstant X Y) (y : Y) : Clopens X :=
  ⟨_, f.isLocallyConstant.isClopen_fiber y⟩

@[simp] lemma mem_fiber {f : LocallyConstant X Y} {y : Y} {x : X} :
    x ∈ fiber f y ↔ f x = y := Iff.rfl

lemma disjoint_fiber (f : LocallyConstant X Y) {y z : Y} (h : y ≠ z) :
    Disjoint (fiber f y) (fiber f z) :=
  Clopens.coe_disjoint.mp <| Set.disjoint_left.mpr fun _ h₁ h₂ =>
    h ((mem_fiber.mp h₁).symm.trans (mem_fiber.mp h₂))

lemma sum_apply [AddCommMonoid Y] {ι : Type*} (s : Finset ι) (f : ι → LocallyConstant X Y)
    (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (LocallyConstant.evalAddMonoidHom x) _ _

section Compact

variable [CompactSpace X]

/-- Finite range as a finset. -/
def values (f : LocallyConstant X Y) : Finset Y := f.range_finite.toFinset

@[simp] lemma mem_values (f : LocallyConstant X Y) (y : Y) : y ∈ values f ↔ ∃ x, f x = y :=
  Set.Finite.mem_toFinset _

lemma sum_fiber [AddCommMonoid Y] (f : LocallyConstant X Y) :
    ∑ y ∈ values f, indicator (fiber f y) y = f := by
  ext x
  rw [sum_apply, Finset.sum_eq_single_of_mem (f x) ((mem_values ..).mpr ⟨_, rfl⟩)]
  · rw [indicator_of_mem (mem_fiber.mpr rfl)]
  · exact fun y _ h => indicator_of_notMem (mt mem_fiber.mp (Ne.symm h)) y

/-- Induct by adding indicators. The base case 0 is subsumed by the `indicator` case. -/
@[elab_as_elim] lemma induction [AddCommMonoid Y] {p : LocallyConstant X Y → Prop}
    (indicator : ∀ s y, p (indicator s y)) (add : ∀ f g, p f → p g → p (f + g))
    (f : LocallyConstant X Y) : p f := by
  conv => arg 1; rw [← sum_fiber f]
  refine Finset.sum_induction _ p (fun _ _ => add _ _) ?_ fun _ _ => indicator ..
  simpa using indicator ⊥ 0

@[elab_as_elim] lemma induction' [NonAssocSemiring R] {p : LocallyConstant X R → Prop}
    (indicator : ∀ s, p (indicator s 1)) (add : ∀ f g, p f → p g → p (f + g))
    (smul : ∀ (r : R) f, p f → p (r • f)) (f : LocallyConstant X R) : p f := by
  refine induction (p := p) ?_ add f
  intro s r
  rw [← smul_indicator_one]
  exact smul _ _ (indicator s)

end Compact

/-! ## Integration -/

/-- A finitely additive clopen measure. -/
@[ext] structure Measure (X : Type*) [TopologicalSpace X] (M : Type*) [AddCommMonoid M] where
  val : Clopens X → M
  bot : val ⊥ = 0
  sup : ∀ {s t}, Disjoint s t → val (s ⊔ t) = val s + val t

attribute [simp] Measure.bot

namespace Measure

section Linear

variable [AddCommMonoid M] (μ : Measure X M)

lemma finset_sup {ι : Type*} {s : Finset ι} {f : ι → Clopens X}
    (h : (s : Set ι).PairwiseDisjoint f) :
    μ.val (s.sup f) = ∑ i ∈ s, μ.val (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, μ.sup, ih]
    · exact h.subset (Finset.subset_insert ..)
    · rw [Finset.disjoint_sup_right]
      exact fun j hj => h (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm

/-- Postcompose a measure. -/
def map {N F : Type*} [AddCommMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]
    (φ : F) : Measure X N where
  val := φ ∘ μ.val
  bot := by simp
  sup := by intro _ _ h; simp [μ.sup h]

variable [CompactSpace X] [Semiring R] [Module R M]

/-- Integral as a sum over distinct values. See the linear map `integrate`. -/
def integral (f : LocallyConstant X R) : M :=
  ∑ r ∈ values f, r • μ.val (fiber f r)

lemma integral_refine (f : LocallyConstant X R) (g : LocallyConstant X Y)
    (φ : Y → R) (h : ∀ x, φ (g x) = f x) :
    μ.integral f = ∑ y ∈ values g, φ y • μ.val (fiber g y) := by
  classical
  have hmap : ∀ y ∈ values g, φ y ∈ values f := by
    intro y hy
    rcases (mem_values ..).mp hy with ⟨x, rfl⟩
    exact (mem_values ..).mpr ⟨x, (h x).symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro r _
  have hp : fiber f r = ((values g).filter (φ · = r)).sup (fiber g) := by
    apply Clopens.ext
    rw [Clopens.coe_finset_sup]
    ext x
    simp [← h]
  rw [hp, μ.finset_sup (by intro _ _ _ _ hn; exact disjoint_fiber g hn), Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ hy => by rw [(Finset.mem_filter.mp hy).2]

lemma integral_add (f g : LocallyConstant X R) :
    μ.integral (f + g) = μ.integral f + μ.integral g := by
  let p : LocallyConstant X (R × R) :=
    ⟨_, f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  rw [μ.integral_refine _ p (fun z => z.1 + z.2) (fun _ => rfl),
      μ.integral_refine _ p Prod.fst (fun _ => rfl),
      μ.integral_refine _ p Prod.snd (fun _ => rfl)]
  simp only [add_smul, Finset.sum_add_distrib]

lemma integral_smul (r : R) (f : LocallyConstant X R) :
    μ.integral (r • f) = r • μ.integral f := by
  rw [μ.integral_refine _ f (r * ·) (fun _ => rfl)]
  simp only [integral, Finset.smul_sum, mul_smul]

variable (R) in
/-- Integration against a finitely additive clopen measure. -/
def integrate : LocallyConstant X R →ₗ[R] M where
  toFun := μ.integral
  map_add' := μ.integral_add
  map_smul' := μ.integral_smul

@[simp] lemma integrate_indicator (s : Clopens X) (r : R) :
    μ.integrate R (indicator s r) = r • μ.val s := by
  classical
  obtain rfl | h := eq_or_ne r 0
  · simp
  change μ.integral _ = _
  have hr : fiber (indicator s r) r = s := SetLike.ext fun x => by
    rw [mem_fiber, indicator_apply]; simp [Ne.symm h]
  rw [integral, Finset.sum_eq_single r, hr]
  · intro t ht htr
    rcases (mem_values ..).mp ht with ⟨x, rfl⟩
    have hx : x ∉ s := fun hx => htr (indicator_of_mem hx r)
    rw [indicator_of_notMem hx, zero_smul]
  · intro hn
    have : fiber (indicator s r) r = ⊥ := SetLike.ext fun x =>
      iff_of_false (fun hx => hn ((mem_values ..).mpr ⟨x, mem_fiber.mp hx⟩)) id
    rw [this, μ.bot, smul_zero]

@[simp] lemma integrate_const (r : R) :
    μ.integrate R (LocallyConstant.const X r) = r • μ.val ⊤ := by
  rw [← indicator_top, integrate_indicator]

@[simp] lemma integrate_one : μ.integrate R 1 = μ.val ⊤ := by
  change μ.integrate R (LocallyConstant.const _ 1) = _
  rw [integrate_const, one_smul]

end Linear

variable {A : Type*} [CompactSpace X]

/-- The measure takes intersections to products. -/
def Multiplicative [AddCommMonoid A] [Mul A] (μ : Measure X A) : Prop :=
  ∀ s t, μ.val (s ⊓ t) = μ.val s * μ.val t

section NonUnital

variable [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] (μ : Measure X A)

lemma integrate_mul (h : μ.Multiplicative) (f g : LocallyConstant X R) :
    μ.integrate R (f * g) = μ.integrate R f * μ.integrate R g := by
  induction f using LC.induction with
  | indicator s r =>
    induction g using LC.induction with
    | indicator t r' =>
      rw [indicator_mul_indicator, integrate_indicator, integrate_indicator, integrate_indicator,
          h, smul_mul_assoc, mul_smul_comm, mul_smul]
    | add _ _ ih ih' => rw [mul_add, map_add, map_add, ih, ih', mul_add]
  | add _ _ ih ih' => rw [add_mul, map_add, map_add, ih, ih', add_mul]

variable (R) in
/-- Multiplicative integration as a non-unital algebra hom. -/
def algebra (h : μ.Multiplicative) : LocallyConstant X R →ₙₐ[R] A where
  toFun := μ.integrate R
  map_smul' := map_smul (μ.integrate R)
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := μ.integrate_mul h

lemma algebra_apply (h : μ.Multiplicative) (f : LocallyConstant X R) :
    μ.algebra R h f = μ.integrate R f := rfl

end NonUnital

section Unital

variable [CommSemiring R] [Semiring A] [Algebra R A] (μ : Measure X A)

variable (R) in
/-- Multiplicative integration as a unital algebra hom. -/
def algebraUnital (h : μ.Multiplicative) (h1 : μ.val ⊤ = 1) :
    LocallyConstant X R →ₐ[R] A where
  toFun := μ.integrate R
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := μ.integrate_mul h
  map_one' := by rw [integrate_one, h1]
  commutes' r := by
    change μ.integrate R (LocallyConstant.const _ r) = _
    rw [integrate_const, h1, Algebra.smul_def, mul_one]

lemma algebraUnital_apply (h : μ.Multiplicative) (h1 : μ.val ⊤ = 1)
    (f : LocallyConstant X R) :
    μ.algebraUnital R h h1 f = μ.integrate R f := rfl

end Unital

end Measure
end BSD.LC

end OAI.NumberTheory.BirchSwinnertonDyer
