module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Batching

Pointwise integration of arbitrarily many components. This allows the
activation calculations to expand a multilinear expression even
when the output includes whole profile families. Reuses scalar zoom integration
via the coordinates.

`batch` (notation `∫ᴮ`); `Laced` (liftable at each coordinate). On Cartesian
spaces these agree with `∫ᶻ` and `LiftsOn`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped FastAdd

variable [Zoom]

class Batched (A : Type) [AddCommGroup A] [Module K A] [Prices A] where
  batch {α : Type} : MeasureZ α → (α → A) → A
  Keys : Type
  pick : Keys → A →ₗ[K] K
  ext {x y : A} : (∀ i, pick i x = pick i y) → x = y
  price {p : ℝ} {x : A} : Price p x ↔ ∀ i, Price p (pick i x)
  map {α} (μ : MeasureZ α) (f : α → A) (i : Keys) :
    pick i (batch μ f) = ∫ᶻ x, pick i (f x) ∂μ

export Batched (batch)
scoped notation3 "∫ᴮ "(...)", "r:60:(scoped f => f)" ∂"μ:70 => batch μ r

variable {A B α β R S : Type} [AddCommGroup A] [Module K A] [Prices A]
  [AddCommGroup B] [Module K B] [Prices B]

namespace Batched

/-- Not an instance in general (to avoid diamonds with products). -/
@[instance_reducible] def ofCart [Arcs A] [Cart A] : Batched A where
  batch := integralZ
  Keys := Cart.Index A
  pick i := (LinearMap.proj i).comp Cart.coord.toLinearMap
  ext h := Cart.coord.injective (funext h)
  price := Cart.price_iff
  map μ f i := Cart.coord_integralZ μ f i

instance : Batched K := ofCart
instance : Batched KC := ofCart

variable [Batched A] [Batched B]

instance : Batched (A × B) where
  batch μ f := (∫ᴮ x, (f x).1 ∂μ, ∫ᴮ x, (f x).2 ∂μ)
  Keys := Keys A ⊕ Keys B
  pick := Sum.elim (fun i => (pick i).comp (LinearMap.fst ..)) (fun i => (pick i).comp (LinearMap.snd ..))
  ext h := Prod.ext (ext fun i => h (.inl i)) (ext fun i => h (.inr i))
  price {_ _} := by
    constructor
    · rintro hx (i|i)
      · exact price.mp hx.1 i
      · exact price.mp hx.2 i
    · exact fun h => ⟨price.mpr fun i => h (.inl i), price.mpr fun i => h (.inr i)⟩
  map μ f := by
    rintro (i|i)
    · exact map μ (fun x => (f x).1) i
    · exact map μ (fun x => (f x).2) i

instance : Batched (α → A) where
  batch μ f i := ∫ᴮ x, f x i ∂μ
  Keys := α × Keys A
  pick i := (pick i.2).comp (LinearMap.proj i.1)
  ext h := funext fun i => ext fun j => h (i,j)
  price := ⟨fun h i => price.mp (h i.1) i.2, fun h i => price.mpr fun j => h (i,j)⟩
  map μ f i := map μ (fun x => f x i.1) i.2

instance : Batched (Matrix α β A) := inferInstanceAs (Batched (α → β → A))

end Batched

variable [Batched A] [Batched B]

/-! ## Algebra -/

open Batched (Keys pick)

theorem fst_batch (μ : MeasureZ α) (f : α → A × B) :
    (batch μ f).1 = ∫ᴮ x, (f x).1 ∂μ := rfl

theorem snd_batch (μ : MeasureZ α) (f : α → A × B) :
    (batch μ f).2 = ∫ᴮ x, (f x).2 ∂μ := rfl

theorem batch_apply (μ : MeasureZ α) (f : α → β → A) (i : β) :
    batch μ f i = ∫ᴮ x, f x i ∂μ := rfl

theorem batch_integral [Arcs A] [Cart A] (μ : MeasureZ α) (f : α → A) :
    batch μ f = integralZ μ f :=
  Batched.ext fun i => (Batched.map ..).trans (map_integralZ μ f (pick i)).symm

theorem batch_congr {μ : MeasureZ α} {f g : α → A}
    (h : ∀ x ∈ μ.set, f x = g x) : batch μ f = batch μ g := by
  refine Batched.ext fun i => ?_
  rw [Batched.map, Batched.map]
  exact integralZ_congr' fun x hx => congrArg _ (h x hx)

theorem batch_const (μ : MeasureZ α) (a : A) : ∫ᴮ _ : α, a ∂μ = μ.mass • a := by
  refine Batched.ext fun i => ?_
  rw [Batched.map, integralZ_const, map_smul]

@[simp] theorem batch_zero (μ : MeasureZ α) : ∫ᴮ _ : α, (0 : A) ∂μ = 0 := by
  rw [batch_const, smul_zero]

theorem batch_add (μ : MeasureZ α) (f g : α → A) :
    ∫ᴮ x, f x + g x ∂μ = batch μ f + batch μ g := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map, map_add]
  exact integralZ_add μ (fun x => pick i (f x)) (fun x => pick i (g x))

theorem batch_sub (μ : MeasureZ α) (f g : α → A) :
    ∫ᴮ x, f x - g x ∂μ = batch μ f - batch μ g := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map, map_sub]
  exact integralZ_sub μ (fun x => pick i (f x)) (fun x => pick i (g x))

theorem batch_neg (μ : MeasureZ α) (f : α → A) :
    ∫ᴮ x, -f x ∂μ = -batch μ f := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map, map_neg]
  exact integralZ_neg μ (fun x => pick i (f x))

theorem batch_smul (μ : MeasureZ α) (c : K) (f : α → A) :
    ∫ᴮ x, c • f x ∂μ = c • batch μ f := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map, map_smul]
  exact integralZ_smul μ c (fun x => pick i (f x))

theorem batch_sum (μ : MeasureZ α) (s : Finset β) (f : β → α → A) :
    ∫ᴮ x, (∑ j ∈ s, f j x) ∂μ = ∑ j ∈ s, batch μ (f j) := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map, map_sum]
  exact integralZ_sum μ s (fun j x => pick i (f j x))

/-! ## Liftability -/

/-- A pointwise lift, i.e. a lift at each fixed output component. -/
def Laced [Reps α R] (f : α → A) (s : Set α) : Prop :=
  ∀ i, LiftsOn (fun x => pick i (f x)) s

namespace Laced

variable [Reps α R] {s t : Set α} {f g : α → A}

theorem mono (h : Laced f s) (ht : t ⊆ s) : Laced f t :=
  fun i => (h i).mono ht

theorem congr (h : Laced f s) (e : ∀ x ∈ s, f x = g x) : Laced g s :=
  fun i => (h i).congr fun _ hx => congrArg _ (e _ hx)

theorem comp [Reps β S] {u : Set β} {e : β → α} (h : Laced f s)
    (he : LiftsOn e u) (hs : Set.MapsTo e u s) : Laced (fun x => f (e x)) u :=
  fun i => (h i).comp he hs

theorem const (a : A) : Laced (fun _ => a) s :=
  fun _ => LiftsOn.const _

theorem add (h : Laced f s) (k : Laced g s) : Laced (fun x => f x + g x) s := fun i =>
  ((h i).add (k i)).congr fun _ _ => (map_add ..).symm

theorem sub (h : Laced f s) (k : Laced g s) : Laced (fun x => f x - g x) s := fun i =>
  ((h i).sub (k i)).congr fun _ _ => (map_sub ..).symm

theorem neg (h : Laced f s) : Laced (fun x => -f x) s := fun i =>
  (h i).neg.congr fun _ _ => (map_neg ..).symm

theorem smul {a : α → K} (h : Laced f s) (ha : LiftsOn a s) :
    Laced (fun x => a x • f x) s := fun i =>
  (ha.smul (h i)).congr fun _ _ => (map_smul ..).symm

theorem sum {u : Finset β} {p : β → α → A} (h : ∀ j ∈ u, Laced (p j) s) :
    Laced (fun x => ∑ j ∈ u, p j x) s := fun i =>
  (LiftsOn.sum fun j hj => h j hj i).congr fun _ _ => (map_sum ..).symm

theorem prod_iff {p : α → A × B} : Laced p s ↔
    Laced (fun x => (p x).1) s ∧ Laced (fun x => (p x).2) s := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, ?_⟩
  rintro ⟨h,k⟩ (i | i)
  · exact h i
  · exact k i

theorem pi_iff {p : α → β → A} : Laced p s ↔ ∀ j, Laced (fun x => p x j) s :=
  ⟨fun h j i => h (j,i), fun h i => h i.1 i.2⟩

/-- Algebraic duality: any observation commuting with batching
(and taking zero to zero) preserves lacing. Here in a criterion form
for scalar observations; see also `Laced.post`. -/
theorem observed {a : α → K} (h : Laced f s)
    (e : ∀ μ, batch μ f = 0 → integralZ μ a = 0) : LiftsOn a s := by
  let U : Submodule K (α → K) := {
    carrier := {p | LiftsOn p s}
    zero_mem' := LiftsOn.const 0
    add_mem' := fun hp hq => LiftsOn.add hp hq
    smul_mem' := fun c _ hp => (LiftsOn.const c).smul hp
  }
  change a ∈ U
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), Submodule.mem_dualCoannihilator]
  intro φ hφ
  let μ : MeasureZ α :=
    ⟨Set.univ, φ, fun k => congrArg _ (funext fun _ => k trivial)⟩
  change μ.eval a = 0
  rw [← integralZ_k]
  refine e μ (Batched.ext fun i => ?_)
  rw [Batched.map, map_zero, integralZ_k]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ (h i)

theorem lifts_iff [Arcs A] [Cart A] [Reps A S] [AddCommGroup S] [Module ℝ S] [RepsCart A S] :
    Laced f s ↔ LiftsOn f s := by
  refine ⟨fun h => ?_, fun h i => h.linear (pick i)⟩
  refine LiftsOn.coord_iff.mpr fun i => h.observed fun μ he => ?_
  rw [← Cart.coord_integralZ, ← batch_integral, he, map_zero, Pi.zero_apply]

end Laced

/-! ## Pointwise maps -/

/-- Commutes with batching (even for non-liftable families). -/
def Passes (L : A → B) : Prop :=
  ∀ ⦃α : Type⦄ (μ : MeasureZ α) (f : α → A),
    L (batch μ f) = ∫ᴮ x, L (f x) ∂μ

theorem Passes.zero {L : A → B} (h : Passes L) : L 0 = 0 := by
  let μ : MeasureZ Unit := ⟨Set.univ, 0, fun _ => rfl⟩
  have e : μ.mass = 0 := (integralZ_k ..).trans rfl
  simpa only [batch_const, e, zero_smul] using h μ (fun _ => 0)

theorem Laced.post [Reps α R] {f : α → A} {s : Set α} {L : A → B} (h : Laced f s)
    (k : Passes L) : Laced (fun x => L (f x)) s := fun i =>
  h.observed fun μ he => by
    rw [← Batched.map μ (fun x => L (f x)), ← k, he, k.zero, map_zero]

theorem Passes.linear [Arcs A] [Cart A] [Arcs B] [Cart B] (L : A →ₗ[K] B) :
    Passes L := by
  intro _ μ f
  rw [batch_integral, batch_integral, map_integralZ]

/-! ## Complexification -/

open Tint (re im)

class Vivid (Z A : Type) [AddCommGroup Z] [Module K Z] [Prices Z] [Batched Z]
    [AddCommGroup A] [Module K A] [Prices A] [Batched A] [Tint Z A] : Prop where
  re_passes : Passes (re (Z := Z))
  im_passes : Passes (im (Z := Z))

section
variable {Z W : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Batched Z] [Tint Z A]
  [AddCommGroup W] [Module K W] [Prices W] [Batched W] [Tint W B]
  [Vivid Z A] [Vivid W B]

theorem re_batch (μ : MeasureZ α) (f : α → Z) :
    re (batch μ f) = ∫ᴮ x, re (f x) ∂μ :=
  Vivid.re_passes μ f

theorem im_batch (μ : MeasureZ α) (f : α → Z) :
    im (batch μ f) = ∫ᴮ x, im (f x) ∂μ :=
  Vivid.im_passes μ f

instance : Vivid (Z × W) (A × B) where
  re_passes _ μ f := Prod.ext (re_batch μ fun x => (f x).1) (re_batch μ fun x => (f x).2)
  im_passes _ μ f := Prod.ext (im_batch μ fun x => (f x).1) (im_batch μ fun x => (f x).2)

instance : Vivid (α → Z) (α → A) where
  re_passes _ μ f := funext fun i => re_batch μ fun x => f x i
  im_passes _ μ f := funext fun i => im_batch μ fun x => f x i

instance : Vivid (Matrix α β Z) (Matrix α β A) :=
  inferInstanceAs (Vivid (α → β → Z) (α → β → A))

instance : Vivid KC K where
  re_passes := Passes.linear ((LinearMap.fst ..).comp (Tint.axes K KC).toLinearMap)
  im_passes := Passes.linear ((LinearMap.snd ..).comp (Tint.axes K KC).toLinearMap)

theorem bar_batch (μ : MeasureZ α) (f : α → Z) :
    Tint.bar (batch μ f) = ∫ᴮ x, Tint.bar (f x) ∂μ := by
  apply Tint.ext
  · simp only [Tint.re_bar, re_batch]
  · simp only [Tint.im_bar, im_batch, batch_neg]

theorem wash_batch [Hue A Z] (μ : MeasureZ α) (f : α → A) :
    Tint.wash (batch μ f) = ∫ᴮ x, Tint.wash (f x) ∂μ := by
  apply Tint.ext
  · simp only [Tint.re_wash, re_batch]
  · simp only [Tint.im_wash, im_batch, batch_zero]

theorem Passes.pack : Passes (fun p : A × A => Tint.pack p.1 p.2 : _ → Z) := by
  intro α μ f
  apply Tint.ext
  · simp only [fst_batch, Tint.re_pack, re_batch]
  · simp only [snd_batch, Tint.im_pack, im_batch]

theorem batch_cmul [SMul KC Z] [Tint.Turns Z A] (μ : MeasureZ α) (z : KC) (f : α → Z) :
    ∫ᴮ x, z • f x ∂μ = z • batch μ f := by
  apply Tint.ext
  · simp only [re_batch, im_batch, Tint.re_cmul, batch_sub, batch_smul]
  · simp only [re_batch, im_batch, Tint.im_cmul, batch_add, batch_smul]

namespace Laced

variable [Reps α R] {s : Set α} {f : α → Z}

theorem tint : Laced f s ↔ Laced (fun x => re (f x)) s ∧ Laced (fun x => im (f x)) s :=
  ⟨fun h => ⟨h.post Vivid.re_passes, h.post Vivid.im_passes⟩, fun h =>
    let g : Laced (fun x => (re (f x), im (f x))) s := prod_iff.mpr h
    (g.post (Passes.pack (Z := Z))).congr fun _ _ => Tint.pack_both _⟩

theorem bar (h : Laced f s) : Laced (fun x => Tint.bar (f x)) s :=
  h.post (fun _ => bar_batch)

theorem wash [Hue A Z] {g : α → A} (h : Laced g s) :
    Laced (fun x => Tint.wash (g x)) s :=
  h.post (fun _ => wash_batch)

theorem cmul [SMul KC Z] [Tint.Turns Z A] {g : α → KC} (h : Laced f s) (hg : LiftsOn g s) :
    Laced (fun x => g x • f x) s := by
  obtain ⟨hr,hi⟩ := tint.mp h
  rw [tint]
  simp only [Tint.re_cmul, Tint.im_cmul]
  exact ⟨(hr.smul hg.re).sub (hi.smul hg.im), (hi.smul hg.re).add (hr.smul hg.im)⟩

end Laced

end

/-! ## Finite measures -/

section
variable [Reps α R] [Reps β S] [GenericTheory]
  {μ : MeasureZ α} {ν : MeasureZ β} [μ.Finite] [ν.Finite]

theorem price_batch {f : α → A} {p q : ℝ} (hμ : Price p μ.mass)
    (hl : Laced f μ.set) (hf : ∀ x ∈ μ.set, Price q (f x)) :
    Price (p + q) (batch μ f) := by
  refine Batched.price.mpr fun i => ?_
  rw [Batched.map]
  exact price_integralZ_finite hμ (hl i) fun x hx => Batched.price.mp (hf x hx) i

theorem batch_swap {f : α → β → A} (hl : Laced (Function.uncurry f) (μ.set ×ˢ ν.set)) :
    (∫ᴮ x, (∫ᴮ y, f x y ∂ν) ∂μ) = ∫ᴮ y, (∫ᴮ x, f x y ∂μ) ∂ν := by
  refine Batched.ext fun i => ?_
  simp only [Batched.map]
  exact integralZ_swap_finite (f := fun x y => pick i (f x y)) (hl i)

theorem laced_batch {f : α → β → A} {s : Set α}
    (hl : Laced (Function.uncurry f) (s ×ˢ ν.set)) :
    Laced (fun x => batch ν (f x)) s := by
  intro i
  simp only [Batched.map]
  exact LiftsOn.integralZ_finite (f := fun x y => pick i (f x y)) (hl i)

end

/-! ## Hyperfinite expansion -/

/-- Each atom integrates with mass one. -/
def Oncers (μ : MeasureZ α) : Prop :=
  ∀ ⦃x⦄, x ∈ μ.set → ∀ f : α → K, (∀ y ∈ μ.set, y ≠ x → f y = 0) → integralZ μ f = f x

/-- A counting measure with integer tags. Used on finite measures. -/
def Serial [Reps α R] (μ : MeasureZ α) : Prop :=
  Oncers μ ∧ ∃ t : α → K, LiftsOn t μ.set ∧ (∀ x ∈ μ.set, IntK (t x)) ∧ μ.set.InjOn t

theorem oncers_grid [IntegrationTheory] [Reps α R]
    [AddCommGroup α] [Module K α] [Prices α] [Arcs α] [Cart α]
    [AddCommGroup R] [Module ℝ R] [RepsCart α R] (a b : α) : Oncers (gridBoxZ a b) :=
  fun _ hx _ hf => gridBoxZ_eq_single hx hf

theorem serial_k [IntegrationTheory] (a b : K) : Serial (gridBoxZ a b) :=
  ⟨oncers_grid .., id, LiftsOn.id, fun _ h => (mem_gridBoxZ_set_k.mp h).1,
    fun _ _ _ _ h => h⟩

theorem Oncers.atom {μ : MeasureZ α} (h : Oncers μ) {f : α → A} {x}
    (hx : x ∈ μ.set) (hf : ∀ y ∈ μ.set, y ≠ x → f y = 0) : batch μ f = f x := by
  refine Batched.ext fun i => ?_
  rw [Batched.map]
  exact h hx (fun y => pick i (f y)) fun y hy ne => by rw [hf y hy ne, map_zero]

theorem Laced.stationary [IntegrationTheory] {f : K → A} (h : Laced f Set.univ)
    (e : ∀ k, IntK k → f (k + 1) = f k) {a b} (ha : IntK a) (hb : IntK b) (hab : a ≤ b) :
    f b = f a := by
  refine Batched.ext fun i => sub_eq_zero.mp ?_
  rw [← gridBoxZ_telescope (f := fun k => pick i (f k)) ha hb hab
      ((h i).mono (Set.subset_univ _)), ← integralZ_zero (gridBoxZ a (b-1))]
  exact integralZ_congr' fun x hx => by rw [e x (mem_gridBoxZ_set_k.mp hx).1, sub_self]

theorem batch_vanish {μ : MeasureZ α} {f : α → A} (h : ∀ x ∈ μ.set, f x = 0) :
    batch μ f = 0 :=
  (batch_congr (g := fun _ => 0) h).trans (batch_zero μ)

namespace Serial

private def cut (k r : K) := min 1 (max 0 (k-r))

private theorem cut_zero {k r} (h : k ≤ r) : cut k r = 0 := by
  rw [cut, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

private theorem cut_one {k r} (h : r+1 ≤ k) : cut k r = 1 :=
  min_eq_left (le_max_of_le_right (le_sub_iff_add_le'.mpr h))

variable {μ : MeasureZ α} {t : α → K}

private def running (μ : MeasureZ α) (t : α → K) (f : α → A) (k : K) :=
  ∫ᴮ x, cut k (t x) • f x ∂μ

private theorem step {f : α → A} (h : Oncers μ)
    (ht : ∀ x ∈ μ.set, IntK (t x)) (inj : μ.set.InjOn t) {k} (hk : IntK k) :
    running μ t f (k + 1) = running μ t f k ∨
      ∃ x ∈ μ.set, running μ t f (k + 1) - running μ t f k = f x := by
  have e (x) (hx : x ∈ μ.set) (hne : t x ≠ k) :
      cut (k+1) (t x) • f x - cut k (t x) • f x = 0 := by
    rcases hne.lt_or_gt with h|h
    · have u := (ht x hx).add_one_le hk h
      rw [cut_one (u.trans (le_add_of_nonneg_right zero_le_one)), cut_one u, sub_self]
    · rw [cut_zero (hk.add_one_le (ht x hx) h), cut_zero h.le, sub_self]
  by_cases g : ∃ x ∈ μ.set, t x = k
  · obtain ⟨x,hx,hk⟩ := g
    right; refine ⟨x,hx,?_⟩
    rw [running, running, ← batch_sub, h.atom hx]
    · rw [hk, cut_one le_rfl, cut_zero le_rfl, zero_smul, one_smul, sub_zero]
    · exact fun y hy ne => e y hy (fun par => ne (inj hy hx (par.trans hk.symm)))
  · left
    apply sub_eq_zero.mp
    rw [running, running, ← batch_sub]
    exact batch_vanish fun x hx => e x hx fun par => g ⟨x, hx, par⟩

variable [IntegrationTheory] [GenericTheory] [Reps α R] [μ.Finite]

/-- **Hyperfinite expansion**. A linear operation commutes with counting
sums provided we have liftability for its outputs on individual terms and on
weighted partial sums. `D` is a domain of additivity. We can restrict it just
to the partial sums (e.g. in an admissible class of profiles). No liftability
of inputs is assumed; a priori even individual terms might be non-liftable
at observations outside a profile domain.

Applied with (say) a third variation, in one slot at a time. -/
theorem expand {f : α → A} {L : A → B} (h : Serial μ) (D : A → Prop) (h0 : L 0 = 0)
    (add : ∀ ⦃a⦄, D a → ∀ x ∈ μ.set, L (a + f x) = L a + L (f x))
    (lace : Laced (fun x => L (f x)) μ.set)
    (weighted : ∀ w : K → α → K, LiftsOn (Function.uncurry w) (Set.univ ×ˢ μ.set) →
      (∀ k x, Price 0 (w k x)) →
      let g := fun k => ∫ᴮ x, w k x • f x ∂μ
      (∀ k, D (g k)) ∧ Laced (fun k => L (g k)) Set.univ) :
    L (batch μ f) = ∫ᴮ x, L (f x) ∂μ := by
  by_cases nonempty : μ.set.Nonempty
  swap
  · rw [batch_vanish, h0, batch_vanish] <;>
      exact fun x hx => (nonempty ⟨x,hx⟩).elim
  obtain ⟨hμ,t,lifts,ht,inj⟩ := h
  let v (x) := (f x, L (f x))
  let g := running μ t v
  let w (k x) := cut k (t x)
  have hw : LiftsOn (Function.uncurry w) (Set.univ ×ˢ μ.set) :=
    (LiftsOn.const _).min ((LiftsOn.const _).max
      (LiftsOn.id.fst.sub (lifts.comp LiftsOn.id.snd (fun _ hx => hx.2))))
  have hg : (∀ k, D (g k).1) ∧ Laced (fun k => L (g k).1) Set.univ :=
    weighted w hw fun _ _ => Price.one.of_le
      (le_min zero_le_one (le_max_left ..)) (min_le_left ..)
  have err : Laced (fun k => L (g k).1 - (g k).2) Set.univ :=
    hg.2.sub (laced_batch (ν := μ) (f := fun k x => w k x • L (f x)) <|
      (lace.comp LiftsOn.id.snd (fun _ hx => hx.2)).smul hw)

  have cp : CompactZ μ.set := MeasureZ.Finite.compact_set
  obtain ⟨i,hi,lo⟩ := cp.exists_isMinOn nonempty lifts
  obtain ⟨j,hj,up⟩ := cp.exists_isMaxOn nonempty lifts
  have e : g (t i) = 0 := batch_vanish fun _ hx => by rw [cut_zero (lo hx), zero_smul]
  have e' : g (t j+1) = batch μ v := batch_congr fun _ hx => by
    rw [cut_one (add_le_add_left (up hx) 1), one_smul]
  have ij : t i ≤ t j + 1 := (lo hj).trans (le_add_of_nonneg_right zero_le_one)
  change L (batch μ v).1 = (batch μ v).2
  rw [← e', ← sub_eq_zero, err.stationary _ (ht i hi) ((ht j hj).add .one) ij, e]
  · simp only [Prod.fst_zero, Prod.snd_zero, h0, sub_self]
  intro k hk
  have hs : g (k+1) = g k ∨ ∃ x ∈ μ.set, g (k+1) - g k = v x :=
    step hμ ht inj hk
  rcases hs with hs|⟨x,hx,hs⟩
  · rw [hs]
  · rw [sub_eq_iff_eq_add'.mp hs]
    change L ((g k).1 + f x) - ((g k).2 + L (f x)) = _
    rw [add (hg.1 k) x hx, add_sub_add_right_eq_sub]

end Serial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
