module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Coin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Igniter

/-!
# Spending coins in a headwind

Eventually in the filter, the projected difference of two coins enjoys
small drift and ignition estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep Filter UpperHalfPlane

variable {F : Type} [Field F] [NumberField F] {X Y : Dial}

def tab (S : FieldSetup F) : ℝ := Detect.Signal.cost S.summerGrid.s

lemma le_tab (S : FieldSetup F) : 16 ≤ tab S := by
  unfold tab Detect.Signal.cost
  exact le_trans (by norm_num : (16:ℝ) ≤ 10^9 * 1)
    (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by positivity))

variable {S : FieldSetup F}

structure Windfall (u : Parcel (Worth.Mask S) X Y)
    (x : X.C.Obj → ℝ) (y : Y.C.Obj → ℝ)
    (δ : ℝ) (k : ℕ) (τ : Task (Worth.Mask S)) (t w : ℚ) : Prop where
  drift : ∀ op ∈ (u τ).S t, ∀ v,
    |(u τ).rate * y (op.tgt.ob v) - x v| ≤ δ * (X.price I).mass v
  toast : (∀ v, |x v| ≤ (X.price I).mass v) →
    ∀ op ∈ (u τ).T w, ∀ K (d : Scalary (heights X) K (u τ).rate),
      Toast (X.price I) (dress (cashBow τ.mask op) K d.exact) x δ (tab S) k

variable {u : Parcel (Worth.Mask S) X Y}
    {x x' : X.C.Obj → ℂ} {y y' : Y.C.Obj → ℂ}

private lemma diff {A : Type} (f : ℂ →L[ℝ] ℝ) (x x' : A → ℂ) :
    f ∘ (x - x') = f ∘ x + (-f) ∘ x' := by
  funext a
  change f (x a - x' a) = _
  rw [map_sub, sub_eq_add_neg]
  rfl

lemma windfall {m : Meter} {b : ℚ} (packed : PackedSpace S)
    (h : Coin S u x y) (h' : Coin S u x' y') (f : ℂ →L[ℝ] ℝ)
    (pair : ∀ τ, τ.Priced S → Wet.Pair u m b 0 τ)
    (solar : Solar u S.summerGrid {τ | τ.Priced S} m)
    (t : ℚ) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∀ᶠ τ in S.headwind t, Windfall u (f ∘ (x - x')) (f ∘ (y - y')) δ k τ t
      (τ.label + b*τ.a) := by
  have sinc : Scintillates u S.summerGrid b 0 (S.headwind t)
      (f ∘ (x - x')) (f ∘ (y - y')) := by
    rw [diff, diff]
    exact (h.scintillates pair packed t f).add (h'.scintillates pair packed t (-f))
  have chr : IsCharge (C := X.C.triCat) (f ∘ (x - x')) := by
    intro a b c e
    simp only [Function.comp_apply, Pi.sub_apply, h.left e, h'.left e]
    rw [add_sub_add_comm, map_add]
  have toasts := eventually_imp_distrib_left.mpr fun ux => sinc.toast
    ((S.tends_headwind t).mono_right nhdsWithin_le_nhds) ux chr le_rfl
    solar.ready solar.exponent hd k
  filter_upwards [sinc δ hd, S.headwind_label t, S.headwind_priced t, toasts] with τ s e p toasty
  constructor
  · intro op mem v
    exact s.driftY (op := op) (by rwa [zero_mul, add_zero, e]) v
  · intro norm op mem
    obtain ⟨_,eng⟩ := solar.power p _ _ mem
    exact toasty (Adjacent.to_zero_iff.mpr fun v => by rw [one_mul]; exact norm v) op mem _ eng

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
