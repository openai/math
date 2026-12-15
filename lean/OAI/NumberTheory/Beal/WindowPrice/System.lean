module

public import OAI.NumberTheory.Beal.WindowPrice.Read
public import OAI.NumberTheory.Beal.WindowPrice.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith

/-- Affine simulation by labs at a given place and temperature. -/
abbrev TestPrice.At {K : Type} [Field K] [NumberField K] (b : TestPrice K)
    (v : FinPlace K) (κ : ℝ) : Prop :=
  b.Transfer (fun L : ScaledModel v κ => L.testPrice)

/-- Our pricing system. -/
structure System (K : Type) [Field K] [NumberField K] where
  /-- Cold prices -/
  C : TestPrice K
  /-- Warm prices by place and temperature (meaningful for `κ > 0`) -/
  W (v : FinPlace K) (κ : ℝ) : TestPrice K
  /-- Base place -/
  v₀ : FinPlace K
  /-- Cold simulation. Even by labs agreeing *exactly* on tap-only tests. -/
  C_transfer' : C.Transfer
    (fun L : {L : ScaledModel v₀ 0 // L.testPrice.SameTaps C} => L.val.testPrice)
  /-- Warm simulation -/
  W_transfer (v : FinPlace K) {κ} (h : 0 < κ) : (W v κ).At v κ
  /-- Positive homogeneity -/
  C_scale {X : Type} [Finite X] [Nonempty X] {A : Env X} {g : ℝ}
      (hg : 0 < g) (t : Test K A) :
    C.cost (t.scale g) = g * C.cost t
  /-- Domination -/
  dom {X : Type} [Finite X] [Nonempty X] {A : Env X} (v : FinPlace K)
      {κ} (h : 0 < κ) {t : Test K A} (ht : t.Pure) :
    (W v κ).cost t ≤ C.cost t
  /-- Product formula -/
  pf {X : Type} [Finite X] [Nonempty X] {A : Env X} {κ} (h : 0 < κ)
      {s : Finset (FinPlace K)} {t : Test K A} (ht : t.Covered s) :
    ∑ v ∈ s, v.place.weight * (C.cost t - (W v κ).cost t) ≤
      C.cost (t.discount κ) - C.cost t + κ * t.fee

variable {K : Type} [Field K] [NumberField K] {κ : ℝ}

theorem _root_.OAI.NumberTheory.Beal.ScaledModel.testPrice_at {v : FinPlace K} (L : ScaledModel v κ) : L.testPrice.At v κ :=
  TestPrice.transfer_of_eq L rfl

theorem TestPrice.At.nonneg {b : TestPrice K} {v : FinPlace K} (h : b.At v κ) : 0 ≤ κ := by
  obtain ⟨L⟩ := h.nonempty
  exact L.nonneg

namespace System
variable (P : System K) {X : Type} [Finite X] [Nonempty X] {A : Env X} {t : Test K A}

theorem C_transfer : P.C.At P.v₀ 0 :=
  P.C_transfer'.reindex Subtype.val (fun _ => rfl)

theorem pf_pure (h : 0 < κ) (s : Finset (FinPlace K)) (ht : t.Pure) :
    ∑ v ∈ s, v.place.weight * (P.C.cost t - (P.W v κ).cost t) ≤ κ * t.fee := by
  simpa [ht.discount] using P.pf h (ht.covered s)

theorem pf_single (v : FinPlace K) (h : 0 < κ) (ht : t.Pure) :
    P.C.cost t - (P.W v κ).cost t ≤ κ * (t.fee / v.place.weight) := by
  rw [← mul_div_assoc, le_div_iff₀' v.place.weight_pos]
  simpa using P.pf_pure h {v} ht

theorem taps (v : FinPlace K) (h : 0 < κ) (ht : t.Taps) :
    (P.W v κ).cost t = P.C.cost t := by
  refine le_antisymm (P.dom v h ht.pure) ?_
  simpa [ht.fee] using P.pf_single v h ht.pure

end System
end OAI.NumberTheory.Beal.WindowPrice
