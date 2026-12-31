module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Score.Saturate

/-!
# Constant Lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

open Lens

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {D : Type} [AddCommMonoid D]
variable (s : Score D)

local notation "z" => (⟨0, 0⟩ : Score ℕ)

variable (p q : Submodule R V)

/-- Constant lift, independent of the choice of score. -/
def warp : (T R V).Sub := (z).lift fun _ ↦ p

theorem lift_const : s.lift (fun _ ↦ p) = warp p := rfl

theorem eta_warp (x : V) : eta R V x ∈ (warp p).space ↔ x ∈ p :=
  Score.Tight.eta (fun _ _ _ ↦ inf_le_left) ((z).ramp_const p) x

theorem burst_warp {n} (x : Dot n → V) :
    burst R V n x ∈ (warp p).space ↔ ∀ i, x i ∈ p :=
  Score.Tight.burst (fun _ _ _ ↦ inf_le_left) ((z).ramp_const p) x

theorem warp_bot : warp (⊥ : Submodule R V) = ⊥ := (z).lift_bot

theorem warp_top : warp (⊤ : Submodule R V) = ⊤ := (z).lift_top

theorem warp_mono {p q : Submodule R V} (h : p ≤ q) : warp p ≤ warp q :=
  (z).lift_mono fun _ _ ↦ h

theorem warp_le_warp : warp p ≤ warp q ↔ p ≤ q :=
  ⟨fun h x hx ↦ (eta_warp q x).mp (h ((eta_warp p x).mpr hx)), warp_mono⟩

theorem warp_inf : warp (p ⊓ q) = warp p ⊓ warp q :=
  (z).lift_inf ((z).ramp_const _) ((z).ramp_const _)

theorem warp_sup : warp (p ⊔ q) = warp p ⊔ warp q :=
  (z).lift_sup (fun _ ↦ p) (fun _ ↦ q)

theorem warp_iSup {ι : Sort*} (p : ι → Submodule R V) :
    warp (⨆ i, p i) = ⨆ i, warp (p i) :=
  (z).lift_iSup (fun i _ ↦ p i)

variable {W : Type} [AddCommGroup W] [Module R W]

theorem warp_map (f : V →ₗ[R] W) :
    warp (p.map f) = (warp p).map (Lens.map f) :=
  (z).lift_map (fun _ ↦ p) f

theorem warp_comap (f : W →ₗ[R] V) :
    warp (p.comap f) = (warp p).comap (Lens.map f) :=
  (z).lift_comap f ((z).ramp_const p)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope
