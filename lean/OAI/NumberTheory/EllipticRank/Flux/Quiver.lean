module
public import OAI.NumberTheory.EllipticRank.Flux.Fixed
public import OAI.NumberTheory.EllipticRank.Flux.Tilt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Menu

@[internal] def lanes (n : ℕˢ) : NSA.Obj.{0} := ★(Rotor.Bus n)
/-- Binary column slots for tray. -/
abbrev Lanes := lanes (Ejbits 21)

instance : Nonempty Lanes := by unfold Lanes; standardize; infer_instance

theorem card_lanes : hcard Lanes = EjN 21 := by
  unfold Lanes EjN; standardize; exact Rotor.card _

instance : z.G.Small Lanes :=
  ⟨by unfold Lanes; standardize; infer_instance,
   by rw [card_lanes]; trop [Regime.high (z := z)]⟩

private theorem wheel_aux (Ω : NSA.Obj.{0}) [hf : HFinite Ω] (D n : ℕˢ)
    (h : 2+n+n ≤ D) (c : hcard Ω = 2 ^ D) :
    Nonempty (Wheel Ω (lanes n) D) := by
  standardize with h c hf
  obtain ⟨e⟩ : Nonempty (Ω ≃ Rotor.Bus D) := Finite.card_eq.mp (by rw [Rotor.card]; exact c)
  exact ⟨(BitRotor.rotor h).pull e⟩

variable (d : Menu p)

private theorem width : 2 + Ejbits 21 + Ejbits 21 ≤ Ejbits 30 := by
  have : (2:ℝˢ) + Ejbits 21 + Ejbits 21 ≤ Ejbits 30 := by trop
  exact_mod_cast this

private theorem speed : (Ejbits 30 : ℝˢ) ≼ z.A := by trop [Regime.age (z := z)]

private theorem short : z.G.Mod (Ejbits 30) := by trop [Regime.high (z := z)]

/-- Quotation on diagonal competitors via sweep. -/
theorem board : Board p.pool (d.tray Lanes) := by
  have := p.pool.small
  have : HFinite z.Ω := p.pool.small.finite
  obtain ⟨w⟩ : Nonempty (Wheel z.Ω Lanes RollWidth) :=
    wheel_aux _ _ _ width (Regime.roll (z := z))
  have bx := p.ok.bareV.pow Lanes
  intro T N d'
  refine Sweep.board (a := d.tray Lanes) (w.sweep p.V d.Bin short speed) (bx.prod (bx.prod d.bareBin))
    d.canvas_tray.some (fun x a => w.fixed_swing p.V d.Bin x.1 x.2.1 x.2.2 a)
    (fun U h => ?_) d'
  obtain ⟨A,B,C,e⟩ := w.unfold_swing p.double (T := U) h
  exact ⟨(A,B,C),e.symm⟩

/-- Approximate optimizers, legally along a small family of tilts. -/
theorem quiver {T : NSA.Obj.{0}} (hi : HFinite T) (hc : hcard T ≤ tinyHorizon)
    (τ : T → z.G.R) (hτ : Legal τ) (ht : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    ∃ x : T → p.V.Sector, Legal x ∧ ∀ t, d.Peak (τ t) p.base (x t) :=
  d.from_tray card_lanes d.board hi hc τ hτ ht
