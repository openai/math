module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof.ThirdPacketTipReset -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTipDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Scope
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

/-!
# Taylor approximation on the source packet box

At the tip of phase space described by `TipDefs`, approximate actual symbols
by low frame expressions.

* anisotropic Taylor estimate & crossed trace identity,
* control from the normalized pole and application to branch symbols.

Also: estimates for the low lift (`FVec.lo`) and control of the
reset map `FVec.back` itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Packet Source PS
open scoped Matrix.Norms.Elementwise

variable [Epoch]

namespace TipGlass

variable [lad : Ladder]
include lad

variable {d : ℝ} {o : ℋ (X 4)} {G : ℋ Glass} {W : ℋ Change} {m : ℝ}
variable {v : Cyl.Rates} {ℓ : ℝ} {w : ℋ Z4}

/-- Normalized frequency: regular optics and top symbol control near the pole. -/
theorem glances (hg : TipGlass d o G) {z : ℋ Z4}
    (hz : K.Bd (-0.4*α*p) (z - (o, -X.cons 1 0))) :
    (∃ a, Cv (G.view z) a ∧ Glass.good a) ∧ Ev (G.Reg z) ∧ K.Sym d 0 G.topB z := /-impl-/
  ⟨TipProof.Ready.view_cv hg hz, TipProof.Ready.reg hg hz,
    TipProof.Ready.pt hg Glass.topB_ofPoint hz⟩

/-- Aligned generator approximated by a dilation phase plus a frozen
order-zero term (including divergence correction). -/
theorem gen (hg : TipGlass d o G) (hv : Source.Good cfg v)
    (ha : K.Bd (-2*p)
      (Source.read cfg (fun u => -G.ham (FVec.testAt o u)) - (Source.target cfg v).1))
    (ht : Tip v o ℓ w) :
    K.Bd (-0.3 * α * p) (
      pScope.gen G 1 w -
        ((-Complex.I * ((w.2 ⬝ᵥ (X.cons v.κ v.b * X.tail (w.1 - o))) : ℝ)) •
           (1 : Matrix BIndex BIndex ℂ)
         + cx (G.turn (o, -X.cons 1 0))
         - ((v.κ + v.b 0 + v.b 1) / 2) • 1)) := /-impl-/
  TipProof.Window.gen ⟨ht, hv⟩ hg ha

/-- Coarse control of velocity symbol under same alignment. -/
theorem vel (hg : TipGlass d o G) (hv : Source.Good cfg v)
    (ha : K.Bd (-2*p)
      (Source.read cfg (fun u => -G.ham (FVec.testAt o u)) - (Source.target cfg v).1))
    (ht : Tip v o ℓ w) :
    K.Bd (0.3 * p) (pScope.vel G 1 w) := /-impl-/
  TipProof.Window.vel ⟨ht, hv⟩ hg ha

/-- The low frame suffices for the back action up to a power-gaining remainder. -/
theorem back (hg : TipGlass d o G) (hv : Source.Good cfg v)
    (hm : m < pScope.maxChange)
    (hw : tipField d o m W) (ht : Tip v o ℓ w) :
    K.Bd (m - 0.3 * α * p) (
      pScope.back G W 1 w -
      (FVec.back G W o).lo (X.tail o) (X.tail w.1, w.2)) := /-impl-/
  TipProof.Window.back ⟨ht, hv⟩ hg hm hw

/-! ### Control of the low reset -/

theorem reset_bd (hg : TipGlass d o G)
    (hw : tipField d o m W) :
    K.Bd (m + (cfg.N + 3) * d) (FVec.back G W o) := /-impl-/
  TipProof.Ready.reset_bd hg le_rfl hw

theorem reset_add (hg : TipGlass d o G) {m' : ℝ} {W' : ℋ Change}
    (hw : tipField d o m W) (hw' : tipField d o m' W') :
    Ev (FVec.back G (W + W') o = FVec.back G W o + FVec.back G W' o) := /-impl-/
  TipProof.Ready.add hg hw hw'

theorem reset_smul (hg : TipGlass d o G)
    (hw : tipField d o m W) (c : ℋ ℝ) :
    Ev (FVec.back G (c • W) o = c • FVec.back G W o) := /-impl-/
  TipProof.Ready.smul hg hw c

theorem reset_negl (hg : TipGlass d o G)
    (hw : tipField d o m W)
    (eq_zero : ∀ x : ℋ (X 4), tipNear o x → K.Negl (W x)) :
    K.Negl (FVec.back G W o) := /-impl-/
  TipProof.Ready.negl hg hw eq_zero

theorem reset_plot (hg : TipGlass d o G)
    {W : ℋ (ℝ → Change)} (hw : ∀ t : ℋ ℝ, K.Bd 0 t → tipField d o m (W t))
    (plot : ∀ x : ℋ (X 4), tipNear o x → K.Plot .arc (fun t => W t x)) :
    K.Plot .arc (fun t => FVec.back G (W t) o) := /-impl-/
  TipProof.Ready.plot hg hw plot

end TipGlass

/-! ### Low symbols -/

namespace FVec

theorem lo_add (F H : FVec) (c : X 3) : (F + H).lo c = F.lo c + H.lo c := /-impl-/
  TipProof.lo_add F H c

theorem lo_smul (r : ℝ) (F : FVec) (c : X 3) : (r • F).lo c = r • F.lo c := /-impl-/
  TipProof.lo_smul r F c

theorem lo_scalar (r : ℝ) (c : X 3) (z : Z3) :
    (FVec.mk 0 r).lo c z = r • 1 := /-impl-/
  TipProof.lo_scalar r c z

variable {F : ℋ FVec} {x c ξ : ℋ (X 3)} {m ℓ δ : ℝ}

theorem lo_sym (hF : K.Bd m F) (hx : K.Bd (-δ) (x - c)) (hδ : 0 < δ)
    (hξ : K.Bd ℓ ξ) (hℓ : 0 ≤ ℓ) :
    K.ASym (Sum.elim (fun _ => 0) (fun _ => -ℓ)) (m + ℓ) (F.lo c) (x, ξ) := /-impl-/
  TipProof.lo_sym hF hx hδ hξ hℓ

theorem lo_plot (hF : K.Modt F) (hx : K.Bd (-δ) (x - c)) (hδ : 0 < δ)
    (hξ : K.Modt ξ) :
    K.Plot .laur (fun t => F.lo c (x, t • ξ)) := /-impl-/
  TipProof.lo_plot hF hx hδ hξ

end FVec

/-! ### Two further tip estimates -/

variable [lad : Ladder] {d m : ℝ} {t : ℋ ℝ} {v : Cyl.Rates}
include lad

/-- Normalizing frequency to longitudinal component −1 puts the point
in a shrinking neighborhood of the pole. -/
theorem Tip.normalize {o : ℋ (X 4)} {ℓ : ℝ} {w : ℋ Z4}
    (ht : Tip v o ℓ w) (hv : Source.Good cfg v) :
    K.Bd (-0.4*α*p) ((w.1, (-(w.2 0))⁻¹ • w.2) - (o, -X.cons 1 0)) := /-impl-/
  TipProof.Window.ball ⟨ht, hv⟩

/-- Leading equivalence of a spatial coordinate variation to its low frame. -/
theorem Tip.field {Y : ℋ (X 3 → X 3)} {w : ℋ Z4} {ℓ : ℝ}
    (ht : Tip v (X.cons t Cyl.focus) ℓ w)
    (hv : Source.Good cfg v)
    (hd : 0 ≤ d) (hD : d ≤ tipSlack)
    (hY : ∀ x : ℋ (X 3), K.Bd (-0.4*α*p) (x - Cyl.focus) → K.Sym d m Y x)
    (ω r : ℋ ℝ) :
    let c := Cyl.focus
    let F : ℋ FVec := FVec.record (Source.read cfg (Source.fiber Y), ω) r
    K.Bd (m - 0.3*α*p) (F.phase c (X.tail w.1, w.2) - (w.2 ⬝ᵥ Y (X.tail w.1))) ∧
    Ev (∀ x, (jac (F.field c) x).tr = (jac Y c).tr) := /-impl-/
  TipProof.field ⟨ht, hv⟩ ⟨hd, hD⟩ hY ω r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
