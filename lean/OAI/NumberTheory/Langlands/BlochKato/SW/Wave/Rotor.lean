module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Spokes
public import OAI.NumberTheory.Langlands.BlochKato.SW.Dial
import OAI.NumberTheory.Langlands.BlochKato.Cal.ChannelTable
import OAI.NumberTheory.Langlands.Reel.Tint

/-!
# Rotor channel

At zero weight, read vertical Frobenius on raw C-channels whenever
a relative leg is active at a dot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {p : B.C.split}

namespace Wave

variable (W : Wave B) (p)

/-- Complex vertical action. -/
def rotor (w : W.Dot p) := carousel B p (W.spindle w)

/-- Physical vertical action. -/
def turn : W.Op p :=
  fun z => B.τ.V _ (W.label .v z.1 z.2)

def unturn : W.Op p :=
  fun z => B.τ.V _ (W.label .v z.1 z.2)⁻¹

def pivot (w : W.Dot p) : TimeGroup B.C.base.G :=
  (.ofAdd (logPrime p), W.spindle w * B.C.phiBase p * (W.spindle w)⁻¹)

lemma flag_lim (w : W.Dot p) :
    Tendsto (fun z => B.C.blur _ (B.C.flag _ z.2.2)) w.f (𝓝 (W.pivot p w)) := by
  have l := W.spindle_lim w
  unfold pivot
  refine (tendsto_const_nhds.prodMk_nhds ((l.mul tendsto_const_nhds).mul l.inv)).congr fun z => ?_
  refine Prod.ext rfl ?_
  change _ = B.C.tr _ (_ * _ * _)
  simp [vertical,hem]

lemma dye_v (z : W.Ω p) : B.C.dye _ (W.label .v z.1 z.2) = 1 :=
  B.C.dye_flag _ _ p.prop

lemma spin (w : W.Dot p) (hs : B.SW) : Spin (W.rotor p w) :=
  spin_carousel hs ..

variable [NeZero n] {j : ℤ}

lemma spokes (w : W.Dot p) (lit : W.Lit w j) (hs : B.SW) (hz : B.τ.w = 0) :
    Spoke w (W.turn p) (W.rotor p w) (W.turn p) (W.rotor p w) ∧
    Spoke w (W.turn p) (W.rotor p w) (W.unturn p) (W.rotor p w)ᴴ := by
  have wire (k : ℤ) :
      Channel w false false (fun z => B.τ.V _ ((W.label .v z.1 z.2)^k))
        (opPin (B.τ.U ((W.pivot p w)^k))) :=
    (W.tunes w).right (valid_pattern hs) lit.path p.prop (W.flag_lim p w) k () none 1 1
  have smooth x : B.τ.U x = B.τ.T x.2⁻¹ := by
    simp [Reel.Tint.U,Reel.Tint.rep,hz]
  constructor
  · refine ⟨?_,fun i => (W.crisp_label .v i).comp (B.τ.V _),Commute.refl _,Commute.refl _⟩
    simpa only [zpow_one,smooth] using! wire 1
  · have sp := W.spin p w hs
    refine ⟨?_,fun i => (W.crisp_label .v i).comp (fun x => B.τ.V _ x⁻¹),?_,
      sp.right.trans sp.left.symm⟩
    · rw [rotor,carousel,wheel, ← pin_adj, ← hs.tint.T_inv]
      simpa only [_root_.zpow_neg_one,smooth] using! wire (-1)
    · unfold Commute SemiconjBy
      funext z
      rw [Pi.mul_apply,Pi.mul_apply,turn,unturn]
      simp only [← hs.tint.V_mul _ (W.dye_v p z), ← hs.tint.V_mul' _ _ (W.dye_v p z),
        inv_mul_cancel,mul_inv_cancel]

end Wave

end OAI.NumberTheory.Langlands.BlochKato.SW
