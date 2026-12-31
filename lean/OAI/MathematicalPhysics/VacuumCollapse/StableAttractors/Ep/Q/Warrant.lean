module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlanGain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Single-session contract

Separates the analysis of one (double or triple) experiment from the
reduction of probe duties to this case. Two launches at most. This file
is internal. In particular `pair` is **not**
the already sewn whole packet: only the traveling-wave outputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q

set_option autoImplicit false

open scoped Price

open Fifth ER
open scoped Matrix.Norms.Elementwise

variable [Epoch]

/-- Input field in the rough problem. -/
abbrev Good := LFGood z 1.008

lemma low_good {f : ℋ LF} (hf : Good f) : Low.Good (f, 0) :=
  ⟨hf, fun _ _ _ => Scale.Rapid.zero⟩

/-- The rough traveling-wave guarantees. -/
class FlightOK : Prop where
  static (P : Probe) (prev : Bool) : Song.Valid (song P prev) (aimQ P prev) .Q
  long (P : Probe) (prev : Bool) (i : ℋ ℤ) {f : ℋ LF} :
    Good f → Del.Long 200000 (aimQ P prev) .Q (song P prev) (f, 0)
      (emit prev i) (render P prev i f) 0
  tube (P : Probe) (prev : Bool) (i : ℋ ℤ) {f : ℋ LF} {x : ℋ (X 4)} :
    Good f → (Del.after .Q (emit prev i)).has x →
    ¬ K.Negl (render P prev i f x) →
    Ev (clock i (x 0) ∈ probeWindow P) ∧
      K.Bd (-0.4*q) (toPrint false i x -
        Ray.event (clock i (x 0)) (probeRay P (clock i (x 0))))
  plot (P : Probe) (prev : Bool) (i : ℋ ℤ) {f : ℋ (ℝ → LF)} :
    (∀ t : ℋ ℝ, K.Bd 0 t → Good (f t)) →
    lfView.Plot .arc f →
    (Del.after .Q (emit prev i)).Plot .arc (fun t => render P prev i (f t))
  sync (P : Probe) (prev : Bool) (i : ℋ ℤ) {f f' : ℋ LF} {τ : RefTime} :
    Good f → Good f' → τ.Agrees lfView f f' →
    τ.Agrees (Del.after .Q (emit prev i))
      (render P prev i f) (render P prev (i + τ.epochs) f')

/-- Exponent of `planGain`: minus log size of perturbation. -/
@[price_unfold] def v := uBudget - 0.061

/-- Low input used when testing a clean direction. -/
def input [Cur] (h : TenF) : LF := planGain⁻¹ • linLowLF h

/-- Suppressed sensor output on the long waves. -/
def Quiet (P : Probe) (i : ℋ ℤ) (h : ℋ TenF) : Prop :=
  ∀ k : Bool, K.Bd (-v - 0.45) (sensor (i + probeLag) P k (pair P i (input h)))

/-- Sharp guarantees. Darkness at nominal, plus measurement:
for triple, detect a column of the reduced symbol; for edge,
detect mismatch as in `Edge.Measured` for this probe. -/
class DarkOK : Prop where
  nominal (P : Probe) (i : ℋ ℤ) :
    (workV 35).Band root eps0 (-1.8 * b) (tail P i)
  triple (P : Probe) (i : ℋ ℤ) {h : ℋ TenF} :
    P.trip = true → Clean h → Quiet P i h →
    ∀ e : ℝ, -0.44 ≤ e → e ≤ 10 → SZ e i (linLowLF h) →
      let a : ℋ Aim := aimQ P false
      K.Bd (max (e - 0.02*q) (-0.448)) ((a.red .Q i (linLowLF h) (a.z, a.ξ)).col 0)
  edge (P : Probe) (i : ℋ ℤ) {h : ℋ TenF} :
    P.trip = false → Clean h → Quiet P i h →
    SZ (-0.44) i (linLowLF h) → SZ (-0.44) (i - 1) (linLowLF h) →
    ∀ (S : ℋ Gap.Symb) (d : ℝ), Edge.Test h i P S d →
      K.Bd (max (d - 0.02*q) (-0.434))
        ((Edge.mismatch h i S (Edge.point P)).mulVec (Pi.single (index P) 1))

/-! ### Shared input to the session and reduction: valid aims -/

private lemma normalize (k : ℋ (X 3))
    (hd : TestDir (K.val ^ (-q) • k)) :
    Ev (0 < -k 0) ∧ K.Mag q (-k 0) ∧ TestDir (Aim.dir k) := by
  have pos [Cur] : 0 < K.val ^ (-q) := Real.rpow_pos_of_pos K.pos _
  have he : Ev (0 < -k 0) :=
    hd.neg.mono fun h => neg_pos.mpr (neg_of_mul_neg_right h pos.le)
  have hQ := (K.pow_mag (-q)).inv
  rw [neg_neg] at hQ
  have hm := hQ.mul hd.mag
  simp only [add_zero, Pi.smul_apply, smul_eq_mul, fun [Cur] => inv_mul_cancel_left₀ pos.ne'] at hm
  refine ⟨he, hm.neg, ?_⟩
  have hs := hm.neg.inv.mul hQ
  rw [neg_add_cancel] at hs
  have h := hd.smul hs (he.mono fun hk => mul_pos (inv_pos.mpr hk) (inv_pos.mpr pos))
  simpa only [mul_smul, fun [Cur] => inv_smul_smul₀ pos.ne' k, Aim.dir] using h

/-- Valid aiming parameters at both launches in each probe. -/
theorem aims [hg : ProbeGeometry] (P : ℋ Probe) (prev : ℋ Bool) :
    Aim.Valid (aimQ P prev) .Q := by
  have ht : Ev (timeQ prev ∈ probeWindow P) := by
    evt [(hg.flight P).stop, (hg.flight P).late 0] with h e
    obtain ⟨a, b⟩ := timeQ_range prev
    constructor <;> linarith only [h, e, Δ_pos, a, b]
  have hd : ordinary.Dom (timeQ prev) 1 := by
    refine ⟨‖Δ‖, Ev.all ?_⟩
    intro c
    change ‖timeQ prev‖ ≤ ‖Δ‖ * |1|
    rw [abs_one, mul_one, timeQ]
    split <;> simp
  have hp := (hg.flight P).prism _ ht hd
  obtain ⟨hz, hm, hw⟩ := normalize (probeRay P (timeQ prev)).2 hp.dir
  refine {
    tint := Ev.all rfl
    trip := Ev.all (fun _ => rfl)
    loom := Ev.all (fun i => ⟨early_mem_looms _, rfl⟩)
    pos := hz
    mag := hm
    where_ := hp.pos
    dir := hw
    time := ?_
    sep := ?_
    distinct := by simp
    box := ?_
  }
  · evt [Probe.u_mem_all K] with h
    exact fun i _ => h P prev i
  · intro i j _ _ h
    exact Probe.u_lo K (p := P) (b := prev) (s := i) (q := P) (c := prev) (t := j)
      (Ev.all <| fun e => h (congrArg (·.2.2) e))
  · apply Ev.all
    intro _ i _
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    obtain ⟨hl, hu⟩ := P.offset_mem i j
    exact (Real.norm_of_nonneg hl).le.trans hu

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q
