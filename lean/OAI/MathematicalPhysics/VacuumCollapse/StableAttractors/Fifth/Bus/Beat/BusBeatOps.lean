module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusBeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Target
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Shapes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Selected cubic operations on signals

Rough lift bounds, linearity or anti-linearity, analytic plots and unit
payload. Used for resets, selected wire comparisons, and nominal
calibration. Payload fixed at each step. Tested cap `.051` on the
signal; low LF cap to use linear tokens. Stating everything at the
full signal cap saves cap bookkeeping. We can place LF-zero steps
at a convenient epoch by `RunLaw.nominal`.

`Beat.Operations`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat

set_option autoImplicit false

open Ep (K LFGood)

local notation "top" => (0.051 - Ep.a)
local notation "Small" => (LFGood (4 * Ep.q) 1.008)

/-- Conjugates on the negative leg. -/
@[expose] def scalar (j : Fin 3) (z : ℂ) : ℂ := if j = 2 then star z else z

section
variable [Epoch]

/-- Priced selected operations at one beat, given a payload and a
signal slot. -/
structure RunLaw (b : ℋ Beat) (j : Fin 3) (pay : ℋ Payload) : Prop where
  rough {f : ℋ LF} (hf : Small f) (i : ℋ ℤ)
      {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    K.Rapid top (c - 10^9) (b.run f i pay j v)

  add {f : ℋ LF} (hf : Small f) (i : ℋ ℤ)
      {v w : ℋ Profile} {c d : ℝ}
      (hv : K.Rapid top c v) (hw : K.Rapid top d w) :
    K.Similar (b.run f i pay j (v + w)) (b.run f i pay j v + b.run f i pay j w)

  smul {f : ℋ LF} (hf : Small f) (i : ℋ ℤ)
      {z : ℋ ℂ} (hz : K.Modt z)
      {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    K.Similar (b.run f i pay j (z • v)) (scalar j z • b.run f i pay j v)

  congr {f : ℋ LF} (hf : Small f) (i : ℋ ℤ)
      {v w : ℋ Profile} {c d : ℝ}
      (hv : K.Rapid top c v) (hw : K.Rapid top d w)
      (h : K.Similar v w) :
    K.Similar (b.run f i pay j v) (b.run f i pay j w)

  plots {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Small (f t))
      (hp : Ep.lfView.Plot m f)
      (i : ℋ ℤ) {v : ℋ (ℝ → Profile)} {c : ℝ}
      (hv : ∀ t : ℋ ℝ, K.PlotDom m t → K.Rapid top c (v t))
      (hpv : K.Plots m v) :
    K.Plots m (fun t => b.run (f t) i pay j (v t))

  nominal (i : ℋ ℤ)
      {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    K.Similar (b.run 0 i pay j v) (b.run 0 0 pay j v)

  /-- Scale one positive token at index 1. -/
  calibrate (hj : j ≠ 1) {z : ℋ ℂ} (hz : K.Modt z) {p : ℋ Payload}
      (hp : Allowed b (some j) p)
      (he : ∀ k : Fin 3, k ≠ j →
        Ev (p (b.leaf k) = (if k = 1 then z else 1 : ℂ) • pay (b.leaf k)))
      {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    K.Similar (b.run 0 0 p j v) (z • b.run 0 0 pay j v)

/-- Rough operations on good beats. -/
class Operations : Prop where
  run {b : ℋ Beat} {j : Fin 3} {screen : Bool}
      (hg : Good b (some j) screen) {pay : ℋ Payload}
      (hp : Allowed b (some j) pay) : RunLaw b j pay

  detect {b : ℋ Beat} {screen : Bool}
      (hg : Good b none screen) {pay : ℋ Payload}
      (hp : Allowed b none pay)
      {f : ℋ LF} (hf : Small f) (i : ℋ ℤ) :
    K.Rapid top (-(10^9)) (b.detect f i pay)

  unit {b : ℋ Beat} {sig : Option (Fin 3)} {screen : Bool}
      (hg : Good b sig screen) :
    Allowed b sig b.unitPay

  gainBd {b : ℋ Beat} {sig : Option (Fin 3)} {screen : Bool}
      (hg : Good b sig screen) :
    K.Bd 1 (b.gate.gain b.key)

  inputs {b : ℋ Beat} {sig : Option (Fin 3)} {screen : Bool}
      (hg : Good b sig screen) {pay : ℋ Payload}
      (hp : Allowed b sig pay)
      {f : ℋ LF} (hf : Small f) (i : ℋ ℤ)
      (k : Fin 3) (hk : some k ≠ sig) :
    K.Rapid top (-(10^8) - 1) (b.inputs f i pay (b.leaf k))

  detectPlots {b : ℋ Beat} {screen : Bool}
      (hg : Good b none screen) {pay : ℋ Payload}
      (hp : Allowed b none pay)
      {m : PlotKind} {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Small (f t))
      (hp' : Ep.lfView.Plot m f) (i : ℋ ℤ) :
    K.Plots m (fun t => b.detect (f t) i pay)

end

/-! ## Leafwise calculations -/

theorem leaf_mem (b : Beat) (j : Fin 3) : b.leaf j ∈ b.row.inputs :=
  b.row.leaf_mem j

theorem leaf_inj (b : Beat) : Function.Injective b.leaf := /-impl-/
  b.shape.leaf_inj b.key

theorem tone_leaf (b : Beat) (n : ℤ) (j : Fin 3) :
    b.row.tone n (b.leaf j) = Far.sign j * n := by
  change (∑ i : Fin 3, if b.leaf i = b.leaf j then Far.sign i * n else 0) = _
  simp [b.leaf_inj.eq_iff]

theorem inputScalar_leaf (b : Beat) (j : Fin 3) (z : ℂ) :
    b.gate.inputScalar true b.key (b.leaf j) z = scalar j z := by
  unfold Gate.inputScalar
  change (if true && b.row.tone 1 (b.leaf j) < 0 then _ else _) = _
  rw [tone_leaf]
  fin_cases j <;> rfl

theorem leaf_cases {b : ℋ Beat} {i : ℋ Addr} (hi : Ev (i ∈ b.row.inputs)) :
    ∃ j : Fin 3, Ev (b.leaf j = i) := /-impl-/
  Ev.exists_finite.mp (hi.mono (b.row.mem_inputs i).mp)

/-- Form row cost at individual leaf costs. -/
theorem rowCost {b : ℋ Beat} {P : (ℋ Addr) → ℝ → Prop} (c : Fin 3 → ℝ)
    (h : ∀ (j : Fin 3) (i : ℋ Addr), Ev (b.leaf j = i) → P i (c j)) :
    RowCost b.row (∑ j, c j) P := by
  let cost : ℋ (Addr → ℝ) := Function.extend b.leaf c (fun _ => 0)
  have hl [Cur] (j : Fin 3) : cost (b.leaf j) = c j :=
    b.leaf_inj.extend_apply _ _ _
  refine ⟨cost, Ev.all ?_, fun i hi => ?_⟩
  · intro _ _
    change _ ≤ ∑ i ∈ Finset.univ.image b.leaf, cost i
    rw [Finset.sum_image b.leaf_inj.injOn]
    simp only [hl, le_refl]
  · obtain ⟨j, hj⟩ := leaf_cases hi
    exact ⟨_, hj.mono fun e => e ▸ hl j, h j i hj⟩

section
variable [Epoch] [Cur]

/-- Row inputs for `run`. -/
@[expose] def feed (b : Beat) (f : LF) (i : ℤ) (pay : Payload) (j : Fin 3)
    (v : Profile) : Addr → Profile :=
  Function.update (b.inputs f i pay) (b.leaf j) v

variable (b : Beat) (f : LF) (i : ℤ) (pay : Payload) {j k : Fin 3} (v : Profile)

theorem feed_hit : b.feed f i pay j v (b.leaf j) = v :=
  Function.update_self ..

theorem feed_miss (h : k ≠ j) :
    b.feed f i pay j v (b.leaf k) = b.inputs f i pay (b.leaf k) :=
  Function.update_of_ne (b.leaf_inj.ne h) ..

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat
