module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.TransitionAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.CountableKeys

/-!
# Keeping the circuit marks through expanding-chamber stabilization

In this pass the contracting chart with the marked optical circuit is acting
as expanding chamber (the stabilization runs in its reverse time).
`Pass.policy` (later) keeps these circuit marks as extra meters.

Here we bundle the meter observations: the optical bridge detunings, the kit
rows with zero ducts and the four source-rate components. We also give the
bookkeeping conventions for installing these meters on an `EastDevice`:
flatten the observations and rename the adjustable optical knobs onto fresh
slots (with presets external).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable (j : Job)

/-- Observation space of the optical marks. -/
abbrev Y := (j.c.nodes → ℝ) × (j.rows → ℝ) × Frame.Rates

def score (k : MarkKit) (target : Frame.Rates) (g : Met) (z : Knob → ℝ) : Y j :=
  (fun n => k.detune j g n, fun r => k.eval j g z 0 0 r, k.red j g - target)

def diff (k : MarkKit) (g : Met) (z : Knob → ℝ) (v : Met) (dz : Knob → ℝ) : Y j :=
  (fun n => k.dDetune j g v n, fun r => k.dEval j g z v dz r, k.dRed j g v)

/-- Variations only in the adjustments, not in the presets. -/
def Allowed (dz : Knob → ℝ) : Prop :=
  ∀ a, a ∉ j.knobs → dz a = 0

/-! ## Meter coordinates -/

def width := Module.finrank ℝ (Y j)

def coord : Y j ≃L[ℝ] V (width j) :=
  (Module.finBasis ℝ (Y j)).equivFun.toContinuousLinearEquiv

def rows : Finset ℕ := Finset.range (width j)

def wire (i : ℕ) : Y j →L[ℝ] ℝ :=
  if h : i < width j then
    (ContinuousLinearMap.proj ⟨i,h⟩).comp (coord j).toContinuousLinearMap
  else 0

def send (y : Y j) (i : ℕ) := wire j i y

def parse (z : ℕ → ℝ) : Y j :=
  (coord j).symm (fun i => z i)

lemma parse_send (y : Y j) : parse j (send j y) = y := by
  unfold parse
  apply (coord j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  rw [send, wire, dite_eq_left i.isLt]
  rfl

lemma sends_iff (y : Y j) (b : ℕ → ℝ) :
    (∀ i ∈ rows j, send j y i = b i) ↔ y = parse j b := by
  rw [← (coord j).injective.eq_iff, parse, ContinuousLinearEquiv.apply_symm_apply,
    funext_iff]
  simp +contextual [rows, send, wire, Fin.forall_iff]

lemma parse_zero : parse j 0 = 0 := (coord j).symm.map_zero

/-! ## Adjuster knobs -/

open scoped SmoothBranching.Hb.CountableKeys

/-- Injection into fresh knobs: chart keys at forbidden degree zero. -/
def fresh (a : Knob) : Knob :=
  .chart ⟨false, .write, (Countable.exists_injective_nat Knob).choose a⟩ 0 0

lemma fresh_injective : Function.Injective fresh := fun _ _ h =>
  (Countable.exists_injective_nat Knob).choose_spec
    (congrArg Code.Gate.num (Knob.chart.inj h).1)

lemma fresh_notMem (a : Knob) : fresh a ∉ j.keys := by
  simp [j.mem_keys, fresh, Knob.preset, Knob.adjustable]

def keys := j.knobs.image fresh

lemma keys_disjoint (j' : Job) : Disjoint (keys j) j'.keys := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
  exact fresh_notMem _ _

def programSlots (z : Knob → ℝ) (a : Knob) : ℝ :=
  if a ∈ keys j then z (Function.invFun fresh a) else 0

lemma programSlots_off (z : Knob → ℝ) {a} (ha : a ∉ keys j) :
    programSlots j z a = 0 :=
  ite_eq_right ha

lemma programSlots_fresh (z : Knob → ℝ) {a} (ha : a ∈ j.knobs) :
    programSlots j z (fresh a) = z a := by
  rw [programSlots, keys, ite_eq_left (Finset.mem_image_of_mem fresh ha),
    Function.leftInverse_invFun fresh_injective]

def step (du : Knob → ℝ) (a : Knob) :=
  if a ∈ j.knobs then du (fresh a) else 0

lemma allowed_step (du : Knob → ℝ) : Allowed j (step j du) :=
  fun _ ha => ite_eq_right ha

lemma step_programSlots (dz : Knob → ℝ) (hz : Allowed j dz) :
    step j (programSlots j dz) = dz := by
  funext a
  rw [step]; split
  · exact programSlots_fresh _ _ ‹_›
  · exact (hz _ ‹_›).symm

/-- Optical hardware. `preset` holds *all* inactive keys, as well as the presets.
This lets us mount literally at the knob provided, not just up to active keys. -/
structure Card where
  kit : MarkKit
  target : Frame.Rates
  preset : Knob → ℝ

namespace Card

variable (c : Card)

def knob (u : Knob → ℝ) (a : Knob) : ℝ :=
  if a ∈ j.knobs then u (fresh a) else c.preset a

lemma knob_programSlots : c.knob j (programSlots j c.preset) = c.preset := by
  funext a
  rw [knob]; split
  · exact programSlots_fresh _ _ ‹_›
  · rfl

lemma knob_congr {u u'} (h : EqOn u u' (keys j)) : c.knob j u = c.knob j u' := by
  funext a
  simp only [knob]
  split
  · exact h (Finset.mem_image_of_mem _ ‹_›)
  · rfl

lemma knob_line (u du : Knob → ℝ) (t : ℝ) :
    c.knob j (u + t • du) = c.knob j u + t • step j du := by
  funext a
  simp only [knob, Pi.add_apply, Pi.smul_apply, step]
  split
  · rfl
  · rw [smul_zero, add_zero]

lemma tendsto_knob {ι : Type*} {l : Filter ι} {u : ι → Knob → ℝ} {u₀}
    (h : ∀ a ∈ keys j, Tendsto (fun i => u i a) l (𝓝 (u₀ a))) (a) :
    Tendsto (fun i => c.knob j (u i) a) l (𝓝 (c.knob j u₀ a)) := by
  simp only [knob]; split
  · exact h _ (Finset.mem_image_of_mem _ ‹_›)
  · exact tendsto_const_nhds

end Card

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
