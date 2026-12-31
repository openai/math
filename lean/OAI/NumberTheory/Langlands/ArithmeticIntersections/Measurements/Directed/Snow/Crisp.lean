module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
import OAI.Probability.Langlands.Call

/-! Snow motor rank criterion. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow

open CategoryTheory.Langlands Probability.Langlands

open scoped Ac _root_.Topology
open Filter _root_.MeasureTheory Spindle

variable {I : Type} {c : Clock I} {D : Ac.{0}} [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {F : Frame c D}
variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]

def obs (c : Clock I) : Observation I C where
  J := I
  u := c.timer.u
  proj := id
  read _ := scroll C
  base := scroll C

lemma obs_law : (obs c).Law c.timer (kit C) where
  tendsto := tendsto_id
  reads _ := scroll_law
  base := scroll_law
  scan _ _ _ _ := tendsto_const_nhds

/-- Rank condition on a motor. -/
def Crisp (M : Motor (kit C) F) : Prop :=
  ∀ (X Y : Arbor c (kit C)), X.energy = Y.energy → ∀ f : Arr X.obj Y.obj,
    Tendsto (fun i ↦ (len C).rk (f i) * Real.exp (-X.energy i)) c.timer.fl
      (𝓝 ((len D).rk (M.send X Y f)))

variable (M : Motor (kit C) F)

variable {H : Type} [Zero H] (j : H → Assignment F) (zero : j 0 = 0)
def glaze : Ink M H where
  vert _ _ := 0
  hor := j

include zero
lemma glaze_flat (A : Rack I C H) (ha : A.Valid c.timer (kit C)) (h : A.Flat) :
    (glaze M j).paint A ha = 0 :=
  ((glaze M j).paint_flat 0 rfl zero A ha h).trans (Ink.paint_zero A ha)

omit zero
omit [Tensor D] [TensorMeasured D] in
lemma zero_call [SingAPI D] {X Y : D} (f : Mor X Y) (x : ℝ) :
    singCall 0 0 f x = (len D).rk f * max (-x) 0 := by
  change callPayoff (singLaw (.constant 0) (.constant 0) f) x = _
  rw [singLaw_const, sub_zero, callPayoff_smul_measure, callPayoff_dirac,
    ENNReal.toReal_ofReal ((len _).rk_nonneg _), zero_sub]

include zero
lemma scan [SingAPI D] (cr : Crisp M) : (glaze M j).Scan (obs c) := by
  intro A B f h fa fb x
  rw [Ink.call _ h.src h.tgt, Ink.law, glaze_flat M j zero _ _ fa, glaze_flat M j zero _ _ fb]
  let m := (len D).rk (M.send (node A h.src) (node B h.tgt) f)
  have hm : Tendsto (fun i ↦ (len C).rk (f i) * Real.exp (-A.energy i)) c.timer.fl (𝓝 m) :=
    cr (node A h.src) (node B h.tgt) h.balance f
  have z := zero_call (M.send (node A h.src) (node B h.tgt) f) x
  change Tendsto (fun i ↦ Real.exp (-A.energy i) / c.timer.N i *
      callPayoff ((scroll C).law (A.dress i) (B.dress i) (f i)) (c.timer.N i * x)) c.timer.fl
      (𝓝 (singCall 0 0 (M.send (node A h.src) (node B h.tgt) f) x))
  rw [z]
  refine (hm.mul_const (max (-x) 0)).congr' (.of_forall fun i ↦ ?_)
  dsimp only
  rw [scroll_call, ← mul_neg]
  have e : max (c.timer.N i * -x) 0 = c.timer.N i * max (-x) 0 := by
    rw [mul_max_of_nonneg _ _ (c.timer.N_pos i).le, mul_zero]
  rw [e]
  field_simp [(c.timer.N_pos i).ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Snow
