module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Consequences
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac NNReal
open Arith MeasureTheory

section
variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H]
    {p : Price C H} {good : C → Prop}

lemma Price.Law.feedback_size (hp : p.Law good) {X Y Z : C}
    (hx : good X) (hy : good Y) (hz : good Z)
    {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g : Mor X Y}
    (h : Feedback Z f g) (c : ℝ≥0) :
    p.size c c g ≤ p.size c c f := by
  let a := Ports.leaf X 0 c
  let b := Ports.leaf Y 0 c
  let z := Ports.leaf Z 0 c
  have hz' : z.Good good := .leaf hz
  have hx' : a.Good good := .leaf hx
  have hy' : b.Good good := .leaf hy
  have ax : (a ⊗ₚ z).At 0 c := .pair .leaf .leaf
  have ay : (b ⊗ₚ z).At 0 c := .pair .leaf .leaf
  have hh : Allowed good (a ⊗ₚ z) (b ⊗ₚ z) (.single (0 : H×ℝ)) 0 (fun _ : Unit => f) :=
    ⟨hx'.pair hz', hy'.pair hz', .const 0, fun _ => .instant ax ay f⟩

  have e := hp.feedback (g:=fun _=>g) hh (fun _ => .instant .leaf .leaf g) (fun _ => h)
  erw [hp.instant _ _ hx' hy' .leaf .leaf,
    hp.instant _ _ (hx'.pair hz') (hy'.pair hz') ax ay] at e
  simpa using! e

end

lemma World.eval_surj_of_compact {R : Arith} {v : R.Place} (w : World v) :
    Function.Surjective w.eval := by
  intro e
  by_contra h
  have hopen := (isCompact_range w.continuous_eval).isClosed.isOpen_compl
  have hpos := hopen.measure_pos v.law ⟨e, h⟩
  rw [←w.map_eval, Measure.map_apply w.continuous_eval.measurable hopen.measurableSet] at hpos
  simp at hpos

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} [∀ v : W, v.val.Central]
    {N : Type} {p : System W N}

namespace System

lemma feedback_gen_zero {r : ℝ} (hp : p.Law r)
    {X Y Z : R.boundCat W} (hx : Bundle.BoundedSlopes X)
    (hy : Bundle.BoundedSlopes Y) (hz : Bundle.BoundedSlopes Z)
    {g : Mor X Y} (h : Feedback Z 0 g) : g = 0 := by
  have hh := hp.gen.feedback_size hx hy hz h 0
  have bot : p.gen.size 0 0 (0 : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)) = ⊥ :=
    hp.gen.zero (.leaf (hp.gen.good_tensor hx hz)) (.leaf (hp.gen.good_tensor hy hz)) (.const 0)
  by_contra ne
  rw [hp.gen_zero hx hy g ne, bot] at hh
  simp at hh

variable [Coherent R] [LocalSingAPI R]

lemma feedback_hasBound (hp : p.Law 1) (hc : p.Calibration 1) (v : W)
    {X Y Z : v.val.L} (hx : Bundle.BoundedSlopes X)
    (hy : Bundle.BoundedSlopes Y) (hz : Bundle.BoundedSlopes Z)
    {f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)} {g : Mor X Y}
    (h : Feedback Z f g) {a : ℝ} (hf : v.val.HasBound f a) :
    v.val.HasBound g a := by
  rw [v.val.hasBound_iff_singCall]
  intro e
  obtain ⟨w, rfl⟩ := (p.world v).eval_surj_of_compact e
  rw [v.val.singCall_eq_zero_iff, ← (hc.loc v w hx hy 0 0 g).size_le]
  have k := hp.loc v w
  apply (k.feedback_size hx hy hz h 0).trans
  simpa using hp.size_le v w (k.good_tensor hx hz) (k.good_tensor hy hz) hf 0 0

lemma feedback_loc_zero (hp : p.Law 1) (hc : p.Calibration 1) (v : W)
    {X Y Z : v.val.L} (hx : Bundle.BoundedSlopes X)
    (hy : Bundle.BoundedSlopes Y) (hz : Bundle.BoundedSlopes Z)
    {g : Mor X Y} (h : Feedback Z 0 g) : g = 0 := by
  apply v.val.eq_zero_of_hasBound
  exact fun _ => feedback_hasBound hp hc v hx hy hz h (v.val.hasBound_zero ..)

end System

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
