module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Ink.Deck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PairAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WireLaw
import OAI.Probability.Langlands.Call

/-!
# Generic wire calls
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

open scoped Ac NNReal
open Filter

variable {I : Type} {c : Clock I}
variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable [Abel D] [Measured D] [LengthComplete D] [TensorMeasured D]
variable {k : Kit C} {F : Frame c D} {M : Motor k F}
variable {H K : Type}


open ProbabilityTheory _root_.MeasureTheory

lemma flip {m : ℝ} {v : ℝ≥0} {μ : Measure (ℝ × ℝ)}
    (h : μ.map (fun p ↦ p.2 - p.1) = ENNReal.ofReal m • gaussianReal 0 v) :
    μ.map (fun p ↦ p.1 - p.2) = ENNReal.ofReal m • gaussianReal 0 v := by
  have h' := congrArg (Measure.map Neg.neg) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_smul _ (by fun_prop),
    gaussianReal_map_neg] at h'
  simpa [Function.comp_def] using h'

lemma pair_gaussian (m : ℝ) (hm : 0 ≤ m) (v : ℝ) :
    let μ := ENNReal.ofReal m • gaussianReal 0 v.toNNReal
    μ ∗ μ = ENNReal.ofReal (m^2) • gaussianReal 0 (2*v).toNNReal := by
  intro μ
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  change (_ • _) ∗ μ = _
  rw [Measure.conv_smul_left, Measure.conv_comm]
  unfold μ
  rw [Measure.conv_smul_left, gaussianReal_conv_gaussianReal, zero_add, smul_smul,
    ENNReal.ofReal_pow hm]
  rw [Real.toNNReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [two_mul, pow_two]

namespace Ink

open CategoryTheory.Langlands Probability.Langlands

variable (d : Ink M H) {o : Observation I C}

section

variable [QLinear C] [SingAPI D] (l : M.Law)
include l

lemma matrix {a b : I → Box} {e : I → ℝ}
    (ha : WireSize c.timer a e) (hb : WireSize c.timer b e)
    (m : ∀ i, Matrix (b i).Ix (a i).Ix ℚ) (x : H)
    (hx : (d.hor x).Charge) :
    (d.deck o).clean (.hor a e x) (.hor b e x) (fun i ↦ (a i).mat C (b i) (m i)) := by
  rw [Deck.clean, d.call_zero_iff (Rack.valid_hor k ha x) (Rack.valid_hor k hb x)]
  unfold Vanishes
  let A : Cable c := ⟨_, _, ha⟩
  let B : Cable c := ⟨_, _, hb⟩
  change (M.send (.hor A) (.hor B) (A.send B m)).ScoreCost
    ((d.hor x).flag A.wire).toScore ((d.hor x).flag B.wire).toScore _
  rw [l.matrix A B rfl m]
  intro s
  rw [sub_zero]
  exact hx.natural ..

variable [PairAPI.{0}] (hf : F.Valid) (hg : ∀ x, ∃ v, (d.hor x).Gaussian v)
include hf hg

lemma wire {a : I → Box} {e : I → ℝ}
    (ha : WireSize c.timer a e) (x y : H) :
    d.law (.hor a e x) (.hor a e y) (Rack.valid_hor k ha x) (Rack.valid_hor k ha y)
      (fun _ ↦ aid _) =
    ENNReal.ofReal ((Rack.hor a e x).mass c.timer k) •
      gaussianReal 0 (c.timer.duration e * ((d.hor x).d (d.hor y)) ^ 2).toNNReal := by
  obtain ⟨_, hx⟩ := hg x
  obtain ⟨_, hy⟩ := hg y
  let A : Cable c := ⟨_, _, ha⟩
  have m : (Rack.hor a e x).mass c.timer k = A.wire.mass :=
    (Node.mass_node _ (Rack.valid_hor k ha x)).symm.trans (Node.mass_hor k A)
  rw [m, law]
  change singLaw ((d.hor x).flag A.wire).toScore ((d.hor y).flag A.wire).toScore
    (M.send (.hor A) (.hor A) (fun _ ↦ aid _)) = _
  rw [l.id, singLaw, pairSingLaw_aid]
  exact flip ((PairAPI.pair hf hx hy).sub_law A.wire)

omit hf hg [PairAPI.{0}] in
lemma law_tensor {A B X Y : Rack I C H} {f g}
    (h : Safe c.timer k A B f) (j : Safe c.timer k X Y g) :
    d.law (A.pair X) (B.pair Y) (h.src.pair j.src) (h.tgt.pair j.tgt)
      (fun i ↦ f i ⊗ₐ g i) =
    d.law A B h.src h.tgt f ∗ d.law X Y j.src j.tgt g := by
  unfold law
  rw [l.tensor (okNode h) (okNode j)]
  exact singLaw_tensor (d.paint _ h.src).toScore (d.paint _ h.tgt).toScore
    (d.paint _ j.src).toScore (d.paint _ j.tgt).toScore ..

lemma exchange_aux {a : I → Box} {e : I → ℝ} (ha : WireSize c.timer a e) (x y : H)
    (s : ℝ) :
    let m := (Rack.hor a e x).mass c.timer k
    (d.deck o).call (.pair (.hor a e x) (.hor a e y))
        (.pair (.hor a e y) (.hor a e x)) (fun _ ↦ aid _) s =
      m ^ 2 * callPayoff
        (gaussianReal 0 (2 * c.timer.duration e * ((d.hor x).d (d.hor y)) ^ 2).toNNReal) s := by
  have safe (x y : H) : Safe c.timer k (.hor a e x) (.hor a e y) (fun _ ↦ aid _) :=
    ⟨Rack.valid_hor k ha x, Rack.valid_hor k ha y, rfl, temp_id ..⟩
  dsimp only
  have h := safe x y
  have j := safe y x
  rw [d.call (h.src.pair h.tgt) (h.tgt.pair h.src)]
  have t := d.law_tensor l h j
  have my : (Rack.hor a e y).mass c.timer k = (Rack.hor a e x).mass c.timer k := by
    unfold Rack.mass; exact congrArg (limUnder c.timer.fl) rfl
  simp only [tMap_aid] at t
  rw [t, d.wire l hf hg ha, d.wire l hf hg ha, (d.hor y).d_comm, my,
    pair_gaussian _ h.src.mass_pos.le, callPayoff_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _), mul_assoc]

public theorem wire_law {r : H → H → ℝ} (hr : ∀ x y, r x y = (d.hor x).d (d.hor y)) :
    (d.deck o).WireLaw c.timer k r where
  matrix ha hb m x := d.matrix l ha hb m x (hg x).choose_spec.toCharge
  change ha x y s := by
    rw [hr, d.call (Rack.valid_hor k ha x) (Rack.valid_hor k ha y), d.wire l hf hg ha,
      callPayoff_smul_measure, ENNReal.toReal_ofReal (Rack.valid_hor k ha x).mass_pos.le]
  exchange ha x y s := by
    rw [hr]
    exact d.exchange_aux l hf hg ha x y s

end

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
