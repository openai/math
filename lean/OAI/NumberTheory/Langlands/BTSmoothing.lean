module

public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Smoothing a BT space to flags

Interface for Paper 7 `lem:smooth` (budget-flags).
Here `smth` uses the centered convention: compared with the lemma for [0,w],
we add w/2 to all scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter MeasureTheory

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- An affinely parametrized geodesic ray for the d₂ metric. -/
structure IsBTRay (o : X) (r : ℝ → X) : Prop where
  start : r 0 = o
  dist {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d₂ (r s) (r t) = |s - t| * d₂ o (r 1)

/-- Centered uniform noise of a given width. -/
def widthNoise (w : PosReal) : Measure ℝ :=
  (ENNReal.ofReal (w.val)⁻¹) •
    volume.restrict (Set.Icc (-(w.val / 2)) (w.val / 2))

/-- Smoothed flag defined by its cuts; see `SmoothingAPI.ge_smth`. -/
def smth [RankCC X] (o : X) (w : PosReal) (x : X) : Score2 (BTWin o w) :=
  haveI : Nonempty (Score2 (BTWin o w)) := ⟨0⟩
  Classical.epsilon fun F => ∀ t, F.ge t = BTWin.clip o w (shift x (w.val / 2 - t))

/-- Slope at infinity of the smoothed flag of a ray. -/
def rayFlag [RankCC X] (o : X) (w : PosReal) (r : ℝ → X) : Score2 (BTWin o w) :=
  limUnder atTop fun t => (smth o w (r t)).scale t⁻¹

universe u

/-- API for smoothed flags; the closure theorem will discharge this interface. -/
structure SmoothingAPI : Prop where
  ge_smth {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o : X) (w : PosReal) (x : X) (t : ℝ) :
      (smth o w x).ge t = BTWin.clip o w (shift x (w.val / 2 - t))

  law_smth {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o : X) (w : PosReal) (x : X) :
      (smth o w x).law =
        ((displacement o x).prod (widthNoise w)).map (fun p => p.1 + p.2)

  radius_sq {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o : X) (w : PosReal) (x : X) :
      dist (smth o w x) 0 ^ 2 = d₂ x o ^ 2 + w.val ^ 2 * BT.mass X / 12
  contraction {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o : X) (w : PosReal) (x y : X) :
      dist (smth o w x) (smth o w y) ≤ d₂ x y

  through_origin {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o : X) (w : PosReal) (x y : X)
      (h : d₂ x y = d₂ x o + d₂ o y) :
      dist (smth o w x) (smth o w y) = d₂ x y

  tendsto_dist {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      (o x y : X) :
      Tendsto (fun w => dist (smth o w x) (smth o w y)) atTop (nhds (d₂ x y))

  smth_ray {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      {o : X} (w : PosReal) {r} (h : IsBTRay o r) {t : ℝ} (ht : 0 ≤ t) :
      smth o w (r t) = smth o w o + (rayFlag o w r).scale t

  law_rayFlag {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      {o : X} (w : PosReal) {r} (h : IsBTRay o r) :
      (rayFlag o w r).law = displacement o (r 1)

  layer_rayFlag {X : Type u} [Lattice X] [Ranked X] [BT X] [RankCC X]
      {o : X} {w a v} (h : Fits w a v) {r} (hr : IsBTRay o r) (t : ℝ) :
      BTWin.layer a v ((rayFlag o w r).ge t) = (rayFlag o v r).ge t

end OAI.NumberTheory.Langlands
