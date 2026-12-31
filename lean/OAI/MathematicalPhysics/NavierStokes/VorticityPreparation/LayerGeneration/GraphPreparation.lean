module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Transcript
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Shutter
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RiggingBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets

/-!
# Graph preparation: labels, scalar accounts for individual legs

Through Fast we work in both U and T. Later we leave U once
the signed area message has melted: the letter may have wing
components, but both the comparison and all endpoint spectra are on T.

Here we set up for the graph patch analysis:

* which frame, which allowances for each leg;
* working margins (hot regions);
* boxes, prices, and graph setup.

In the Euler spectra we can use $V$ based on $R_s$ rather than
viscosity, so we will have extra regularity in longitude at
comparison.

-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open VortexLayer Set

def FastWindows (d : Rigging) (f : Frame) : Prop :=
  ∀ x : R3, ∀ B : ℝ, d.p.V⁻¹ ≤ B → box x B 8 ⊆ f.dom →
    WinBounds ⟨f, x, B⟩ (Icc release d.g) (d.p.tierBudget 113000) (d.p.T ^ (0.0001:ℝ))

def Moat (p : TierBudgets) (c : Flat) (z : ℝ) : Prop :=
  ∀ x y : R3, ‖hor (y - x)‖ ≤ 1e4 → |y 2 - x 2| ≤ z →
    c.hot x - (p.tierBudget 0)⁻¹ ≤ c.hot y

namespace Z

open Filter Phys
open scoped FastVector

/-- Actual history. -/
def hist (p : TierBudgets) (g : Plot) (u : ℝ) : Graph.History :=
  fun t i => g.gs (p.pair u i) t

/-- State read out. -/
def Eye.state (eye : Eye) (p : TierBudgets) (g : Plot) (u t : ℝ) :=
  eye.see p (hist p g u t)

/-- Target (for the secant use the input direction directly). -/
def Eye.mail (i : Eye) (p : TierBudgets) (s : Scan) (u : ℝ) : Target :=
  match i with
  | .side b => (s.pt (p.pair u b)).f
  | .sec => s.tan.f

/-- Which chart. -/
inductive Part
  | U | T

namespace Part

variable (j : Part) (d : Rigging)

def body : Flat := match j with
  | U => d.n.U
  | T => d.n.T

def placement := match j with
  | U => d.U.F
  | T => d.T.F

def chart := (j.body d).chart d.R (j.placement d)

def through : ℝ := match j with
  | U => d.s
  | T => d.f

def fast := d.frame (j.chart d) true

def slow := d.frame (j.chart d) false

abbrev hot := (j.body d).hot

/-- A region in labels on which we estimate. -/
def hearth (h : ℝ) := {x | h ≤ j.hot d x}

abbrev lit := j.hearth d 0.1

/-- Width of a vertical patch. -/
def width := match j with
  | U => (d.p.Rb^2)⁻¹
  | T => d.p.Rf ^ (-2.5:ℝ)

def swift (v : Tape) := match j with
  | U => v.fastU
  | T => v.fastT

def plot (v : Tape) := match j with
  | U => v.slowU
  | T => v.slowT

end Part

/-! ## Warmth and depth margins -/

namespace Part

variable (j : Part) {d : Rigging} (hd : d.OK)
include hd

lemma deck : d.Deck (j.body d) (j.chart d) (Icc release (j.through d)) := by
  cases j
  · exact hd.chartU
  · exact hd.chartT

lemma begin_last : d.s ≤ j.through d := by cases j; exact le_rfl; exact hd.sf

lemma last : j.through d ≤ d.f := by cases j; exact hd.sf; exact le_rfl

def trench (j : Part) (d : Rigging) := match j with
  | U => d.p.Rb⁻¹
  | T => (d.p.Rf ^ 2)⁻¹

omit hd in
lemma width_bounds (d : Rigging) :
    d.p.V⁻¹ ≤ j.width d ∧ 1e4 * j.width d ≤ j.trench d ∧ j.trench d ≤ 1 := by
  cases j <;> dsimp [width, trench] <;> refine ⟨?_, ?_, ?_⟩ <;> payfund []

lemma moat : Moat d.p (j.body d) (j.trench d) := by
  intro x y hh hv
  rw [sub_le_comm]
  rw [← neg_sub]
  refine (neg_le_abs _).trans (((j.deck hd).hot_modulus x y).trans ?_)
  cases j <;> dsimp only [trench, body] at hv ⊢
  · payfund [hd.U_r, hh, hv]
  · payfund [hd.T_r, hh, hv]

lemma lit_chart : j.lit d ⊆ (j.chart d).dom :=
  fun _ hx => (j.deck hd).hot _ ((show (0:ℝ)<0.1 by norm_num).trans_le hx)

omit hd in
lemma width_pos (d : Rigging) : 0 < j.width d := by payfund [j.width_bounds d]

omit hd in
lemma sub {a b : ℝ} (h : b ≤ a) : j.hearth d a ⊆ j.hearth d b := fun _ hx => h.trans hx

lemma shift {x : R3} {a b r : ℝ} (hx : x ∈ j.hearth d a)
    (num : b ≤ a - 0.0001 ∧ r ≤ 1e4) :
    box x (j.width d) r ⊆ j.hearth d b := by
  intro y hy
  have hy' := box_mono num.2 hy
  have hz := vert_le_of_mem_box (j.width_pos d) hy'
  rw [mul_comm] at hz
  exact num.1.trans ((sub_le_sub hx (by payfund [] : (d.p.tierBudget 0)⁻¹ ≤ 0.0001)).trans
    (j.moat hd _ _ (hor_le_of_mem_box hy')
      (hz.trans (j.width_bounds d).2.1)))

end Part

/-! ## Setup -/

/-- Leg to be estimated; or subleg at some price.
`V` sometimes represents effective Euler vertical budget instead
of physical inverse-viscosity scale. -/
structure Leg where
  fast : Bool
  a : ℝ
  b : ℝ
  M : ℝ
  V : ℝ

def Leg.I (l : Leg) := Icc l.a l.b

def fastLeg (d : Rigging) : Leg :=
  ⟨true, release, d.g, d.p.T ^ (0.0001:ℝ), d.p.V⟩

def earlyLeg (d : Rigging) : Leg :=
  ⟨false, d.g, d.b, d.p.E ^ 100, d.p.V⟩

def lateLeg (d : Rigging) : Leg :=
  ⟨false, d.b, d.f, d.p.tierBudget 177000, d.p.V⟩

def eulerLeg (d : Rigging) : Leg :=
  ⟨false, d.s, d.f, d.p.tierBudget 177000, d.p.Rs ^ 10⟩

def cooling (d : Rigging) : Leg :=
  { earlyLeg d with M := d.p.V ^ (1e-7:ℝ) }

def freezeLeg (d : Rigging) : Leg :=
  { lateLeg d with M := d.p.Rs ^ (1e-7:ℝ), b := d.s }

/-- Common setup for both solutions. -/
def compareLeg (d : Rigging) : Leg :=
  { lateLeg d with M := d.p.tierBudget 179500, a := d.s }

/-- Physical diffusive length. -/
abbrev depth (d : Rigging) (t : ℝ) := (d.p.V * d.R t ^ 2)⁻¹

/-- The length used for Euler comparison. -/
abbrev allowance (p : TierBudgets) := (p.Rs ^ 10)⁻¹

namespace Leg

variable (l : Leg) (d : Rigging) (j : Part)

/-- Graph frame in the physical tape. -/
def frame : Frame := d.frame (j.chart d) l.fast

/-- Graph frame for this estimate. -/
def effective : Frame := { l.frame d j with V := l.V }

/-- Vertical scale for spectrum estimate. -/
def vertical (vis : Bool) (t : ℝ) : ℝ :=
  if vis then (l.V * d.R t ^ 2)⁻¹ else l.V⁻¹

def setup (x : R3) (cap : ℝ) : Graph.Setup where
  toFrame := l.effective d j
  w := x
  B := j.width d
  t₀ := l.a
  t₁ := l.b
  G := d.p.tierBudget 113000
  M := l.M
  E := cap
  Z := d.p.tierBudget 152000
  ρ := nearScale d
  s := d.p.factor

/-- Sufficient budget on slower legs: the main gain is that
we may spend currency up to the order of a small power of the
minimum depth on the leg. -/
structure OK (vis : Bool) : Prop where
  time : l.a ≤ l.b
  start : release ≤ l.a
  last : l.b ≤ j.through d
  large : d.p.tierBudget 176500 ≤ l.M
  viscous : vis = true → l.V = d.p.V
  euler : vis = false → d.s ≤ l.a ∧ l.fast = false ∧
    l.V ∈ Icc (d.p.Rs ^ 10) d.p.V
  fast : l.fast = true → l = fastLeg d
  slow : l.fast = false →
    d.g ≤ l.a ∧ (j = .U → l.b ≤ d.b) ∧ ∀ t ∈ l.I, l.M ^ (1e5:ℝ) ≤ d.R t

end Leg

def capRange (p : TierBudgets) := Icc (p.tierBudget 146000) (p.tierBudget 149900)

namespace Leg.OK

variable {d : Rigging} {j : Part} {l : Leg} {vis : Bool}
    (hl : l.OK d j vis) (hd : d.OK)
include hl

lemma left : l.a ∈ l.I := left_mem_Icc.mpr hl.time

lemma right : l.b ∈ l.I := right_mem_Icc.mpr hl.time

lemma sub : l.I ⊆ Icc release (j.through d) := Icc_subset_Icc hl.start hl.last

include hd

lemma whole : l.I ⊆ Icc release d.f :=
  hl.sub.trans (Icc_subset_Icc le_rfl (j.last hd))

lemma slow_interval (hs : l.fast = false) : l.I ⊆ Icc d.g d.f :=
  Icc_subset_Icc (hl.slow hs).1 (hl.whole hd hl.right).2

lemma deep (he : vis = false) : l.I ⊆ d.plan.deep :=
  Icc_subset_Icc (hl.euler he).1 (hl.whole hd hl.right).2

omit hd in
lemma speed : d.p.Rs^10 ≤ l.V ∧ l.V ≤ d.p.V := by
  cases vis
  · exact (hl.euler rfl).2.2
  · rw [hl.viscous rfl]
    exact ⟨by payfund [], le_rfl⟩

/-- Estimates on slower legs. Conclusions written out as conjunctions
so readily consumable by `payfund`. -/
lemma pace (hs : l.fast = false) {t} (ht : t ∈ l.I) :
    d.p.Rf / d.p.geo ≤ d.R t ∧ d.R t ≤ l.V ^ (0.601:ℝ) ∧
      d.p.Rs^10 ≤ l.V ∧ l.V ≤ d.p.V ∧
      d.p.tierBudget 176500 ≤ l.M ∧ l.M ^ (1e5:ℝ) ≤ d.R t := by
  obtain ⟨lo, hi⟩ := hd.r_slow (hl.slow_interval hd hs ht)
  refine ⟨lo, ?_, hl.speed.1, hl.speed.2, hl.large, (hl.slow hs).2.2 _ ht⟩
  cases vis
  · payfund [hd.r_deep (hl.deep hd rfl ht), (hl.euler rfl).2.2.1]
  · payfund [hi, hl.viscous rfl, lo]

omit hl in
private lemma scales_fast {t} (ht : t ∈ Icc release d.g) :
    FrameScales (j.fast d) t (d.p.T ^ (0.0001:ℝ)) := by
  constructor
  · payfund []
  all_goals
    simp only [Frame.unit, Frame.m, Frame.k, Frame.c, Frame.b, Part.fast, Rigging.frame,
      Part.chart, Flat.chart, ite_true, Bool.true_eq_false, false_implies]
  all_goals payfund [hd.r_fast ht, hd.pitch, hd.q]

lemma scales {t} (ht : t ∈ l.I) : FrameScales (l.effective d j) t l.M := by
  cases hs : l.fast
  · constructor
    · payfund [hl.large]
    all_goals
      simp only [Frame.unit, Frame.m, Frame.k, Frame.c, Frame.b, effective, frame,
        Rigging.frame, Part.chart, Flat.chart, hs, Bool.false_eq_true, ↓reduceIte,
        true_implies]
      payfund [hl.pace hd hs ht]
  · obtain rfl := hl.fast hs
    exact scales_fast hd ht

lemma eulerScales {t} (ht : t ∈ l.I) :
    EulerScales (l.effective d j) vis t l.M := by
  intro he
  refine ⟨(hl.euler he).2.1, ?_⟩
  change l.M^100 * d.R t^3 ≤ l.V
  payfund [hd.r_deep (hl.deep hd he ht), (hl.euler he).2.2.1,
    hl.pace hd (hl.euler he).2.1 ht]

lemma depth_width {t} (ht : t ∈ l.I) :
    (d.R t ^ 3)⁻¹ ≤ j.width d := by
  cases hs : l.fast
  · cases j
    · have he := hd.r_early (show t ∈ Icc d.g d.b from
        ⟨(hl.slow_interval hd hs ht).1, ht.2.trans ((hl.slow hs).2.1 rfl)⟩)
      dsimp only [Part.width]; payfund [he]
    · dsimp only [Part.width]
      payfund [hl.pace hd hs ht]
  · obtain rfl := hl.fast hs
    payfund [hd.r_fast ht, j.width_bounds d]

/-- A coarse receipt for any time, for bookkeeping in leg estimates. -/
lemma receipt {t} (ht : t ∈ l.I) :
    d.p.tierBudget 176500 ≤ l.M ∧ 1 ≤ d.R t ∧ d.R t ≤ l.V ∧
      l.V ≤ d.p.V ∧ l.M ^ (1e5:ℝ) ≤ d.p.V ^ (0.601:ℝ) :=
  ⟨hl.large, (hl.scales hd ht).R_one, (hl.scales hd ht).R_le, hl.speed.2, by
    cases hs : l.fast
    · payfund [hl.pace hd hs ht]
    · obtain rfl := hl.fast hs
      dsimp [fastLeg]; payfund []⟩

lemma vertical_bounds {t} (ht : t ∈ l.I) :
    0 < l.vertical d vis t ∧ l.vertical d vis t ≤ j.width d := by
  refine ⟨(hl.scales hd ht).vert_pos _, le_trans ?_ (hl.depth_width hd ht)⟩
  cases vis
  · change l.V⁻¹ ≤ _
    payfund [hd.r_deep (hl.deep hd rfl ht), hl.speed]
  · change (l.V * d.R t ^ 2)⁻¹ ≤ _
    payfund [hl.receipt hd ht]

lemma winBounds (x : R3) (B : ℝ)
    (hB : ∀ t ∈ l.I, (d.R t^3)⁻¹ ≤ B) (sub : box x B 8 ⊆ (j.chart d).dom) :
    WinBounds ⟨l.effective d j, x, B⟩ l.I (d.p.tierBudget 113000) l.M where
  toChartBound :=
    let hc := (j.deck hd).chart.of_subset hl.sub
    ⟨hc.toIsChart, by payfund [], fun t ht y hy k =>
      ((hc.gev _ ht _ hy k).shrink (by payfund [])).weaken (by payfund [])⟩
  scales _ ht := hl.scales hd ht
  B_large := hB
  sub := sub
  ratio t ht s hs diff := by
    change d.R t ≤ d.p.tierBudget 113000 * d.R s
    refine (hd.clock.ratio (convex_Icc ..) (hl.whole hd ht) (hl.whole hd hs) ?_).trans ?_
    · payfund [diff]
    · payfund [hl.receipt hd hs]
  R_anti slow := hd.anti.mono (hl.slow_interval hd slow)
  gamma_nn slow _ ht :=
    div_nonneg (neg_nonneg.mpr (hd.nonpos (hl.slow_interval hd slow ht)))
      ((hl.scales hd ht).R_pos.le)
  R_deriv _ t ht := by
    change HasDerivWithinAt d.R (- (-(deriv d.R t) / d.R t) * d.R t) _ _
    rw [← neg_div, neg_neg, div_mul_cancel₀ _ (show d.R t ≠ 0 from (hl.scales hd ht).R_pos.ne')]
    exact (hd.clock.smooth.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
  duration _ ht _ hs := le_trans (sub_le_sub ((hl.whole hd ht).2.trans hd.needle.end_time)
    (hl.whole hd hs).1) ((show (0.30:ℝ)-release ≤ 1 by norm_num [release]).trans (by payfund []))

end Leg.OK

variable {d : Rigging} (hd : d.OK)
include hd

lemma fast_ok (j : Part) : (fastLeg d).OK d j true where
  time := hd.rg
  start := le_rfl
  last := hd.gs.trans (j.begin_last hd)
  large := by dsimp only [fastLeg]; payfund []
  viscous _ := rfl
  euler h := by cases h
  fast _ := rfl
  slow h := by cases h

lemma windows (j : Part) : FastWindows d (j.fast d) :=
  fun x B vb sub => (fast_ok hd j).winBounds hd x B
    (fun _ ht => by payfund [hd.r_fast ht, vb]) sub

private lemma early_m {M : ℝ} (lo : d.p.tierBudget 176500 ≤ M)
    (hi : M ≤ d.p.V ^ (1e-7:ℝ)) (j : Part) :
    Leg.OK ⟨false, d.g, d.b, M, d.p.V⟩ d j true where
  time := hd.gb
  start := hd.rg
  last := hd.b_s.trans (j.begin_last hd)
  large := lo
  viscous _ := rfl
  euler h := by cases h
  fast h := by cases h
  slow _ := ⟨le_rfl, fun _ => le_rfl,
    fun _ ht => by change M ^ (1e5:ℝ) ≤ _; payfund [lo, hi, hd.r_early ht]⟩

lemma early_ok (j : Part) : (earlyLeg d).OK d j true :=
  early_m hd (M := d.p.E ^ 100) (by payfund []) (by payfund []) j

lemma cooling_ok (j : Part) : (cooling d).OK d j true :=
  early_m hd (M := d.p.V ^ (1e-7:ℝ)) (by payfund []) le_rfl j

lemma late_ok : (lateLeg d).OK d .T true where
  time := hd.bf
  start := hd.rb
  last := le_rfl
  large := by dsimp only [lateLeg]; payfund []
  viscous _ := rfl
  euler h := by cases h
  fast h := by cases h
  slow _ := ⟨hd.gb, nofun, fun _ ht => by dsimp [lateLeg]; payfund [hd.r_late ht]⟩

lemma freeze_ok : (freezeLeg d).OK d .T true where
  time := hd.b_s
  start := hd.rb
  last := hd.sf
  large := by dsimp only [freezeLeg]; payfund []
  viscous _ := rfl
  euler h := by cases h
  fast h := by cases h
  slow _ := ⟨hd.gb, nofun, fun _ ht => by dsimp [freezeLeg]; payfund [hd.r_freeze ht]⟩

lemma euler_ok : (eulerLeg d).OK d .T false where
  time := hd.sf
  start := hd.rs
  last := le_rfl
  large := by dsimp only [eulerLeg]; payfund []
  viscous h := by cases h
  euler _ := ⟨le_rfl, rfl, le_rfl, by dsimp [eulerLeg]; payfund []⟩
  fast h := by cases h
  slow _ := ⟨hd.gs, nofun, fun _ ht => by dsimp [eulerLeg]; payfund [hd.r_deep ht]⟩

lemma compare_ok (vis : Bool) : (compareLeg d).OK d .T vis where
  time := hd.sf
  start := hd.rs
  last := le_rfl
  large := by dsimp only [compareLeg]; payfund []
  viscous _ := rfl
  euler _ := ⟨le_rfl, rfl, by dsimp [compareLeg, lateLeg]; payfund [], le_rfl⟩
  fast h := by cases h
  slow _ := ⟨hd.gs, nofun, fun _ ht => by dsimp [compareLeg]; payfund [hd.r_deep ht]⟩

omit hd

/-! ## Currency receipts

In addition to ordinary budget facts (`payfund`), we use:

* eventual adequate funding for large fixed powers;
* exponential precision between carrier resolution, comparison toggle,
  and the defect.

These also pay for the patch theorem setup.

-/

/-- A power can be treated by moving one step. -/
structure Stair (p : TierBudgets) (m : ℕ) : Prop where
  here : (m:ℝ) ≤ p.tierBudget 0
  pow (i : ℕ) : 0 ≤ p.tierBudget i ^ m ∧ p.tierBudget i ^ m ≤ p.tierBudget (i+1)

lemma stair (m : ℕ) : ∀ᶠ p in funded, Stair p m := by
  filter_upwards [steep m, pennies m] with p h penny
  refine ⟨penny, fun i => ⟨pow_nonneg (p.pos i).le _, ?_⟩⟩
  simpa only [Real.rpow_natCast] using h i (i+1) (by omega)

lemma Stair.hike {p : TierBudgets} {m} (s : Stair p m) (i : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hle : x ≤ p.tierBudget i) :
    0 ≤ x^m ∧ x^m ≤ p.tierBudget (i+1) :=
  ⟨pow_nonneg hx _, (pow_le_pow_left₀ hx hle m).trans (s.pow i).2⟩

lemma cap_lo {p : TierBudgets} {a : ℝ} (ha : a ∈ capRange p) :
    p.bond 146000 ≤ Real.exp a :=
  (p.bond_eq 146000).le.trans (Real.exp_le_exp.mpr ha.1)

lemma cap_hi {p : TierBudgets} {a : ℝ} (ha : a ∈ capRange p) :
    Real.exp a ≤ p.bond 149900 :=
  (Real.exp_le_exp.mpr ha.2).trans (p.bond_eq 149900).ge

lemma defect_cost (p : TierBudgets) :
    Real.exp (-(p.V ^ (0.001:ℝ))) ≤ (p.bond 249000)⁻¹ := by
  rw [p.bond_eq, ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (neg_le_neg (by payfund []))

lemma Leg.OK.setup_ok {C : ℕ} {d : Rigging} {j : Part} {l : Leg} {vis : Bool}
    (hl : l.OK d j vis) (hd : d.OK) (st : Stair d.p C)
    {x} (hx : x ∈ j.hearth d 0.15) {cap : ℝ} (hc : cap ∈ capRange d.p) :
    (l.setup d j x cap).OK C := by
  refine ⟨hl.winBounds hd _ _ (fun _ ht => hl.depth_width hd ht)
      ((j.shift hd hx (by norm_num)).trans (j.lit_chart hd)),
    hl.time, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [Leg.setup, Leg.effective, nearScale]
  · payfund [hc.1]
  · payfund []
  · payfund [hc.1, hc.2]
  · exact (log_tierBudget (p := d.p) (i := 0) (by payfund [hl.speed]) (by payfund [hl.speed])).trans
      (by payfund [hc.1])
  · payfund []
  · payfund [hc.2]
  · payfund []
  · payfund [st.here, hc.1]
  · payfund [hl.large, st.pow 152000]
  · rw [abs_of_pos (by payfund [])]
    payfund [cap_lo hc]

/-- Predicate eventually given any layout. -/
abbrev AllReady (P : Rigging → Prop) :=
  ∀ᶠ p in funded, ∀ d : Rigging, d.p = p → d.OK → P d

end Z
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
