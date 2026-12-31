module

public import OAI.MathematicalPhysics.NewtonianGravity.VolumeSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Target
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.Mass.NBody
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.MeasureTheory.Function.Jacobian
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

noncomputable section

open Cloud MeasureTheory Set Ul
open scoped Gauge Superscripts FastNormed FastBox FastVolume

namespace Trio

/-- Variables for sweep: seed, elapsed time (from launch), fee coordinate. -/
abbrev Sweep := Z₃ × ℝ × ℝ

variable [World] (T : Trio)

@[ultra] def elapsed (w : Ul Sweep) := w.snd.fst
@[ultra] def fee (w : Ul Sweep) := w.snd.snd
@[ultra] def observe (w : Ul Sweep) := T.path w.fst (elapsed w)

structure Seed (u v D ε : R) (z : Ul Z₃) : Prop where
  full : T.Full z
  launch : T.Launch z u v D
  pos : un (T.cm z.fst) ≤ ε
  vel : un (T.cm z.snd) ≤ ε

variable {G : Gauge R}

/-! ### Sweeping keeps volume -/

omit [World] in
lemma flow_vol (t : ℝ) (c : Set Z₃) (hc : IsCompact c)
    (h : c ⊆ (T.m.vf 2).source t) :
    let d := (T.m.vf 2).flow t '' c
    IsCompact d ∧ volR d = volR c := by
  refine ⟨hc.image_of_continuousOn (((T.m.vf 2).continuousOn_flow_const t).mono h), ?_⟩
  unfold volR
  rw [vol_eq, vol_eq, ← lintegral_abs_det_fderiv_eq_addHaar_image _ hc.measurableSet
    (fun x hx => ((T.m.vf 2).differentiableAt_flow_const (h hx)).hasFDerivAt.hasFDerivWithinAt)
    (((T.m.vf 2).bijOn_flow t).injOn.mono h),
    setLIntegral_congr_fun hc.measurableSet (g := fun _ => 1), setLIntegral_one]
  intro x hx
  dsimp only
  rw [T.pos.det_flow (h hx), abs_one, ENNReal.ofReal_one]

lemma flow_change (t : R) : Change G {z | T.Full z} (fun z => T.path z t) where
  borel := by
    transfer
    exact ⟨trivial, mapB_iff.mpr ((T.m.vf 2).measurable_flow_const _)⟩
  inj x hx y hy := by
    transfer [hx t, hy t]
    exact fun hx hy => ((T.m.vf 2).bijOn_flow _).injOn hx hy
  push C inc := by
    have time : ∀ x ∈ C.box, t ∈ T.m.utimes x := fun _ hx => inc hx t
    obtain ⟨d, cd, m, sub⟩ : ∃ d, std IsCompact d ∧ std volR d = C.mass ∧
        ∀ y ∈ d, ∃ x ∈ C.box, T.path x t = y := by
      transfer [C.compact, time]
      intro hc h
      obtain ⟨cd, m⟩ := T.flow_vol _ _ hc (fun _ => h _)
      exact ⟨_, cd, m, fun _ hy => hy⟩
    exact ⟨⟨d, cd, m.symm ▸ C.pos⟩, fun _ => sub _, show C.mass ≼⟦G⟧ std volR d by rw [m]⟩

lemma observe_borel : Borel T.observe := by
  transfer
  exact ⟨trivial, mapB_iff.mpr ((T.m.vf 2).measurable_flow.comp
    (measurable_snd.fst.prodMk measurable_fst))⟩

lemma observe_change {s : Set (Ul Sweep)} (hs : ∀ w ∈ s, T.Full w.fst) :
    Change G s (fun w => pair (T.observe w) w.snd) := by
  refine Change.triangular_left (k := fun z a => T.path z a.fst) T.observe_borel
    (fun a _ => (T.flow_change _).subset ?_)
  intro z hz
  simpa only [fst_pair, mem_ofPred_eq] using hs (pair z a) hz

variable (i : Chart)

/-! ### Observation coordinates -/

/-- Coordinates for pricing the sweep, taken in this order:

* locations x and q (Jacobi coordinates at observation)
* fee
* velocities y and p
* elapsed time, center velocity, center position. -/
abbrev Coords := (V₂ × V₂) × ℝ × (V₂ × V₂) × ℝ × V₂ × V₂

def readMap : Sweep →ₗ[ℝ] Coords where
  toFun w :=
    ((T.bigMap i w.1.1, smallMap i w.1.1), w.2.2,
     (T.bigMap i w.1.2, smallMap i w.1.2), w.2.1,
     T.m.cm w.1.2, T.m.cm w.1.1)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; rfl
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul]; rfl

omit [World] in
lemma inj : Function.Injective (T.readMap i) := by
  intro a b h
  change ((_, _), _, (_, _), _, _, _) = ((_, _), _, (_, _), _, _, _) at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨x, q⟩, f, ⟨y, p⟩, t, v, r⟩ := h
  exact Prod.ext (Prod.ext (T.inject i _ _ q x r) (T.inject i _ _ p y v)) (Prod.ext t f)

omit [World] in
lemma dim : Module.finrank ℝ Sweep = Module.finrank ℝ Coords := by
  simp [Sweep, Z₃, Phase, Config, I₃, Coords, V₂, V, Module.finrank_pi_fintype]

def obs (w : Ul Sweep) := T.chart i (T.observe w)
@[ultra] def loc (w : Ul Sweep) := pair (T.obs i w).x (T.obs i w).q
@[ultra] def vel (w : Ul Sweep) := pair (T.obs i w).y (T.obs i w).p
@[ultra] def center (w : Ul Sweep) :=
  pair (elapsed w) (pair (T.cm (T.observe w).snd) (T.cm (T.observe w).fst))

@[ultra] def rest (w : Ul Sweep) := pair (fee w) (pair (T.vel i w) (T.center w))

lemma change {s : Set (Ul Sweep)} (hs : ∀ w ∈ s, T.Full w.fst) :
    Change G s (fun w => pair (T.loc i w) (T.rest i w)) := by
  refine ((T.observe_change hs).trans (Change.linearMap dim (T.readMap i) (T.inj i))).congr ?_
  intro w
  transfer
  rfl

/-! ### Constraints -/

variable {u v D ε L : R}

section
variable {M : Three} {z z' : Modes M}

lemma outer_size (bp : 0 < z.b) (n : z.Nearest) : un z.x ≍₀ z.ρ := by
  have add : M.α + M.β = 1 := by
    transfer
    rw [← add_div, div_self (add_pos M.ha M.hb).ne']
  have b : 0 ≤ M.β := by trop
  have h : M.α * un z.x₁ ≤ un z.x := by
    rw [eq_sub_of_add_eq add, sub_mul, one_mul, sub_le_iff_le_add]
    refine (un_sub_le ..).trans (add_le_add le_rfl ?_)
    rw [un_smul, abs_of_nonneg b]
    exact mul_le_mul_of_nonneg_left n.1 b
  have f := n.far bp
  trop [h, f.x, f.fst]

lemma pair_spin (e : Low z u) (n : z.Nearest) : un (uwedge z.q z.p) ≼₀ 1 / u := by
  have g := e.canonical (n.far e.bp)
  trop [g.p, g.b, e.pos]

lemma spin_bound (e : Low z u) (f : Fast z z.ρ v) (uv : u ≼⟦G⟧ v)
    (h : z.ρ ≼⟦G⟧ 1 / v²) : un z.J ≼⟦G⟧ 1 / u := by
  have n : z.Nearest := by unfold Modes.Nearest; trop [f.tiny e, f.fst, f.snd]
  unfold Modes.J
  trop [pair_spin e n, f.x, f.y, e.pos, uv, h]

lemma shell (e : Low z u) (e' : Low z' u)
    (x : z.x = z'.x) (q : z.q = z'.q) (y : z.y = z'.y) :
    (un z.p)² - (un z'.p)² ≼₀ u² := by
  have h : z.H - z'.H = M.μ * ((un z.p)² - (un z'.p)²) / 2 := by
    unfold Modes.H Modes.x₁ Modes.x₂ Modes.e Modes.b
    rw [x, q, y]
    transfer
    vector
  trop [e.size, e'.size, h]

lemma chord {x y z : E} {t r : R}
    (hy : (un y)² - (un x)² ≼⟦G⟧ r) (hz : (un z)² - (un x)² ≼⟦G⟧ r)
    (b : t ∈ Icc 0 1) (h : y - x = t • (z - x)) :
    t * (1 - t) * (un (z - x))² ≼⟦G⟧ r := by
  have id : t * (1 - t) * (un (z - x))² =
      t * ((un z)² - (un x)²) - ((un y)² - (un x)²) := by
    rw [sub_eq_iff_eq_add.mp h]
    transfer
    simp only [← real_inner_self_eq_norm_sq]
    vector
  rw [id]
  trop [hy, hz, b.1, b.2]

end

@[ultra] def Zone (u D : R) (w : Ul Sweep) : Prop :=
  (T.obs i w).Active u D (fee w)

/-- Diameter layer parameter. -/
@[ultra] def breadth (u : R) (w : Ul Sweep) := sqrt (1 + (T.obs i w).ρ * u²)

lemma one_breadth (w : Ul Sweep) : 1 ≤ T.breadth i u w := by
  transfer
  apply Real.one_le_sqrt.mpr
  exact le_add_of_nonneg_right (mul_nonneg ((norm_nonneg _).trans (le_max_left ..))
    (sq_nonneg _))

/-- Sweep data on a given diameter layer. -/
structure Layer (G : Gauge R) (u v D ε L : R) (w : Ul Sweep) : Prop where
  seed : T.Seed u v D ε w.fst
  zone : T.Zone i u D w
  uv : u ≼⟦G⟧ v
  slack : D ≼⟦G⟧ 1
  layer : T.breadth i u w ≍₀ L

variable {T i}

namespace Layer
variable {w : Ul Sweep} (g : T.Layer i G u v D ε L w)
include g

lemma low : Low (T.obs i w) u :=
  g.seed.launch.low_path i g.seed.full _

lemma near : (T.obs i w).Nearest := g.zone.1

lemma outer : un (T.obs i w).x ≍₀ (T.obs i w).ρ := outer_size g.low.bp g.near

lemma far : Far (T.obs i w) (T.obs i w).ρ := g.near.far g.low.bp

lemma x : un (T.obs i w).x ≼⟦G⟧ L² / u² := by
  utrop <breadth> [g.outer, g.layer, g.low.pos]

lemma x_pos : 0 < un (T.obs i w).x := by trop [g.outer, g.far.pos]

lemma q : un (T.obs i w).q ≼⟦G⟧ un (T.obs i w).x / L² := by
  utrop <breadth> [g.outer, g.far.binary, (g.low.canonical g.far).b, g.layer, g.low.pos]

/-- Key velocity gain (activity needed at large diameter). -/
lemma y : un (T.obs i w).y ≼⟦G⟧ 1 / (sqrt (un (T.obs i w).q) * L) := by
  utrop <breadth> [(g.low.canonical g.far).b, g.layer, g.zone.2.1, g.slack, g.low.pos, g.low.bp]

/-- Spin bounded at launch, then for the exterior mode at observation. -/
lemma spin : un (uwedge (T.obs i w).x (T.obs i w).y) ≼⟦G⟧ 1 / u := by
  have f := g.seed.launch
  have j : un (T.obs i w).J ≼⟦G⟧ 1 / u := by
    rw [obs, observe, T.spin_path i g.seed.full]
    exact spin_bound f.low f.fast g.uv (by trop [g.slack, f.width])
  unfold Modes.J at j
  trop [j, pair_spin g.low g.near]

lemma pay : fee w ≼⟦G⟧ 1 / (sqrt (un (T.obs i w).q) * un (T.obs i w).x) := by
  trop [g.outer, (g.low.canonical g.far).b, g.zone.2.2.1, g.zone.2.2.2, g.low.bp]

end Layer

/-! ### Pricing a layer -/

section

variable {s : Set (Ul Sweep)} (good : ∀ w ∈ s, T.Layer i G u v D ε L w)
include good

/-- Two radial rates: x in radius L²/u², then q in radius |x|/L².
The L factors cancel. -/
lemma loc_code :
    Code G s (T.loc i) (fun w => (un (T.obs i w).x)² * un (T.obs i w).q / u²) := by
  refine (Code.vradial (by decide) (fun w hw => (good w hw).x)).peel ?_
  intro w hw _
  refine (Code.vradial (r := un (T.obs i w).x / L²) (by decide) ?_).mono ?_
  · rintro a ⟨ha, e⟩
    rw [← e]
    exact (good a ha).q
  · rintro a ⟨ha, e⟩
    rw [← e, show 2 - 1 = 1 by rfl]
    trop [(good a ha).low.pos]

/-- Fixing both Jacobi modes at observation, price time then center velocity and position. -/
lemma center_code (fix : ∀ a ∈ s, ∀ b ∈ s, T.obs i a = T.obs i b) :
    Code G s T.center (fun _ => (1 / v³) * (ε² * ε²)) := by
  refine (Code.real_diam ?_).prod ?_
  · intro a ha b hb
    have f := (good a ha).seed
    have g := (good b hb).seed
    trop [occupancy i f.launch g.launch f.full g.full (fix a ha b hb), (good a ha).slack]
  intro w _
  refine (Code.vnorm ?_).prod ?_
  · rintro a ⟨ha, _⟩
    have f := (good a ha).seed
    rw [observe, (T.drift f.full _).1]
    trop [f.vel]
  refine fun _ _ => Code.vdiam ?_
  rintro a ⟨⟨ha, ea⟩, va⟩ b ⟨⟨hb, eb⟩, vb⟩
  have f := (good a ha).seed
  have g := (good b hb).seed
  have e := va.trans vb.symm
  rw [observe, observe, (T.drift f.full _).1, (T.drift g.full _).1] at e
  rw [observe, observe, (T.drift f.full _).2, (T.drift g.full _).2, ea, eb, e,
    add_sub_add_right_eq_sub]
  trop [f.pos, g.pos]

section
variable {x q : E} (hx : 0 < un x) (fx : ∀ a ∈ s, (T.obs i a).x = x)
  (fq : ∀ a ∈ s, (T.obs i a).q = q)
include hx fx fq

/-- For y we have a speed and spin bound; for p just use the area of an energy shell. -/
lemma vel_code :
    Code G s (T.vel i)
      (fun _ => (1 / (sqrt (un q) * L) * ((1 / u) / un x) ^ 1) * u²) := by
  refine (axial_code hx ?_).prod ?_
  · intro a ha
    rw [← fx a ha, ← fq a ha]
    exact ⟨(good a ha).y, (good a ha).spin⟩
  intro a _
  have h : ∀ b ∈ s, ∀ c ∈ s, (T.obs i b).y = (T.obs i c).y →
      (un (T.obs i b).p)² - (un (T.obs i c).p)² ≼₀ u² :=
    fun b hb c hc => shell (good b hb).low (good c hc).low
      ((fx b hb).trans (fx c hc).symm) ((fq b hb).trans (fq c hc).symm)
  apply Code.chord rfl
  rintro b ⟨hb, eb⟩ c ⟨hc, ec⟩ d ⟨hd, ed⟩ t ht he
  trop [chord (h c hc b hb (ec.trans eb.symm)) (h d hd b hb (ed.trans eb.symm)) ht he]

lemma rest_code :
    Code G s (T.rest i) (fun w =>
      (ε⁴ / (L * u * v³)) / ((un (T.obs i w).x)² * un (T.obs i w).q / u²)) := by
  have cost : Code G s fee (fun _ => 1 / (sqrt (un q) * un x)) := by
    refine Code.real (fun a ha => ?_)
    rw [← fq a ha, ← fx a ha]
    exact (good a ha).pay
  refine (cost.prod_of ((vel_code good hx fx fq).prod (σ := fun _ => (1 / v³) * (ε² * ε²))
    (fun _ _ => center_code (fun a ha => good a ha.1) ?_))).mono ?_
  · rintro a ⟨ha, ea⟩ b ⟨hb, eb⟩
    obtain ⟨ey, ep⟩ := pair_inj.mp (ea.trans eb.symm)
    exact (Modes.mk.injEq ..).mpr ⟨(fq a ha).trans (fq b hb).symm, ep,
      (fx a ha).trans (fx b hb).symm, ey⟩
  · intro a ha
    rw [fx a ha, fq a ha]
    trop

end

/-- The poles in |x| and |q| have all canceled and the 1/L gain survives. -/
lemma layer_cost : Cost G s (ε⁴ / (L * u * v³)) := by
  apply Code.cost_id
  refine Code.change (T.change i ?_) <| (loc_code good).peel (fun w hw _ => ?_)
  · rintro _ ⟨a, ha, rfl⟩
    exact (good a ha).seed.full
  exact rest_code (fun a ha => good a ha.1) (good w hw).x_pos
    (fun _ ha => (pair_inj.mp ha.2).1) (fun _ ha => (pair_inj.mp ha.2).2)

end

/-! ### Internal partition -/

variable (T i)

lemma chart_borel :
    Borel (fun z => (T.chart i z).b) ∧
    Borel (fun z => un (T.chart i z).x₁) ∧
    Borel (fun z => un (T.chart i z).x₂) ∧
    Borel (fun z => un (T.chart i z).y) := by
  simp only [← T.edge₁, ← T.edge₂]
  transfer
  simp only [mapB_iff, true_and]
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- Measurability for two splittings, by chart (zone) and by breadth. -/
lemma borel_data (u D : R) :
    Borel (fun w => 1 / T.breadth i u w) ∧
    ∃ p, std SetB p ∧ ∀ w, w ∈ p ↔ T.Zone i u D w := by
  obtain ⟨b, r, s, y⟩ := T.chart_borel i
  have e := T.observe_borel
  have f : Borel fee := Borel.snd.comp Borel.snd
  transfer [(b.comp e).2, (r.comp e).2, (s.comp e).2, (y.comp e).2, f.2]
  simp only [mapB_iff, setB_iff]
  intro b' r' s' y' f'
  have ρ := b'.max (r'.max s')
  refine ⟨⟨trivial,
    measurable_const.div (measurable_const.add (ρ.mul measurable_const)).sqrt⟩,
    _, ?_, fun _ => Iff.rfl⟩
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (measurableSet_le b' r').inter (measurableSet_le b' s')
  · exact (measurableSet_le (ρ.mul measurable_const) measurable_const).union
      (measurableSet_le ((y'.pow_const 2).mul ρ) measurable_const)
  · exact (measurableSet_le measurable_const f').inter (measurableSet_le f'
      (((measurable_const.add (measurable_const.div ρ.sqrt)).add y').div ρ))

/-- Cash the diameter gain (summability over layers). -/
lemma zone_cost (uv : u ≼⟦G⟧ v) (slack : D ≼⟦G⟧ 1)
    (C : Cloud Sweep) (h : ∀ w ∈ C.set, T.Seed u v D ε w.fst)
    (hz : ∀ w ∈ C.set, T.Zone i u D w) :
    C.mass ≼⟦G⟧ ε⁴ / (u * v³) := by
  obtain ⟨B, sub, comparable, r, _, loss, m⟩ :=
    C.geometric (R := 1) (T.borel_data i u D).1 fun w _ => by
      have p := T.one_breadth (u := u) i w
      have h := zero_le_one.trans p
      rwa [abs_of_nonneg (one_div_nonneg.mpr h), div_le_one (by trop [p])]
  obtain ⟨a, ha⟩ := B.nonempty
  have layer : ∀ w ∈ B.set, T.Layer i G u v D ε (T.breadth i u a) w := fun w hw =>
    ⟨h w (sub hw), hz w (sub hw), uv, slack,
      by trop [comparable a ha w hw, comparable w hw a ha]⟩
  have paid := layer_cost layer B subset_rfl
  trop [m, paid, loss a ha, T.one_breadth (u := u) i a]

/-- Sweep over a set of good seeds. Return an internally Borel set containing
all the bills we'll need, with a cost bound. -/
lemma sweep (uv : u ≼⟦G⟧ v) (slack : D ≼⟦G⟧ 1) (k : Ul (Set Z₃))
    (hk : std Cloud.SetB k) (good : ∀ z ∈ k, T.Seed u v D ε z) :
    ∃ s : Ul (Set Sweep), std Cloud.SetB s ∧
      Cost G {w | w ∈ s} (ε⁴ / (u * v³)) ∧
      (∀ z ∈ k, ∀ w : Ul (ℝ × ℝ), T.Active (T.path z w.fst) u D w.snd → pair z w ∈ s) := by
  choose p bp ep using fun i => (T.borel_data i u D).2
  obtain ⟨s, bs, es⟩ : ∃ s, std SetB s ∧ ∀ w, w ∈ s ↔ w.fst ∈ k ∧ ∃ i, w ∈ p i := by
    transfer [hk, bp]
    simp only [setB_iff]
    intro h b
    exact ⟨_, ((h.preimage measurable_fst).inter (MeasurableSet.iUnion b)),
      fun w => and_congr Iff.rfl mem_iUnion⟩
  refine ⟨s, bs, ?_, ?_⟩
  · intro C inc
    obtain ⟨i, B, sub, hi, m⟩ := C.finite_split bp (fun w hw => ((es w).mp (inc hw)).2)
    exact (show C.mass ≼⟦G⟧ B.mass by trop [m]).trans <|
      T.zone_cost i uv slack B (fun w hw => good _ ((es w).mp (inc (sub hw))).1)
        (fun w hw => (ep i w).mp (hi w hw))
  · rintro z hz w ⟨i, hi⟩
    rw [es, fst_pair]
    refine ⟨hz, i, (ep _ _).mpr ?_⟩
    simpa only [Zone, obs, observe, elapsed, fee, fst_pair, snd_pair]

end Trio

/-!
## Counting the launch target

Paper I X. Using observations in the sweep of isolated triples to pay
for the logarithmic range of radii.

For clarity we keep two sets: the rich target in original phase
(including dummy), encoded by a triple seed, outer position,
outer velocity and dummy; and the sweep over seeds, including time and
fee. See `Guest.pay` (uses past witness) and `Guest.aim`
(uses future witness). Neither witnesses nor regularized times
are used as measurable data.
-/

variable [World] {G : Gauge R} {D P v u : R}

namespace Fold

/-- Outer coordinates: position, velocity, dummy. -/
abbrev Outer := V₂ × V₂ × ℝ

/-! ### Making all seeds complete -/

omit [World] in
lemma ae_full (ends : EndsVolume) (T : Trio) :
    ∀ᵐ x : Z₃ × Outer ∂Measure.addHaar, ∀ t, t ∈ (T.m.vf 2).times x.1 := by
  have n :=
    (ends (l := (Level.lab : Level 2)) (by decide) (Or.inl rfl)
      T.pos trivial).ae_normal (by decide)
  rw [T.m.vol_lab (by decide), Measure.ae_ennreal_smul_measure_eq (T.pos.scaling_pos 2).ne'] at n
  apply (Measure.absolutelyContinuous_isAddHaarMeasure _ (volume.prod volume)).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae n] with x h
  intro t
  rcases le_total 0 t with ht | ht
  · exact (T.m.vf 2).life_top_iff.mp (h .future).2.1 _ ht
  · simpa only [Side.time, neg_neg] using
      (T.m.vf 2).life_top_iff.mp (h .past).2.1 _ (neg_nonneg.mpr ht)

lemma trim (ends : EndsVolume) (T : Trio) (C : Cloud (Z₃ × Outer)) :
    ∃ B : Cloud (Z₃ × Outer), B.set ⊆ C.set ∧
      (∀ x ∈ B.set, T.Full x.fst) ∧ C.mass ≼₀ B.mass := by
  obtain ⟨s, hs, bs, ns⟩ := exists_measurable_superset_of_null (ae_full ends T)
  obtain ⟨B, sub, mass, alt⟩ := C.split_set (s := std s) (by
    transfer; exact setB_iff.mpr bs)
  rcases alt with inS | out
  · exfalso
    transfer [B.pos, inS]
    intro pos inc
    rw [volR_eq, measureReal_def, measure_mono_null (fun _ => inc _) ns] at pos
    exact pos.ne' ENNReal.toReal_zero
  · refine ⟨B, sub, fun x hx => ?_, mass⟩
    transfer [out x hx]
    exact fun h => by_contra fun e => h (hs e)

/-! ### Encoding the rich cloud -/

variable {m : Mass (Fin 4)} (f : Fold m)

def map : Space 2 →ₗ[ℝ] Z₃ × Outer where
  toFun a :=
    ((f.copy a.1.1, f.copy (-a.1.2)), f.outer a.1.1, f.outer a.1.2, a.2)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, neg_add, map_add]
    rfl
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, ← smul_neg, map_smul]
    rfl

omit [World] in
lemma injective : Function.Injective f.map := by
  intro a b h
  change ((_, _), _, _, _) = ((_, _), _, _, _) at h
  simp only [map_neg, Prod.mk.injEq, neg_inj] at h
  obtain ⟨⟨q, v⟩, x, w, d⟩ := h
  exact Prod.ext (Prod.ext (f.inject q x) (f.inject v w)) d

omit [World] in
lemma dim : Module.finrank ℝ (Space 2) = Module.finrank ℝ (Z₃ × Outer) := by
  simp [Space, Z₃, I₃, Phase, Config, Outer, V₂, V, Module.finrank_pi_fintype]

def encode (x : Ul (Space 2)) : Ul (Z₃ × Outer) :=
  pair (f.seed x.fst) (pair (f.X x.fst.fst) (pair (f.X x.fst.snd) x.snd))

lemma change : Change G univ f.encode :=
  (Change.linearMap dim f.map f.injective).congr (fun x => by unfold encode; transfer; rfl)

/-! ### Single radius shell over a seed -/

/-- Parameters common to all shells and seeds. -/
structure Parameters (f : Fold m) where
  g : Gauge R
  D : R
  P : R
  v : R
  u : R
  size : Scale g D P v u
  e : R
  j : Ul (Biv 2)
  ε : R
  pos : 0 < ε

variable {f}

/-- Properties of a point in the cloud after trimming.
The four-body state z is represented by seed Z and outer variables a
(which include the extra dummy). -/
structure Point (A : Parameters f) (Z : Ul Z₃) (a : Ul Outer) (z : Ul Z₄) : Prop where
  guest : f.Guest A.g A.D A.P A.v A.u z
  seed : f.seed z = Z
  x : f.X z.fst = a.fst
  w : f.X z.snd = a.snd.fst
  dummy : a.snd.snd ≼₀ A.v³
  slab : Slab m A.e A.j A.ε z
  full : f.trio.Full Z

variable {A : Parameters f} {Z : Ul Z₃} {a b : Ul Outer} {z z' : Ul Z₄}

namespace Point
variable (p : Point A Z a z)
include p

lemma start : f.trio.Seed A.u A.v A.D A.ε Z := by
  refine ⟨p.full, p.seed ▸ p.guest.rev_launch, ?_, ?_⟩
  · rw [← p.seed, Fold.seed, (f.cm_cast _).1, urev_fst]
    exact p.slab.2.1
  · rw [← p.seed, Fold.seed, (f.cm_cast _).2, urev_snd, m.uc_neg, un_neg]
    exact p.slab.2.2.1

lemma rad : f.radius z = un a.fst := by rw [radius, p.x]

lemma large : A.D * A.P < un a.fst := by rw [← p.rad]; exact p.guest.gate.1

lemma pos : 0 < un a.fst := p.rad ▸ p.guest.wide.pos

/-- Comparing two points with the same launch position X and seed.
In decomposing energy or angular momentum, only the outer velocity's
contribution can vary. -/
lemma diff (q : Point A Z b z') (sx : a.fst = b.fst) :
    (un a.snd.fst)² - (un b.snd.fst)² ≼₀ A.ε ∧
    un (uwedge a.fst (a.snd.fst - b.snd.fst)) ≼₀ A.ε := by
  have seed := p.seed.trans q.seed.symm
  have cast := same_cast seed
  have eq := f.fst_inject cast (p.x.trans (sx.trans q.x.symm))
  have mode := same_mode seed
  unfold Fold.mode at mode
  have cm : m.uc Finset.univ z.snd = m.uc Finset.univ z'.snd := by
    rw [← (f.cm_cast z).2, ← (f.cm_cast z').2, cast]
  have h : m.uH z - m.uH z' ≼₀ A.ε := by
    rw [← sub_sub_sub_cancel_right _ _ A.e]
    trop [p.slab.2.2.2.1, q.slab.2.2.2.1]
  have j : un (m.uJ z - m.uJ z') ≼₀ A.ε := by
    rw [← sub_sub_sub_cancel_right _ _ A.j]
    trop [p.slab.2.2.2.2, q.slab.2.2.2.2]
  rw [f.energy 1, f.energy 1, mode, cm, eq, sub_sub_sub_cancel_right,
      add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
      ← sub_div, ← mul_sub, p.w, q.w] at h
  rw [f.spin 1, f.spin 1, mode, cm, ← eq,
      add_sub_add_right_eq_sub, add_sub_add_left_eq_sub,
      ← smul_sub, ← wedge_sub, p.w, q.w, p.x] at j
  have c : 0 < std f.μ := by transfer; exact f.μ_pos
  exact ⟨by trop [h, c], by trop [j, c]⟩

variable {axis : Axis 2}

lemma long (dir : axis.Along a.fst) :
    0 < axis.long a.snd.fst ∧ axis.long a.snd.fst ≍₀ A.u := by
  obtain ⟨_, s, h, _⟩ := p.guest.gate
  rw [p.x, p.w, dir.inn_eq] at s
  rw [p.x, p.w, dir.norm_wedge] at h
  have size := p.guest.wide.outer
  rw [p.w] at size
  utrop [s, h, size, p.large, A.size, axis.norm_sq a.snd.fst]

lemma long_diff (q : Point A Z b z') (sx : a.fst = b.fst) (dir : axis.Along a.fst)
    (same : axis.tang a.snd.fst = axis.tang b.snd.fst) :
    axis.long a.snd.fst - axis.long b.snd.fst ≼₀ A.ε / A.u := by
  have h := (p.diff q sx).1
  rw [axis.norm_sq, axis.norm_sq, same, add_sub_add_right_eq_sub, sq_sub_sq] at h
  trop [p.long dir, q.long (sx ▸ dir), h]

end Point

def Good (A : Parameters f) (Z : Ul Z₃) (a : Ul Outer) : Prop :=
  ∃ z, Point A Z a z

section Shell

variable {s : Set (Ul Outer)} (good : ∀ a ∈ s, Good A Z a)
include good

/-- Velocity area: angular momentum cuts down transverse width, then
energy cuts longitudinal width. -/
lemma velocity_code {x : E} (xp : 0 < un x) (same : ∀ a ∈ s, a.fst = x) :
    Code A.g s (fun a => a.snd.fst)
      (fun _ => (A.ε / un x) ^ 1 * (A.ε / A.u)) := by
  obtain ⟨axis, dir⟩ := Axis.exists_along (by decide) x
  refine Code.axis axis (Code.swap ((Code.vdiam ?_).prod fun _ _ => Code.real_diam ?_))
  · intro a ha b hb
    obtain ⟨_, p⟩ := good a ha
    obtain ⟨_, q⟩ := good b hb
    have h := (p.diff q ((same a ha).trans (same b hb).symm)).2
    rw [same a ha, dir.norm_wedge, axis.tang_sub] at h
    trop [h, xp]
  · rintro a ⟨ha, ta⟩ b ⟨hb, tb⟩
    obtain ⟨_, p⟩ := good a ha
    obtain ⟨_, q⟩ := good b hb
    trop [p.long_diff q ((same a ha).trans (same b hb).symm)
      ((same a ha).symm ▸ dir) (ta.trans tb.symm)]

variable {r : R} (rad : ∀ a ∈ s, un a.fst ≍₀ r)
include rad

/-- Aiming axis dictated by seed (on one radius shell), so almost only radial freedom. -/
lemma pos_code : Code A.g s (fun a => a.fst) (fun _ => r / A.v) := by
  refine Code.of_nonempty ?_
  rintro ⟨a, ha⟩
  obtain ⟨_, p⟩ := good a ha
  obtain ⟨y, speed, aim⟩ := p.guest.aim
  have yp : 0 < un y := by utrop [A.size, speed]
  refine (axial_code (r := r) (w := A.D) yp ?_).mono ?_
  · intro b hb
    obtain ⟨_, q⟩ := good b hb
    have cost := aim q.guest (q.seed.trans p.seed.symm)
      (by rw [q.rad, p.rad]; exact (rad b hb).trans (rad a ha).symm)
    rw [q.x, wedge_sym] at cost
    trop [rad b hb, cost]
  · intro _ _
    rw [show 2 - 1 = 1 by rfl]
    utrop [speed, A.size]

/-- At a fixed seed, pricing one radius shell. The radius from
position area (one-dimensional thanks to aim) cancels against
the transverse velocity width. -/
lemma shell_cost : Cost A.g s (A.ε² * A.v² / A.u) := by
  refine Code.cost_id (Code.congr
    (f := fun a => pair a.fst (pair a.snd.fst a.snd.snd)) ?_
    (fun _ _ => by rw [pair_fst_snd, pair_fst_snd]; rfl))
  refine (pos_code good rad).peel ?_
  intro a ha _
  have xp := (good a ha).choose_spec.pos
  refine ((velocity_code (fun b hb => good b hb.1) xp (fun _ hb => hb.2)).prod_of
    (Code.real (r := A.v³) (fun b hb => by trop [(good b hb.1).choose_spec.dummy]))).mono ?_
  intro _ _
  utrop [A.size, xp, rad a ha]

end Shell

/-! ### Combining -/

/-- Summing shells up to the largest radius with logarithmic loss,
then paying this loss with area attached only to the seed. -/
lemma fiber (C : Cloud Outer) (good : ∀ a ∈ C.set, Good A Z a) :
    ∃ W : Cloud (ℝ × ℝ),
      (∀ w ∈ W.set, f.trio.Active (f.trio.path Z w.fst) A.u A.D w.snd) ∧
      C.mass ≼⟦A.g⟧ (A.ε² * A.v² / A.u) * W.mass := by
  obtain ⟨a, ha, mx⟩ : ∃ a ∈ C.box, ∀ b ∈ C.box, un b.fst ≤ un a.fst := by
    have h : ∃ b, b ∈ C.box := C.nonempty
    transfer [C.compact, h]
    intro k p
    obtain ⟨a, ha, h⟩ := k.exists_isMaxOn p continuous_fst.norm.continuousOn
    exact ⟨a, ha, fun _ hx => h hx⟩
  obtain ⟨z, p⟩ := good a ha
  obtain ⟨W, bill, loss⟩ := p.guest.pay (p.seed.symm ▸ p.full)
  rw [p.seed] at bill
  rw [p.rad] at loss
  have big : 1 ≺₀ un a.fst / A.P := by utrop [A.size, p.large]
  have hb : Borel (fun a : Ul Outer => un a.fst) := by
    transfer
    exact ⟨trivial, mapB_iff.mpr measurable_fst.norm⟩
  obtain ⟨B, sub, shell, m⟩ := C.dyadic hb big 1
    (fun b gb c gc => by utrop [A.size, (good c gc).choose_spec.large, mx b gb])
  obtain ⟨x, hx⟩ := B.nonempty
  have paid := shell_cost (s := B.set) (fun b h => good b (sub h))
    (fun b h => ⟨shell b h x hx, shell x hx b h⟩) B subset_rfl
  exact ⟨W, fun w hw => (bill w hw).2, by utrop [A.size, loss, m, paid]⟩

/-- Bound on the whole cloud: set up a sweep over all its seeds, then
compare the two costs via Fubini (`Cloud.charge`). On the selected fiber,
`fiber` pays for the log loss with swept time-fee area. -/
lemma charge (B : Cloud (Z₃ × Outer)) (good : ∀ x ∈ B.set, Good A x.fst x.snd) :
    B.mass ≼⟦A.g⟧ A.ε ^ (6 : ℕ) / (A.u² * A.v) := by
  obtain ⟨k, bk, mk⟩ : ∃ k, std SetB k ∧ ∀ z, z ∈ k ↔ ∃ x ∈ B.box, x.fst = z := by
    transfer [B.compact]
    exact fun h => ⟨_, setB_iff.mpr (h.image continuous_fst).measurableSet, fun _ => Iff.rfl⟩
  have seeds : ∀ z ∈ k, f.trio.Seed A.u A.v A.D A.ε z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mk z).mp hz
    exact (good x hx).choose_spec.start
  obtain ⟨S, bs, upper, act⟩ := f.trio.sweep (G := A.g)
    (by utrop [A.size]) (by utrop [A.size]) k bk seeds
  obtain ⟨Z, C, inc, cost⟩ := B.charge bs upper
  have g : ∀ a ∈ C.set, Good A Z a :=
    fun a ha => by simpa only [fst_pair, snd_pair] using good _ (inc a ha)
  obtain ⟨a, ha⟩ := C.nonempty
  have hz := (mk Z).mpr ⟨_, inc a ha, fst_pair ..⟩
  obtain ⟨W, bill, c⟩ := fiber C g
  trop [cost W (fun w hw => act Z hz w (bill w hw)), c, C.pos]

/-- This leaves too little for the required budget. -/
theorem long (ends : EndsVolume) (f : Fold m) {e : R} {j : Ul (Biv 2)}
    (size : Scale G D P v u) (eBound : e ≼₀ 1)
    (rich : Rich m e j (tax D v u)
      (Probe.uhit (std (test m f) D P v u) 0)) :
    False := by
  obtain ⟨ε, pos, le, C, ample, slab⟩ := rich 1 zero_lt_one
  obtain ⟨X, image, xsize⟩ := (f.change (G := G)).push C (subset_univ _)
  obtain ⟨B, sub, full, bsize⟩ := trim ends f.trio X
  let A : Parameters f := ⟨G, D, P, v, u, size, e, j, ε, pos⟩
  have paid : B.mass ≼⟦G⟧ ε ^ (6 : ℕ) / (u² * v) := by
    refine charge (A := A) B ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := image (sub hx)
    obtain ⟨h, s⟩ := slab y hy
    obtain ⟨hit, a, b⟩ := f.mem.mp h
    have g : f.Guest G D P v u y.fst := ⟨size, hit, by trop [s.2.2.2.1, le, eBound]⟩
    have hz := full _ hx
    simp only [encode, fst_pair, snd_pair] at hz ⊢
    refine ⟨y.fst, g, rfl, ?_, ?_, ?_, s, hz⟩
    · rw [fst_pair]
    · rw [snd_pair, fst_pair]
    rw [snd_pair, snd_pair]
    exact show y.snd ≼₀ v³ by trop [a, b]
  change tax D v u * ε ^ (6 : ℕ) ≼₀ C.mass at ample
  utrop <tax> [ample, pos, size, xsize, bsize, paid]

end Fold
end

/-! ## Conclusion -/

open MeasureTheory

/-- At centered regular joints, almost surely no anomaly at the forward end.
Uses the earlier volume theory (`ends`, supplied in `Exclusions`). -/
public theorem result (ends : EndsVolume) {d : ℕ} {m : Mass (Fin 4)} (e : ℝ) (j : Biv d)
    (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1) :
    ∀ᵐ z ∂m.vol (.joint e j), ¬ m.Anomalous .future z := by
  rcases hd with rfl | rfl
  · let := World.standard
    filter_upwards [planar hm ht e j (Fold.test m)] with z hz az
    obtain ⟨_, _, _, _, g, gap, fund⟩ := hz az
    obtain ⟨_, _, size, f, _, _, bound, rich⟩ := g.launch fund gap
    exact Fold.long ends f size bound rich
  · exact spatial hm ht e j

end OAI.MathematicalPhysics.NewtonianGravity.One.Four
