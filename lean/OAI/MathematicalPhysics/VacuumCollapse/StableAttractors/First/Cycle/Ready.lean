module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Stasis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Early
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Pair
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.RoundAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonPersistence
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Readiness for stationary perturbations

* Canvas convergence implies strong convergence (metrics and horizons).
* `Approach`: stability of a crest of spherical symmetry.
* `Equipped.ready`: a radial seed with all these properties.
* Consequently at the seed: stationary generators fixed, rates as in
  `Passage.Round`, `Drive.Base` (see `Ready.base`).
-/
open scoped Accelerate FastAdditive FastGear
open Drive Cyl Filter Set Solve Topology

local macro "room" : tactic => `(tactic| (have := Cut.hM; norm_cast <;> omega))
@[expose] public section

variable {q : ℕ} {x : Canvas q} {a : ℋ (Canvas q)}

theorem Canvas.cssG (z : Canvas q) {t : ℝ} (ht : 0 < t) :
    Gear.scale t z.g = z.g :=
  congrArg Frame.g (z.css _ ht)

variable [Cut]

/-- Canvas with plenty of regularity. -/
def Loft (q : ℕ) := 10 * Cut.M + 10 ≤ q

variable (l : Loft q)
include l

private theorem canvas_freeze (c : Cv a x) :
    Gear.Freeze (10 * Cut.M) a.frame x.frame := by
  have m : 4 + ((10 * Cut.M : ℕ):ℝ) < q := by unfold Loft at l; norm_cast; omega
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using Canvas.freeze c m

theorem canvas_frost (c : Cv a x) :
    Red.Frost (10 * Cut.M) a.g x.g :=
  (canvas_freeze l c).metric.frost

theorem canvas_cmp (c : Cv a x) (s : Side) :
    MetCmp (10 * Cut.M) (toPair a.g s) 0 (toPair x.g s) :=
  cmpFrost (canvas_frost l c) s

theorem canvas_reg (x : Canvas q) :
    COn (10 * Cut.M) x.g {0}ᶜ :=
  fun y hy => (canvas_frost l (cv_const (a := x)) y hy _ cv_const).reg

theorem Loft.rich : 16 < q := by unfold Loft at l; have := Cut.hM; omega

theorem canvas_good (c : Cv a x) (hx : Good 0 (toPair x.g)) :
    Ev (Good (10 * Cut.M) (toPair a.g)) := by
  refine goodFrost (by evt []; exact canvas_reg l a)
    (by evt []; exact (a.nice l.rich).symm) ?_
  intro L
  refine ⟨_, ?_, hx⟩
  simp only [Canvas.cssG _ (Real.exp_pos _)]
  exact fun y hy z cz => (canvas_frost l c y hy z cz).lower bot_le

omit l [Cut] in
theorem Canvas.per (x : Canvas q) (s : Side) (L : ℝ) : Periodic (toPair x.g s) L := by
  exact toPair_periodic s (congrFun (x.cssG (Real.exp_pos L)))

omit l

/-- Ready for stationary perturbations. -/
structure Ready (x : Canvas q) (κ : ℝ) : Prop extends Crest (toPair x.g) κ where
  loft : Loft q
  round : ∃ p : Passage.Profile, Passage.Round p (toPair x.g) ∧ p.rate .inner = κ
  rot : ∀ A : Mat 3, Similarity 1 A → ∀ y : X 4, y 0 < 5 * len y.tail →
    Similarity.pullG A x.g y = x.g y
  temporal : Red.Temp x.g
  bright : Bright x.frame

theorem Ready.toStill {κ : ℝ} (r : Ready x κ) : Still x.g :=
  ⟨x.nice r.loft.rich, r.toSteady, r.temporal⟩

include l in
theorem canvas_hor (c : Cv a x) (h : Steady (toPair x.g)) (s : Side) :
    HorCmp 30 (rims (toPair a.g) s) 0 (rims (toPair x.g) s) := by
  have hg := canvas_good l c (h.good.of_le bot_le)
  intro t t₀ y y₀ ht hy hn
  rw [show (30:ℕ∞) = ((20:ℕ):ℕ∞)+10 by norm_num]
  exact MetCmp.horizon_high (k := 20)
    (MetCmp.of_le (canvas_cmp l c s) (by room))
    (by
      evt [hg] with d
      exact (d.of_le (by room)).side s)
    ((h.attractor s).of_le (by room)) ((h.horizon s).of_le (by room))
    ⟨1, by evt []; exact ⟨1, ⟨zero_lt_one, le_rfl⟩, a.per s 1⟩⟩
    ht hy hn

omit [Cut] in
theorem rims_round {g : Pair} {p : Passage.Profile} (hp : Passage.Round p g)
    (s : Side) : rims g s = Passage.sphereH :=
  let h := hp.attractor s 0
  (eq_theHorizon ((hp.good.of_le (by decide)).side s) h.horizon h.attracts).symm

theorem Ready.rims {κ : ℝ} (h : Ready x κ) (s : Side) :
    rims (toPair x.g) s = Passage.sphereH := by
  obtain ⟨_, p, _⟩ := h.round
  exact rims_round p s

end

/-! ### Crest stability -/

section Stability

variable [Cut] {q : ℕ} {x : Canvas q} {a : ℋ (Canvas q)} {κ : ℝ}

/-- Approach to a ready crest. -/
private structure Approach (a : ℋ (Canvas q)) (x : Canvas q) (κ : ℝ) : Prop where
  cv : Cv a x
  base : Ready x κ

namespace Approach
variable (p : Approach a x κ)
include p

theorem good : Ev (Good (10 * Cut.M) (toPair a.g)) :=
  canvas_good p.base.loft p.cv (p.base.good.of_le bot_le)

theorem met (t : ℋ ℝ) (s : Side) :
    MetCmp 2 (toPair a.g s) t (toPair x.g s) :=
  MetCmp.shift (MetCmp.of_le (canvas_cmp p.base.loft p.cv s) (by room))
    (by evt []; exact a.per _ _)

theorem weak (t : ℋ ℝ) (s : Side) :
    WeakCmp (toPair a.g s) Corr.id t (toPair x.g s) univ :=
  MetCmp.weak (p.met t s)
    (by evt [p.good] with d; exact (d.of_le (by room)).side _)
    ((p.base.good.of_le (by room)).side _)

theorem stop (t : ℋ ℝ) :
    Stop (toPair a.g) (fun _ => Corr.id) t (toPair x.g) κ :=
  ⟨p.base.toCrest, p.weak .., p.weak ..⟩

theorem one : Cruise (toPair a.g) (fun _ => Corr.id) 1 where
  scene := by
    evt [p.good] with d
    exact ⟨d, fun s => a.per s _, fun _ => Corr.regular_id _, fun _ => Corr.periodic_id _⟩
  pos := by evt []; exact zero_lt_one
  stop t := ⟨_, _, p.stop t⟩

theorem steadyH (s : Side) :
    Ev (∀ L, Periodic (rims (toPair a.g) s) L) := by
  evt [p.good, p.one.horizons s] with d h
  exact fun L => h.2.periodic (h.1.of_le (by room)) ((d.of_le (by room)).side _) (a.per _ _)

theorem hor (B : ℋ ℝ) (s : Side) :
    HorCmp 2 (rims (toPair a.g) s) B (rims (toPair x.g) s) := by
  intro t t₀ y y₀ ht hy hn
  have ht' : Cv (t-B-0) t₀ := by simpa using ht
  apply (CvJet.translate_iff (y := X.cons (t-B) y) (a := X.cons B 0)
    (by evt []; rw [← X.cons_add, sub_add_cancel, add_zero])).mp
  have j := canvas_hor p.base.loft p.cv p.base.toSteady s ht' hy hn
  refine (j.lower (by decide : (2:ℕ∞) ≤ 30)).congr ?_ .rfl
  evt [p.steadyH s] with e
  exact .of_forall (e _)

theorem cert (s : Side) :
    Ev (∃ c, Cert 2 s (toPair a.g s) univ (rims (toPair a.g) s)
      (simpleCert (rims (toPair a.g) s)) c) := by
  obtain ⟨_, ch⟩ := p.base.cert s
  have bh := (p.base.horizon s).of_le (by room : (2:ℕ∞) ≤ Cut.M)
  have hor : Ev (IsHorizon 2 s (toPair a.g s) univ (rims (toPair a.g) s)) := by
    evt [p.one.horizons s] with h; exact h.1.of_le (by room)
  obtain ⟨_, _, e⟩ := transfer_cert_strong (le_refl 2) (by
    evt [hor, p.good] with h d
    exact ⟨((d.of_le (by room)).side _).good, h, h.trial_simple⟩)
    (fun t => ⟨t, _, _, _, _, ⟨0, by simp⟩,
      ((p.base.good.of_le (by room)).side _).good, bh, ch,
      MetCmp.of_le (p.met t s) (by decide), p.hor t s,
      HorCmp.simple_cert (p.hor t s) hor bh⟩)
  evt [hor, e] with h d
  rw [adapt_simple h] at d
  exact ⟨_, d⟩

theorem freq {s : Side} {lo hi : ℋ ℝ} {l₀ u₀ : ℝ}
    (cl : Cv lo l₀) (cu : Cv hi u₀)
    (h : Freq (toPair x.g s) (tube 1) l₀ u₀) :
    Ev (Freq (toPair a.g s) (tube 1) lo hi) :=
  Freq.persist cl cu fun t => ⟨t, ⟨0, by simp⟩, _, (p.weak t s).toRayCmp, h⟩

theorem growth {s : Side} {μ : ℋ ℝ} {μ₀ : ℝ}
    (cm : Cv μ μ₀)
    (h : HorGrowth s (toPair x.g s) (rims (toPair x.g) s) μ₀) :
    Ev (HorGrowth s (toPair a.g s) (rims (toPair a.g) s) μ) := by
  refine HorGrowth.persist cm ?_ ?_ ?_
  · evt [p.one.cycle s] with c; exact c.good
  · evt [p.one.cycle s] with c; exact c.horizon
  intro t
  refine ⟨_, ⟨0, ?_⟩, _, _, _, p.one.horFreeze (p.stop (dialTime s t)) s, h⟩
  cases s <;> simp [dialTime]

theorem bright : Ev (Bright a.frame) := by
  refine p.one.bright a.frame.b 0 cv_const fun t => ⟨x.frame, _, p.stop t, p.base.bright, ?_⟩
  intro y y₀ cy ny v hv
  have z := (canvas_freeze p.base.loft p.cv).bright.br
  refine (z _ _ ny (ne_zero_of_mem_shell hv) _ _ cy cv_const).val.congr_ev ?_
  evt []
  exact (congrFun (congrFun (congrArg Frame.b (a.css _ (Real.exp_pos (-t)))) y) v).symm

end Approach

omit [Cut] in
private theorem round_freq {p : Passage.Profile} {g : Pair} (hp : Passage.Round p g)
    (s : Side) (l u : ℝ) (h : s.sign * p.rate s ∈ Ioo l u) :
    Freq (g s) (tube 1) l u := by
  have a := hp.attractor s 0
  obtain ⟨L, pos, p1, p2⟩ := a.period
  refine Freq.of_generators ⟨pos, a.good, a.horizon, p1, p2⟩ a.attracts ?_
  intro t θ hθ
  let y := s.sign * p.rate s
  obtain ⟨d, hd⟩ := exists_gt (max 1 (max (1/(y-l)) (1/(u-y))))
  rw [max_lt_iff, max_lt_iff,
    div_lt_iff₀ (show 0 < y-l from sub_pos.mpr h.1),
    div_lt_iff₀ (show 0 < u-y from sub_pos.mpr h.2)] at hd
  refine ⟨t+d, by linarith [hd.1], ?_⟩
  rw [hp.factor _ _ _ (ne_zero_of_mem_shell hθ), Real.log_exp, add_sub_cancel_left]
  unfold y at hd
  constructor <;> linarith [hd.2.1, hd.2.2]

namespace Approach
variable (p : Approach a x κ)
include p

-- Persistence gives a horizon; restore bunching by transferring
-- frequency and growth bounds from the spherical background.

theorem attractor (s : Side) :
    Ev (IsAttractor Cut.M s (toPair a.g s) (rims (toPair a.g) s)) := by
  obtain ⟨r, hp, _⟩ := p.base.round
  have pos := hp.rate_pos s
  let b := r.rate s / 2
  have hb : 0 < b := half_pos pos
  have den : 0 < bunch Cut.M := by unfold bunch; positivity
  let μ := b / bunch Cut.M
  have hμ : 0 < μ := div_pos hb den
  have grow := p.growth (s := s) (cv_const (a := μ)) (by rw [rims_round hp]; exact hp.growth _ hμ)
  let y := s.sign * r.rate s
  have freq := p.freq cv_const cv_const
    (round_freq hp s (y-b) (y+b) ⟨sub_lt_self _ hb, lt_add_of_pos_right _ hb⟩)
  evt [p.one.cycle s, p.one.horizons s, grow, freq] with cy h g f
  refine ⟨cy.good, cy.horizon, ⟨_, cy.pos, cy.periodic, cy.horPeriodic⟩, h.2, μ, hμ, g, ?_⟩
  rw [show bunch Cut.M * μ = b from mul_div_cancel₀ _ den.ne']
  apply (f.gain cy.good cy.horizon).mono
  dsimp only [y, b]
  cases s <;> simp only [Side.sign] <;> exact le_of_eq (by ring)

theorem steady : Ev (Steady (toPair a.g)) := by
  evt [p.good, sides p.one.horizons, sides p.steadyH, sides p.attractor] with d h e att
  exact ⟨d.of_le (by room), fun s => (h s).1, a.per, e, att⟩

theorem crest {k : ℋ ℝ} (ck : Cv k κ) :
    Ev (Crest (toPair a.g) k) := by
  have cones := p.one.cones (by evt [p.steady] with h; exact h.bi)
  have f := p.freq (ck.const_mul _) (ck.const_mul _) p.base.freq
  have g := p.growth ((ck.const_mul _).div_const _) p.base.growth
  evt [p.steady, p.one.flat, cones, p.one.reach, sides p.cert, f, g] with s fl cn re ce fq gr
  exact ⟨s, fl, cn, re, ce, fq, gr⟩
end Approach

public theorem Ready.crest (r : Ready x κ) :
    ∀ᶠ p in 𝓝 (x, κ), Crest (toPair p.1.g) p.2 ∧ Bright p.1.frame := by
  refine eventually_of_follows fun a ha => ?_
  have p : Approach a.1 x κ := ⟨ha.fst_nhds, r⟩
  exact Ev.and_iff.mpr ⟨p.crest ha.snd_nhds, p.bright⟩

public theorem Ready.still (r : Ready x κ) :
    ∀ᶠ z in 𝓝 x, Still z.g := by
  refine eventually_of_follows fun a ha => ?_
  have p : Approach a x κ := ⟨ha, r⟩
  evt [p.steady, Canvas.temporal r.loft.rich ha r.temporal] with s h
  exact ⟨a.nice r.loft.rich, s, h⟩

end Stability

/-! ### Readiness at the supplied seeds -/

private theorem seedCrest [Cut] (x : Radial.Seed) (reg : 4 * Cut.M ≤ x.reg)
    (small : x.κ < Real.exp (-100)) : Crest (toPair x.g) x.κ := by
  have hp := x.round
  have eq : rims (toPair x.g) = fun _ => Passage.sphereH :=
    funext (rims_round hp)
  refine ⟨⟨x.good.of_le (by exact_mod_cast reg), ?_, hp.periodic, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact fun s => hp.isHorizon s _
  · rw [eq]; exact fun _ _ _ => rfl
  · rw [eq]; exact fun s => hp.attractor s _
  · rw [eq]
    intro _ _ _
    unfold pd Passage.sphereH
    norm_num
  · rw [eq]; exact hp.centerCones
  · rw [eq]; exact hp.reach (by rwa [x.rate_inner])
  · rw [eq]; exact fun s => hp.cert s _
  · apply round_freq hp
    rw [x.rate_outer, Side.sign, one_mul]
    constructor
    · linarith [x.κ_pos, x.χ_lower]
    · linarith [x.κ_pos, x.χ_upper]
  · have : 0 < Cut.M := by room
    have := x.κ_pos
    rw [eq]; exact hp.growth _ (by positivity)

private theorem seedBright {k : ℕ} {x : Radial.Seed} (h : Radial.Global k x) :
    Bright x.frame := by
  intro z hz
  change gap (rims (toPair x.g) .inner) z = 0 at hz
  rw [gap, rims_round x.round] at hz
  have rz : rad z = 0.25 := sub_eq_zero.mp hz
  refine seed_bright h _ (pun_ne_zero _ _) ?_
  rw [pun_inner (by rw [rz]; norm_num), X.tail_smul, X.tail_cons, len_smul,
    show len z.tail = 0.25 from rz, Pi.smul_apply, X.cons_zero, smul_eq_mul, mul_neg_one, abs_neg,
    mul_comm]

public theorem Equipped.ready [Cut] {n : ℕ} {cfg : Radial.Config} (h : Equipped n cfg)
    (t : ℝ) (z : Canvas (fee n)) (ez : z.frame = (cfg.seed t).frame) :
    Ready z (cfg.seed t).κ := by
  have l : Loft (fee n) := by
    have := h.room; unfold Loft fee; omega
  let x := cfg.seed t
  have reg : 4 * Cut.M ≤ x.reg := by
    change 4 * Cut.M ≤ cfg.N + 30
    have r := h.suitable.reg
    have s : n ≤ stock n := by unfold stock high fee; omega
    have := h.room
    omega
  have eq : z.g = x.g := congrArg Frame.g ez
  refine ⟨?_, l, ⟨x.profile, eq.symm ▸ x.round, x.rate_inner⟩, ?_, ?_, ?_⟩
  · rw [eq]; exact seedCrest x reg (x.κ_lt.trans_le h.slow)
  · rw [eq]
    intro A hA y hy
    exact x.g_rot A (fun v => (hA.len_mv v).trans (one_mul _)) _
      (Similarity.P_mv A) y hy.le
  · rw [eq]; exact fun y ny => (x.temporal _ ny).temporal
  · rw [ez]; exact seedBright (h.ok t)

/-! ## Spherical baseline calculations -/

open Section

namespace Ready
public section

variable [Cut] {q : ℕ} {x : Canvas q} {κ : ℝ} (r : Ready x κ)
    {n : X 3}
include r

theorem shape_round (s : Side) : shape x.g s = Drive.round := by
  funext n
  unfold shape roof
  rw [r.rims]
  rfl

theorem fixed (s : Side) (hn : n ≠ 0) : Fixed x.g s n := by
  obtain ⟨_, hp, _⟩ := r.round
  unfold Fixed track roof
  rw [r.rims]
  exact fun _ _ => hp.flow _ _ _ hn

theorem rate {p : Passage.Profile} (hp : Passage.Round p (toPair x.g))
    (s : Side) (hn : n ≠ 0) :
    rateTest s x.g (shape x.g s) n = -(s.sign * p.rate s) := by
  have a := factor r.toStill s hn (r.fixed s hn) 0 1
  unfold lift roof at a
  rw [r.rims, hp.factor _ _ _ hn, Real.log_exp, sub_zero, mul_one, mul_one] at a
  exact a.symm

theorem inner_rate (hn : n ≠ 0) :
    rateTest .inner x.g (shape x.g .inner) n = κ := by
  obtain ⟨_, hp, e⟩ := r.round
  rw [r.rate hp _ hn, Side.sign, neg_one_mul, neg_neg, e]

theorem base : Drive.Base x.g where
  toNice := r.toStill.toNice
  temporal := r.temporal
  rot := r.rot
  nullTest s _ hn := by
    rw [← r.shape_round s]
    exact null_fixed r.toStill s hn (r.fixed s hn)
  drag s _ hn v := by
    rw [← r.shape_round s]
    have e := (turns r.toStill s hn).orth v
    rw [wind_fixed r.toStill s hn (r.fixed s hn), map_zero, add_zero] at e
    exact e
  rate s := by
    obtain ⟨_, hp, _⟩ := r.round
    rw [← r.shape_round s]
    exact ⟨_, fun _ hn => r.rate hp s hn⟩
  radial s _ hn := by
    unfold Drive.radial
    rw [← r.shape_round s]
    apply radial_ne r.toStill s hn (r.fixed s hn)
    obtain ⟨_, hp, _⟩ := r.round
    rw [r.rate hp s hn]
    exact neg_ne_zero.mpr (mul_ne_zero (by cases s <;> norm_num [Side.sign]) (hp.rate_pos s).ne')

end
end Ready

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
