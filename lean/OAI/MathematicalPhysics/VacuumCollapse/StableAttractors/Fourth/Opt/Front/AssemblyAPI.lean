module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.AmbientAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Assembly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Warp.WarpAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Metric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Lift.Score -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthRaysInstalledGeometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice

-- internal

/-!
# Through-tape panel assembly

We pay for a ledger that upgrades incident estimates to through-panel
solutions on straight charts of every shape.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

-- begin internal

section
namespace Assembly
open scoped Dominance

open Ep (K H shutter)
open Warp Sheaf Opt.Frame Set ER Wedge Filter
open scoped Accelerate

variable [Epoch]

/-! ## Days: issuing offices with price margins -/

section
variable (R : Region) (j : Task) [Ladder]

-- Entrance fees. We need neither an explicit graph exponent nor
-- expanded estimates for the compounded cost: reserve a gap
-- `big 200` at every tick.

def fee : Tier → ℋ ℝ
  | .sharp => light R
  | .coarse => j.heavy

def toll [Cur] (t : Tier) (i : ℕ) :=
  fee R j t ^ (Epoch.big 200 ^ i)

lemma heavy_vs_soft : K.g.Dom (Lift.loss R) j.heavy := by
  dominance only [loss_ok R, heavy_ok j]

lemma cost_ok :
    Ev (1 ≤ j.cost) ∧ K.g.Dom (j.heavy ^ 3) j.cost := by
  cases j <;>
    simp only [Task.cost, Task.heavy, Task.mild, Bool.false_eq_true, ↓reduceIte,
      Bad.Loft.price, Mild.cost, Mild.price] <;>
    exact ⟨by dominance, by dominance⟩

lemma fee_ok (t) :
    Ev (1 < fee R j t) ∧
    K.Modt (fee R j t) ∧ ¬ K.Bd 0 (fee R j t) ∧
    K.g.Dom (light R) (fee R j t) := by
  cases t
  · simp only [fee]
    exact ⟨(light_ok R).1, by unfold light; dominance, (light_ok R).2.1, .refl⟩
  · simp only [fee]
    exact ⟨(heavy_ok j).1, (heavy_ok j).2.1, by dominance only [heavy_ok j],
      (light_ok R).2.2.trans (heavy_vs_soft R j)⟩

lemma growth (i : ℕ) : 1 ≤ Epoch.big 200 ^ i :=
  one_le_pow₀ (by dominance)

lemma toll_ok (t i) :
    Ev (1 ≤ toll R j t i) ∧ ¬ K.Bd 0 (toll R j t i) ∧ K.Modt (toll R j t i) := by
  unfold toll
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [fee_ok R j t, growth i]

lemma toll_gap (t i) (n : ℕ) (hn : ↑n ≤ Epoch.big 200) :
    K.g.Dom (toll R j t i ^ n) (toll R j t (i+1)) := by
  unfold toll
  simp only [pow_succ]
  dominance only [fee_ok R j t, growth i, hn]

def issue (f : Panel → Move) : Office R j where
  data := {
    g := K.g
    full := j.quick
    loss t i := toll R j t i
    paid t i := by dominance only [toll_ok R j t i]
    wide t i := toll_gap R j t i 100 (by dominance)
    rich t i := by
      change K.g.Dom ((light R) ^ (Epoch.big 200 ^ i)) (toll R j t i)
      unfold toll
      dominance only [growth i, fee_ok R j t, light_ok R] }
  agrees := rfl
  solve := f

lemma toll_limit (t i) (hi : i ≤ Ladder.limit) :
    K.g.Dom (toll R j t i) ((fee R j t) ^ Epoch.big 201) := by
  have bound : Epoch.big 200 ^ i ≤ Epoch.big 201 := by
    obtain ⟨r, hr, hrm, g⟩ := Ladder.gap 201
    have hp := pow_le_pow_left₀ (Epoch.big_pos 200).le (hrm 200 (by decide)) i
    refine hp.trans ((pow_le_pow_right₀ hr hi).trans ((le_mul_of_one_le_left
      (pow_nonneg (zero_le_one.trans hr) _) ?_).trans g.le))
    exact_mod_cast (by decide : 1 ≤ Ladder.margin)
  unfold toll; dominance only [bound, fee_ok R j t]

lemma budget (i) (hi : i ≤ Ladder.limit) :
    K.g.Dom (toll R j .sharp i ^ (10^50 : ℝ)) (Lift.loss R) := by
  have hi := toll_limit R j .sharp i hi
  have hp := toll_ok R j .sharp i
  cases R
  all_goals
    simp only [fee, light, reduceCtorEq, ↓reduceIte] at hi
    simp only [Lift.loss, Region.soft, Region.mesh, Region.base]
    dominance only [hi, hp]

lemma cheap_long (i) (hi : i ≤ Ladder.limit) (hj : j.quick = false) :
    Ev (toll R j .coarse i ^ 1000 ≤ j.cost) := by
  have hi := toll_limit R j .coarse i hi
  cases j <;> try contradiction
  all_goals
    simp only [fee, Task.heavy, Task.mild, Bool.false_eq_true, ↓reduceIte] at hi
    simp only [Task.cost, Bad.Loft.price, Mild.cost]
    dominance only [hi]

lemma tape : K.g.Dom R.reed.R (light R) := by
  cases R <;> simp only [Region.reed, light, Ep.hostX, reduceCtorEq, ↓reduceIte] <;> dominance

lemma issue_paid (f : Panel → Move) : Paid R j (issue R j f).B := by
  have eq (t) : Ev ((issue R j f).B.loss t 0 = fee R j t) := by
    change Ev (toll R j t 0 = _)
    simp [toll]
  have pro : K.g.Dom profileCap (light R) := by
    cases R <;> simp only [profileCap, light, reduceCtorEq, ↓reduceIte] <;> dominance
  exact {
    tape := (tape R).congr_right ((eq .sharp).mono Eq.symm)
    profile := pro.congr_right ((eq .sharp).mono Eq.symm)
    moderate t i := (toll_ok R j t i).2.2
    large t i := ⟨(toll_ok R j t i).1, (toll_ok R j t i).2.1⟩
    budget := budget R j 1200 (by decide)
    loss_ge := (loss_ok R).1.mono (fun h => h.le)
    full := rfl
    sharp := eq .sharp
    coarse := eq .coarse }

end

variable {R : Region} {j : Task}

/-- Price and solver hypotheses for processing prepared panels.
This includes the coarse all-orders tier to carry through long
tasks; `cheap` budgets it for downstream use. -/
structure Day (o : Office R j) : Prop extends Post o where
  install : Ep.Fill.Installed R
  tapes : Ep.RealForce
  cheap : j.quick = false → Ev (o.B.loss .coarse 981 ^ 1000 ≤ j.cost)
  solves (p : ℋ Panel) (S : ℋ (Set (X 4))) :
    Warp.Ready K p (j.k + 8) → Ev (p.R = o.B.loss .sharp 980) →
    K.g.Dom ((Lift.rate o.B)^(10^14)*p.ℓ) 1 →
    Success K p j.k (Lift.rate o.B) (o.solve p) S ∧
    (Warp.Coarse K p (o.B.loss .coarse 980) →
      ∀ x : ℋ (X 4), Ev (x ∈ p.target) →
      Frame.Big K ((o.solve p).pack p S (Lift.rate o.B)) x (o.B.loss .coarse 981))

omit [Epoch] in
lemma days : Usually (Ladder ∧
    ∀ (R : Region) (j : Task), ∃ o : Office R j, Day o) := by
  obtain ⟨f, n, hn, e⟩ := Warp.exists_works
  refine Usually.mono (ladder.and <| weather.and <| Ep.Fill.installed.and <| Ep.realForce.and <|
    ambient.and <| (Early.const 200 (n : ℝ)).lt_big) ?_
  rintro _ ⟨lad, good, install, tapes, bg, gap⟩
  refine ⟨lad, ?_⟩
  intro region task
  have paid := issue_paid region task f
  refine ⟨_, ⟨good, paid, bg _ _ _ paid⟩, install _, tapes, cheap_long _ _ _ (by decide), ?_⟩
  intro p S ready eq cost
  let b := (issue region task f).B
  have jump (t) : K.g.Dom (b.loss t 980 ^ n) (b.loss t 981) :=
    toll_gap region task t _ _ gap.le
  have hs : K.g.Dom (p.R ^ n) (Lift.rate b) :=
    ((jump .sharp).trans (b.growth _ (by decide))).congr
      (eq.mono (fun hz => congrArg (· ^ n) hz.symm))
  obtain ⟨succ, big⟩ := e _ _ _ (k_min task) ready _ (paid.large .sharp 990).1 hs cost S
  exact ⟨succ, fun c => big _ _ c (paid.large .coarse 981).1 (jump .coarse)⟩

/-! ## Processing a prepared panel -/

structure Shift (o : Office R j) (v : ℋ Site) (s : ℋ Shape) : Prop extends
    Prepared o v s, Day o, March o v s

variable [Ladder] {o : Office R j} {v : ℋ Site} {s : ℋ Shape} {x : ℋ (X 4)}

local notation "P" => (Office.panel o v s)
local notation "M" => (Office.move o v s)
local notation "S" => (Office.strong o v s)
local notation "W" => (Office.pack o v s)
local notation "D" => (Office.deck o v s)
local notation "B" => (Office.B o)
local notation "J" => (Ledger.loss (Office.B o))
local notation "ρ" => (Lift.rate B)

variable (h : Shift o v s)
include h

namespace Shift

omit [Ladder] in
lemma width_panel : K.Mag (-Ep.a * Ep.dr) (P).w ∧ Ev (0 < (P).w) := h.width

lemma setup : Lift.SetUp B R P := h.pave h.off

lemma rate : K.g.Dom ρ (Lift.loss R) := h.setup.rates

lemma extra : Extra B P where
  pos := by dominance only [h.large .coarse 980]
  big := by dominance only [h.large .coarse 980]
  ell := by
    have ht := h.heavy.trans ((B).growth .coarse (by decide : 0 ≤ 960))
    dominance only [ht, heavy_ok j, h.waist_prices]
  cost z hz := (h.d_cost hz).2.2.trans (h.heavy.trans ((B).growth _ (by decide)))
  sigma z hz := by
    obtain ⟨g, d⟩ := h.chart.sigma z hz
    have boost := (B).growth .coarse (by decide : 600 ≤ 980)
    have gap : K.g.Dom ((J .coarse 600)^100) (J .coarse 980) :=
      ((B).wide _ _).trans ((B).growth _ (by decide))
    have size : K.g.Dom (J .coarse 600 * j.heavy) (J .coarse 980) := by
      have hh := h.heavy.trans ((B).growth .coarse (by decide : 0 ≤ 600))
      dominance only [hh, gap, (B).paid .coarse 600]
    specialize g .coarse
    rw [Ledger.order_coarse] at g
    exact ⟨(g.mono size).cost (fun _ => by dominance only [boost]),
      (d .coarse).val.trans size⟩

lemma real (d : Ev (v.dummy = false)) : Lift.Site o.toBill R P v.lens :=
  ⟨h.setup, h.ribbon d, h.install, h.tapes, h.chart.path⟩

omit h [Ladder] in
lemma dummy (d : Ev (v.dummy = true)) : Ev ((P).act = (P).host) := by
  evt [d] with e
  change j.box _ _ R (if v.dummy then R.host else R.actual) = _
  rw [ite_eq_left e]; rfl

lemma seen : ∃ H, Seeing B P H := by
  rcases (split_dummy v).symm with d | d
  · exact Lift.SetUp.dummy_sees (dummy d)
  · exact (h.real d).sees

/-- Across the tape. `seen` has given us the lift
(`Seeing`); `ready` does the component algebra in the straight
chart. Now run the graph lemma to obtain the shifted panel with
the frame-building estimates. -/
lemma delivery :
    Success K P j.k ρ M S ∧
    ∀ z : ℋ (X 4), Ev (z ∈ (P).target) → Frame.Big K W z (J .coarse 981) := by
  obtain ⟨_, hs⟩ := h.seen
  have ready := h.setup.ready hs (K := K) rfl
  have ord : (B).order .sharp 33 = j.k+8 := by
    unfold Ledger.order Task.k
    rw [h.full]
    cases j.quick <;> decide
  rw [ord] at ready
  have success := h.solves P S ready (.all rfl) (by
    dominance only [h.margin, h.rate, (loss_ok R).1])
  exact ⟨success.1, success.2 (h.setup.coarse hs h.extra rfl)⟩

lemma success : Success K P j.k ρ M S := h.delivery.1

lemma in_dom (hx : Ev (x ∈ (P).target)) : Ev (x ∈ (P).dom) :=
  h.setup.target_ok hx

/-! ## Short panels: tags, force, and profile transfer -/

section
variable (q : j.quick)
include q

lemma short_success : Success K P ⊤ ρ M S :=
  (show j.k = ⊤ from ite_eq_left q) ▸ h.success

omit [Ladder] in
lemma transverse : Ev ((P).T = 1) :=
  h.T_one (h.full.trans q)

lemma impact :
    ∃ near : ℋ (X 4 → Prop), Lift.Impact P near ∧
      Ev (∀ x, x ∈ S ↔ x ∈ (P).target ∧ |x 0| ≤ (P).w ∧ near ((M).shift x)) := by
  rcases (split_dummy v).symm with d | d
  · refine ⟨_, h.setup.dummy_impact (h.transverse q) (dummy d), ?_⟩
    evt [d] with d; simp [Office.strong, Site.set, d]
  · refine ⟨_, (h.real d).impact (h.transverse q), ?_⟩
    evt [d] with d
    simp only [Office.strong, Site.set, ite_eq_right (by simp [d] : ¬v.dummy = true)]
    exact fun _ => Iff.rfl

lemma strong_info :
    Ev (∀ x ∈ S, x ∈ (P).target ∧ |x 0| ≤ (P).w ∧
      (P).radius x ≤ (P).ℓ ^ (0.99 : ℝ)) := by
  obtain ⟨near, raw, zone⟩ := h.impact q
  evt [raw.thin, zone, h.success.in_place] with hi hz v
  intro x hx
  obtain ⟨hx, hw, he⟩ := (hz x).mp hx
  have hi' := (hi _ (v.inside x hx) he).2
  unfold Deck.radius at hi'
  rw [v.line x hx] at hi'
  exact ⟨hx, hw, hi'⟩

lemma force (hx : Ev (x ∈ (P).target)) (i) {c : ℋ ℝ}
    (one : K.g.Dom (1 : ℋ ℝ) c) (fee : Ev (x ∈ S) → K.g.Dom shutter⁻¹ c) :
    K.g.Dom (pd (screen i) (m W (W).act 0 0) x) c := by
  apply (h.success.force x hx i).trans
  obtain ⟨near, raw, zone⟩ := h.impact q
  have holds : Ev ((M).shift x ∈ (P).dom) := by
    evt [h.success.in_place, hx] with v e; exact v.inside _ e
  refine one.add (raw.force i _ holds c one (fun e => fee ?_)).abs_left
  evt [zone, hx, e, h.success.in_place, raw.thin] with z hx e v hi
  refine (z x).mpr ⟨hx, ?_, e⟩
  by_contra! hw
  have hh := (hi _ (v.inside x hx) e).1
  rw [v.off x hx hw] at hh
  exact hw.not_ge hh

lemma sigma (hx : Ev (x ∈ (P).dom)) :
    K.g.Sym ⊤ (P).host.σ x (fun _ => (P).R) j.cost ∧
    K.g.Sym ⊤ (P).host.σ⁻¹ x (fun _ => (P).R) j.cost := by
  have ord : (B).order .sharp 34 = ⊤ := ite_eq_left (.inl (h.full.trans q))
  have boost : K.g.Dom (J .sharp 600) (P).R :=
    (B).growth .sharp (by decide : 600 ≤ 980)
  have size : K.g.Dom (J .sharp 600 * j.heavy) j.cost := by
    dominance only [boost, h.setup.rp, heavy_vs_soft R j, cost_ok j, heavy_ok j]
  obtain ⟨g, d⟩ := h.chart.sigma _ hx
  rw [← ord]
  exact ⟨((g .sharp).mono size).cost (fun _ => by dominance only [boost]),
    ((d .sharp).mono size).cost (fun _ => by dominance only [boost])⟩

lemma short : Frame.Short K W (Lift.loss R) j.cost where
  input := (h.short_success q).input
  transverse := h.transverse q
  scale := h.width_panel.2.and (h.loss_ge.and (cost_ok j).1)
  convex := h.convex
  width := by
    change K.g.Dom (P).w 1
    dominance only [h.width_panel]
  chi i :=
    let ⟨_, hz⟩ := h.eventual_dom
    (h.gain hz i).2.1.trans ((B).paid .sharp 990)
  loss_big := h.setup.fees
  phase_inv := h.phase_ok.2.2
  cost_big := by
    change K.g.Dom ((P).ℓ⁻¹ ^ 4) _
    dominance only [h.waist_prices, heavy_ok j, cost_ok j]
  cost_depth z hz := by
    have g := h.in_dom hz
    change K.g.Dom ((P).host.depth z)⁻¹ j.cost
    dominance only [h.d_cost g, (h.setup.base z g).budget, cost_ok j, heavy_ok j]
  sigma := h.setup.plain (h.short_success q) (h.transverse q)
    (fun _ hx => (h.sigma q hx).1)
  sigma_inv := h.setup.plain (h.short_success q) (h.transverse q)
    (fun _ hx => (h.sigma q hx).2)
  strong_info := h.strong_info q
  off := by
    evt [h.success.in_place, h.off] with hp off
    intro x hx he
    change ((P).host.y ((M).shift x) = (P).host.y x) ∧
      ((P).act.g ((P).host.y ((M).shift x)) = (P).host.g ((P).host.y x)) ∧
      ((P).host.a ((P).host.y ((M).shift x)) = (P).host.a ((P).host.y x))
    have hi := hp.inside x hx
    rw [hp.off x hx he] at hi ⊢
    exact ⟨rfl, off x hi he, rfl⟩
  loss_small := by
    change K.g.Dom (Lift.loss R) (P).ℓ⁻¹
    dominance only [h.setup.residue, h.loss_ge, h.setup.ell]
  force i _ hx :=
    h.force q hx i (c := (P).w⁻¹) (by dominance only [h.width_panel])
      (fun _ => by dominance only [h.width_panel])
  calm i _ hx miss :=
    h.force q hx i .refl (fun e => False.elim ((Ev.not_iff.mp miss) e))

end

lemma transfer (r : R = .interior) (q : j.quick) (d : Ev (v.dummy = false)) :
    Transfers D := by
  intro E _ _ a g f pf
  have off (x y : ℋ (X 4)) (hx : Ev (x ∈ (P).dom)) (he : Ev ((P).w < |x 0|))
      (hy : K.Negl (y - (P).host.y x)) : Ev (f y = g y) := by
    obtain ⟨hv, hv'⟩ := h.sees r q d x y hx hy
    evt [he.mp hv', pf.off y hv] with h1 h2
    exact h2 (fun hmem => h1 ⟨trivial, hmem⟩)
  have score := (h.real d).score r (h.full.trans q)
    (fun x y hx hy => (h.sees r q d x y hx hy).1) pf
  have played := h.setup.pair (h.short_success q) (h.transverse q)
    (h.chart.lines q r pf) score
    (Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => Ev.imp_iff.mpr fun he =>
      off x _ hx he (by simp only [sub_self]; exact .zero))
  subst R
  exact ⟨⟨played.slow, played.env, played.off⟩,
    fun x y hx => off x y (h.in_dom (Ev.and_iff.mp hx).1) (Ev.and_iff.mp hx).2⟩

/-! ## Long panels, and chart closeness -/

lemma coarse_deck (q : j.quick = false) (k : List (Fin 4)) :
    Ev (∀ z ∈ s.target, Rough.CoarseAt (D).act z k (j.cost ^ (k.length + 1))) := by
  apply Ev.forall_iff.mpr; intro z
  apply Ev.imp_iff.mpr; intro hz
  evt [h.success.input.coarse (k_min _) hz (h.delivery.2 z hz) k, h.cheap q] with c price
  have le := pow_le_pow_left₀ (by positivity) price (k.length + 1)
  rw [← pow_mul] at le
  exact ⟨c.g.trans le, c.inv.trans le, c.inv00.trans le, c.aux.trans le, c.scale.trans le,
    c.scale_inv.trans le, c.depth.trans le, c.depth_inv.trans le, c.J.trans le, c.J_inv.trans le,
    c.fr.trans le, c.fr_inv.trans le⟩

lemma gap (hx : Ev (x ∈ (P).target)) :
    K.g.Dom ((M).shift x - x) (√((P).ℓ)) :=
  (h.success.near x hx).1.trans (by dominance only [h.d_cost (h.in_dom hx)])

lemma trail (hx : Ev (x ∈ (P).target)) {z : ℋ (X 4)}
    (hz : Ev (z ∈ segment ℝ x ((M).shift x))) :
    Ev (z ∈ (P).dom) := by
  have near : Ev (‖(M).shift x - x‖ ≤ (P).R⁻¹) := by
    have rp : Ev (1 ≤ (P).R) := (h.large .sharp 980).1
    dominance only [h.gap hx, rp, h.setup.rp, h.margin, h.waist_prices, (loss_ok R).1, h.setup.r]
  evt [h.setup.valid, hx, h.success.in_place, near, hz] with g hx e n hz
  have tail : X.tail z = X.tail x := by
    funext i
    obtain ⟨a, b, _, _, sum, pt⟩ := hz
    rw [← pt]
    change a * X.tail x i + b * X.tail ((M).shift x) i = _
    rw [e.line x hx, ← add_mul, sum, one_mul]
  refine Lift.SetUp.service_line g hx tail ((dist_le_pi_dist z x 0).trans ?_)
  rw [dist_eq_norm]
  exact (norm_sub_le_of_mem_segment hz).trans n

lemma close (hx : Ev (x ∈ (P).target)) :
    K.g.Dom ((D).act.y x - (D).host.y x) shutter := by
  change K.g.Dom ((P).host.y ((M).shift x) - (P).host.y x) _
  refine (Gauge.dom_segment (s := Lift.loss R) ?_).trans ?_
  · intro z hz
    have g := h.chart.path z (h.trail hx hz)
    have boost : K.g.Dom (J .sharp 601) (Lift.loss R) :=
      ((B).growth _ (by decide : 601 ≤ 980)).trans h.setup.rp
    exact ⟨(g .coarse).uc.diff (by simp [Ledger.order_coarse]),
      fun i => (g.pd i).val.trans (by simpa only [Pi.one_apply, mul_one] using boost)⟩
  · dominance only [h.gap hx, h.waist_prices, loss_ok R]

/-! ## A loft on a through chart

Along a requested sweep segment, the depth is large enough for
subpower geometry, and the host estimates price ordinary units.
-/

open Bad Axial

lemma charge (job : j = .sweep ∨ j = .narrow) (hx : Ev (x ∈ (P).target)) :
    ordinary.Dom (Frame.charge W x) 1 := by
  have m := (h.chart.base x (h.in_dom hx)).2
  rw [show j.gauge = ordinary by rcases job with rfl | rfl <;> rfl] at m
  apply (Frame.mild_iff _ _ h.success.input.base _ hx).mp
  exact ⟨m.g, m.aux, m.dg, m.daux, m.gdet, m.inv00, m.depth, m.depth_bound, m.unit, m.metric,
    m.screen, m.kappa, m.jac, m.jac_cut, m.lapse, m.cutdet, m.future⟩

lemma low (job : j = .sweep ∨ j = .narrow) (ps : List Rough.Probe) :
    ∃ A : ℝ, 2 ≤ A ∧ Ev (∀ x ∈ (P).target,
      Rough.LowAt ps (D).act (radius W) A x) := by
  obtain ⟨c, _, hu⟩ := Gauge.Dom.uniform_ordinary_one
    (x := Frame.charge W) (p := fun z => z ∈ (P).target) fun _ => h.charge job
  obtain ⟨a, cost⟩ := Frame.low ps c
  refine ⟨max 2 a, le_max_left .., Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_⟩
  have mild : Ev (x ∈ (W).dom ∧ |Frame.charge W x| ≤ c) := by
    evt [hx, hu] with hx m
    exact ⟨hx, m x hx⟩
  have gain (i) : K.g.Dom ((P).χ i * (P).T (x 1) i) ρ :=
    Gauge.Dom.trans (by dominance only [h.gain (h.in_dom hx) i]) ((B).paid .sharp 990)
  exact (cost h.success.input (k_min _) x mild gain).mono (fun g => g _ (le_max_right ..))

@[elab_without_expected_type]
lemma std (hx : Ev (x ∈ (P).target)) {f : ℋ CF}
    (g : Std K W j.k f) (host : K.g.Dom (f (W).host x) 1) :
    K.g.Dom (f (W).act x) 1 := by
  obtain ⟨edge, carrier, eq, bound⟩ := g.pert
  obtain ⟨e, c⟩ := bound x hx
  have sizes : K.g.Dom (ρ * (P).d x ^ 2 * (P).ℓ) 1 ∧
      K.g.Dom (ρ * (P).d x ^ 2 * ((P).ℓ * √((P).ℓ))) 1 := by
    constructor <;> dominance only [h.d_cost (h.in_dom hx), h.margin, h.rate,
      (loss_ok R).1, h.waist_prices]
  refine (((e.val.trans sizes.1).add ((c ((W).Ω * x 0)).val.trans sizes.2)).add host).congr ?_
  evt [hx, eq] with hx eq
  exact (sub_eq_iff_eq_add.mp (eq x hx).1).symm

lemma metric (hx : Ev (x ∈ (P).target)) :
    K.g.Dom (tensor (D).act.g ((D).act.y x)) 1 := by
  refine Gauge.Dom.pi fun i => Gauge.Dom.pi fun k => ?_
  exact h.std hx (h.success.input.g s(i, k)) ((h.success.input.mild x hx).g _).val

lemma units (hx : Ev (x ∈ (P).target)) (i) :
    K.g.Dom (unit W i x) 1 ∧ K.g.Dom ((P).d x) (unit W i x) := by
  have d := (h.d_cost (h.in_dom hx)).2.1
  cases i using Fin.cases with
  | zero => exact ⟨.refl, d⟩
  | succ i => cases i using Fin.cases with
    | zero => exact ⟨.refl, d⟩
    | succ i =>
      change K.g.Dom ((P).T (x 1) i) 1 ∧ K.g.Dom _ ((P).T (x 1) i)
      obtain ⟨⟨low, _⟩, chi, upper⟩ := h.gain (h.in_dom hx) i
      exact ⟨upper, by dominance only [low, chi]⟩

lemma frame (hx : Ev (x ∈ (P).target)) :
    K.g.Dom ((D).act.frame x) 1 :=
  .pi fun i => .pi fun k =>
    (h.success.input.frame (k_min _) hx i k).2.1.trans (h.units hx k).1

lemma valid_frame :
    Ev ((D).act.Valid ∧ ∀ x ∈ (P).target, (D).host.D x = axis (X 4) 1) :=
  (h.success.input.valid (k_min _)).mono (·.2)

lemma screen_low (hx : Ev (x ∈ (P).target)) (i : Fin 2) :
    Ev (|(D).act.D x (screen i)| ≤ Loft.tolerance) := by
  have g : K.g.Dom ((D).act.D x (screen i)) shutter := by
    have diff : K.g.Dom ((D).act.D x (screen i) - (D).host.D x (screen i))
        (unit W (screen i) x * ((P).d x ^ 2 * √((P).ℓ))) :=
      (h.success.input.frame (k_min _) hx 0 (screen i)).2.2
    refine (diff.trans ?_).congr ?_
    · dominance only [h.units hx (screen i), h.d_cost (h.in_dom hx), h.waist_prices]
    evt [hx, h.valid_frame] with hx e
    rw [e.2 x hx]
    fin_cases i <;> exact sub_zero _
  unfold Loft.tolerance
  dominance only [g]

lemma jac (hx : Ev (x ∈ (P).target)) (deep : K.Mag 0 ((P).d x)) :
    K.g.Dom ((D).act.J x) 1 := by
  refine Gauge.Dom.pi fun i => Gauge.Dom.pi fun k => ?_
  have scaled : K.g.Dom ((D).act.J x i k * unit W k x) 1 :=
    h.std hx (h.success.input.jac i k) ((h.success.input.mild x hx).jac i k).val
  dominance only [scaled, h.units hx k, deep]

omit h [Epoch] [Ladder] in
lemma frame_identity (b : Box) (g : b.Valid) (z) (hz : z ∈ b.dom) :
    Box.η.det ≠ 0 ∧
      Box.η.det = (b.depth z)⁻¹ ^ 4 *
        ((tensor b.g (b.y z)).det * (b.J z).det ^ 2) * (b.frame z).det ^ 2 := by
  have eq : Box.η = (b.metric z).pull (b.frame z).tp := by
    have axis_eq (i) : (b.frame z).tp.mv (axis (X 4) i) = b.fr i z :=
      funext fun _ => Mat.mv_axis_apply ..
    ext i k
    rw [← Mat.bil_axis_axis ((b.metric z).pull _), Mat.pull_bil,
      axis_eq, axis_eq, g.norm_fr _ _ z hz]
  rw [eq, Box.metric, Mat.det_pull, Mat.det_smul, Mat.det_pull, Mat.det_tp]
  simp [g.det_fr z hz, g.det_J z hz, g.det_g _ ⟨z, hz, rfl⟩, (g.depth_pos z hz).ne']

lemma inv (hx : Ev (x ∈ (P).target)) (deep : K.Mag 0 ((P).d x)) :
    K.g.Dom ((D).act.J x).inv 1 := by
  have size : K.g.Dom ((D).act.depth x)⁻¹ 1 := by
    have eq := h.success.input.base
    have host : K.g.Dom ((W).host.depth x)⁻¹ 1 := by
      change K.g.Dom (j.N * (P).d x)⁻¹ 1
      dominance only [deep, h.N_cost]
    refine host.congr ?_
    evt [hx, eq] with hx g
    exact congrArg Inv.inv (g.depth _ hx).symm
  obtain ⟨ne, eq⟩ := Ev.and_iff.mp ((h.valid_frame.and hx).mono fun ⟨g, e⟩ =>
    frame_identity _ g.1 _ e)
  have det : K.g.Dom ((D).act.J x).det⁻¹ 1 := by
    dominance only [Ev.const_iff.mp ne, eq, size, (h.frame hx).det, (h.metric hx).det]
  simpa using (h.jac hx deep).mat_inv det

variable {t : ℋ Segment} (runs : Runs (o.panel v s) t)
include runs

lemma geometry {r : ℋ ℝ} (large : K.Lo 0 r) (pos : Ev (0 < r)) :
    ∃ L : ℋ ℝ, K.Bd 0 L ∧ Ev (2 ≤ L ∧ L⁻¹ ≤ r ∧ ∀ x ∈ (P).target,
      ‖(D).act.J x‖ ≤ L ∧ ‖((D).act.J x).inv‖ ≤ L ∧ ‖(D).act.frame x‖ ≤ L) := by
  obtain ⟨u, bound, costs⟩ := Gauge.Dom.uniform (G := K.g)
    (x := fun z => ((D).act.J z, ((D).act.J z).inv, (D).act.frame z)) (a := fun _ => 1)
    (p := fun z => z ∈ (P).target)
    fun z e => (h.jac e (runs.depth z e)).prodMk ((h.inv e (runs.depth z e)).prodMk (h.frame e))
  simp only [Prod.norm_def, abs_one, mul_one, max_le_iff] at costs
  refine ⟨max (max 2 r⁻¹) u, by dominance only [bound, large], ?_⟩
  evt [pos, costs] with p c
  refine ⟨le_max_of_le_left (le_max_left ..), ?_, ?_⟩
  · simpa using one_div_le_one_div_of_le (inv_pos.mpr p)
      (le_max_of_le_left (le_max_right 2 r⁻¹) (c := u))
  intro z hz
  obtain ⟨a, b, d⟩ := c.2 z hz
  exact ⟨le_max_of_le_right a, le_max_of_le_right b, le_max_of_le_right d⟩

lemma clock :
    Ev (∀ x ∈ (P).target, t.clock ((D).act.y x) = x 1 + t.μ 1) := by
  evt [runs.clock, h.success.in_place] with g e
  intro z hz
  change t.clock ((P).host.y ((M).shift z)) = _
  rw [g.2.2 _ (e.inside z hz), show (M).shift z 1 = z 1 from congrFun (e.line z hz) 0]

lemma track :
    Ev (∀ u ∈ Icc t.lo t.hi, dist ((D).act.y (t.center u)) (t.l.pt u) ≤ Loft.tolerance) := by
  refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => ?_
  have hz : Ev (t.center u ∈ (P).target) := by
    obtain ⟨_, _, room⟩ := runs.room
    evt [hu, room] with e r
    exact r.2 _ e (Metric.mem_closedBall_self r.1.le)
  have bound : K.g.Dom ((D).act.y (t.center u) - t.l.pt u) shutter :=
    ((h.close hz).add (runs.track u hu)).congr (.all (sub_add_sub_cancel ..))
  simp only [dist_eq_norm, Loft.tolerance]
  dominance only [bound]

omit h [Ladder] in
lemma time (a : ℝ) :
    Ev (a * (4 + (t.clock (t.l.pt t.hi) - t.clock (t.l.pt t.lo))) ≤ Real.log H.val) := by
  have c : Cv (4 / Real.log H.val) 0 :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (tendsto_atTop.2 H.large))
  have v := ((c.add runs.time).const_mul a).eventually (ge_mem_nhds (show a*(0+0) < 1 by simp))
  refine Ev.mono v ?_
  intro _ g
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ (Real.log_pos H.one_lt), one_mul] at g
  exact g

omit runs

lemma loft (t : ℋ Segment) (runs : Runs P t) (job : j = .sweep ∨ j = .narrow)
    (d : Ev (v.dummy = false)) (ps : List Rough.Probe) (N : ℕ) :
    Sweep.Single R t.l t.clock t.lo t.hi ps N := by
  obtain ⟨A, a2, low⟩ := h.low job ps
  obtain ⟨r, large, room⟩ := runs.room
  obtain ⟨L, bd, cost⟩ := h.geometry runs large (room.mono (·.1))
  let loft : ℋ Loft := ⟨(D).act, radius W, t.μ, A, L⟩
  have sub : Ev (loft.tests t.l t.clock t.lo t.hi ⊆ (P).target) := by
    evt [room, cost] with rm c
    rintro z ⟨u, hu, ne⟩
    exact rm.2 u hu (ne.trans c.2.1)
  refine ⟨loft, ?_, bd, ?_⟩
  · have atPoint : Ev (∀ x ∈ (P).target, Loft.At ps t.clock loft x) := by
      refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun e => ?_
      evt [e, h.clock runs, cost, low, h.screen_low e 0, h.screen_low e 1] with hx clk g low e0 e1
      obtain ⟨y, i, f⟩ := g.2.2 x hx
      exact ⟨hx, clk x hx, y, i, f, by intro j; fin_cases j <;> assumption, low x hx⟩
    evt [d, h.valid_frame, runs.clock, cost, h.track runs, sub, atPoint, time runs (A ^ N)] with
      d valid clk g trk inc pt tm
    exact ⟨valid.1, ite_eq_right (by simp [d]), rfl, a2, g.1, tm, clk.1, clk.2.1, trk,
      fun _ e => pt _ (inc e)⟩
  · intro k
    evt [h.coarse_deck (by rcases job with rfl | rfl <;> rfl) k, sub] with c inc
    intro z hz
    rcases job with rfl | rfl <;> exact c z (inc hz)

/-! ## Conclusion -/

lemma result : Result o v s where
  toSuccess := h.success
  short := h.short
  fast := ⟨h.scale, h.width.1⟩
  transfer := h.transfer
  coarse := h.coarse_deck
  close _ := h.close
  loft job d t runs := h.loft t runs job d

end Shift

end Assembly
end

-- end internal

public theorem assembly :
    Usually (∀ (R : Region) (j : Task), ∃ o : Office R j, Valid o) := /-impl-/ by
  refine Assembly.days.mono ?_
  rintro _ ⟨lad, day⟩ region task
  obtain ⟨office, g⟩ := day region task
  exact ⟨office, g.toPaid, g.ambient, fun _ _ prep => Assembly.Shift.result ⟨prep, g⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
