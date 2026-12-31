module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.LiftPrices
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI

/-!
# Ledger prices on straight panels

Common bounds used for venue construction and for assembly.
Given the `March` assumptions, we have price margins at hand.
The panel is then poised (`pave`) as soon as we provide off-width
compatibility of the two metrics in the straight chart.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Assembly

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section
open scoped Dominance Price

open Ep (K H rates rimWidth shutter waist)
open Warp Sheaf Opt.Frame Set ER Wedge Filter
open scoped Accelerate

variable [Epoch]

section
variable (R : Region) (j : Task) [Ladder]

lemma light_ok : Ev (1 < light R) ∧ ¬ K.Bd 0 (light R) ∧ K.g.Dom (light R) (Lift.loss R) := by
  cases R <;>
    simp only [light, reduceCtorEq, ↓reduceIte, Lift.loss, Region.soft, Region.mesh,
      Region.base] <;>
    exact ⟨by dominance, by dominance, by dominance⟩

lemma loss_ok : Ev (1 < Lift.loss R) ∧
    K.g.Dom ((Lift.loss R) ^ (10^70 : ℝ)) H.val := by
  cases R <;>
    simp only [Lift.loss, Region.soft, Region.mesh, Region.base] <;>
    exact ⟨by dominance, by dominance⟩

lemma heavy_ok : Ev (1 < j.heavy) ∧ K.Modt j.heavy ∧
    K.g.Dom (H.val ^ (100 : ℝ)) j.heavy := by
  unfold Task.heavy; split <;>
    exact ⟨by dominance, by dominance, by dominance⟩

end

variable {R : Region} {j : Task}

structure Weather : Prop where
  rim : K.Mag 0 rimWidth ∧ Ev (1 ≤ rimWidth)
  alpha (i : Fin 2) : 0 < αs rates i ∧ αs rates i < 0.5
  kappa : 0 < rates.κ

omit [Epoch] in
lemma weather : Usually Weather := by
  refine Usually.mono (ladder.and <| Ep.rims.and Ep.rates_good) ?_
  rintro _ ⟨lad, rim, g⟩
  refine ⟨⟨rim.widthMag, rim.widthPos⟩, fun i => ?_, g.pos⟩
  have h : |αs rates i - Ep.α| < Ep.α ^ 3 := g.near i
  obtain ⟨a, b⟩ := abs_lt.mp h
  constructor <;> price

structure Post (o : Office R j) : Prop extends Weather, Paid R j o.B where
  ambient : Ambient R j o.B

/-- Straight panel assumptions common to both stages: the venue
proof (working from aperture estimates) and the office proof
(working with a prepared request). -/
structure March (o : Office R j) (v : ℋ Site) (s : ℋ Shape) : Prop extends
    Post o, Fits R j v.a s o.B, Extended (o.panel v s), Quality v

omit [Epoch] in
lemma k_min (j : Task) : 25 ≤ j.k := by
  unfold Task.k; split <;> simp

omit [Epoch] in
lemma split_dummy (v : ℋ Site) : Ev (v.dummy = false) ∨ Ev (v.dummy = true) :=
  Ev.or_iff.mp (.all (by intro _; cases v.dummy <;> simp))

variable [Ladder] {o : Office R j} {v : ℋ Site} {s : ℋ Shape} {x : ℋ (X 4)}

local notation "P" => (Office.panel o v s)
local notation "B" => (Office.B o)
local notation "J" => (Ledger.loss (Office.B o))

namespace March

variable (h : March o v s)
include h

section
omit [Ladder]

lemma chart : Charted R j v.a s B P :=
  h.ambient.chart _ _ _ _ _ _ h.toFits

lemma eventual_dom : ∃ z : ℋ (X 4), Ev (z ∈ (P).dom) :=
  Ev.exists_iff.mp h.nonempty

lemma heavy : K.g.Dom j.heavy (J .coarse 0) :=
  .congr .refl h.coarse

lemma light_fee : K.g.Dom (Front.light R) (J .sharp 0) :=
  .congr .refl h.sharp

lemma N_cost : K.Mag 0 j.N ∧ Ev (1 ≤ j.N) := by
  unfold Task.N; split
  · exact h.rim
  · exact ⟨by dominance only, .all le_rfl⟩

end

omit [Ladder] in
lemma waist_prices :
    Ev (0 < (P).ℓ) ∧ K.g.Dom (P).ℓ⁻¹ H.val ∧ K.g.Dom ((P).ℓ * √H.val) 1 := by
  change Ev (0 < v.ℓ) ∧ K.g.Dom v.ℓ⁻¹ H.val ∧ K.g.Dom (v.ℓ * √H.val) 1
  rcases Ev.or_iff.mp h.scale with e | e
  all_goals
    exact ⟨e.mono (by intro _ eq; rw [eq]; unfold waist; exact Real.rpow_pos_of_pos H.pos _),
      by dominance only [e], by dominance only [e]⟩

lemma margin : K.g.Dom ((Lift.loss R) ^ (10^50 : ℝ) * (P).ℓ) 1 := by
  dominance only [h.waist_prices, loss_ok R]

lemma phase_ok :
    Ev (0 < (P).Ω) ∧ K.g.Dom ((P).Ω * (P).ℓ ^ 2) 1 ∧
    K.g.Dom ((P).Ω * (P).ℓ ^ 2)⁻¹ (Lift.loss R) := by
  have budget : K.g.Dom Ep.diffB (Lift.loss R) := by
    cases R <;> simp only [Lift.loss, Region.soft, Region.mesh, Region.base] <;> dominance
  have hp : Ev (0 < v.ℓ) := h.waist_prices.1
  change Ev (0 < v.Ω) ∧ K.g.Dom (v.Ω*v.ℓ^2) 1 ∧ K.g.Dom (v.Ω*v.ℓ^2)⁻¹ (Lift.loss R)
  unfold Site.Ω
  refine ⟨?_, ?_, ?_⟩
  · evt [hp, h.label.2] with hp hn
    exact div_pos hn (mul_pos (Real.rpow_pos_of_pos H.pos _) (by positivity))
  all_goals dominance only [hp, h.label, budget]

/-! ## Transverse scales and depth inside the service domain -/

section
omit [Ladder]

omit h in
lemma d_pos (job : Task) (a t : ℋ ℝ) : Ev (0 < job.d a t) := by
  unfold Task.d; split
  · exact .all (Real.exp_pos _)
  · exact .all zero_lt_one

lemma ti_pos : Ev (∀ t i, 0 < j.ti v.a t i) := by
  refine Ev.forall_iff.mpr fun t => ?_
  unfold Task.ti
  split
  · evt [h.N_cost.2, d_pos j v.a t] with hn dp
    have : 0 < j.N := zero_lt_one.trans_le hn
    intro; positivity
  · exact Ev.all fun _ => zero_lt_one

lemma T_pos :
    Ev (∀ i, 0 < (P).χ i) ∧ Ev (∀ t i, 0 < (P).T t i) := by
  change Ev (∀ i, 0 < j.χ v.a s i) ∧ Ev (∀ t i, 0 < j.T v.a s t i)
  unfold Task.χ Task.T
  split
  · exact ⟨h.ti_pos.mono (fun e => e _), .all fun _ _ => zero_lt_one⟩
  · exact ⟨.all fun _ => zero_lt_one, h.ti_pos.mono (fun e t => e _)⟩

omit h in
lemma T_smooth (j : Task) [Cur] (a s) :
    ContDiff ℝ (⊤ : ℕ∞) (j.T a s) := by
  unfold Task.T Task.ti Task.d
  split
  · exact contDiff_const
  split
  · unfold Wedge.depth
    apply contDiff_pi.mpr
    intro i
    simp_rw [← Real.exp_mul]
    fun_prop
  · exact contDiff_const

lemma d_shape :
    Ev ((∀ z, 0 < (P).d z) ∧ (∀ z y, z 1 ≤ y 1 → (P).d z ≤ (P).d y)) := by
  change Ev ((∀ z, 0 < j.gain v.a s z) ∧
    (∀ z y, z 1 ≤ y 1 → j.gain v.a s z ≤ j.gain v.a s y))
  unfold Task.gain Task.d
  split
  · unfold Wedge.depth
    refine .all ⟨fun _ => Real.exp_pos _, fun z y e => Real.exp_le_exp.mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [e]) h.kappa.le
  · exact .all ⟨fun _ => zero_lt_one, fun _ _ _ => le_rfl⟩

lemma d_eq (hx : Ev (x ∈ (P).dom)) : Ev (j.d v.a (s.q x 0) = (P).d x) := by
  by_cases hj : j = .sweep
  · subst j; exact .all rfl
  evt [hx, h.shape] with hz a
  rw [a.clock x hz hj]; rfl

lemma d_cost (hx : Ev (x ∈ (P).dom)) :
    Ev (0 < (P).d x) ∧ K.g.Dom ((P).d x) 1 ∧ K.g.Dom ((P).d x)⁻¹ j.heavy := by
  have pl := h.place x hx
  have eq := h.d_eq hx
  refine ⟨h.d_shape.mono (fun e => e.1 x), ?_,
    pl.depth.congr (eq.mono fun a => congrArg Inv.inv a)⟩
  refine Gauge.Dom.congr ?_ eq
  by_cases ht : j.tail = true
  · have hp := ((pl.deep ht).2.1 0).dom
    simp only [pow_zero, mul_one] at hp
    exact hp.of_ordinary
  · simp only [Task.d, ite_eq_right ht]; exact Gauge.Dom.refl (a := (1 : ℋ ℝ))

omit h in
lemma d_near (job : Task) (a : ℋ ℝ) {t u : ℋ ℝ}
    (hu : job.tail → ordinary.Dom (t-u) 1) :
    K.g.Dom (job.d a t) (job.d a u) ∧ K.g.Dom (job.d a u) (job.d a t) := by
  unfold Task.d
  split
  case isFalse => exact ⟨.refl, .refl⟩
  obtain ⟨_, hb⟩ := (hu ‹_›).exists_cv
  have small : ordinary.Dom (Real.exp (rates.κ * (t-u))) 1 :=
    Cv.dom (hb.const_mul _).rexp
  have big : ordinary.Dom (Real.exp (rates.κ * (t-u)))⁻¹ 1 :=
    Cv.dom ((hb.const_mul _).rexp.inv₀ (Real.exp_ne_zero _))
  have eq : Ev (depth rates a t =
      depth rates a u * Real.exp (rates.κ * (t-u))) := by
    unfold Wedge.depth; exact .all (by intro _; rw [← Real.exp_add]; ring_nf)
  have pos : Ev (0 < Real.exp (rates.κ * (t-u))) := .all (Real.exp_pos _)
  constructor <;> dominance only [eq, pos, small, big]

lemma lag (hq : j.quick) (hx : Ev (x ∈ (P).dom)) :
    K.g.Dom ((P).d x) (j.d v.a s.lag) ∧ K.g.Dom (j.d v.a s.lag) ((P).d x) := by
  change K.g.Dom (j.d v.a (s.lag+x 1)) _ ∧ K.g.Dom _ (j.d v.a (s.lag+x 1))
  apply d_near; intro q
  simpa only [add_sub_cancel_left] using
    (h.builds x hx).quick (by cases j <;> first | contradiction | rfl)

lemma ti (hx : Ev (x ∈ (P).dom)) (i) (t : ℋ ℝ)
    (cmp : K.g.Dom ((P).d x) (j.d v.a t) ∧ K.g.Dom (j.d v.a t) ((P).d x)) :
    K.g.Dom ((P).d x) (j.ti v.a t i) ∧ K.g.Dom (j.ti v.a t i) 1 ∧
    K.g.Dom (j.ti v.a t i) ((P).d x ^ (0.5 - αs rates i)) := by
  unfold Task.ti
  split
  · refine ⟨?_, ?_, ?_⟩ <;>
      dominance only [cmp, d_pos j v.a t, h.d_cost hx, h.alpha i, h.N_cost]
  · have e : Ev (j.d v.a t = 1) := by simp [Task.d, ‹¬ _›]
    simp only [Pi.one_apply]
    exact ⟨(h.d_cost hx).2.1, .refl, by dominance only [e, cmp, h.d_cost hx]⟩

/-- Depth budget. In quick tasks T is trivial and χ uses the
reference time, comparable in depth throughout the panel. In
long tasks χ is trivial and T uses the running time. -/
lemma gain (hx : Ev (x ∈ (P).dom)) (i) :
    (K.g.Dom ((P).d x) ((P).χ i * (P).T (x 1) i) ∧
     K.g.Dom ((P).χ i * (P).T (x 1) i) ((P).d x ^ (0.5 - αs rates i))) ∧
    K.g.Dom ((P).χ i) 1 ∧ K.g.Dom ((P).T (x 1) i) 1 := by
  change (K.g.Dom _ (j.χ v.a s i * j.T v.a s (x 1) i) ∧
          K.g.Dom (j.χ v.a s i * j.T v.a s (x 1) i) _) ∧
    K.g.Dom (j.χ v.a s i) 1 ∧ K.g.Dom (j.T v.a s (x 1) i) 1
  unfold Task.χ Task.T
  split
  · have e := h.ti hx i _ (h.lag ‹_› hx)
    simp only [Pi.one_apply, mul_one]
    exact ⟨⟨e.1, e.2.2⟩, e.2.1, .refl⟩
  · have e := h.ti hx i (s.lag+x 1) ⟨.refl, .refl⟩
    simp only [Pi.one_apply, one_mul]
    exact ⟨⟨e.1, e.2.2⟩, .refl, e.2.1⟩

lemma T_one (hq : (B).full) : Ev ((P).T = 1) := by
  rw [h.full] at hq
  change Ev (j.T v.a s = 1)
  simp [Task.T, hq]

end

/-! ## Getting to a poised panel -/

lemma pave (off : Ev (∀ z ∈ (P).dom, (P).w < |z 0| →
      (P).act.g ((P).host.y z) = (P).host.g ((P).host.y z))) :
    Lift.SetUp B R P where
  toFees := h.toFees
  valid := by
    have ell : Ev (0 < (P).ℓ ∧ (P).ℓ ≤ 1) := by
      refine h.waist_prices.1.and ?_
      dominance only [h.waist_prices]
    have rp : Ev (1 ≤ (P).R) := (h.large .sharp 980).1
    evt [h.chart.host, h.chart.act, h.chart.flat, off, h.open_target, h.convex, h.start, h.fits,
      h.d_shape, h.T_pos.1, h.T_pos.2, ell, rp, h.phase_ok.1] with
      host act flat off op cv st fs dp cp tp el r om
    exact ⟨host, act, ⟨rfl, rfl, rfl, rfl, rfl⟩,
      fun z y eq => by
        change j.depth v.a s z = j.depth v.a s y
        unfold Task.depth Task.gain; rw [eq],
      flat, fun z _ => ⟨(March.T_smooth j v.a s).contDiffAt, tp _, dp.1 z⟩,
      ⟨el.1, el.2, r, om, cp⟩, off, op, cv, st, fs⟩
  r := by
    change ¬ K.g.Dom (J .sharp 980) 1
    dominance only [h.large .sharp 980]
  reserve := .refl
  duration z hz := by dominance only [h.duration z hz]
  phase := h.phase_ok.2.1.trans ((B).paid _ _)
  rough _ hz := (h.d_cost hz).2.2.trans (h.heavy.trans ((B).growth _ (by decide)))
  short z _ hq i := by
    have eq : Ev ((unit P i z)⁻¹ = 1) := by
      evt [h.T_one hq] with t
      unfold unit; rw [t]
      fin_cases i <;> exact inv_one
    dominance only [eq]
  gain _ hz := ⟨(h.d_cost hz).2.1, fun i => ⟨(h.gain hz i).1.1, (h.gain hz i).2⟩⟩
  prior z y _ hy := by
    have lt : Ev ((P).d y ≤ (P).d z) := by
      evt [hy, h.d_shape] with e d
      exact d.2 y z e.1.2
    dominance only [lt, h.d_shape.mono (fun e => e.1 y)]
  base z hz := (h.chart.base z hz).1
  same_rate := .all rfl
  margin := h.margin
  waist := by dominance only [h.waist_prices]

end March

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Assembly
