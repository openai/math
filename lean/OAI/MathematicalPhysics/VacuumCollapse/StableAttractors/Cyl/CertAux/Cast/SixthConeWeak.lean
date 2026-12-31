module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast.SixthConeCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeRideCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagFast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.HJ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Passing the finite-time radial envelope criterion

On the reference graph, we have strict contraction between durations;
the key is to transfer *derivative* estimates for winning bids near
the graph. Extremality and full projection of the propagated vertical
give alignment (sign by freezing). So the rise formula from Cast
transfers the radial slopes, even though we don't compare raw flow
derivatives.

Main result: `criterion`, for a periodic comparison which can freeze
around any time.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast

set_option autoImplicit false

open scoped EO

open Set Filter Topology Ray

section
variable {s : Side} {k : ℕ∞} {A : Cast s} {p : X 3}

abbrev plane (A : Cast s) (p : X 3) (z : Lot) :=
  prop A.g (z.1 0) (date s z) (start z.1 p) vertPlane

lemma SetUp.align (sA : A.SetUp k) {z : Lot} (hz : Ready z) (hp : A.Wins p z)
    (hr : Projects 2 (A.plane p z)) (pos : 0 < A.odds p z) :
    A.Aligned p z := by
  have r := sA.toss_unit hz hp.1
  refine ⟨pos, of_orthogonal r.ne fun w hw => ?_⟩
  change w ∈ ortho (A.mom p z) at hw
  have be : baseSpace (A.plane p z) = ortho (A.mom p z) :=
    (lag_prop r.flows (lag_vert _)).baseSpace_eq r.ne hr
  rw [← be] at hw
  -- So w is realized as position variation from a momentum variation q.
  obtain ⟨_, ⟨⟨v, q⟩, hv, rfl⟩, rfl⟩ := hw
  obtain rfl : v = 0 := hv
  -- Test against the terminal payoff gradient. Get zero by stationarity.
  have m := (((Moves.const p q z.1.tail).pair (.id ..)).trans
    (.of_diff r.flows.differentiableAt)).fst
  have e := (((Moves.const p q (date s z)).cons m).trans (sA.depth_moves r.tip_mem _)).velocity
  change fderiv ℝ (fun p => A.bid p z) p q = _ at e
  rw [sA.station hz hp] at e
  rw [aim_dot]
  exact mul_eq_zero_of_right _ e.symm

end

/-! ## Freezing onto graph -/

variable {s : Side}

structure Freeze (A : ℋ (Cast s)) (B : ℋ ℝ) (A₀ : Cast s) : Prop
    extends View univ A B A₀ where
  stage : A₀.SetUp 1
  rays : ∃ c : ℋ Corr, Ev (Corr.Regular 1 c) ∧
    WeakCmp A.g c B A₀.g (horSet s A₀.h)

-- Also specify a starting point limiting to the graph,
-- and a duration limiting to a strictly positive one.

structure Sample (A : ℋ (Cast s)) (B : ℋ ℝ) (A₀ : Cast s) (z : ℋ Lot) (z₀ : Lot) : Prop
    extends Freeze A B A₀ where
  sound : Ev (A.SetUp 1)
  fits : Fits univ B z.1 z₀.1
  graph : A₀.gap z₀.1 = 0
  duration : Cv z.2 z₀.2
  pos : 0 < z₀.2

variable {A : ℋ (Cast s)} {B : ℋ ℝ} {A₀ : Cast s}
  {x : ℋ (X 4)} {x₀ : X 4} {p : ℋ (X 3)}

namespace Sample

variable {z : ℋ Lot} {z₀ : Lot} (w : Sample A B A₀ z z₀)
include w

lemma ready : Ev (Ready z) :=
  w.fits.inside.and ((cvLt (cvK 0) w.duration w.pos).mono fun p => p.le)

lemma ref : Ready z₀ := (w.stage.fresh w.graph w.pos).ready

lemma date_cv : Cv (date s z - B) (date s z₀) :=
  Cv.congr_ev (w.fits.time.add ((cvK s.sign).mul w.duration)) (.all (sub_add_eq_add_sub ..))

lemma toss (hp : Ev (p ∈ shell 3)) : Ev (A.Toss p z) := by
  evt [w.sound, w.ready, hp] with h r m
  exact h.toss_unit r m

lemma tip_cv {q : X 3} (hp : Ev (p ∈ shell 3)) (hq : q ∈ shell 3) (cp : Cv p q) :
    Fits univ B (A.tip p z) (A₀.tip q z₀) ∧
      Cv (A.mom p z) (A₀.mom q z₀) := by
  obtain ⟨_, _, r⟩ := w.rays
  have e := w.toss hp
  have b : Cv (start z.1 p) (start z₀.1 q) := w.fits.tail.prodMk_nhds cp
  have c := (r.segment_full w.fits.time w.date_cv b (ne_zero_of_mem_shell hq) e).2.1
  exact ⟨⟨at_cons w.date_cv c.fst_nhds, .all trivial, e.mono fun u => u.tip_mem⟩, c.snd_nhds⟩

lemma winner_cv (hp : Ev (A.Wins p z)) : Cv p (A₀.gen z₀.1) := by
  obtain ⟨q, hq, cp⟩ := (w.stage.wins_cv w.ref w.sound w.ready
    (fun _ h _ g c => w.value (w.tip_cv h g c).1) hp).1
  exact w.stage.win_gen w.graph w.pos hq ▸ cp

/-- Full rank on generator (disconjugacy) transfers using ray comparison. -/
lemma projects (hp : Ev (A.Wins p z)) : Ev (Projects 2 (A.plane p z)) := by
  have hm := w.stage.gen_mem w.graph
  have hn := w.stage.gen_hor w.graph
  have hh := w.stage.hor₂
  have hg := w.stage.good₂
  have ne : z₀.1 0 ≠ date s z₀ := by simp [date, s.sign_ne, w.pos.ne']
  obtain ⟨_, c, r⟩ := w.rays
  have b : Cv (start z.1 p) (start z₀.1 (A₀.gen z₀.1)) :=
    w.fits.tail.prodMk_nhds (w.winner_cv hp)
  refine r.vertical_projects c w.fits.time b (ne_zero_of_mem_shell hm) w.date_cv
    (w.toss (hp.mono fun h => h.1)) (fun t _ => hh.dflow_mem hg ?_ t) (hh.gen_disjoint hg hn ne)
  change (_, start _ (ang _)) ∈ _
  rwa [ang_of_mem hm]

/-- Alignment and rise transfer for every winner. -/
lemma transfer (hp : Ev (A.Wins p z)) :
    Ev (A.Aligned p z) ∧ Cv (riseOf (A.bid p) z) (riseOf (A₀.bid (A₀.gen z₀.1)) z₀) := by
  have cp := w.winner_cv hp
  obtain ⟨f, cm⟩ := w.tip_cv (hp.mono fun h => h.1) (w.stage.gen_mem w.graph) cp
  have r := w.stage.gen_toss w.graph
  have a := w.stage.gen_aligned w.graph
  have d := (current_jet (k := 0) s (w.cmp f)).val.post X.continuous_tail.continuousAt
  have o : Cv (A.odds p z) (A₀.odds (A₀.gen z₀.1) z₀) :=
    (cv_dot d cm).div (cv_dot cm cm) (dotProduct_self_eq_zero.not.mpr r.ne)
  have u : Ev (A.Aligned p z) := by
    evt [w.sound, w.ready, hp, w.projects hp, cvLt (cvK 0) o a.1] with h rd g j pos
    exact h.align rd g j pos
  refine ⟨u, ?_⟩
  rw [w.stage.rise_formula r a]
  refine Cv.congr_ev (o.mul ((cvK _).mul (cv_dot cp
    (w.fits.tail.post (continuousAt_ang (w.stage.tail w.graph)))))) ?_
  evt [w.sound, w.ready, hp, u] with h r g b
  exact (h.rise_formula (h.toss_unit r g.1) b).symm

end Sample

/-! ## Passing the criterion of Cast -/

variable {m : ℋ ℝ}

namespace Freeze
variable (w : Freeze A B A₀) (sound : Ev (A.SetUp 1)) (f : Fits univ B x x₀)
include w sound f

-- For starts limiting to graph all the winner tests pass
-- with infinitesimal margin, thanks to strict margins in the limit.

lemma sharp (hm : Tiny m) (he : A₀.gap x₀ = 0) :
    Ev (A.Sharp m x) := by
  obtain ⟨_, c⟩ := w.cert₀
  have samp {t : ℋ ℝ} {t₀ : ℝ} (ct : Cv t t₀) (pt : 0 < t₀) :
      Sample A B A₀ (x, t) (x₀, t₀) := ⟨w, sound, f, he, ct, pt⟩
  refine Ev.and (Ev.forall_imp.mpr fun t ht => Ev.forall_imp.mpr fun p hp => ?_)
    (Ev.forall_iff.mpr fun p => Ev.forall_iff.mpr fun q =>
      Ev.imp_iff.mpr fun hp => Ev.imp_iff.mpr fun hq => ?_)
  · obtain ⟨t₀, ht₀, ct⟩ := exists_cv_mem isCompact_Icc ht
    obtain ⟨a, b⟩ := (samp ct (long_pos ht₀)).transfer hp
    have d := w.out_cv f (w.stage.inside he).1
    have lo := cvLt hm.cv b (w.stage.rise_gen (z := (x₀, t₀)) he)
    have hi := cvLt b (d.sub hm.cv)
      (by rw [sub_zero]; exact w.stage.rise_lt c he (long_pos ht₀))
    evt [a, lo, hi]
    exact ⟨a, lo.le, hi.le⟩
  · have u := ((samp (cvK 1) one_pos).transfer hp).2
    have v := ((samp (cvK 2) zero_lt_two).transfer hq).2
    exact (cvLt hm.cv (u.sub v) (sub_pos.mpr
      (w.stage.contraction c he zero_le_one one_lt_two))).mono fun h => h.le

lemma test (hm : Tiny m) : Ev (A.Test m x) := by
  have abs {u v : ℋ ℝ} (h : Tracks u v) : Ev (m * |u| ≤ |v|) := by
    evt [hm.pos, hm.abs_le h.cost] with p l
    exact (le_inv_mul_iff₀ p).mp l
  have t := w.track f
  refine Ev.and (Ev.imp_iff.mpr (w.slope f hm)) (Ev.and (abs t.symm) (Ev.and (abs t) ?_))
  exact Ev.imp_iff.mpr fun h => w.sharp sound f hm (w.graph f (squeeze_zero_norm' h hm.cv))

end Freeze

variable {k : ℕ} {L : ℋ ℝ} (hk : 2 ≤ k)
  (hg : Ev (GoodSide ((k : ℕ∞) + 1) s A.g))
  (hh : Ev (IsHorizon k s A.g univ A.h))
  (pin : Ev (Pin k univ A.h A.f))
  (e : CanFreeze (Freeze A))
include hk hg hh pin e

lemma sound : Ev (A.SetUp k) := by
  have lo : 2 ≤ (k : ℕ∞) := by enat_omega
  have h : Ev (∀ x ∈ tube 1,
      ((A.depth x < 0 ↔ A.gap x < 0) ∧ (A.depth x = 0 ↔ A.gap x = 0)) ∧
      (A.gap x = 0 → 0 < A.slope x)) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨_, _, _, w, f⟩ := e.point hx
    refine Ev.and ((w.track f).signs.mono fun h => h.symm) (Ev.imp_iff.mpr fun he => ?_)
    have g := w.graph f ((cvK 0).congr_ev (he.mono fun h => h.symm))
    exact cvLt (cvK 0) (w.out_cv f (w.stage.inside g).1) (w.stage.pos _ g)
  evt [hg, hh, pin, h] with g a p s
  exact ⟨by enat_omega, g, by rwa [sup_eq_left.mpr lo], p, fun x hx => (s x hx).1,
    fun x he => (s x (a.graph_mem trivial he)).2 he⟩

lemma criterion (per : Ev (A.Period L)) : Ev (∃ m, A.Criterion k L m) := by
  have so := sound hk hg hh pin e
  have so₁ : Ev (A.SetUp 1) := so.mono fun h =>
    ⟨le_rfl, h.good₂, h.hor₂, h.pin.lower h.one, h.signs, h.pos⟩
  -- First standardize a band width and margin.
  obtain ⟨m, mp, test⟩ := standardize
    (fun m => m ≤ 0.05 ∧ ∀ x ∈ tube 1, A.Test m x) (by
      refine fun d hd => Ev.and ((hd.small (by norm_num)).mono fun h => h.le)
        (Ev.forall_imp.mpr fun x hx => ?_)
      obtain ⟨_, _, _, w, f⟩ := e.point hx
      exact w.test so₁ f hd)
  -- Now we can freeze off the graph for depths ≥ m²/2.
  obtain ⟨c, cp, speed⟩ := standardize
    (fun c => ∀ x ∈ tube 1, m^2/2 ≤ A.depth x → A.Speed c x) (by
      refine fun d hd => Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun h => ?_
      obtain ⟨_, _, _, w, f⟩ := e.point hx
      obtain ⟨_, hc⟩ := w.cert₀
      have pos : 0 < m^2/2 := by positivity
      have v := pos.trans_le (cvLe (cvK _) (w.value f) h)
      exact w.speed f hd ((hc.gt trivial f.ref).mp (sub_pos.mp v)))
  evt [so, test, speed, per] with h t u p
  exact ⟨m, h, hk, p, mp, t.1, t.2, c, cp, u⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast
