module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.SixthConeStrong
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay

/-!
# Finite-time envelopes of a trial radial certificate

For the weak-comparison radial certificate proof, in place of optimizing over
causal controls, we optimize just over rays. On maximizing rays near the
horizon we will arrange that the terminal spatial certificate differential
is aligned with the terminal ray momentum. The contact identity then gives
the requisite dynamic inequality for the value function; we won't need
optimal control theory.

Here we develop the construction at a fixed metric, including exact
regularity at the horizon (used later in smoothing the envelope).

`SetUp` packages the background assumptions here;
`Criterion` below is the quantitative hypothesis we'll ultimately
need, including alignment.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped EO

open Set Filter Topology Ray

variable {s : Side} {k : ℕ∞} {A : Cast s} {x : X 4} {p : X 3} {t : ℝ}

/-- Bidding problem (start event, duration). -/
abbrev Lot := X 4 × ℝ
abbrev Cash := Lot → ℝ
abbrev riseOf (w : Cash) (z : Lot) := fderiv ℝ w z (radial z.1, 0)
abbrev Ready (z : Lot) := z.1 ∈ tube 1 ∧ 0 ≤ z.2
abbrev Fresh (z : Lot) := rad z.1 < 1 ∧ 0 < z.2
abbrev start (x : X 4) (p : X 3) : Phase 3 := (X.tail x, p)
abbrev date (s : Side) (z : Lot) := z.1 0 + s.sign * z.2

section
variable (A : Cast s)

abbrev aim (x : X 4) := X.tail (current s A.f x)

structure SetUp (k : ℕ∞) : Prop where
  one : 1 ≤ k
  good : GoodSide (k + 1) s A.g
  hor : IsHorizon (max k 2) s A.g univ A.h
  pin : Pin k univ A.h A.f
  signs (x : X 4) : x ∈ tube 1 →
    (A.depth x < 0 ↔ A.gap x < 0) ∧ (A.depth x = 0 ↔ A.gap x = 0)
  pos (x : X 4) : A.gap x = 0 → 0 < A.slope x

abbrev Toss (p : X 3) (z : Lot) :=
  Segment A.g (z.1 0) (date s z) (start z.1 p) (tube 1)

abbrev land (p : X 3) (z : Lot) := flow A.g 0 (z.1 0) (date s z) (start z.1 p)
abbrev tip (p : X 3) (z : Lot) := event (date s z) (A.land p z)
abbrev mom (p : X 3) (z : Lot) := (A.land p z).2
abbrev bid (p : X 3) : Cash := fun z => A.depth (A.tip p z)

def value : Cash := fun z => sSup ((fun p => A.bid p z) '' shell 3)
abbrev Wins (p : X 3) (z : Lot) := p ∈ shell 3 ∧ A.bid p z = A.value z

/-- Projection coefficient of the signed payoff gradient onto the
endpoint momentum. -/
abbrev odds (p : X 3) (z : Lot) :=
  (A.aim (A.tip p z) ⬝ᵥ A.mom p z) / (A.mom p z ⬝ᵥ A.mom p z)

def Aligned (p : X 3) (z : Lot) :=
  0 < A.odds p z ∧ A.aim (A.tip p z) = A.odds p z • A.mom p z

end

variable {z : Lot}

lemma Fresh.ready (hz : Fresh z) : Ready z := ⟨hz.1.le, hz.2.le⟩

lemma Fresh.near (hz : Fresh z) : ∀ᶠ w in 𝓝 z, Fresh w :=
  ((continuous_rad.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hz.1)).and
    (continuous_snd.continuousAt.eventually (lt_mem_nhds hz.2))

lemma at_start (x : X 4) (p : X 3) : event (x 0) (start x p) = x := X.cons_tail x

lemma tip_time (A : Cast s) (p : X 3) (z : Lot) : A.tip p z 0 = date s z := X.cons_zero _ _

lemma signed_date (s : Side) (z : Lot) : s.sign * (date s z - z.1 0) = z.2 := by
  rw [date, add_sub_cancel_left, s.sign_cancel]

lemma aim_dot (A : Cast s) (x : X 4) (v : X 3) :
    A.aim x ⬝ᵥ v = s.sign * fderiv ℝ A.f x (X.cons 0 v) := by
  rw [← current_dot, X.dot_tail (current _ _ _), X.cons_zero, mul_zero, zero_add, X.tail_cons]

namespace Toss
variable (r : A.Toss p z)
include r

lemma tip_mem : A.tip p z ∈ tube 1 := r.mem

lemma ne : A.mom p z ≠ 0 := r.flows.good.snd_ne

lemma ang_tip : A.tip (ang p) z = A.tip p z :=
  (congrArg (event (date s z)) r.flows.dflow_dir : _)

lemma reverse_land {a : ℝ} (ha : 0 < a) :
    A.land (a • A.mom p z) (A.tip p z, -z.2) = start z.1 (a • p) := by
  dsimp only [land, date, start]
  rw [tip_time, tip, event, X.tail_cons, date, mul_neg, add_neg_cancel_right]
  exact (r.symm.flows.flow_dil ha).trans (congrArg _ r.flows.flow_symm)

lemma reverse_tip {a : ℝ} (ha : 0 < a) :
    A.tip (a • A.mom p z) (A.tip p z, -z.2) = z.1 := by
  rw [tip, r.reverse_land ha, date]
  dsimp only
  rw [tip_time, date, mul_neg, add_neg_cancel_right, at_start]

lemma contact (q : X 3) (d : Lot) : ∃ w : X 4,
    Moves (fun v => A.tip v.1 v.2) (p, z) (q, d) (A.tip p z) w ∧
    w 0 = date s d ∧
    conormal A.g (date s z) (A.land p z) ⬝ᵥ w =
      conormal A.g (z.1 0) (start z.1 p) ⬝ᵥ d.1 := by
  have i := Moves.id (p, z) (q, d)
  have a := i.snd.fst.apply 0
  have b : Moves (fun v => date s v.2) (p, z) (q, d) _ (date s d) :=
    (a.add ((Moves.const _ _ s.sign).mul i.snd.snd)).change rfl
      (by rw [zero_mul, add_zero])
  have c := (a.pair (b.pair (i.snd.fst.tail.pair i.fst))).trans
    (.of_diff (r.flows.reg.diff le_rfl))
  have e := r.flows.ext_contact (d.1 0) (date s d) (start d.1 q)
  rw [theta_eq, theta_eq, at_start] at e
  exact ⟨_, b.cons c.fst, X.cons_zero _ _, e⟩

end Toss

/-! ## Taking the maximum -/

namespace SetUp
open scoped Est
variable (sA : A.SetUp k)
include sA

lemma good₂ : GoodSide 2 s A.g := sA.good.of_le (by have := sA.one; enat_omega)
lemma hor₂ : IsHorizon 2 s A.g univ A.h := sA.hor.of_le (le_max_right ..)
lemma hor₁ : IsHorizon 1 s A.g univ A.h := sA.hor₂.of_le (by decide)

lemma toss (hz : Ready z) (hp : p ≠ 0) : A.Toss p z :=
  sA.good₂.segment le_rfl hp hz.1 ((signed_date s z).symm ▸ hz.2)

lemma toss_unit (hz : Ready z) (hp : p ∈ shell 3) : A.Toss p z :=
  sA.toss hz (ne_zero_of_mem_shell hp)

lemma reg (hx : x ∈ tube 1) : CAt k A.f x := sA.pin.reg x trivial hx

lemma depth_reg (hx : x ∈ tube 1) : CAt k A.depth x := (sA.reg hx).sub contDiffAt_const

lemma depth_moves (hx : x ∈ tube 1) (v) :
    Moves A.depth x v (A.depth x) (fderiv ℝ A.f x v) :=
  ((Moves.of_diff ((sA.reg hx).diff sA.one)).sub (.const ..)).change rfl (sub_zero _)

lemma land_reg (r : A.Toss p z) : CAt k (fun v => A.land v.1 v.2) (p, z) := by
  have h : CAt k (fun v => (v.2.1 0, date s v.2, start v.2.1 v.1)) (p, z) := by
    unfold date start
    est
  exact CAt.thenPost h (segment_reg r sA.good)

lemma tip_reg (r : A.Toss p z) : CAt k (fun v => A.tip v.1 v.2) (p, z) := by
  have h := sA.land_reg r
  unfold tip event date
  est

lemma bid_reg (r : A.Toss p z) : CAt k (fun v => A.bid v.1 v.2) (p, z) :=
  CAt.thenPost (sA.tip_reg r) (sA.depth_reg r.mem)

lemma at_bid (r : A.Toss p z) : CAt k (A.bid p) z :=
  CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id) (sA.bid_reg r)

lemma max (hz : Ready z) :
    IsGreatest ((fun p => A.bid p z) '' shell 3) (A.value z) := by
  have c : ContinuousOn (fun p => A.bid p z) (shell 3) := fun p hp =>
    (CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const)
      (sA.bid_reg (sA.toss_unit hz hp))).continuousAt.continuousWithinAt
  exact ((isCompact_shell 3).image_of_continuousOn c).isGreatest_sSup
    ((nonempty_shell (by decide)).image _)

lemma winner (hz : Ready z) : ∃ p, A.Wins p z := (sA.max hz).1

lemma bid_le (hz : Ready z) (hp : p ∈ shell 3) : A.bid p z ≤ A.value z :=
  (sA.max hz).2 ⟨p, hp, rfl⟩

/-- Compactness of optimizers under bid convergence. -/
lemma wins_cv (hz : Ready z)
    {B : ℋ (Cast s)} (sB : Ev (B.SetUp k)) {w : ℋ Lot} (hw : Ev (Ready w))
    (limit : ∀ q : ℋ (X 3), Ev (q ∈ shell 3) → ∀ p ∈ shell 3,
      Cv q p → Cv (B.bid q w) (A.bid p z))
    {q : ℋ (X 3)} (h : Ev (B.Wins q w)) :
    (∃ p, A.Wins p z ∧ Cv q p) ∧ Cv (B.value w) (A.value z) := by
  have m := h.mono fun h => h.1
  obtain ⟨p, hp, cp⟩ := exists_cv_mem (isCompact_shell 3) m
  have c := (limit q m p hp cp).congr_ev (h.mono fun h => h.2)
  have e : A.bid p z = A.value z := by
    refine (sA.bid_le hz hp).antisymm ?_
    obtain ⟨n, hn, e⟩ := sA.winner hz
    rw [← e]
    refine cvLe (limit n (.all hn) n hn (cvK n)) c ?_
    evt [sB, hw]
    exact sB.bid_le hw hn
  exact ⟨⟨p, ⟨hp, e⟩, cp⟩, e ▸ c⟩

lemma envelope (hz : Fresh z) (hd : DifferentiableAt ℝ A.value z) (hp : A.Wins p z) :
    fderiv ℝ A.value z = fderiv ℝ (A.bid p) z := by
  have h : IsLocalMax (A.bid p - A.value) z :=
    hz.near.mono fun _ hn => (sub_nonpos.mpr (sA.bid_le hn.ready hp.1)).trans
      (sub_nonneg.mpr hp.2.ge)
  have e := h.fderiv_eq_zero
  rw [fderiv_sub ((sA.at_bid (sA.toss_unit hz.ready hp.1)).diff sA.one) hd] at e
  exact (sub_eq_zero.mp e).symm

lemma station (hz : Ready z) (hp : A.Wins p z) :
    fderiv ℝ (fun q => A.bid q z) p = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  refine (eventually_ne_nhds (ne_zero_of_mem_shell hp.1)).mono fun q hn => ?_
  have h := sA.bid_le hz (ang_mem hn)
  rw [bid, (sA.toss hz hn).ang_tip, ← hp.2] at h
  exact h

/-! ## The contact identity gives control on aligned bids -/

lemma bid_contact (r : A.Toss p z) (h : A.Aligned p z)
    {d : Lot} (hd : date s d = 0) :
    fderiv ℝ (A.bid p) z d =
      A.odds p z * (s.sign * (conormal A.g (z.1 0) (start z.1 p) ⬝ᵥ d.1)) := by
  have e := h.2
  obtain ⟨w, m, wt, ww⟩ := r.contact 0 d
  have m2 : fderiv ℝ (A.bid p) z d = fderiv ℝ A.f (A.tip p z) w :=
    ((((Moves.const z d p).pair (.id ..)).trans m).trans (sA.depth_moves r.tip_mem w)).velocity
  unfold aim at e
  rw [← s.sign_cancel (fderiv _ _ _ _), m2, ← current_dot, mul_left_comm (A.odds p z),
    ← ww, X.dot_tail, X.dot_tail (conormal _ _ _), wt, hd, e,
    mul_zero, zero_add, mul_zero, zero_add, smul_dotProduct, smul_eq_mul,
    conormal, Ray.momentum, cov, X.tail_cons]

lemma guard (r : A.Toss p z) (h : A.Aligned p z)
    {v : X 4} (hv : UnitVel (A.g z.1) v) :
    0 ≤ fderiv ℝ (A.bid p) z (-s.sign • v, 1) := by
  have d : date s (-s.sign • v, 1) = 0 := by simp [date, hv.1]
  rw [sA.bid_contact r h d]
  refine mul_nonneg h.1.le ?_
  dsimp only
  rw [dotProduct_smul, smul_eq_mul, neg_mul, mul_neg, s.sign_cancel, neg_nonneg]
  exact Blade.dot_le r.flows.start (by rw [at_start]; exact hv.2)

lemma rise_formula (r : A.Toss p z) (h : A.Aligned p z) :
    riseOf (A.bid p) z = A.odds p z * (s.sign * (p ⬝ᵥ dir z.1)) := by
  have u : date s (radial z.1, 0) = 0 := by simp [date, radial]
  rw [riseOf, sA.bid_contact r h u]
  dsimp only
  rw [conormal, Ray.momentum, cov, radial, X.dot_cons, mul_zero, zero_add]

end SetUp

/-! ## The unique winner on the graph is the generator -/

abbrev gen (A : Cast s) (x : X 4) := ang (A.aim x)

lemma Aligned.gen (h : A.Aligned p z) :
    A.gen (A.tip p z) = ang (A.mom p z) := by
  rw [Cast.gen, h.2, ang_smul h.1]

private lemma project {v w : X 3} (hv : v ≠ 0) (hw : w ≠ 0) (e : ang w = ang v) :
    0 < (v ⬝ᵥ w)/(w ⬝ᵥ w) ∧ v = ((v ⬝ᵥ w)/(w ⬝ᵥ w)) • w := by
  have eq : v = (len v * (len w)⁻¹) • w := by
    rw [mul_smul, ← ang, e, len_smul_ang]
  have d := congrArg (· ⬝ᵥ w) eq
  rw [smul_dotProduct, smul_eq_mul] at d
  rw [d, mul_div_cancel_right₀ _ (dotProduct_self_eq_zero.not.mpr hw)]
  exact ⟨mul_pos (len_pos.mpr hv) (inv_pos.mpr (len_pos.mpr hw)), eq⟩

namespace SetUp
variable (sA : A.SetUp k)
include sA

section
variable (he : A.gap x = 0)
include he

lemma df (v : X 4) : fderiv ℝ A.f x v = A.slope x * fderiv ℝ A.gap x v :=
  sA.pin.normal sA.hor₁ sA.one trivial he v

lemma inside : rad x ∈ Ioo (0:ℝ) 1 := sA.hor.gap_span trivial he

lemma tail : X.tail x ≠ 0 := len_pos.mp (sA.inside he).1

lemma aim_ne : A.aim x ≠ 0 := tail_ne s (sA.pos x he)

lemma gen_mem : A.gen x ∈ shell 3 := ang_mem (sA.aim_ne he)

lemma gen_start : start x (A.gen x) = horLift s A.h (x 0) (X.tail x) := by
  dsimp only [horLift, gen, aim]
  rw [sA.hor.pos_eq trivial he, X.cons_tail, current_normal s (sA.df he),
    X.tail_smul, ang_smul (sA.pos x he)]

lemma gen_hor : (x 0, start x (A.gen x)) ∈ horSet s A.h := by
  rw [sA.gen_start he]
  exact sA.hor.lift_mem _ (sA.tail he)

lemma hor_gen (hp : (x 0, start x p) ∈ horSet s A.h) : p = A.gen x :=
  congrArg Prod.snd ((sA.hor.lift_eq trivial hp).symm.trans (sA.gen_start he).symm)

end

variable (he : A.gap z.1 = 0)
include he

lemma gen_toss : A.Toss (A.gen z.1) z := by
  rw [Toss, sA.gen_start he]
  exact sA.hor₂.segment_lift sA.good₂ _ _ (sA.tail he)

lemma gen_land : (date s z, Ray.dir (A.land (A.gen z.1) z)) ∈ horSet s A.h :=
  sA.hor₂.dflow_mem sA.good₂ (sA.gen_hor he) _

lemma gen_tip : A.gap (A.tip (A.gen z.1) z) = 0 :=
  sA.hor.on_graph (sA.gen_land he)

lemma gen_aligned : A.Aligned (A.gen z.1) z := by
  refine project (sA.aim_ne (sA.gen_tip he)) (sA.gen_toss he).ne
    (sA.hor_gen (sA.gen_tip he) ?_)
  rw [tip_time, start, tip, event, X.tail_cons]
  exact sA.gen_land he

lemma bid_gen : A.bid (A.gen z.1) z = 0 :=
  (sA.signs _ (sA.gen_toss he).mem).2.mpr (sA.gen_tip he)

lemma rise_gen : 0 < riseOf (A.bid (A.gen z.1)) z := by
  have c := sA.gen_aligned he
  rw [sA.rise_formula (sA.gen_toss he) c]
  refine mul_pos c.1 ?_
  have h := sA.hor₁.lift_sign le_rfl (mem_univ (z.1 0))
    (ne_zero_of_mem_shell (ang_mem (sA.tail he)))
  rw [sA.hor₁.lift_ang, ← sA.gen_start he] at h
  exact h

lemma fresh (ht : 0 < z.2) : Fresh z := ⟨(sA.inside he).2, ht⟩

lemma win_gen (ht : 0 < z.2) (hp : A.Wins p z) : p = A.gen z.1 := by
  have hz := (sA.fresh he ht).ready
  have r := sA.toss_unit hz hp.1
  apply sA.hor_gen he
  by_contra hn
  have hn' : (z.1 0, Ray.dir (start z.1 p)) ∉ horSet s A.h := by
    change (_, start _ (ang p)) ∉ _
    rwa [ang_of_mem hp.1]
  have d : 0 < s.sign * (date s z - z.1 0) := by rwa [signed_date]
  have ne : z.1 0 ≠ date s z := by
    intro e; rw [e, sub_self, mul_zero] at d; simp at d
  have h := segment_cross_sign sA.hor₂ sA.good₂
    (by rw [at_start]; exact he) hn' r ne
  have b : A.bid p z < 0 :=
    (sA.signs _ r.mem).1.mpr (neg_of_mul_neg_right h d.le)
  have u := sA.bid_le hz (sA.gen_mem he)
  rw [sA.bid_gen he, ← hp.2] at u
  exact b.not_ge u

lemma trace (ht : 0 < z.2) : A.value z = 0 := by
  obtain ⟨p, hp⟩ := sA.winner (sA.fresh he ht).ready
  rw [← hp.2, sA.win_gen he ht hp, sA.bid_gen he]

end SetUp

/-! ## Exact regularity at the graph

Reverse the characteristics. An aligned optimizer satisfies a terminal
condition uniquely specifying its launch from the terminal point. At the
graph the backward shooting map is nonsingular in the tangential directions
by generator invariance, in the normal direction by contact.
-/

abbrev finish (A : Cast s) (p : X 3) (z : Lot) : Lot := (A.tip p z, -z.2)
abbrev shoot (A : Cast s) (z : Lot) := A.finish (A.gen z.1) z
abbrev angle (A : Cast s) (z : Lot) := ang (A.mom (A.gen z.1) z)

lemma Aligned.shoot (h : A.Aligned p z) (r : A.Toss p z) :
    A.shoot (A.finish p z) = z := by
  refine Prod.ext ?_ (neg_neg _)
  dsimp only [Cast.shoot, finish]
  rw [h.gen]
  exact r.reverse_tip (inv_pos.mpr (len_pos.mpr r.ne))

lemma Aligned.angle (h : A.Aligned p z) (r : A.Toss p z) :
    A.angle (A.finish p z) = ang p := by
  have a := inv_pos.mpr (len_pos.mpr r.ne)
  dsimp only [Cast.angle, finish]
  rw [h.gen, mom, show ang (A.mom p z) = _ • A.mom p z from rfl, r.reverse_land a]
  exact ang_smul a p

namespace SetUp
variable (sA : A.SetUp k) {j : ℕ∞}
include sA

lemma gen_reg (hj : j + 1 ≤ k) (he : A.gap x = 0) : CAt j A.gen x := by
  have r := sA.reg (sA.inside he).2.le
  have c : CAt j (current s A.f) x :=
    (contDiffAt_const (c := s.sign)).smul (contDiffAt_pi.mpr fun i => r.pd i hj)
  have a : CAt j A.aim x := CAt.thenPost c X.contDiff_tail.contDiffAt
  exact CAt.thenPost a (contDiffAt_ang (sA.aim_ne he))

lemma cast_reg (hj : j + 1 ≤ k) (he : A.gap z.1 = 0) :
    CAt j A.shoot z ∧ CAt j A.angle z := by
  have b : CAt j (fun w => (A.gen w.1, w)) z :=
    (CAt.thenPost contDiffAt_fst (sA.gen_reg hj he)).prodMk contDiffAt_id
  have r := sA.gen_toss he
  have le : j ≤ k := by enat_omega
  constructor
  · exact (CAt.thenPost b ((sA.tip_reg r).lower le)).prodMk contDiffAt_snd.neg
  · exact CAt.thenPost (CAt.thenPost b ((sA.land_reg r).lower le)).snd (contDiffAt_ang r.ne)

lemma gap_tangent (he : A.gap x = 0) (v : X 4)
    (hv : conormal A.g (x 0) (start x (A.gen x)) ⬝ᵥ v = 0) :
    fderiv ℝ A.gap x v = 0 := by
  have e := sA.hor₁.cov_lift le_rfl (mem_univ (x 0)) (sA.tail he)
  rw [← sA.gen_start he] at e
  dsimp only at e
  have g := (sA.good.good x (sA.inside he).2.le).of_le bot_le
  rw [conormal, Ray.momentum, at_start] at hv
  rw [at_start] at e
  change fderiv ℝ (Cyl.gap A.h) x v = 0
  rw [sA.hor₁.fderiv_gap le_rfl trivial (sA.inside he).1, ← e g, smul_dotProduct]
  exact mul_eq_zero_of_right _ (smul_eq_zero_of_right _ hv)

lemma shoot_kernel (hk : 2 ≤ k) (he : A.gap z.1 = 0) (d : Lot)
    (hn : fderiv ℝ A.shoot z d = 0) : d = 0 := by
  -- A shoot variation in the kernel. By contact it must be tangent to the graph.
  obtain ⟨w, m, -, ww⟩ := (sA.gen_toss he).contact (fderiv ℝ A.gen z.1 d.1) d
  have r : 1 + 1 ≤ k := hk
  have i := Moves.id z d
  have j := (i.fst.trans (.of_diff ((sA.gen_reg r he).diff le_rfl))).pair i
  have u : Moves A.shoot z d (A.shoot z) (w, -d.2) := (j.trans m).pair i.snd.neg
  have h := u.velocity.symm.trans hn
  obtain rfl : w = 0 := congrArg Prod.fst h
  rw [dotProduct_zero] at ww
  have t := sA.gap_tangent he d.1 ww.symm
  -- But shooting twice after projection to graph is just projection,
  -- whose derivative fixes tangents.
  have l := sA.hor₁.moves_foot trivial le_rfl he d.1
  rw [show Cyl.gap A.h = A.gap from rfl, t, zero_smul, sub_zero] at l
  have b : Moves (fun z => (foot A.h z.1, z.2)) z d z d := (i.fst.trans l).pair i.snd
  have ey : A.gap (A.shoot z).1 = 0 := sA.gen_tip he
  refine b.eq ((b.trans (u.change rfl h)).trans (.zero ((sA.cast_reg r ey).1.diff le_rfl))) ?_
  filter_upwards [(continuous_rad.comp continuous_fst).continuousAt.eventually
    (lt_mem_nhds (sA.inside he).1)] with z hz
  have he' : A.gap (foot A.h z.1, z.2).1 = 0 := sA.hor.foot_gap trivial hz
  exact ((sA.gen_aligned he').shoot (sA.gen_toss he')).symm

end SetUp

def pick (A : Cast s) (z : Lot) := Classical.epsilon (fun p => A.Wins p z)

namespace SetUp
variable (sA : A.SetUp k) {j : ℕ∞}
include sA

lemma pick (hz : Ready z) : A.Wins (A.pick z) z :=
  Classical.epsilon_spec (sA.winner hz)

lemma bid_cv (hz : Ready z) (hp : p ∈ shell 3)
    {w : ℋ Lot} {q : ℋ (X 3)} (cz : Cv w z) (cp : Cv q p) :
    Cv (A.bid q w) (A.bid p z) :=
  Cv.post (cp.prodMk_nhds cz) (sA.bid_reg (sA.toss_unit hz hp)).continuousAt

lemma pick_cv (hz : Fresh z) {w : ℋ Lot} (cz : Cv w z) :
    (∃ p, A.Wins p z ∧ Cv (A.pick w) p) ∧ Cv (A.value w) (A.value z) := by
  have r := (cz.ev hz.near).mono fun hz => hz.ready
  exact sA.wins_cv hz.ready (.all sA) r (fun _ _ _ hp => sA.bid_cv hz.ready hp cz)
    (r.mono sA.pick)

lemma pick_lim (he : A.gap z.1 = 0) (ht : 0 < z.2) :
    Tendsto A.pick (𝓝 z) (𝓝 (A.gen z.1)) := by
  refine tendsto_of_follows fun w c => ?_
  obtain ⟨p, hp, cp⟩ := (sA.pick_cv (sA.fresh he ht) c).1
  exact sA.win_gen he ht hp ▸ cp

lemma pick_reg (hj : j + 1 ≤ k) (hj' : 1 ≤ j) (he : A.gap z.1 = 0) (ht : 0 < z.2)
    (h : ∀ᶠ w in 𝓝 z, A.Aligned (A.pick w) w) :
    CAt j A.pick z := by
  have hz := sA.fresh he ht
  have r := sA.gen_toss he
  have q := (sA.pick_lim he ht).prodMk_nhds tendsto_id
  have lim : Tendsto (fun w => A.finish (A.pick w) w) (𝓝 z) (𝓝 (A.shoot z)) :=
    ((sA.tip_reg r).continuousAt.tendsto.comp q).prodMk_nhds continuous_snd.neg.continuousAt
  have ey : A.gap (A.shoot z).1 = 0 := sA.gen_tip he
  obtain ⟨c, a⟩ := sA.cast_reg hj ey
  obtain ⟨g, hg⟩ := inverseAt c hj' rfl (sA.shoot_kernel (by enat_omega) ey)
  rw [show A.shoot (A.shoot z) = z from (sA.gen_aligned he).shoot r] at hg
  rw [← hg.value] at a
  refine (CAt.thenPost hg.reg a).congr_of_eventuallyEq ?_
  filter_upwards [hz.near, h, lim.eventually hg.left] with w hw e l
  have m := (sA.pick hw.ready).1
  have b := sA.toss_unit hw.ready m
  rw [e.shoot b] at l
  rw [l, e.angle b, ang_of_mem m]

lemma bid_diff_reg (r : A.Toss p z) (hj : j + 1 ≤ k) :
    CAt j (fun v => fderiv ℝ (A.bid v.1) v.2) (p, z) := by
  apply ContDiffAt.fderiv (f := fun v : X 3 × Lot => A.bid v.1) (n := k) _ contDiffAt_snd
  · exact WithTop.coe_le_coe.mpr hj
  exact CAt.thenPost (contDiffAt_fst.fst.prodMk contDiffAt_snd) (sA.bid_reg r)

lemma value_reg (n : ℕ) (h₁ : 1 ≤ (n : ℕ∞)) (h₂ : (n : ℕ∞) + 1 ≤ k)
    (he : A.gap z.1 = 0) (ht : 0 < z.2)
    (h : ∀ᶠ w in 𝓝 z, A.Aligned (A.pick w) w) :
    CAt ((n : ℕ∞) + 1) A.value z := by
  have hz := sA.fresh he ht
  have r := sA.toss_unit hz.ready (sA.pick hz.ready).1
  have c := (sA.pick_reg h₂ h₁ he ht h).prodMk contDiffAt_id
  have v : CAt n A.value z :=
    (CAt.thenPost c ((sA.bid_reg r).lower (by enat_omega))).congr_of_eventuallyEq
      (hz.near.mono fun _ hw => (sA.pick hw.ready).2.symm)
  have d := CAt.thenPost c (sA.bid_diff_reg r h₂)
  refine (contDiffAt_succ_iff_hasFDerivAt (n := n)).mpr ⟨_, ?_, d⟩
  apply eventually_iff_exists_mem.mp
  filter_upwards [v.eventually (by simp), hz.near] with w c hw
  have dw := CAt.diff c h₁
  rw [id_eq, ← sA.envelope hw dw (sA.pick hw.ready)]
  exact dw.hasFDerivAt

end SetUp

/-! ## Reference contraction

If the trial itself satisfies the certificate speed, then at a graph
point the radial derivative of the winning bid is strictly decreasing
in positive duration.
-/

lemma decay {F : ℝ → ℝ} {u c : ℝ} (hc : 0 < c) (hu : u ≤ t)
    (h : ∀ v ∈ Icc u t, ∃ d, HasDerivAt F d v ∧ (0 < F v → c * F v ≤ -d))
    (hp : 0 < F t) :
    (1 + c * (t-u)) * F t ≤ F u := by
  choose! d hd h using h
  obtain ⟨v, hv, e⟩ := mvt_Icc_within hu fun x hx => (hd x hx).hasDerivWithinAt
  have m : F t ≤ F v := by
    by_contra! n
    have lt : v < t := hv.2.lt_of_ne (ne_of_apply_ne F n.ne)
    have s := Icc_subset_Icc hv.1 (le_refl t)
    refine lt_irrefl _ (OneWay.deriv_down lt (fun x hx => hd x (s hx)) ?_ n.le)
    intro x hx e
    have p : 0 < F x := hp.trans_eq e.symm
    exact neg_pos.mp ((mul_pos hc p).trans_le (h x (s hx) p))
  have speed : c * F t ≤ -d v :=
    (mul_le_mul_of_nonneg_left m hc.le).trans (h v hv (hp.trans_le m))
  linarith only [e, mul_le_mul_of_nonneg_right speed (sub_nonneg.mpr hu)]

lemma bid_zero (A : Cast s) (p : X 3) (x : X 4) : A.bid p (x, 0) = A.depth x := by
  dsimp only [bid, tip, land, date]
  rw [mul_zero, add_zero, flow_self, at_start]

namespace SetUp
variable (sA : A.SetUp k)
include sA

lemma rise_zero (r : A.Toss p (x, 0)) (hx : x ∈ tube 1) :
    riseOf (A.bid p) (x, 0) = A.slope x := by
  have h := ((Moves.id x (radial x)).pair (.const _ _ (0:ℝ))).trans
    (.of_diff ((sA.at_bid r).diff sA.one))
  exact h.eq (sA.depth_moves hx _) (Eventually.of_forall (A.bid_zero p))

variable {c : ℝ} (hc : Cert 1 s A.g univ A.h A.f c)
include hc

lemma bid_speed (r : A.Toss p (x, t)) :
    ∃ d, HasDerivAt (fun u => A.bid p (x, u)) d t ∧
      (0 < A.bid p (x, t) → c * A.bid p (x, t) ≤ -d) := by
  let y := A.tip p (x, t)
  let v := blade A.g (date s (x, t)) (A.land p (x, t))
  have d : HasDerivAt (fun u => date s (x, u)) s.sign t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul s.sign).const_add (x 0))
  have a := ((Moves.of_deriv d).deriv (track_deriv r.flows)).trans
    (sA.depth_moves r.tip_mem _)
  refine ⟨_, a.to_deriv, fun hy => ?_⟩
  change c * A.depth y ≤ - fderiv ℝ A.f y (s.sign • v)
  rw [map_smul, smul_eq_mul, ← neg_mul]
  exact hc.speed y trivial r.tip_mem ((hc.ge trivial r.tip_mem).mp (sub_nonneg.mp hy.le)) v
    (X.cons_zero _ _) r.flows.good.lightlike.future

lemma contraction (he : A.gap x = 0) {u : ℝ} (hu : 0 ≤ u) (ht : u < t) :
    riseOf (A.bid (A.gen x)) (x, t) < riseOf (A.bid (A.gen x)) (x, u) := by
  let p := A.gen x
  have h (v : ℝ) : A.gap (x, v).1 = 0 := he
  have n (v : ℝ) : Moves (fun y => A.bid p (y, v)) x (radial x) 0 (riseOf (A.bid p) (x, v)) :=
    (((Moves.id ..).pair (.const _ _ v)).trans
      (.of_diff ((sA.at_bid (sA.gen_toss (h v))).diff sA.one))).change (sA.bid_gen (h v)) rfl
  have hp : 1 < 1 + c * (t-u) := lt_add_of_pos_right _ (mul_pos hc.pos (sub_pos.mpr ht))
  have hr := sA.rise_gen (h t)
  refine (lt_mul_of_one_lt_left hr hp).trans_le
    (first_order (sA.inside he).2 (n t) (n u) hr fun y hy => ?_)
  exact decay (F := fun v => A.bid p (y, v)) hc.pos ht.le fun v hv =>
    sA.bid_speed hc (sA.toss_unit ⟨hy, hu.trans hv.1⟩ (sA.gen_mem he))

lemma rise_lt (he : A.gap x = 0) (ht : 0 < t) :
    riseOf (A.bid (A.gen x)) (x, t) < A.slope x := by
  have e : A.gap (x, (0:ℝ)).1 = 0 := he
  rw [← sA.rise_zero (sA.gen_toss e) (sA.inside he).2.le]
  exact sA.contraction hc he le_rfl ht

end SetUp

/-! ## Inputs to the final smoothing-and-blending construction -/

abbrev Band (A : Cast s) (m : ℝ) (x : X 4) := |A.gap x| ≤ m
abbrev durations := Icc (1:ℝ) 2
abbrev longer := Icc (0.5:ℝ) 2.5

lemma long_pos (h : t ∈ longer) : 0 < t := (show (0:ℝ) < 0.5 by norm_num).trans_le h.1

lemma long_near (h : t ∈ durations) : longer ∈ 𝓝 t :=
  Icc_mem_nhds ((show (0.5:ℝ) < 1 by norm_num).trans_le h.1)
    (h.2.trans_lt (by norm_num))

lemma long (h : t ∈ durations) : t ∈ longer := mem_of_mem_nhds (long_near h)

lemma duration₁ : (1:ℝ) ∈ durations := left_mem_Icc.mpr (by norm_num)
lemma duration₂ : (2:ℝ) ∈ durations := right_mem_Icc.mpr (by norm_num)

section
variable (A : Cast s)

structure Period (L : ℝ) : Prop where
  length : 0 < L
  met : Periodic A.g L
  hor : Periodic A.h L
  cert : Periodic A.f L

def Sharp (m : ℝ) (x : X 4) :=
  (∀ t ∈ longer, ∀ p, A.Wins p (x, t) →
    A.Aligned p (x, t) ∧ riseOf (A.bid p) (x, t) ∈ Icc m (A.slope x - m)) ∧
  (∀ p q, A.Wins p (x, 1) → A.Wins q (x, 2) →
    m ≤ riseOf (A.bid p) (x, 1) - riseOf (A.bid q) (x, 2))

def Test (m : ℝ) (x : X 4) :=
  (0 ≤ A.gap x → m ≤ A.slope x) ∧
  m * |A.gap x| ≤ |A.depth x| ∧
  m * |A.depth x| ≤ |A.gap x| ∧
  (A.Band m x → A.Sharp m x)

structure Criterion (k : ℕ) (L m : ℝ) : Prop extends A.SetUp k where
  two : 2 ≤ k
  per : A.Period L
  margin : 0 < m
  small : m ≤ 0.05
  test (x : X 4) : x ∈ tube 1 → A.Test m x
  speed : ∃ c > (0 : ℝ), ∀ x ∈ tube 1, m^2/2 ≤ A.depth x → A.Speed c x

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.CertAux.Cast
