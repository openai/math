module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Branch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Interior
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLineJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Theorem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondETile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gate.Core.SecondFoundryStrike
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.TubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSiteBeam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationNearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPackedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRelease
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Assembly of an Anchor by carving

This implementation needs just `CanMark`, the local sensor criterion
supplied later.

* `choose_site`: small neighborhood of a long tiled station
* `choose_pack`: fixed compact for profile changes by carving
* `step`: increase order of flatness, by focused surgery
* `high_steps`: compactness sequence
* `all_steps_high`: end of the iteration; select a branch limit
  and recover site jets by uniqueness and interpolation
* `assemble`: plant marker first to get the needed detector
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry

open scoped Accelerate FastAdditive

noncomputable section

set_option autoImplicit false

open Set Filter Topology Cyl

variable {c : Source.Config}

section

variable [c.Ready] {S : Station c}

def tiny : ℋ ℝ := slack Cur.n

lemma tiny_pos [Cur] : 0 < tiny := slack_pos _

lemma tiny_cv : Cv tiny 0 := Large.cv_slack Ev.le_n

/-! ## Choosing a design with room to maneuver -/

section Room
open StableAttractors.Extensions

variable (h : S.Good)
include h

lemma ray_cv {T : ℋ (Station c)} (hs : Ev (Station.soft tiny S T))
    {t : ℋ ℝ} {t₀} (ht : Cv t t₀) :
    Cv (T.orbit.ray t) (S.orbit.ray t₀) :=
  (soft_charts_cv h tiny_cv hs (ht.xcons (tendsto_const_nhds (x := focus)))).1

lemma ray_temporal (t : ℝ) : TemporalAt (4 * c.M) (S.G .inner) (S.orbit.ray t) :=
  h.geo.good.good .inner _ (h.ray_tube t)

lemma witness_cv {T : ℋ (Station c)} (hg : Ev T.Good) (hs : Ev (Station.soft tiny S T))
    {t : ℋ ℝ} {t₀} (ht : Cv t t₀) (hw : HasWitness (phys ell S.G .inner) (S.orbit.ray t₀)) :
    Ev (HasWitness (phys ell T.G .inner) (T.orbit.ray t)) := by
  have hb : (11 : ℕ∞) ≤ 4 * c.M := by
    have := Source.Config.Ready.large (c := c)
    exact_mod_cast (by omega : 11 ≤ 4 * c.M)
  have hx := ray_cv h (Ev.all ((Station.soft.refl S).mono tiny_pos.le)) ht
  have hj := CvJet.fixed ((ray_temporal h t₀).smooth.lower hb) hx
  have hj' : CvJet 11 (T.G .inner) (T.orbit.ray t) (S.G .inner) (S.orbit.ray t₀) := by
    refine ⟨fun _ hl => hg.mono fun hg => (ray_temporal hg t).smooth.lower (hl.trans hb),
      hj.reg, fun w hl => cv_near tiny_cv (hj.cv w hl) (hs.mono fun hs => ?_)⟩
    exact (dist_le_pi_dist (tape 15 (S.G .inner) (S.orbit.ray t))
      (tape 15 (T.G .inner) (T.orbit.ray t))
      ⟨w, by exact_mod_cast hl.trans (by decide : (11 : ℕ∞) ≤ 15)⟩).trans
      (hs.ray t)
  have h0 := h.ray_tube t₀
  have hreg : CAt 11 (fun x => Real.exp (2 * ell .inner x)) (S.orbit.ray t₀) :=
    (contDiffAt_const.mul ((ell_good 11 S.L).reg .inner _ h0)).exp
  have hg := (h.geo.good.phys (ell_good _ S.L)).good .inner _ h0
  exact ((CvJet.fixed hreg (ray_cv h hs ht)).smul hj').hasWitness hg.metricAt.det hw

omit h in
lemma obtain_tiny {P : ℝ → Prop} (h : Ev (P tiny)) : ∃ δ > 0, P δ :=
  Ev.const_iff.mp (h.mono fun h => ⟨_, tiny_pos, h⟩)

lemma witness_margin {t₀} (hw : HasWitness (phys ell S.G .inner) (S.orbit.ray t₀)) :
    ∃ δ > 0, ∀ T : Station c, T.Good → Station.soft δ S T → ∀ t, |t-t₀| ≤ δ →
      HasWitness (phys ell T.G .inner) (T.orbit.ray t) := by
  refine obtain_tiny (Ev.forall_imp.mpr fun T hg => Ev.imp_iff.mpr fun hs =>
    Ev.forall_imp.mpr fun t ht => witness_cv h hg hs ?_ hw)
  exact cv_near tiny_cv cv_const (ht.mono fun ht => by rwa [dist_comm, Real.dist_eq])

lemma robust_gap {d : ℝ} (hd : ∀ x ∈ (S.par .inner).patch,
    2*d < dist x (S.orbit.ray (x 0))) :
    ∃ δ > 0, ∀ T : Station c, Station.soft δ S T →
      ∀ x ∈ (S.par .inner).patch, 2*(d+δ) < dist x (T.orbit.ray (x 0)) := by
  refine obtain_tiny (Ev.forall_imp.mpr fun T hs => Ev.forall_imp.mpr fun x hx => ?_)
  obtain ⟨_, _, hi⟩ := h.bg.setup.inner.channels
  obtain ⟨x₀, hx₀, hxc⟩ := exists_cv_mem hi.patch_compact hx
  have hry := ray_cv h hs (hxc.post (continuous_apply 0).continuousAt)
  exact ((tiny_cv.const_add d).const_mul 2).eventually_lt (hxc.dist hry) (by
    rw [add_zero]; exact hd x₀ hx₀)

lemma initial_gap : ∃ ε > 0, ∀ x ∈ (S.par .inner).patch, 2*ε < dist x (S.orbit.ray (x 0)) := by
  obtain ⟨ε, hε, hd⟩ := robust_gap h (d := 0) (by
    intro x hx
    rw [mul_zero, dist_pos]
    obtain ⟨_, _, hi⟩ := h.bg.setup.inner.channels
    exact fun he => (hi.patch_subset hx).2.1.ne
      ((congrArg _ he).trans (h.gap_ray _)))
  simp only [zero_add] at hd
  exact ⟨ε, hε, hd S ((Station.soft.refl S).mono hε.le)⟩

omit h in
lemma district_tile {D : Transmit.District} {L : ℝ} (hd : D.Periodic L) (n : ℕ) :
    D.Periodic (n * L) := by
  exact ⟨by simpa using hd.line.nsmul n, Periodic.nat_mul hd.region n,
    Periodic.nat_mul hd.corridor n, Periodic.nat_mul hd.rulings n⟩

omit [c.Ready] in
lemma gap_tile {d : ℝ} (hd : ∀ x ∈ (S.par .inner).patch,
    2*d < dist x (S.orbit.ray (x 0))) (n : ℕ) :
    ∀ x ∈ ((S.tile n).par .inner).patch, 2*d < dist x ((S.tile n).orbit.ray (x 0)) := by
  let z (x : X 4) := dist x (S.orbit.ray (x 0))
  have hp : Periodic z S.L := periodic_dist_ray h
  let W := {x | 2*d < z x}
  obtain ⟨_, _, hi⟩ := h.bg.setup.inner.channels
  change _ ⊆ W at hd
  exact ((hi.of_patch hd).tiled fun i _ x hx =>
    lt_of_lt_of_eq hx ((hp.nat_mul i).neg x)).patch_subset

omit [c.Ready] in
lemma long_tile (d : Passage.Design) :
    ∃ n : ℕ, 0 < n ∧ 2 < n*S.L ∧ d.time+d.τ < n*S.L-1 ∧ Passage.Long d S.v (n*S.L) := by
  have ht : Tendsto (fun n : ℕ => n*S.L) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const h.pos
  have slow : ∀ᶠ n : ℕ in atTop, ∀ i, d.B ^ 100 < Real.exp (S.v.b i * (n*S.L) / 100) := by
    refine eventually_all.mpr fun i => ?_
    have ho := h.geo.mark.ordered
    have hb : 0 < S.v.b i := by
      fin_cases i
      · exact ho.pos
      · exact ho.pos.trans ho.lt
    exact (Real.tendsto_exp_atTop.comp
      ((ht.const_mul_atTop hb).atTop_div_const (by norm_num : (0 : ℝ) < 100))).eventually
      (eventually_gt_atTop _)
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [slow, eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 2),
    ht.eventually (eventually_gt_atTop (d.time+d.τ+1)),
    ht.eventually (eventually_gt_atTop (1000 * (d.B + d.τ + 1))),
    ht.eventually (eventually_gt_atTop (1000 / S.v.κ))] with n hs hp h2 hw ht hf
  exact ⟨hp, h2, lt_sub_iff_add_lt.mpr hw, ht, hf, hs⟩

lemma choose_site (hs : S.Stable) :
    ∃ (T : Station c) (d : Passage.Design) (δ : ℝ), T.Good ∧ T.Stable ∧ T.v = S.v ∧
      2 < T.L ∧ 0 < δ ∧ ∀ U : Station c, U.Good → U.L = T.L → U.par = T.par →
        Station.soft δ T U → U.Roomy d := by
  obtain ⟨t, ⟨ht, _⟩, hw, _⟩ := h.geo.witness
    ((by decide : 1000 ≤ _).trans (Source.Config.Ready.large (c := c)))
  rw [h.mark_ray] at hw
  obtain ⟨w, hw, hwit⟩ := witness_margin h hw
  obtain ⟨p, hp, hgap⟩ := initial_gap h
  obtain ⟨d, r, hr, rfl, hτ, hn, hd, htube⟩ := Passage.exists_tube
    (Source.Config.EReady.alpha_lt c) h.winds h.geometry.escape t
    (by positivity : 0 < min t (min p w))
  obtain ⟨n, hn0, hL, hwin, hlong⟩ := long_tile h d
  obtain ⟨q, hq, hfir⟩ := robust_gap (h.tile hn0) (gap_tile h hgap n)
  refine ⟨S.tile n, d, min r (min q w), h.tile hn0, h.tile_stable hn0 hs, rfl, hL,
    by positivity, fun U hu hl he hc => ?_⟩
  have us := (S.soft_tile n).trans hc
  rw [zero_add] at us
  obtain ⟨htube, hwide, hprint⟩ := htube U hu.winds (us.mono (min_le_left ..))
  change U.L = n*S.L at hl
  obtain ⟨hτ, _, hτw⟩ := show d.τ < _ ∧ _ ∧ _ from (by simpa only [lt_min_iff] using hτ)
  refine ⟨by rwa [hl, ← us.v], hl.symm ▸ district_tile hd n, htube, hwide, hprint,
    ?_, fun t ht => hwit U hu (us.mono (min_le_of_right_le (min_le_right ..))) _ (ht.trans hτw.le),
    ?_⟩
  · intro t ht
    rw [hl]
    rw [abs_le] at ht
    constructor <;> linarith only [ht, hτ, hwin]
  · rewrite [he]
    obtain ⟨_, ht, hi⟩ := (h.tile hn0).bg.setup.inner.channels
    refine ⟨_, ht, hi.of_patch fun x hx => ?_⟩
    have : d.near < p := (lt_min_iff.mp (lt_min_iff.mp hn).2).1
    exact lt_trans (by linarith only [this, hq])
      (hfir U (hc.mono (min_le_of_right_le (min_le_left ..))) x hx)

end Room

end

/-!
## Iterating the carving step

Low steps are small in the soft metric. High steps can also be
taken small in high profile norms and path topology.
-/

open Aug

/-- Compact profile support off the axis. -/
public structure Pack (B : Set (X 3)) : Prop where
  compact : IsCompact B
  off : ∀ x ∈ B, X.tail x ≠ 0

variable {S T U : Station c} {B : Set (X 3)} {d : Passage.Design} {δ ε r : ℝ} {k : ℕ}

lemma Pack.box (h : Pack B) : Box B := Box.of_axis h.compact h.off

def Flat (S : Station c) (d : Passage.Design) (k : ℕ) :=
  Gate.read k (S.G .inner) d.site = 0

lemma flat_one : Flat S d 1 := by
  funext i
  obtain ⟨_, hk, _⟩ := Gate.Core.cover i
  omega

open Gate.Core in
lemma Flat.lower (h : Flat S d k) {j} (hj : j ≤ k) : Flat S d j := by
  change Gate.readTape _ (tape k (S.G .inner) d.site) = 0 at h
  change Gate.readTape _ (tape j (S.G .inner) d.site) = 0
  funext i
  obtain ⟨l, hl, i, rfl⟩ := cover i
  have he := congrFun h (subidx (hl.trans hj) i)
  rw [read_subidx] at he ⊢
  exact he

/-- A move within good stable stations, staying close in the soft observables
and localized as to profile change. -/
structure Move (S : Station c) (B : Set (X 3)) (r : ℝ) (T : Station c) : Prop where
  good : T.Good
  stable : T.Stable
  soft : Station.soft r S T
  period : T.L = S.L
  par : T.par = S.par
  supp : tsupport (T.profile - S.profile) ⊆ B

/-- Also small in high profile norms and the topology of plays. -/
structure High (S : Station c) (B : Set (X 3)) (k : ℕ) (r : ℝ)
    (T : Station c) : Prop extends Move S B r T where
  cost : CBd k (T.profile - S.profile) r
  delta : S.orbit.delta T.orbit ≤ r

lemma Move.refl (h : S.Good) (hs : S.Stable) : Move S B 0 S :=
  ⟨h, hs, Station.soft.refl S, rfl, rfl, by simp⟩

lemma High.refl (h : S.Good) (hs : S.Stable) : High S B k 0 S :=
  ⟨Move.refl h hs, by rw [sub_self]; exact CBd.zero, by simp [Play.delta]⟩

lemma Move.mono (h : Move S B δ T) (le : δ ≤ r) : Move S B r T :=
  { h with soft := h.soft.mono le }

lemma High.mono (h : High S B k δ T) (le : δ ≤ r) : High S B k r T :=
  ⟨h.toMove.mono le, h.cost.mono le, h.delta.trans le⟩

lemma High.lower (h : High S B k δ T) {j} (le : j ≤ k) : High S B j δ T :=
  ⟨h.toMove, h.cost.lower le, h.delta⟩

lemma Move.trans (h : Move S B δ T) (h' : Move T B ε U) : Move S B (δ + ε) U :=
  ⟨h'.good, h'.stable, h.soft.trans h'.soft, h'.period.trans h.period, h'.par.trans h.par,
    by
      rw [← sub_add_sub_cancel U.profile T.profile S.profile]
      exact (tsupport_add ..).trans (union_subset h'.supp h.supp)⟩

lemma Move.stage (h : Move S B δ T) : T.orbit.toStage = S.orbit.toStage := by
  change T.stage = S.stage
  unfold Background.stage
  rw [h.period, h.par]

lemma Move.delta (h : Move S B δ T) (U : Station c) :
    S.orbit.delta U.orbit ≤ S.orbit.delta T.orbit + T.orbit.delta U.orbit := by
  unfold Play.delta
  rw [h.stage]
  exact dist_triangle ..

lemma High.trans (h : High S B k δ T) (h' : High T B k ε U) : High S B k (δ + ε) U := by
  refine ⟨h.toMove.trans h'.toMove, ?_, (h.toMove.delta U).trans (add_le_add h.delta h'.delta)⟩
  rw [add_comm, ← sub_add_sub_cancel U.profile T.profile S.profile]
  exact h'.cost.add h.cost

variable [c.Ready]

lemma high_ev (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (hk : profileReg c ≤ k) {φ : ℋ Source.Profile} (hv : Ev (Source.Valid φ))
    (hb : Ev (tsupport φ ⊆ B)) {s : ℋ ℝ} (hc : Cv s 0) (hsmall : Ev (CBd k φ s)) :
    ∃ T : ℋ (Station c), Station.Cvg T S ∧ Ev (T.profile = S.profile + φ) ∧
      ∀ ε > 0, Ev (High S B k ε T) := by
  obtain ⟨T, ht, hx⟩ := h.adjust hs hB.box hc (hv.and (hb.and (hsmall.mono fun h => h.lower hk)))
  have hg : Ev T.Good := hx.mono fun h => h.1
  refine ⟨T, ht, hx.mono (fun h => h.2.2.2.1), fun ε hε => ?_⟩
  evt [hx, ht.soft h hg (hx.mono fun h => h.2.2.1) ε hε, ht.period, ht.par, hb, hsmall,
    hc.eventually (ge_mem_nhds hε), (ht.delta h hg).eventually (ge_mem_nhds hε)] with
    hx hs hp hpar hb hsmall hc hd
  have he : T.profile - S.profile = φ := by rw [hx.2.2.2.1, add_sub_cancel_left]
  exact ⟨⟨hx.1, hx.2.1, hs, hp, hpar, he.symm ▸ hb⟩, he.symm ▸ hsmall.mono hc, hd⟩

structure ReadyAt (T : Station c) (d : Passage.Design) (B : Set (X 3)) : Prop where
  inside : ∀ᶠ x in 𝓝 d.site, gap (T.H .inner) x < 0
  serves (m : ℕ) (_ : 2 ≤ m) : ∃ p : Carve.Port, p.Serves m T d.site B

lemma choose_pack (S : Station c) (d : Passage.Design) :
    ∃ B, Pack B ∧ ∀ T : Station c, T.Good → T.Stable → T.v = S.v → T.Roomy d →
      ReadyAt T d B := by
  obtain ⟨B, hc, ho, hu⟩ := Station.site_box c S.v d
  refine ⟨B, ⟨hc, ho⟩, fun T h hs hv hr => ⟨site_inside hr, fun m hm => ?_⟩⟩
  obtain ⟨q, hq, hq', he⟩ := hu T h hv hr
  obtain ⟨hd, hb, _⟩ := he.self_of_nhds hq'
  have hc := Carve.carve m hm h hs q hd B hb
  rwa [hq, h.solves.charts.phi_psi] at hc

/-- The inductive flattening step via the strike and carving results.
Above threshold we recreate the output at low profile cost via
branch continuation; carving's jet agreement clause protects flatness. -/
lemma step (h : S.Good) (hs : S.Stable) (hB : Pack B) (hp : ReadyAt S d B)
    (hk : 1 ≤ k) (hf : Flat S d k) (he : 0 < ε) :
    ∃ T, Move S B ε T ∧ Flat T d (k+1) ∧
      (10*c.r ≤ k → High S B k ε T) := by
  obtain ⟨p, hd⟩ := hp.serves (k+1) (by omega)
  obtain ⟨u, T, hc, hz⟩ := Gate.Core.strike (Nat.succ_pos k)
    (inside_regular h hp.inside.self_of_nhds).temporal hf hd Ep.K
  by_cases hl : 10*c.r ≤ k
  · have hv := hc.good.mono fun h' => h'.1.profile.sub h.profile
    obtain ⟨r, hr, hsmall⟩ := CBd.tender hc.cost (Nat.lt_succ_self _)
    obtain ⟨U, hu, hu', hm⟩ := high_ev h hs hB (by unfold profileReg; omega)
      hv hc.support hr hsmall
    have hj := hc.high U (by omega) hu (by
      evt [hm ε he, hu'] with hm hu'
      exact ⟨hm.good, hm.soft.v.symm, by rw [hu', add_sub_cancel]⟩)
    apply Ev.const_iff.mp
    evt [hm ε he, hj, hz] with hm hj hz
    refine ⟨U, hm.toMove, ?_, fun _ => hm⟩
    exact (congrArg (Gate.readTape _) hj).trans hz
  · apply Ev.const_iff.mp
    evt [hc.good, hc.same, hc.soft ε he, hc.support, hz] with hg hx hs hb hz
    exact ⟨T, ⟨hg.1, hg.2, hs, hx.1, hx.2.2, hb⟩, hz, fun h => (hl h).elim⟩

lemma finite_steps (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (he : 0 < ε) (hp : ∀ T, Move S B ε T → ReadyAt T d B) (hk : 1 ≤ k) :
    ∃ T, Move S B ε T ∧ Flat T d k := by
  induction k, hk using Nat.le_induction generalizing ε with
  | base => exact ⟨S, (Move.refl h hs).mono he.le, flat_one⟩
  | succ k hk ih =>
    obtain ⟨T, ht, hf⟩ := ih (half_pos he) (fun T ht => hp T (ht.mono (half_le_self he.le)))
    obtain ⟨U, hu, hf, _⟩ := step ht.good ht.stable hB (hp T (ht.mono (half_le_self he.le)))
      hk hf (half_pos he)
    exact ⟨U, add_halves ε ▸ ht.trans hu, hf⟩

/-- Sample increasing flat orders, with uniform profile bounds through each fixed order. -/
lemma high_steps (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (he : 0 < ε) (hp : ∀ T, Move S B ε T → ReadyAt T d B)
    (hk : 1 ≤ k) (hl : 10*c.r ≤ k) (hf : Flat S d k) :
    ∃ T : ℋ (Station c), Ev (High S B k ε T) ∧ (∀ j, Ev (Flat T d j)) ∧
      ∀ j, ∃ a, Ev (CBd j (T.profile-S.profile) a) := by
  -- Reserve half of the remaining budget at every step.
  let b (n : ℕ) := ε / 2^n
  have hb n : 0 < b n := by unfold b; positivity
  have hb' n : b (n+1) + b (n+1) = b n := by
    dsimp [b]; rw [pow_succ, ← div_div]; exact add_halves _
  let R (n : ℕ) := {T // High S B k (ε - b n) T ∧ Flat T d (k+n)}
  have hr : ∀ n (T : R n), ∃ U : R (n+1), High T.val B (k+n) (b (n+1)) U.val := by
    rintro n ⟨T, hT, hf⟩
    obtain ⟨U, -, hf, hU⟩ := step hT.good hT.stable hB
      (hp T (hT.toMove.mono (sub_le_self _ (hb n).le))) (by omega) hf (hb (n+1))
    specialize hU (by omega)
    exact ⟨⟨U, (hT.trans (hU.lower (by omega))).mono (by linarith only [hb' n]), hf⟩, hU⟩
  choose f hf' using hr
  let X : ∀ n, R n := Nat.rec ⟨S, by simpa [b] using (High.refl (k := k) (B := B) h hs), hf⟩ f
  refine ⟨(X Cur.n).val, Ev.all ((X _).property.1.mono (sub_le_self _ (hb _).le)),
    fun j => (Ev.le_n j).mono (fun hn => (X _).property.2.lower (by omega)), fun j => ?_⟩
  -- For order j, start bounding at step j; total subsequent budget b j.
  obtain ⟨a, ha⟩ := ((X j).property.1.good.profile.sub h.profile).cBd j
  have hx (n : ℕ) (hn : j ≤ n) :
      CBd j ((X n).val.profile-S.profile) (a + b j - b n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using ha
    | succ n hn ih =>
      rw [← sub_add_sub_cancel _ (X n).val.profile S.profile]
      have hc := (hf' n (X n)).cost.lower (by omega : j ≤ k+n)
      exact (hc.add ih).mono (by linarith only [hb' n])
  exact ⟨a + b j, (Ev.le_n j).mono fun hn => (hx _ hn).mono (sub_le_self _ (hb _).le)⟩

lemma small_cost {φ : ℋ Source.Profile} (h : ∀ r > 0, Ev (CBd k φ r)) :
    ∃ s : ℋ ℝ, Cv s (0 : ℝ) ∧ Ev (CBd k φ s) := by
  obtain ⟨n, hn, he⟩ := diagonal (p := fun n => CBd k φ (slack n)) (fun n => h _ (slack_pos n))
  exact ⟨_, hn.cv_slack, he⟩

lemma profile_limit {f : ℋ Source.Profile} (hB : Pack B)
    (hv : Ev (Source.Valid f)) (hs : Ev (tsupport f ⊆ B)) (hc : Ev (CBd k f r))
    (hb : ∀ j, ∃ a, Ev (CBd j f a)) :
    ∃ g, Source.Valid g ∧ tsupport g ⊆ B ∧ CBd k g r ∧
      ∀ j ε, 0 < ε → Ev (CBd j (f-g) ε) := by
  obtain ⟨g, hg⟩ := exists_cvJet (f := f) (k := ⊤) isOpen_univ (by
    intro y _ x _
    rw [top_add]
    refine Gauge.Sym.of_fin fun j _ => ?_
    obtain ⟨_, ha⟩ := hb j
    exact (Gauge.Sym.of_cb ha x).mono (.const _))
  have hj y := hg y trivial y cv_const
  have ht : tsupport g ⊆ B := closure_minimal (fun y hy => by
    by_contra h
    have he : Cv (f y) 0 := cv_const.congr_ev (hs.mono fun hs =>
      (image_eq_zero_of_notMem_tsupport (fun hy => h (hs hy))).symm)
    exact hy (tendsto_nhds_unique (hj y).val he)) hB.compact.isClosed
  have hvg : Source.Valid g :=
    ⟨fun y _ => (hj y).reg,
      hB.compact.of_isClosed_subset (isClosed_tsupport _) ht, fun x hx => hB.off x (ht hx)⟩
  refine ⟨g, hvg, ht, ⟨contDiff_iff_contDiffAt.mpr (fun y => (hj y).reg.lower le_top), ?_⟩,
    fun j ε hε => ?_⟩
  · exact fun w hw y => le_of_tendsto ((hj y).cv w le_top).norm (hc.mono fun h => h.bound w hw y)
  refine Ev.cBd (fun x => hv.mono fun h => ((h.sub hvg).reg x).lower le_top)
    (.all hε.le) (fun w _ x hx => ?_)
  obtain ⟨y, _, hx⟩ := exists_cv_mem hB.compact
    ((hx.and hs).mono fun h => union_subset h.2 ht (tsupport_sub _ _ h.1))
  have hz := ((hg y trivial x hx).sub (CvJet.fixed (hj y).reg hx)).cv w le_top
  have hl : ‖pds w (g-g) y‖ < ε := by rw [sub_self, Pi.zero_def, pds_zero, norm_zero]; exact hε
  exact hz.norm.eventually (ge_mem_nhds hl)

/-!
## Continuity of site jets

Although high-frequency steps are small at growing orders, a final pass to
a message limit must be reflected in *every* jet, not just low jets in the
continuation topology. We get uniform smooth bounds there via the wedge
upgrade, then interpolate `cvJet_of_pointwise`.
-/

open Wedge

omit [c.Ready] in
lemma Move.feed (h : Move S B δ T) :
    T.orbit.feed = S.orbit.feed + .ofProfile (T.profile-S.profile) := by
  change (T.v, T.profile, 0) = (S.v+0, S.profile + (T.profile-S.profile), 0+0)
  rw [h.soft.v, add_zero, add_sub_cancel, add_zero]

/-- Convergence by high moves of arbitrarily small cost in arbitrarily high norms. -/
structure Tracks (S : Station c) (B : Set (X 3)) (T : ℋ (Station c)) : Prop where
  cv : Station.Cvg T S
  small (j : ℕ) (ε : ℝ) (_ : 0 < ε) : Ev (High S B j ε T)

omit [c.Ready] in
lemma Tracks.good {T : ℋ (Station c)} (ht : Tracks S B T) : Ev T.Good :=
  (ht.small 0 1 one_pos).mono fun h => h.good

lemma tracks_near (h : S.Good) (hB : Pack B) {T : ℋ (Station c)} (ht : Tracks S B T) :
    Near S.orbit T.orbit := by
  obtain ⟨r, hr, hc⟩ := small_cost fun ε hε =>
    (ht.small (profileReg c) ε hε).mono fun h => h.cost
  have hx := ht.small 0 1 one_pos
  refine ⟨hx.mono (fun h => h.stage), ht.good.mono (fun h => h.host.candidate),
    ht.cv.delta h ht.good, .inl h.tune, ht.good.mono (fun h => h.profile), B, r, hB.box, hr, ?_⟩
  evt [hx, hc] with hx hc
  rw [hx.feed, add_sub_cancel_left]
  exact ⟨(norm_zero.trans_le hc.nonneg), hx.supp, hc, CBd.zero.mono hc.nonneg⟩

lemma Pack.profile {φ : Source.Profile} (h : Source.Valid φ) : Pack (tsupport φ) :=
  ⟨h.compact, h.offAxis⟩

lemma Pack.union (h : Pack B) {A} (h' : Pack A) : Pack (B ∪ A) :=
  ⟨h.compact.union h'.compact, fun x hx => hx.elim (h.off x) (h'.off x)⟩

omit [c.Ready] in
lemma Move.full_supp (h : Move S B δ T) :
    tsupport T.profile ⊆ B ∪ tsupport S.profile := by
  rw [← sub_add_cancel T.profile S.profile]
  exact (tsupport_add ..).trans (union_subset_union h.supp Subset.rfl)

section
variable (h : S.Good) (hB : Pack B) {T : ℋ (Station c)} (ht : Tracks S B T)
include h hB ht

lemma clear_deck (hε : 0 < ε) :
    ∃ D, S.Deck D ∧ D.patch < ε ∧ Tail.Clear ordinary S.v D (T.deckPlay D) := by
  have hA := hB.union (Pack.profile h.profile)
  obtain ⟨D, hd, hp, hc⟩ := h.exists_home_deck hB.compact hB.off hε
  have hx := ht.small 0 1 one_pos
  refine ⟨D, hd, hp, (hd.family ht.cv (hx.mono fun h =>
    ⟨h.good, h.soft.v.symm, Tail.fitsLow_of_packed hc hd.sound h.full_supp⟩)
    ?_
    (Tail.contained_of_compact _ hA.compact hA.off (hx.mono fun h => h.full_supp))
    (Station.snap_of_bounded _ ht.good ((tracks_near h hB ht).state_bound h.host))).2⟩
  refine fun x => Gauge.Sym.of_fin fun j _ => ?_
  obtain ⟨a, ha⟩ := h.profile.cBd j
  refine (Gauge.Sym.of_cb ?_ x).mono (.const (1+a))
  evt [ht.small j 1 one_pos] with hm
  rw [← sub_add_cancel T.profile S.profile]
  exact hm.cost.add ha

lemma slot_jets (t : ℋ ℝ) (u : ℝ) (hc : Cv t u) :
    CvJet ⊤ T.slots t S.slots u := by
  obtain ⟨D, -, -, hd⟩ := clear_deck h hB ht one_pos
  refine cvJet_of_pointwise isOpen_univ ?_ (fun x _ => (ht.cv.slots x x cv_const).val) _ trivial _ hc
  intro x _ y _
  rw [top_add]
  exact hd.slots y

lemma aligned_jets {y : X 4} (hy : gap (S.H .inner) y < 0)
    {x : ℋ (X 4)} (hx : Cv x (S.orbit.psi y)) :
    CvJet ⊤ T.orbit.G x S.orbit.G (S.orbit.psi y) := by
  have hy' := off_center h hy
  obtain ⟨D, hd, hp, hc⟩ := clear_deck h hB ht (norm_pos_iff.mpr (sub_ne_zero.mpr hy'))
  rw [← hd.sound.center] at hy' hp
  have hv := hd.nest.strict y hy.le hy'
  let A := interior D.wedge ∩ {z | D.patch < ‖D.rel z‖}
  have ho : IsOpen A := isOpen_interior.inter (isOpen_lt continuous_const
    (X.continuous_tail.sub continuous_const).norm)
  refine cvJet_of_pointwise ho ?_ ?_ _ ⟨hv, hp⟩ _ hx
  · intro z hz x hx
    rw [top_add]
    refine hc.smooth.outside x ?_
    refine (hx.ev (ho.eventually_mem hz)).mono fun hx =>
      ⟨trivial, interior_subset hx.1, fun hs => ?_⟩
    have hr := (hd.sound.room _ (hd.sound.cove_mono (by linarith only [hd.sound.tail_pos] :
        D.tail ≤ 20*D.tail)
      (hd.sound.band_subset_cove (hd.sound.tail_small.le.trans (by norm_num)) hs))).1
    exact (not_lt_of_ge ((by linarith only [hd.sound.patch_pos] :
      D.patch / 4 ≤ D.patch).trans (le_of_lt hx.2))) hr
  · intro z hz
    exact (ht.cv.lab h ht.good cv_const (Ev.all (interior_subset hz.1).1.1)).2.val

lemma lab_jets {y : X 4} (hy : gap (S.H .inner) y < 0)
    {x : ℋ (X 4)} (hx : Cv x y) :
    CvJet ⊤ (T.G .inner) x (S.G .inner) y := by
  have hg' : CvJet ⊤ T.orbit.g x S.orbit.g y :=
    Play.cv_lab _ _ h.solves (ht.good.mono fun h => h.solves) (slot_jets h hB ht) hx
      fun ha => aligned_jets h hB ht hy ha
  exact CvJet.pi (fun i => CvJet.pi (fun j => hg'.apply s(i, j)))

lemma flat_limit (hy : gap (S.H .inner) d.site < 0) (hf : Ev (Flat T d k)) : Flat S d k := by
  have hr := (inside_regular h hy).temporal
  have hj := lab_jets h hB ht hy cv_const
  have hx : Cv (tape k (T.G .inner) d.site) (tape k (S.G .inner) d.site) :=
    tendsto_pi_nhds.mpr fun w => hj.cv w.val le_top
  have hc : Cv (Gate.read k (T.G .inner) d.site) (Gate.read k (S.G .inner) d.site) :=
    hx.post (Gate.Core.read_reg (t := tape k (S.G .inner) d.site) hr).continuousAt
  exact tendsto_nhds_unique hc (cv_const.congr_ev (hf.mono fun hf => Eq.symm hf))

end

/-!
## Taking a branch limit; using local uniqueness
-/

lemma high_exists (h : S.Good) (hs : S.Stable) (hB : Pack B) (he : 0 < ε) :
    ∃ r > 0, ∀ φ : Source.Profile, Source.Valid φ → tsupport φ ⊆ B →
      CBd (profileReg c) φ r →
      ∃ T, High S B (profileReg c) ε T ∧ T.profile = S.profile + φ := by
  refine obtain_tiny (Ev.forall_imp.mpr fun φ hv =>
    Ev.imp_iff.mpr fun hb => Ev.imp_iff.mpr fun hc => ?_)
  obtain ⟨T, _, hp, ht⟩ := high_ev h hs hB le_rfl hv hb tiny_cv hc
  exact Ev.exists_iff.mpr ⟨T, (ht ε he).and hp⟩

lemma high_uniq (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (hy : ∀ᶠ x in 𝓝 d.site, gap (S.H .inner) x < 0) :
    ∃ r > 0, ∀ T U, High S B (profileReg c) r T → High S B (profileReg c) r U →
      T.profile = U.profile → ∀ j, Flat T d j → Flat U d j := by
  obtain ⟨r, hr, hu⟩ := h.host.uniq_change hs hB.box
  refine ⟨r, hr, fun T U ht hv he j hf => ?_⟩
  have hg := (hu _ (ht.good.profile.sub h.profile) ht.supp ht.cost
    _ _ ht.stage ht.feed ht.good.host.candidate hv.stage (he.symm ▸ hv.feed)
    hv.good.host.candidate ht.delta hv.delta).same.g
  have hl : (U.G .inner) =ᶠ[𝓝 d.site] T.G .inner :=
    hy.mono fun _ hx => congrArg ER.unpack (hg (ht.good.lab_univ.ge (h.inside_tube hx.le))).symm
  unfold Flat Gate.read
  rw [tape_congr hl]
  exact hf

lemma tracks_exists (h : S.Good) (hs : S.Stable) (hB : Pack B)
    {φ : ℋ Source.Profile} (hv : Ev (Source.Valid φ)) (hb : Ev (tsupport φ ⊆ B))
    (hc : ∀ j ε, 0 < ε → Ev (CBd j φ ε)) :
    ∃ T : ℋ (Station c), Tracks S B T ∧ Ev (T.profile = S.profile + φ) := by
  obtain ⟨r, hr, hc'⟩ := small_cost (hc (profileReg c))
  obtain ⟨T, ht, hp, hm⟩ := high_ev h hs hB le_rfl hv hb hr hc'
  refine ⟨T, ⟨ht, fun j ε hε => ?_⟩, hp⟩
  evt [hm ε hε, hp, hc j ε hε] with hm hp hc
  exact ⟨hm.toMove, by rw [hp, add_sub_cancel_left]; exact hc, hm.delta⟩

/-- Infinite iteration. No global topology of stations is needed:
take a profile limit and work by branch uniqueness below a fixed radius. -/
lemma all_steps_high (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (he : 0 < ε) (hp : ∀ T, Move S B ε T → ReadyAt T d B)
    (hk : 1 ≤ k) (hl : 10*c.r ≤ k) (hf : Flat S d k) :
    ∃ T, Move S B ε T ∧ ∀ j, Flat T d j := by
  -- Radii: uniqueness at u; existence within w ≤ u/2 for profiles small at r.
  obtain ⟨u, hu, uniq⟩ := high_uniq h hs hB (hp S ((Move.refl h hs).mono he.le)).inside
  let w := min ε (u/2)
  obtain ⟨r, hr, adj⟩ := high_exists h hs hB (by unfold w; positivity : 0 < w)
  let a := min w r
  have ae : a ≤ ε := (min_le_left ..).trans (min_le_left ..)
  have au : a ≤ u := (min_le_left ..).trans ((min_le_right ..).trans (half_le_self hu.le))
  -- Sample many steps T and take a profile limit; high steps give the bounds.
  obtain ⟨T, ht, flat, hb⟩ := high_steps h hs hB (ε := a) (by unfold a w; positivity)
    (fun _ hm => hp _ (hm.mono ae)) hk hl hf
  have hv := ht.mono fun ht => ht.good.profile.sub h.profile
  have hsup := ht.mono fun ht => ht.supp
  have ht' := ht.mono fun ht => ht.lower (by unfold profileReg; omega : profileReg c ≤ k)
  obtain ⟨g, hg, hgB, hsmall, hc⟩ := profile_limit hB hv hsup (ht'.mono fun ht => ht.cost) hb
  -- Candidate limit U by realizing this profile.
  obtain ⟨U, hU, hUp⟩ := adj g hg hgB (hsmall.mono (min_le_right ..))
  have hm := hU.toMove.mono (min_le_left ..)
  -- Track the profiles of T approaching U via nearby stations V.
  obtain ⟨V, hV, hVp⟩ := tracks_exists hU.good hU.stable hB (hv.mono fun hv => hv.sub hg)
    (hsup.mono fun hs => (tsupport_sub ..).trans (union_subset hs hgB)) hc
  refine ⟨U, hm, fun j => flat_limit hU.good hB hV (hp U hm).inside.self_of_nhds ?_⟩
  -- T and V: same profile, small high moves from S. Transfer flatness from T to V.
  evt [ht', hV.small (profileReg c) _ (half_pos hu), hVp, flat j] with ht hh he hf
  have hw : w + u/2 ≤ u := (add_le_add (min_le_right ..) le_rfl).trans (add_halves u).le
  exact uniq T V (ht.mono au) ((hU.trans hh).mono hw) (by rw [he, hUp]; abel) j hf

lemma all_steps (h : S.Good) (hs : S.Stable) (hB : Pack B)
    (he : 0 < ε) (hp : ∀ T, Move S B ε T → ReadyAt T d B) :
    ∃ T, Move S B ε T ∧ ∀ j, Flat T d j := by
  obtain ⟨T, ht, hf⟩ := finite_steps h hs hB (half_pos he)
    (fun _ ht => hp _ (ht.mono (half_le_self he.le))) (Nat.succ_pos (10*c.r))
  obtain ⟨U, hu, hf⟩ := all_steps_high ht.good ht.stable hB (half_pos he)
    (fun _ hu => hp _ (add_halves ε ▸ ht.trans hu)) (by omega) (by omega) hf
  exact ⟨U, add_halves ε ▸ ht.trans hu, hf⟩

/-!
## Assembly with a marker

The only localization needed: one's own profile can be sensed by
scaling if an isolated pulse is planted.
-/

/-- Marker criterion for obtaining a detector. -/
@[expose] public def CanMark (c : Source.Config) : Prop :=
  ∀ (S : Station c), S.Good → 2 < S.L → ∀ (d : Passage.Design), S.Roomy d →
    ∀ B, Pack B → ∃ (φ : Source.Profile) (δ : ℝ), Source.Valid φ ∧ 0 < δ ∧
      ∀ T : Station c, T.Good → T.Stable → T.L = S.L → Station.soft δ S T →
        ∀ a : ℝ, a ≠ 0 → tsupport (T.profile - a • φ) ⊆ B →
        ∃ f, Detector T d f

lemma plant (h : S.Good) (hs : S.Stable) {φ : Source.Profile} (hv : Source.Valid φ)
    (he : 0 < ε) :
    ∃ (a : ℝ) (T : Station c), a ≠ 0 ∧ Move S (tsupport φ) ε T ∧ T.profile = S.profile + a • φ := by
  obtain ⟨r, hr, hp⟩ := high_exists h hs (Pack.profile hv) he
  obtain ⟨b, hb⟩ := hv.cBd (profileReg c)
  have hb1 : 0 < b + 1 := add_pos_of_nonneg_of_pos hb.nonneg one_pos
  let a := r / (b+1)
  have ha : 0 < a := div_pos hr hb1
  have hc : ‖a‖ * b ≤ r :=
    calc
      _ ≤ ‖a‖ * (b+1) := by gcongr; linarith only
      _ = r := by rw [Real.norm_of_nonneg ha.le, div_mul_cancel₀ _ hb1.ne']
  obtain ⟨T, ht, he⟩ := hp _ (hv.smul a) (tsupport_smul_subset_right (fun _ => a) φ)
    ((hb.const_smul a).mono hc)
  exact ⟨a, T, ha.ne', ht.toMove, he⟩

/-- Good stable station → station with a flat-jet site, in a design
with the required margins; also with a detector for its own scaling. -/
public theorem assemble (mark : CanMark c) (hg : S.Good) (hs : S.Stable) :
    ∃ a : Anchor c, a.Good S.v.κ := by
  obtain ⟨T, d, r, h, hs, hv, hL, hr, room⟩ := choose_site hg hs
  obtain ⟨B, hB, hready⟩ := choose_pack T d
  obtain ⟨φ, δ, hφ, hδ, detect⟩ := mark T h hL d
    (room T h rfl rfl ((Station.soft.refl T).mono hr.le)) _ (hB.union (Pack.profile h.profile))
  let p := min (r/2) δ / 2
  have hp : 0 < p := by unfold p; positivity
  have pp : p + p = min (r/2) δ := add_halves _
  have pr : p+p ≤ r/2 := pp.le.trans (min_le_left ..)
  obtain ⟨a, U, ha, hu, he⟩ := plant h hs hφ hp
  obtain ⟨V, hV, flat⟩ := all_steps hu.good hu.stable hB hp (fun V hV => by
    have hm := hu.soft.trans hV.soft
    exact hready V hV.good hV.stable hm.v.symm (room V hV.good (hV.period.trans hu.period)
      (hV.par.trans hu.par) (hm.mono (pr.trans (half_le_self hr.le)))))
  have hm := hu.soft.trans hV.soft
  have hl := hV.period.trans hu.period
  obtain ⟨f, hf⟩ := detect V hV.good hV.stable hl (hm.mono (pp.le.trans (min_le_right ..))) a ha
    (by
      have he' : U.profile - a • φ = T.profile := by rw [he, add_sub_cancel_right]
      rw [← sub_add_sub_cancel V.profile U.profile, he']
      exact (tsupport_add ..).trans (union_subset_union hV.supp Subset.rfl))
  refine ⟨⟨V, d, f⟩, hf, hV.good, hV.stable, congrArg Rates.κ (hm.v.symm.trans hv),
    hl.symm ▸ le_trans (by norm_num) hL.le, flat,
    ⟨_, half_pos hr, fun W hw hl' he hx => ?_⟩⟩
  exact room W hw (hl'.trans hl) (he.trans (hV.par.trans hu.par))
    ((hm.trans hx).mono ((add_le_add pr le_rfl).trans (add_halves r).le))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry
