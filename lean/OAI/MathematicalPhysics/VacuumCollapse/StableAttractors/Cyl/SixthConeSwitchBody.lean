module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCross
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

/-!
# Through ray calculus

Core of `SwitchAPI`. `Ride` bundles exit with the basic geometry assumptions,
to amortize parameters. We also work with the open conditions of restart
(shift the launch to a different slice, still below radius .5) and through-flow
to a slice (`Active`, not requiring to stay within tube on the last part —
purposeful because we'll want identities of germs even on the rim).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Est

open Set Function Filter Topology Ray

/-! ## Basics -/

variable {k : ℕ∞}

abbrev track (G : GField) (a : ℝ) (z : Phase 3) (b : ℝ) := event b (flow G 0 a b z)

variable {G : GField} {g : Pair} {z : Phase 3} {s : Side} {a b u t R : ℝ}

lemma track_deriv (seg : Flows G 0 a b z) :
    HasDerivAt (track G a z) (event 1 (rhs G 0 b (flow G 0 a b z))) b :=
  ((Moves.id b 1).cons (.fst (Moves.of_deriv seg.hasDerivAt))).to_deriv

lemma seg_of_ends (hg : GoodSide k s G) (hk : 2 ≤ k) (seg : Flows G 0 a b z)
    (hx : len z.1 ≤ 1) (hy : len (flow G 0 a b z).1 ≤ 1) :
    Segment G a b z (tube 1) := by
  rcases le_total 0 (s.sign * (b-a)) with h|h
  · exact hg.segment hk seg.start.snd_ne hx h
  have h' : 0 ≤ s.sign * (a-b) := by rwa [← neg_sub b a, mul_neg, neg_nonneg]
  simpa only [seg.flow_symm] using (hg.segment hk seg.good.snd_ne hy h').symm

lemma segment_reg (seg : Segment G a b z (tube 1)) (hg : GoodSide (k+1) s G) :
    CAt k (fun q => flow G 0 q.1 q.2.1 q.2.2) (a, b, z) :=
  seg.reg_of fun x hx => (hg.good x hx).smooth

/-! ## Rim crossings on the inner side -/

abbrev legIn (g : Pair) (u : ℝ) (z : Phase 3) (t : ℝ) := flow (g .inner) 0 u t z
abbrev legSeg (g : Pair) (u : ℝ) (z : Phase 3) (t : ℝ) :=
  Segment (g .inner) u t z (tube 1)

lemma in_mono (hg : Good 3 g) (ha : legSeg g u z a) (hb : legSeg g u z b)
    (hab : a < b) (hx : 0.5 ≤ len (legIn g u z a).1) :
    len (legIn g u z a).1 < len (legIn g u z b).1 := by
  have h := hg.over_segment (by simp [Side.sign, hab.le]) (hb.change ha)
  have hf : len (dflow (g .inner) b a (legIn g u z b)).1 = len (legIn g u z a).1 :=
    congrArg (fun w => len w.1) (hb.flows.flow_change ha.flows)
  rw [hf] at h
  exact (lt_add_of_pos_right _ (abs_pos.mpr (sub_ne_zero.mpr hab.ne))).trans_le (h hx).2

structure RimCross (g : Pair) (u : ℝ) (z : Phase 3) (R t : ℝ) : Prop where
  good : Good 3 g
  low : 0.5 ≤ R
  start : len z.1 < 0.5
  seg : legSeg g u z t
  rim : len (legIn g u z t).1 = R

namespace RimCross
variable (r : RimCross g u z R t)
include r

lemma high : R ≤ 1 := r.rim ▸ r.seg.mem

lemma over : event t (legIn g u z t) ∈ over :=
  ⟨r.low.trans_eq r.rim.symm, r.seg.mem⟩

lemma gt (ha : legSeg g u z a) (h : t < a) :
    R < len (legIn g u z a).1 :=
  r.rim.symm.trans_lt (in_mono r.good r.seg ha h r.over.1)

lemma lt_iff (ha : legSeg g u z a) :
    len (legIn g u z a).1 < R ↔ a < t := by
  rcases lt_trichotomy a t with h|rfl|h
  · refine iff_of_true (lt_of_not_ge fun he => ?_) h
    exact (in_mono r.good ha r.seg h (r.low.trans he)).not_ge (r.rim.trans_le he)
  · rw [r.rim]; simp
  · exact iff_of_false (r.gt ha h).not_gt h.not_gt

lemma eq_iff (ha : legSeg g u z a) :
    len (legIn g u z a).1 = R ↔ a = t :=
  ⟨fun e => le_antisymm
    (le_of_not_gt fun h => (r.gt ha h).ne e.symm)
    (le_of_not_gt fun h => ((r.lt_iff ha).mpr h).ne e),
    fun h => h.symm ▸ r.rim⟩

lemma lt : u < t := (r.lt_iff (r.seg.mono left_mem_uIcc)).mp (by
  rw [legIn, flow_self]
  exact r.start.trans_le r.low)

lemma time_eq : rimTime g R u z = t :=
  IsLeast.csInf_eq ⟨⟨r.lt.le, r.seg, r.rim⟩, by
    rintro a ⟨_, ha, he⟩; exact ((r.eq_iff ha).mp he).ge⟩

lemma transverse :
    0 < deriv (fun a => len (legIn g u z a).1) t := by
  have hp := (over_rad r.over).1
  have hd := (track_deriv r.seg.flows)
  have hr := (rad_cAt hp).diff1.hasFDerivAt.comp_hasDerivAt t hd
  have he := (r.good.switch .inner r.over).rad_speed hp r.seg.flows.good.metric.temporal
    (r.seg.flows.good.future_base le_rfl) rfl
  simp only [Side.sign, neg_one_mul, neg_lt_neg_iff] at he
  exact (zero_lt_one.trans he).trans_eq hr.deriv.symm

lemma local_time (hk : 1 ≤ k) (hg : Good (k+1) g) :
    CAt k (fun p => rimTime g R p.1 p.2) (u, z) ∧
      ∀ᶠ p in 𝓝 (u, z), RimCross g p.1 p.2 R (rimTime g R p.1 p.2) := by
  let F : (ℝ × Phase 3) × ℝ → ℝ := fun q => len (legIn g q.1.1 q.1.2 q.2).1
  have d : CAt k F ((u, z), t) := by
    have hp : (legIn g u z t).1 ≠ 0 := rad_pos.mp (over_rad r.over).1
    have h0 : CAt k (fun q => (q.1.1, q.2, q.1.2)) ((u, z), t) := by est
    exact CAt.thenPost (CAt.thenPost h0 (segment_reg r.seg (hg.side _))).fst (contDiffAt_len hp)
  obtain ⟨τ, dτ, hτ, he, -⟩ := d.implicit_solution hk (invertible_real r.transverse.ne')
  have ht : Tendsto τ (𝓝 (u, z)) (𝓝 t) := hτ ▸ dτ.continuousAt
  have h : ∀ᶠ p in 𝓝 (u, z), RimCross g p.1 p.2 R (τ p) := by
    filter_upwards [he, (continuous_len.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds r.start),
      (continuousAt_fst.prodMk_nhds (ht.prodMk_nhds continuousAt_snd)).eventually
        r.seg.flows.eventually] with p he hp hf
    have hr := he.trans r.rim
    exact ⟨r.good, r.low, hp, seg_of_ends (r.good.side _) (by decide) hf
      (hp.le.trans (r.low.trans r.high)) (hr.trans_le r.high), hr⟩
  exact ⟨dτ.congr (h.mono fun _ h => h.time_eq), h.mono fun _ h => by rwa [h.time_eq]⟩

lemma restart (ha : legSeg g u z a) (hx : len (legIn g u z a).1 < 0.5) :
    RimCross g a (legIn g u z a) R t :=
  ⟨r.good, r.low, hx, ha.change r.seg, by rw [legIn, ha.flows.flow_change r.seg.flows]; exact r.rim⟩

lemma dilate {c : ℝ} (hc : 0 < c) : RimCross g u (dil c z) R t :=
  ⟨r.good, r.low, r.start, r.seg.to_dil hc, by rw [legIn, r.seg.flows.flow_dil hc]; exact r.rim⟩

end RimCross

abbrev gate (g : Pair) (u : ℝ) (z : Phase 3) := rimTime g 0.5 u z
abbrev crest (g : Pair) (u : ℝ) (z : Phase 3) := legIn g u z (gate g u z)

structure Ride (g : Pair) (u : ℝ) (z : Phase 3) : Prop where
  exits : Exits g u z
  good : Good 3 g

lemma RimCross.ride (r : RimCross g u z 1 t) : Ride g u z := by
  have e := r.time_eq
  subst t
  exact ⟨⟨r.start, r.lt, r.seg, r.rim⟩, r.good⟩

lemma half_mem : (0.5:ℝ) ∈ Icc 0.5 1 := ⟨le_rfl, by norm_num⟩
lemma one_mem : (1:ℝ) ∈ Icc 0.5 1 := ⟨half_mem.2, le_rfl⟩

namespace Ride
open scoped EO

variable (r : Ride g u z)
include r

lemma top : RimCross g u z 1 (endTime g u z) :=
  ⟨r.good, half_mem.2, r.exits.start, r.exits.seg, r.exits.rim⟩

lemma nz : z.2 ≠ 0 := r.top.seg.flows.start.snd_ne

lemma inner : legSeg g u z t ↔ t ≤ endTime g u z := by
  constructor
  · exact fun seg => le_of_not_gt fun h => (r.top.gt seg h).not_ge seg.mem
  · intro ht
    rcases le_total u t with hu|hu
    · exact r.top.seg.mono (Icc_subset_uIcc ⟨hu, ht⟩)
    · exact (r.good.side _).segment (by decide) r.nz r.top.seg.start (by simp [Side.sign, hu])

lemma crosses (hR : R ∈ Icc 0.5 1) : RimCross g u z R (rimTime g R u z) := by
  have c : ContinuousOn (fun t => len (legIn g u z t).1) (Icc u (endTime g u z)) := by
    intro t ht
    exact (continuous_len.continuousAt.comp
      (r.inner.mpr ht.2).flows.hasDerivAt.continuousAt.fst).continuousWithinAt
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc r.top.lt.le c (show R ∈ _ from ⟨by
    rw [legIn, flow_self]; exact r.top.start.le.trans hR.1,
    hR.2.trans_eq r.top.rim.symm⟩)
  have hc : RimCross g u z R t := ⟨r.good, hR.1, r.top.start, r.inner.mpr ht.2, he⟩
  exact hc.time_eq.symm ▸ hc

lemma bottom : RimCross g u z 0.5 (gate g u z) := r.crosses half_mem

lemma near : ∀ᶠ p in 𝓝 (u, z), Ride g p.1 p.2 :=
  (r.top.local_time (k := 2) (by decide) r.good).2.mono fun _ h => h.ride

lemma rim_reg (hg : Good (k+1) g) (hR : R ∈ Icc 0.5 1) :
    CAt k (fun p => rimTime g R p.1 p.2) (u, z) := by
  rcases le_total 1 k with h|h
  · exact ((r.crosses hR).local_time h hg).1
  · exact ((r.crosses hR).local_time (k := 2) (by decide) r.good).1.lower (h.trans (by decide))

lemma gate_reg (hg : Good (k+1) g) :
    CAt k (fun p => gate g p.1 p.2) (u, z) :=
  r.rim_reg hg half_mem

lemma end_cont : ContinuousAt (fun p => endTime g p.1 p.2) (u, z) :=
  (r.rim_reg (k := 2) r.good one_mem).continuousAt

lemma crest_reg (hg : Good (k+1) g) :
    CAt k (fun p => crest g p.1 p.2) (u, z) :=
  CAt.thenPost (contDiffAt_fst.prodMk ((r.gate_reg hg).prodMk contDiffAt_snd))
    (segment_reg r.bottom.seg (hg.side _))

/-! ## Chart switch -/

lemma birth_reg (hg : Good (k+1) g) :
    CAt k (fun p => birth g p.1 p.2) (u, z) :=
  contDiffAt_const.sub (r.gate_reg hg)

lemma cross_time_gate :
    crossTime .inner (gate g u z) (crest g u z) = birth g u z :=
  congrArg (· - gate g u z) r.bottom.rim

lemma crest_ne : (crest g u z).2 ≠ 0 := r.bottom.seg.flows.good.snd_ne

lemma newborn_reg (hg : Good (k+1) g) :
    CAt k (fun p => newborn g p.1 p.2) (u, z) :=
  CAt.thenPost ((r.gate_reg hg).prodMk (r.crest_reg hg))
    ((hg.of_le (show k ≤ k+1 by enat_omega)).crossPhase_reg .inner r.bottom.over r.crest_ne)

lemma newborn_ne : (newborn g u z).2 ≠ 0 :=
  r.good.crossPhase_snd_ne .inner r.bottom.over r.crest_ne

lemma newborn_event :
    event (birth g u z) (newborn g u z) = cross .inner (event (gate g u z) (crest g u z)) := by
  rw [← r.cross_time_gate]
  exact event_crossPhase ..

lemma newborn_cross :
    crossPhase g .outer (birth g u z) (newborn g u z) = crest g u z := by
  rw [← r.cross_time_gate]
  exact r.good.crossPhase_crossPhase .inner r.bottom.over

lemma newborn_time :
    crossTime .outer (birth g u z) (newborn g u z) = gate g u z := by
  rw [crossTime, r.newborn_event]
  exact congrArg (fun x => x 0) (cross_cross (s := .inner) (over_rad r.bottom.over))

lemma newborn_len : len (newborn g u z).1 = 1 := by
  have h0 : rad (event (gate g u z) (crest g u z)) = 0.5 := r.bottom.rim
  change rad (event (birth g u z) (newborn g u z)) = 1
  rw [r.newborn_event, rad_cross (over_rad r.bottom.over), h0]
  norm_num

lemma outer (ht : birth g u z ≤ t) :
    Segment (g .outer) (birth g u z) t (newborn g u z) (tube 1) :=
  (r.good.side _).segment (by decide) r.newborn_ne r.newborn_len.le (by simp [Side.sign, ht])

lemma over_inner (ht : t ≤ endTime g u z) (ho : event t (legIn g u z t) ∈ over) :
    gate g u z ≤ t ∧ Segment (g .inner) (gate g u z) t (crest g u z) over := by
  have seg := r.inner.mpr ht
  have h := le_of_not_gt (mt (r.bottom.lt_iff seg).mpr (not_lt.mpr ho.1))
  refine ⟨h, ⟨(r.bottom.seg.change seg).flows, ?_⟩⟩
  rw [uIcc_of_le h]
  intro b hb
  have s := r.inner.mpr (hb.2.trans ht)
  rw [r.bottom.seg.flows.flow_change s.flows]
  exact ⟨le_of_not_gt (mt (r.bottom.lt_iff s).mp hb.1.not_gt), s.mem⟩

lemma cross_rule (ht : Window g s u t z) (ho : event t (through g s u t z) ∈ over) :
    let t' := crossTime s t (through g s u t z)
    Window g s.other u t' z ∧ through g s.other u t' z = crossPhase g s t (through g s u t z) := by
  cases s with
  | inner =>
    obtain ⟨h, seg⟩ := r.over_inner ht ho
    have he : flow (g .inner) 0 (gate g u z) t (crest g u z) = through g .inner u t z :=
      r.bottom.seg.flows.flow_change (r.inner.mpr ht).flows
    constructor
    · change birth g u z ≤ _
      rw [← r.cross_time_gate, ← he]
      rcases h.lt_or_eq with h|rfl
      · exact (r.good.crossTime_lt (by decide) seg h).le
      · rw [flow_self]
    · have hc := r.good.cross_flow (by decide) seg
      rwa [r.cross_time_gate, he] at hc
  | outer =>
    change birth g u z ≤ t at ht
    have seg := (r.good.over_segment (by simp [Side.sign, ht]) (r.outer ht) ho.1).1
    have si := r.good.cross_segment (by decide) seg
    have he := r.good.cross_flow (by decide) seg
    rw [r.newborn_time, r.newborn_cross] at si he
    exact ⟨r.inner.mp (r.bottom.seg.trans (si.subset over_subset)),
      (r.bottom.seg.flows.flow_trans si.flows).symm.trans he⟩

end Ride

/-! ## Rays in each side -/

/-- Starting side-time and phase. -/
def entry (g : Pair) (s : Side) (u : ℝ) (z : Phase 3) : ℝ × Phase 3 :=
  match s with
  | .inner => (u, z)
  | .outer => (birth g u z, newborn g u z)

lemma through_eq (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) :
    through g s u t z = flow (g s) 0 (entry g s u z).1 t (entry g s u z).2 := by cases s <;> rfl

/-- Open domain just requiring through-flow to exist. -/
structure Active (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Prop where
  ride : Ride g u z
  flows : Flows (g s) 0 (entry g s u z).1 t (entry g s u z).2

abbrev fullThrough (g : Pair) (s : Side) (p : ℝ × ℝ × Phase 3) :=
  through g s p.1 p.2.1 p.2.2

lemma full_eq (g : Pair) (s : Side) : fullThrough g s =
    fun p => flow (g s) 0 (entry g s p.1 p.2.2).1 p.2.1 (entry g s p.1 p.2.2).2 :=
  funext fun _ => through_eq ..

namespace Ride
variable (r : Ride g u z)
include r

lemma entry_reg (s : Side) (hg : Good (k+1) g) :
    CAt k (fun p => entry g s p.1 p.2) (u, z) := by
  cases s
  · exact contDiffAt_id
  · exact (r.birth_reg hg).prodMk (r.newborn_reg hg)

lemma entry2 (s : Side) : CAt 2 (fun p => entry g s p.1 p.2) (u, z) :=
  r.entry_reg s r.good

omit r in
lemma args (he : CAt k (fun p => entry g s p.1 p.2) (u, z)) (t : ℝ) :
    CAt k (fun p => ((entry g s p.1 p.2.2).1, p.2.1, (entry g s p.1 p.2.2).2)) (u, t, z) := by
  have h : CAt k (fun p => (p.1, p.2.2)) (u, t, z) := by est
  exact (CAt.thenPost h he).fst.prodMk (contDiffAt_snd.fst.prodMk (CAt.thenPost h he).snd)

variable (ht : Window g s u t z)
include ht

lemma side_seg : Segment (g s) (entry g s u z).1 t (entry g s u z).2 (tube 1) := by
  cases s
  · exact r.inner.mpr ht
  · exact r.outer ht

lemma active : Active g s u t z := ⟨r, (r.side_seg ht).flows⟩

lemma reg (hg : Good (k+1) g) : CAt k (fullThrough g s) (u, t, z) := by
  rw [full_eq]
  exact CAt.thenPost (args (r.entry_reg s hg) t) (segment_reg (r.side_seg ht) (hg.side _))

lemma reg2 : CAt 2 (fullThrough g s) (u, t, z) := r.reg ht r.good

lemma reg_slice : CAt 2 (through g s u t) z := by
  have h : CAt 2 (fun z => (u, t, z)) z := by est
  exact CAt.thenPost h (r.reg2 ht)

end Ride

namespace Active

variable (d : Active g s u t z)
include d

lemma near : ∀ᶠ p in 𝓝 (u, t, z), Active g s p.1 p.2.1 p.2.2 := by
  filter_upwards [(continuousAt_fst.prodMk_nhds continuousAt_snd.snd).eventually d.ride.near,
    (Ride.args (d.ride.entry2 s) t).continuousAt.eventually d.flows.eventually]
    with p r hf using ⟨r, hf⟩

lemma change {t' : ℝ} (d' : Active g s u t' z) :
    flow (g s) 0 t t' (through g s u t z) = through g s u t' z := by
  rw [through_eq, through_eq]
  exact d.flows.flow_change d'.flows

lemma diff : DifferentiableAt ℝ (fullThrough g s) (u, t, z) := by
  rw [full_eq]
  exact (CAt.thenPost ((Ride.args (d.ride.entry2 s) t).lower (by decide)) d.flows.reg).diff1

lemma deriv : HasDerivAt (fun v => through g s u v z) (rhs (g s) 0 t (through g s u t z)) t := by
  simp_rw [through_eq]
  exact d.flows.hasDerivAt

end Active

/-! ## Restart -/

structure Restart (g : Pair) (u a : ℝ) (z : Phase 3) : Prop where
  ride : Ride g u z
  seg : legSeg g u z a
  small : len (legIn g u z a).1 < 0.5

lemma Ride.idRestart (r : Ride g u z) : Restart g u u z :=
  ⟨r, r.inner.mpr r.top.lt.le, by rw [legIn, flow_self]; exact r.top.start⟩

namespace Restart

variable (h : Restart g u a z)
include h

lemma near : ∀ᶠ p in 𝓝 (u, a, z), Restart g p.1 p.2.1 p.2.2 := by
  filter_upwards [(continuousAt_fst.prodMk_nhds continuousAt_snd.snd).eventually h.ride.near,
    h.seg.flows.eventually,
    (continuous_len.continuousAt.comp h.seg.flows.reg.continuousAt.fst).eventually
      (gt_mem_nhds h.small)] with p r hf hx
  exact ⟨r, seg_of_ends (r.good.side _) (by decide) hf r.top.seg.start
    (hx.le.trans half_mem.2), hx⟩

lemma rim (hR : R ∈ Icc 0.5 1) :
    RimCross g a (legIn g u z a) R (rimTime g R u z) :=
  (h.ride.crosses hR).restart h.seg h.small

lemma restarted : Ride g a (legIn g u z a) :=
  (h.rim one_mem).ride

lemma birth_eq : birth g a (legIn g u z a) = birth g u z :=
  congrArg _ (h.rim half_mem).time_eq

lemma newborn_eq : newborn g a (legIn g u z a) = newborn g u z := by
  dsimp only [newborn]
  rw [(h.rim half_mem).time_eq, h.seg.flows.flow_change h.ride.bottom.seg.flows]

lemma window : Window g s a t (legIn g u z a) ↔ Window g s u t z := by
  cases s
  · rw [Window, Window, endTime, (h.rim one_mem).time_eq]
  · rw [Window, Window, h.birth_eq]

lemma through_restart (d : Active g s u t z) :
    through g s a t (legIn g u z a) = through g s u t z := by
  cases s
  · exact h.seg.flows.flow_change d.flows
  · rw [through, through, h.birth_eq, h.newborn_eq]

end Restart

/-! ## Windows -/

def InsideWindow (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) : Prop :=
  match s with
  | .inner => t < endTime g u z
  | .outer => birth g u z < t

lemma InsideWindow.window (ht : InsideWindow g s u t z) : Window g s u t z := by
  cases s <;> exact le_of_lt ht

namespace Ride
variable (r : Ride g u z)
include r

lemma inside_near (ht : InsideWindow g s u t z) :
    ∀ᶠ p in 𝓝 (u, t, z), InsideWindow g s p.1 p.2.1 p.2.2 := by
  have h : ContinuousAt (fun p => (p.1, p.2.2)) (u, t, z) := by fun_prop
  cases s
  · have e := r.end_cont.tendsto.comp h
    exact continuousAt_snd.fst.tendsto.eventually_lt e ht
  · have e := (r.birth_reg (k := 2) r.good).continuousAt.tendsto.comp h
    exact e.eventually_lt continuousAt_snd.fst ht

lemma inside_len (ht : InsideWindow g s u t z) : len (through g s u t z).1 < 1 := by
  cases s
  · exact (r.top.lt_iff (r.inner.mpr ht.window)).mpr ht
  · exact (r.good.side .outer).ends_inside (by simpa [InsideWindow, Side.sign] using ht) (r.outer ht.window)

lemma exists_inside (s : Side) : ∃ t, InsideWindow g s u t z := by
  cases s
  · exact ⟨u, r.top.lt⟩
  · exact exists_gt _

lemma len_win (ht : Window g s u t z) : len (through g s u t z).1 ≤ 1 := by
  rw [through_eq]; exact (r.side_seg ht).mem

lemma ray_good (ht : Window g s u t z) : Ray.Good (g s) 0 t (through g s u t z) := by
  rw [through_eq]; exact (r.side_seg ht).flows.good

end Ride

lemma Active.window (d : Active g s u t z) (hx : len (through g s u t z).1 ≤ 1) :
    Window g s u t z := by
  cases s
  · exact d.ride.inner.mp
      (seg_of_ends (d.ride.good.side _) (by decide) d.flows d.ride.top.seg.start hx)
  · have seg : Segment (g .outer) (birth g u z) t (newborn g u z) (tube 1) :=
      seg_of_ends (d.ride.good.side _) (by decide) d.flows d.ride.newborn_len.le hx
    refine le_of_not_gt fun h => ?_
    have hb := (d.ride.good.side .outer).ends_inside (by simp [Side.sign, h]) seg.symm
    change len (flow _ _ _ _ _).1 < 1 at hb
    rw [seg.flows.flow_symm, d.ride.newborn_len] at hb
    exact lt_irrefl _ hb

/-! ## Scaling -/

variable {c : ℝ}

namespace Ride
variable (r : Ride g u z) (hc : 0 < c)
include r hc

lemma dilate : Ride g u (dil c z) := (r.top.dilate hc).ride

lemma birth_dil : birth g u (dil c z) = birth g u z :=
  congrArg (0.5 - ·) (r.bottom.dilate hc).time_eq

lemma newborn_dil : newborn g u (dil c z) = dil c (newborn g u z) := by
  dsimp only [newborn]
  rw [(r.bottom.dilate hc).time_eq, r.bottom.seg.flows.flow_dil hc, crossPhase_dil _ _ _ _ hc.le]

lemma window_dil : Window g s u t (dil c z) ↔ Window g s u t z := by
  cases s
  · rw [Window, Window, endTime, (r.top.dilate hc).time_eq]
  · rw [Window, Window, r.birth_dil hc]

end Ride

lemma Active.through_dil (d : Active g s u t z) (hc : 0 < c) :
    through g s u t (dil c z) = dil c (through g s u t z) := by
  cases s
  · exact d.flows.flow_dil hc
  · rw [through, d.ride.birth_dil hc, d.ride.newborn_dil hc]
    exact d.flows.flow_dil hc

lemma Ride.through_dil (r : Ride g u z) (hc : 0 < c) (ht : Window g s u t z) :
    through g s u t (dil c z) = dil c (through g s u t z) :=
  (r.active ht).through_dil hc

/-! ## Canonical identity -/

lemma Ride.entry_contact (r : Ride g u z) (s : Side) (v : ℝ × Phase 3) :
    theta (g s) 0 (entry g s u z).1 (entry g s u z).2
      (fderiv ℝ (fun p => entry g s p.1 p.2) (u, z) v) =
    theta (g .inner) 0 u z v := by
  cases s with
  | inner =>
    change theta _ _ u z (fderiv ℝ id (u, z) v) = _
    rw [fderiv_id]; rfl
  | outer =>
    have m := Moves.id (u, z) v
    have dg := Moves.of_diff (v := v) ((r.gate_reg (k := 2) r.good).diff (by decide))
    have dc := (m.fst.pair (dg.pair m.snd)).trans (.of_diff r.bottom.seg.flows.reg.diff1)
    have de := (dg.pair dc).trans ((Moves.of_diff
      ((crossTime_reg .inner r.bottom.over).diff le_top)).pair (.of_diff
      ((r.good.crossPhase_reg .inner r.bottom.over r.crest_ne).diff (by decide))))
    have de' := de.congr (g := fun p : ℝ × Phase 3 => entry g .outer p.1 p.2)
      (r.near.mono fun _ hr => Prod.ext hr.cross_time_gate.symm rfl)
    rw [de'.velocity]
    change theta _ _ (birth g u z) _ _ = _
    rw [← r.cross_time_gate]
    exact (r.good.crossPhase_theta .inner r.bottom.over r.crest_ne (by decide) _).trans
      (r.bottom.seg.flows.ext_contact _ _ _)

namespace Active
variable (d : Active g s u t z)
include d

lemma contact (du dt : ℝ) (v : Phase 3) :
    theta (g s) 0 t (through g s u t z)
      (dt, fderiv ℝ (fullThrough g s) (u, t, z) (du, dt, v)) =
    theta (g .inner) 0 u z (du, v) := by
  have m := Moves.id (u, t, z) (du, dt, v)
  have de := (m.fst.pair m.snd.snd).trans (.of_diff ((d.ride.entry2 s).diff (by decide)))
  have df := (de.fst.pair (m.snd.fst.pair de.snd)).trans (.of_diff d.flows.reg.diff1)
  rw [through_eq, full_eq, df.velocity]
  exact (d.flows.ext_contact _ _ _).trans (d.ride.entry_contact s _)

lemma slice (v : Phase 3) :
    fderiv ℝ (through g s u t) z v = fderiv ℝ (fullThrough g s) (u, t, z) (0, 0, v) :=
  (((Moves.const z v u).pair ((Moves.const z v t).pair (.id ..))).trans (.of_diff d.diff)).velocity

lemma taut_eq (v : Phase 3) :
    taut (through g s u t z) (fderiv ℝ (through g s u t) z v) = taut z v := by
  rw [d.slice]
  simpa only [theta, mul_zero, sub_zero] using d.contact 0 0 v

lemma initial_var :
    fderiv ℝ (fullThrough g s) (u, t, z) (1, 0, rhs (g .inner) 0 u z) = 0 := by
  have mv := Moves.of_deriv d.ride.idRestart.seg.flows.hasDerivAt
  rw [flow_self] at mv
  have df := ((Moves.id u 1).pair ((Moves.const u 1 t).pair mv)).trans (.of_diff d.diff)
  rw [← df.velocity]
  have he : (fun b => through g s b t (legIn g u z b)) =ᶠ[𝓝 u] fun _ => through g s u t z := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds
      tendsto_const_nhds)).eventually d.ride.idRestart.near] with b hb using hb.through_restart d
  change fderiv ℝ (fun b => through g s b t (legIn g u z b)) u 1 = 0
  rw [he.fderiv_eq, fderiv_fun_const]
  rfl

lemma final_var :
    fderiv ℝ (fullThrough g s) (u, t, z) (0, 1, 0) = rhs (g s) 0 t (through g s u t z) := by
  have df := ((Moves.const t 1 u).pair ((Moves.id t 1).pair (.const _ _ z))).trans (.of_diff d.diff)
  exact df.to_deriv.unique d.deriv

lemma variation (du dt : ℝ) (v : Phase 3) :
    fderiv ℝ (fullThrough g s) (u, t, z) (du, dt, v) =
      dt • rhs (g s) 0 t (through g s u t z) +
      fderiv ℝ (through g s u t) z (v - du • rhs (g .inner) 0 u z) := by
  have h : (du, dt, v) =
      du • ((1:ℝ), (0:ℝ), rhs (g .inner) 0 u z) +
        (dt • ((0:ℝ), (1:ℝ), (0:Phase 3)) + ((0:ℝ), (0:ℝ), v-du • rhs (g .inner) 0 u z)) := by simp
  rw [h, map_add, map_smul, d.initial_var, smul_zero, zero_add, map_add, map_smul, d.final_var, d.slice]

end Active

lemma Ride.can (r : Ride g u z) (ht : Window g s u t z) :
    Canonical z (through g s u t z) (fderiv ℝ (through g s u t) z) := by
  have d := r.active ht
  refine ⟨symplectic_of_taut (r.reg_slice ht) ?_, d.taut_eq⟩
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually d.near] with w dw using dw.taut_eq

abbrev launchJac (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) :=
  fderiv ℝ (through g s u t) z

namespace Ride

variable (r : Ride g u z) (ht : Window g s u t z)
include r ht

lemma slice_diff : DifferentiableAt ℝ (through g s u t) z :=
  (r.reg_slice ht).diff (by decide)

variable (ha : Window g s u a z)
include ha

lemma path : Segment (g s) t a (through g s u t z) (tube 1) := by
  rw [through_eq]
  exact (r.side_seg ht).change (r.side_seg ha)

lemma path_end : flow (g s) 0 t a (through g s u t z) = through g s u a z :=
  (r.active ht).change (r.active ha)

lemma launch_change (v : Phase 3) :
    rayJac (g s) t a (through g s u t z) (launchJac g s u t z v) = launchJac g s u a z v := by
  refine ((Moves.of_diff (r.slice_diff ht)).trans (.of_diff
    (r.path ht ha).flows.differentiableAt)).eq (.of_diff (r.slice_diff ha)) ?_
  have hc (t : ℝ) : ContinuousAt (fun z => (u, t, z)) z := by fun_prop
  filter_upwards [(hc t).eventually (r.active ht).near, (hc a).eventually (r.active ha).near]
    with w dt da using dt.change da

end Ride

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
