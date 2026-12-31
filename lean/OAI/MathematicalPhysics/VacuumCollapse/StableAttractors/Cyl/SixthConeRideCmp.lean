module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagFast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds

/-!
# Comparing both legs of a ride

Weak comparison gives corrected direction derivatives along a
single chart. To transfer through the switch we use *observability*:
a corrected direction variation on the second chart can be recovered
from position observations on the first chart over a short overlap
window. Indeed a vertical variation invisible over the window can
only be radial. Thus we never have to match corrections.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Est

open Set Function Filter Topology Ray

/-- Time convergence with moving origin. -/
abbrev TimeCv (B t : ℋ ℝ) (t₀ : ℝ) := Cv (t-B) t₀

namespace TimeCv

variable {B a b t : ℋ ℝ} {a₀ b₀ : ℝ}

lemma at_ (B : ℋ ℝ) (a : ℝ) : TimeCv B (a+B) a :=
  (cvK a).congr_ev (by evt []; exact (add_sub_cancel_right a B).symm)

lemma le_limit (ha : TimeCv B a a₀) (hb : TimeCv B b b₀) (he : Ev (a ≤ b)) : a₀ ≤ b₀ :=
  le_of_tendsto_of_tendsto ha hb (show Ev (a-B ≤ b-B) from he.mono fun h => sub_le_sub_right h B)

lemma lt_ev (ha : TimeCv B a a₀) (hb : TimeCv B b b₀) (he : a₀ < b₀) : Ev (a < b) :=
  Ev.mono (p := a - B < b - B) (ha.eventually_lt hb he)
    (fun h => (sub_lt_sub_iff_right B).mp h)

lemma between (ha : TimeCv B a a₀) (hb : TimeCv B b b₀) (he : Ev (t ∈ uIcc a b)) :
    ∃ t₀ ∈ uIcc a₀ b₀, TimeCv B t t₀ :=
  exists_cv_uIcc ha hb (he.mono fun h => by simpa only [mem_uIcc, sub_le_sub_iff_right] using h)

end TimeCv

/-- Phase comparison assumptions, just for the inner chart. The exit hypothesis on
`base` means a ride can be compared all the way to its last inner time. -/
structure RideStart (g : ℋ Pair) (B u : ℋ ℝ) (z : ℋ (Phase 3))
    (g₀ : Pair) (u₀ : ℝ) (z₀ : Phase 3) : Prop where
  good : Ev (Good 3 g)
  time : TimeCv B u u₀
  phase : Cv z z₀
  base : Ride g₀ u₀ z₀
  inner : RayCmp (g .inner) B (g₀ .inner)

/-- Compare phases on the whole ride. -/
structure RideCmp (g : ℋ Pair) (B u : ℋ ℝ) (z : ℋ (Phase 3))
    (g₀ : Pair) (u₀ : ℝ) (z₀ : Phase 3) : Prop extends RideStart g B u z g₀ u₀ z₀ where
  outer : RayCmp (g .outer) (-B) (g₀ .outer)

/-- A time still in view of the comparison window. -/
structure Stop (g : ℋ Pair) (B u : ℋ ℝ) (z : ℋ (Phase 3)) (s : Side) (t : ℋ ℝ)
    (t₀ : ℝ) : Prop where
  time : TimeCv (offset s B) t t₀
  win : Ev (Window g s u t z)

section Phase

variable {g : ℋ Pair} {B u : ℋ ℝ} {z : ℋ (Phase 3)}
  {g₀ : Pair} {u₀ : ℝ} {z₀ : Phase 3}
  {s : Side} {t : ℋ ℝ} {t₀ : ℝ}

namespace RideStart

variable (d : RideStart g B u z g₀ u₀ z₀)
include d

lemma too_late (ht : TimeCv B t t₀) (he : endTime g₀ u₀ z₀ < t₀) :
    Ev (¬ legSeg g u z t) := by
  rw [Ev.not_iff]
  intro h
  exact he.not_ge (d.base.inner.mp <|
    (d.inner.segment_full d.time ht d.phase d.base.nz h).1)

lemma rides : Ev (Ride g u z) := by
  obtain ⟨t₀, ht⟩ := exists_gt (endTime g₀ u₀ z₀)
  have hx : Ev (len z.1 < 0.5) :=
    (continuous_len.continuousAt.tendsto.comp d.phase.fst_nhds).eventually
      (gt_mem_nhds d.base.top.start)
  evt [d.too_late (.at_ B t₀) ht, d.good, hx, cv_ne d.phase.snd_nhds (cvK 0) d.base.nz]
    with late good hx hn
  obtain ⟨a, -, ha, hr⟩ := ((good.side .inner).of_le (by decide)).rim_of_failure
    (hx.le.trans half_mem.2) hn late
  have r : RimCross g u z 1 a := ⟨good, half_mem.2, hx, ha, hr⟩
  exact r.ride

lemma rim {R : ℝ} (hR : R ∈ Icc 0.5 1) :
    TimeCv B (rimTime g R u z) (rimTime g₀ R u₀ z₀) := by
  obtain ⟨e₀, he⟩ := exists_gt (endTime g₀ u₀ z₀)
  obtain ⟨t₀, -, ht⟩ := d.time.between (.at_ B e₀) (t := rimTime g R u z) (by
    evt [d.rides, d.too_late (.at_ B e₀) he] with r late
    have a := r.crosses hR
    rw [r.inner, not_le] at late
    exact Icc_subset_uIcc ⟨a.lt.le, (r.inner.mp a.seg).trans late.le⟩)
  obtain ⟨seg, cv, -⟩ := d.inner.segment_full d.time ht d.phase d.base.nz
    (d.rides.mono fun r => (r.crosses hR).seg)
  have eq := ((d.base.crosses hR).eq_iff seg).mp <|
    cvEqK (Cv.post cv.fst_nhds continuous_len.continuousAt)
      (d.rides.mono fun r => (r.crosses hR).rim)
  exact eq ▸ ht

lemma top : TimeCv B (endTime g u z) (endTime g₀ u₀ z₀) :=
  d.rim one_mem

lemma born : TimeCv (-B) (birth g u z) (birth g₀ u₀ z₀) :=
  Cv.congr_ev ((cvK (0.5:ℝ)).sub (d.rim half_mem)) (by evt []; unfold birth; ring)

lemma inner_phase (p : Stop g B u z .inner t t₀) :
    Cv (legIn g u z t) (legIn g₀ u₀ z₀ t₀) :=
  (d.inner.segment_full d.time p.time d.phase d.base.nz (by
    evt [d.rides, p.win] with r w
    exact r.inner.mpr w)).2.1

lemma newborn_phase : Cv (newborn g u z) (newborn g₀ u₀ z₀) := by
  have hg := d.rim half_mem
  have seg := d.rides.mono fun r => r.bottom.seg
  obtain ⟨s, cv, -⟩ := d.inner.segment_full d.time hg d.phase d.base.nz seg
  have cm := d.inner.val hg cv.fst_nhds (seg.mono fun h => h.mem)
  have gj := jump_reg .inner s.flows.good.metric.temporal d.base.bottom.over d.base.crest_ne
  unfold newborn
  simp only [jump_eq]
  exact Cv.post (cm.prodMk_nhds cv) gj.continuousAt

lemma win (p : Stop g B u z s t t₀) : Window g₀ s u₀ t₀ z₀ := by
  cases s with
  | inner => exact p.time.le_limit d.top p.win
  | outer => exact d.born.le_limit p.time p.win

lemma inside (ht : TimeCv (offset s B) t t₀) (hw : InsideWindow g₀ s u₀ t₀ z₀) :
    Ev (InsideWindow g s u t z) := by
  cases s with
  | inner => exact ht.lt_ev d.top hw
  | outer => exact d.born.lt_ev ht hw

lemma insideStop (ht : TimeCv (offset s B) t t₀) (hw : InsideWindow g₀ s u₀ t₀ z₀) :
    Stop g B u z s t t₀ :=
  ⟨ht, (d.inside ht hw).mono (fun w => w.window)⟩

end RideStart

namespace RideCmp

variable (d : RideCmp g B u z g₀ u₀ z₀)
include d

lemma side (s : Side) : RayCmp (g s) (offset s B) (g₀ s) := by
  cases s with
  | inner => exact d.inner
  | outer => exact d.outer

variable (p : Stop g B u z s t t₀)
include p

lemma stop : Cv (through g s u t z) (through g₀ s u₀ t₀ z₀) := by
  cases s with
  | inner => exact d.inner_phase p
  | outer =>
    exact (d.outer.segment_full d.born p.time d.newborn_phase d.base.newborn_ne (by
      evt [d.rides, p.win] with r w
      exact r.outer w)).2.1

lemma slope :
    Cv (rhs (g s) 0 t (through g s u t z)).1 (rhs (g₀ s) 0 t₀ (through g₀ s u₀ t₀ z₀)).1 := by
  have cv := d.stop p
  have g₁ := d.base.ray_good (d.win p)
  have cm := (d.side s).val p.time cv.fst_nhds (by
    evt [d.rides, p.win] with r w
    exact r.len_win w)
  rw [g₁.rhs_fst]
  refine Cv.congr_ev (Cv.post (cm.prodMk_nhds ((cvK 0).prodMk_nhds cv.snd_nhds))
    (speed_reg g₁.metric.temporal g₁.rad).continuousAt) ?_
  evt [d.rides, p.win] with r w
  exact (r.ray_good w).rhs_fst.symm

end RideCmp

end Phase

/-- The launch derivative, in direction variables (both ends), taken at `dir z`. -/
abbrev dirLaunch (g : Pair) (s : Side) (u t : ℝ) (z : Phase 3) :=
  fderiv ℝ (dthrough g s u t) (dir z)

section Normal

variable {G : GField} {s : Side} {g : Pair} {u t a : ℝ} {z : Phase 3}

lemma dflow_dir_linear (seg : Flows G 0 t a z) (v : Phase 3) :
    fderiv ℝ (dflow G t a) (dir z) (fderiv ℝ dir z v) =
      fderiv ℝ dir (flow G 0 t a z) (rayJac G t a z v) :=
  (seg.ddflow_dir v).trans (seg.ddflow v)

lemma dflow_fst (seg : Flows G 0 t a z) (v : Phase 3) :
    (fderiv ℝ (dflow G t a) z v).1 = (rayJac G t a z v).1 := by
  rw [seg.ddflow, fderiv_dir_fst seg.ne_flow]

namespace Ride

variable (r : Ride g u z) (ht : Window g s u t z)
include r ht

lemma stop_ne : (through g s u t z).2 ≠ 0 :=
  (r.can ht).nonzero r.nz

/-- Lift direction variation to the original frequency. -/
lemma norm_linear (v : Phase 3) :
    dirLaunch g s u t z v =
      fderiv ℝ dir (through g s u t z) (launchJac g s u t z (dil (freq z) v)) := by
  have m : Moves (dil (freq z)) (dir z) v z (dil (freq z) v) := by
    have i := Moves.id (dir z) v
    refine (i.fst.pair ((Moves.const _ _ (freq z)).smul i.snd)).change (dil_dir z) ?_
    rw [zero_smul, add_zero]
    rfl
  have j := (m.trans (.of_diff (r.slice_diff ht))).trans (.of_diff (diff_dir (r.stop_ne ht)))
  refine (j.congr (g := dthrough g s u t) ?_).velocity
  have c := freq_pos.mpr r.nz
  have b := inv_pos_of_pos c
  have a := (r.dilate b).active ((r.window_dil b).mpr ht)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually a.near] with q h
  change Active g s u t q at h
  rw [h.through_dil c, dir_dil c]; rfl

lemma norm_linear_level (v : Phase 3) : dirLaunch g s u t z v ∈ level (dthrough g s u t z) := by
  rw [r.norm_linear ht]
  exact fderiv_dir_tangent (r.stop_ne ht) _

lemma norm_change (ha : Window g s u a z) (v : Phase 3) :
    fderiv ℝ (dflow (g s) t a) (dthrough g s u t z) (dirLaunch g s u t z v) =
      dirLaunch g s u a z v := by
  rw [r.norm_linear ht, r.norm_linear ha, dthrough, dflow_dir_linear (r.path ht ha).flows,
    r.path_end ht ha, r.launch_change ht ha]

end Ride

end Normal

/-! ## Position observation across the overlap

A `Facet` marks an inner time that's also in the (open) overlap.
`hinge` maps it to the corresponding outer time.

`project` maps a position variation (fixed time) from inner to outer.
When switching charts time doesn't stay fixed, hence velocity enters.
`observe` : this applies to position variations coming from the
launch phase. `second` gives us another such overlap observation,
with the vertical plane projecting between the two.
-/

def mirror (x : X 3) := cross .inner (X.cons 0 x)

lemma mirror_reg {x : X 3} (hx : 0 < len x) : CAt 1 mirror x :=
  CAt.thenPost (f := fun x => X.cons 0 x) (by est)
    (cross_cAt (s := .inner) ((rad_cons 0 x).symm ▸ hx))

def hinge (g : Pair) (u t : ℝ) (z : Phase 3) :=
  mirror (sight g .inner u t z) 0 - t

def project (x w v : X 3) : X 3 :=
  let a := fderiv ℝ mirror x w
  X.tail a - a 0 • v

structure Facet (g : Pair) (u t : ℝ) (z : Phase 3) : Prop where
  ride : Ride g u z
  inside : InsideWindow g .inner u t z
  high : 0.5 < len (sight g .inner u t z)

section Facet

variable {g : Pair} {u t : ℝ} {z : Phase 3}

lemma Ride.exists_facet (r : Ride g u z) : ∃ t, Facet g u t z := by
  have a := r.crosses (R := 0.75) (by constructor <;> norm_num)
  exact ⟨_, r, (r.top.lt_iff a.seg).mp (lt_of_eq_of_lt a.rim (by norm_num)),
    lt_of_lt_of_eq (by norm_num) a.rim.symm⟩

namespace Facet

variable (f : Facet g u t z)
include f

lemma win : Window g .inner u t z := f.inside.window
lemma pos : 0 < len (sight g .inner u t z) := lt_trans (by norm_num) f.high

lemma near : ∀ᶠ p in 𝓝 (t, z), Facet g u p.1 p.2 := by
  have zc : Tendsto (fun p => (u, p.2)) (𝓝 (t, z)) (𝓝 (u, z)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have tc : Tendsto (fun p => (u, p)) (𝓝 (t, z)) (𝓝 (u, t, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have cv := (f.ride.reg2 f.win).continuousAt.tendsto.comp tc
  have hi := (continuous_len.continuousAt.tendsto.comp cv.fst_nhds).eventually
    (lt_mem_nhds f.high)
  filter_upwards [zc.eventually f.ride.near, tc.eventually (f.ride.inside_near f.inside), hi]
    with p r i h using ⟨r, i, h⟩

lemma over : event t (through g .inner u t z) ∈ over := by
  rw [over_mem, event, rad_cons]
  exact ⟨f.high.le, f.ride.len_win f.win⟩

omit f in
lemma hinge_eq :
    hinge g u t z = crossTime .inner t (through g .inner u t z) := by
  simp only [hinge, mirror, crossTime, cross_time, event, r, rad_cons, X.cons_zero, sub_zero]

lemma out : Window g .outer u (hinge g u t z) z := by
  rw [hinge_eq]
  exact (f.ride.cross_rule f.win f.over).1

lemma image :
    sight g .outer u (hinge g u t z) z = X.tail (mirror (sight g .inner u t z)) := by
  rw [hinge_eq]
  have h := congrArg Prod.fst (f.ride.cross_rule f.win f.over).2
  refine h.trans ?_
  simp only [crossPhase, event, mirror, cross, rad_cons, X.tail_cons, sight]

lemma observe (v : Phase 3) :
    (launchJac g .outer u (hinge g u t z) z v).1 =
      project (sight g .inner u t z) (launchJac g .inner u t z v).1
        (rhs (g .outer) 0 (hinge g u t z) (through g .outer u (hinge g u t z) z)).1 := by
  let a := fderiv ℝ mirror (sight g .inner u t z) (launchJac g .inner u t z v).1
  have m := (Moves.of_diff (v := v) (f.ride.slice_diff f.win)).fst.trans
    (Moves.of_diff ((mirror_reg f.pos).differentiableAt (by decide)))
  have τ : Moves (hinge g u t) z v (hinge g u t z) (a 0) :=
    ((m.apply 0).sub (.const _ _ t)).change rfl (sub_zero _)
  have d := f.ride.active f.out
  have he := (((Moves.const _ _ u).pair (τ.pair (.id _ _))).trans (.of_diff d.diff)).fst.eq
    m.tail (by
      have cv : Tendsto (fun w => (t, w)) (𝓝 z) (𝓝 (t, z)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact (cv.eventually f.near).mono fun _ x => x.image)
  rw [d.variation, zero_smul, sub_zero] at he
  exact eq_sub_of_add_eq' he

lemma dir_observe (v : Phase 3) :
    (dirLaunch g .outer u (hinge g u t z) z v).1 =
      project (sight g .inner u t z) (dirLaunch g .inner u t z v).1
        (rhs (g .outer) 0 (hinge g u t z) (through g .outer u (hinge g u t z) z)).1 := by
  rw [f.ride.norm_linear f.win, fderiv_dir_fst (f.ride.stop_ne f.win),
    f.ride.norm_linear f.out, fderiv_dir_fst (f.ride.stop_ne f.out), f.observe]

lemma hinge_back :
    crossTime Side.inner.other (hinge g u t z) (through g Side.inner.other u (hinge g u t z) z) = t := by
  rw [hinge_eq, (f.ride.cross_rule f.win f.over).2, crossTime, event_crossPhase,
    cross_cross (over_rad f.over), event, X.cons_zero]

lemma second :
    ∃ a, Facet g u a z ∧ Projects 2 (prop (g .outer) (hinge g u t z) (hinge g u a z)
      (dthrough g .outer u (hinge g u t z) z) vertPlane) := by
  have nearF : ∀ᶠ a in 𝓝[≠] t, Facet g u a z :=
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually f.near).filter_mono nhdsWithin_le_nhds
  have cv := (mirror_reg f.pos).continuousAt.tendsto.comp
    (f.ride.active f.win).deriv.continuousAt.tendsto.fst_nhds
  have ct : Tendsto (fun a => hinge g u a z) (𝓝[≠] t) (𝓝[≠] hinge g u t z) := by
    have h := ((continuous_apply 0).continuousAt.tendsto.comp cv).sub tendsto_id
    refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nearF, self_mem_nhdsWithin] with a p ne
    intro e
    have eq : hinge g u a z = hinge g u t z := e
    have b := p.hinge_back
    rw [eq, f.hinge_back] at b
    exact ne b.symm
  exact (nearF.and (ct.eventually (Disconj.recover (lag_vert _)
    (f.ride.path f.out f.out).flows.to_dir))).exists

end Facet
end Facet

lemma project_cv {x w v : ℋ (X 3)} {x₀ w₀ v₀ : X 3} (hx : Cv x x₀) (hw : Cv w w₀) (hv : Cv v v₀)
    (hp : 0 < len x₀) : Cv (project x w v) (project x₀ w₀ v₀) := by
  have cv := cv_eval (hx.post ((mirror_reg hp).continuousAt_fderiv (by decide))) hw
  exact (cv.post X.continuous_tail.continuousAt).sub
    ((cv.post (continuous_apply 0).continuousAt).smul hv)

/-! ## Corrected comparisons -/

/-- Differential to the corrected direction space (time fixed). -/
abbrev corrected (c : Corr) (t : ℝ) (z v : Phase 3) :=
  fderiv ℝ (Corr.act c) (t, z) (0, v)

abbrev bendJac (g : Pair) (c : Side → Corr) (s : Side) (u t : ℝ) (z v : Phase 3) :=
  corrected (c s) t (through g s u t z) (launchJac g s u t z v)

lemma bendJac_smul (g : Pair) (c : Side → Corr) (s : Side) (u t : ℝ) (z v : Phase 3) (k : ℝ) :
    bendJac g c s u t z (k • v) = k • bendJac g c s u t z v := by
  unfold bendJac corrected
  rw [← map_smul, Prod.smul_mk k (0:ℝ), smul_zero, map_smul]

lemma Ride.bendJac_fst {g : Pair} {s : Side} {u t : ℝ} {z : Phase 3} (r : Ride g u z)
    {c : Side → Corr} (hc : Corr.Regular 1 (c s)) (w : Window g s u t z) (v : Phase 3) :
    (bendJac g c s u t z v).1 = (launchJac g s u t z v).1 :=
  hc.diff_fst t (r.len_win w) (r.stop_ne w) _ _

/-- Assumptions for corrected comparisons on the whole ride (allow inner comparison
domain to be limited; the frozen ride must stay in it). -/
structure RideWeak (g : ℋ Pair) (c : ℋ (Side → Corr)) (B u : ℋ ℝ) (z : ℋ (Phase 3))
    (g₀ : Pair) (u₀ : ℝ) (z₀ : Phase 3) (D : Set (ℝ × Phase 3)) : Prop
    extends RideCmp g B u z g₀ u₀ z₀ where
  regular (s : Side) : Ev (Corr.Regular 1 (c s))
  weakIn : WeakCmp (g .inner) (c .inner) B (g₀ .inner) D
  weakOut : WeakCmp (g .outer) (c .outer) (-B) (g₀ .outer) univ
  path (t : ℝ) : t ≤ endTime g₀ u₀ z₀ → (t, dthrough g₀ .inner u₀ t z₀) ∈ D

section Weak

variable {g : ℋ Pair} {B u : ℋ ℝ} {z : ℋ (Phase 3)}
  {g₀ : Pair} {u₀ : ℝ} {z₀ : Phase 3} {c : ℋ (Side → Corr)} {D : Set (ℝ × Phase 3)}
  {s : Side} {t : ℋ ℝ} {t₀ : ℝ}

namespace RideCmp

variable (d : RideCmp g B u z g₀ u₀ z₀)
include d

lemma cvDir (p : Stop g B u z s t t₀) :
    Cv (dthrough g s u t z) (dthrough g₀ s u₀ t₀ z₀) :=
  (d.stop p).post (dir_reg (d.base.stop_ne (d.win p))).continuousAt

variable (ht : TimeCv B t t₀) (f : Facet g₀ u₀ t₀ z₀)
include ht f

lemma facet : Ev (Facet g u t z) := by
  have p := d.insideStop (s := .inner) ht f.inside
  have cv := Cv.post (d.stop p).fst_nhds continuous_len.continuousAt
  evt [d.rides, d.inside p.time f.inside, cv.ev (lt_mem_nhds f.high)] with r w h
  exact ⟨r, w, h⟩

lemma hingeStop : Stop g B u z .outer (hinge g u t z) (hinge g₀ u₀ t₀ z₀) := by
  have p := d.insideStop (s := .inner) ht f.inside
  have cv := Cv.post (d.stop p).fst_nhds (mirror_reg f.pos).continuousAt
  refine ⟨Cv.congr_ev ((cv.post (continuous_apply 0).continuousAt).sub ht) ?_,
    (d.facet ht f).mono (fun x => x.out)⟩
  evt []
  unfold hinge sight
  change _ = _ - -B
  ring

end RideCmp

namespace RideWeak

variable (d : RideWeak g c B u z g₀ u₀ z₀ D) {v : ℋ (Phase 3)} {v₀ : Phase 3}
include d

lemma levelOut (p : Stop g B u z .outer t t₀)
    (h : Cv (bendJac g c .outer u t z v) v₀) :
    v₀ ∈ level (dthrough g₀ .outer u₀ t₀ z₀) := by
  have cv := d.weakOut.cv_act p.time (d.cvDir p) (by
    evt [d.rides, p.win] with r w; exact r.len_win w) (by
    evt [d.rides, p.win] with r w; exact r.stop_ne w)
  refine mem_level.mpr (cvEqK (cv_dot cv.snd_nhds h.snd_nhds) ?_)
  evt [d.rides, p.win, d.regular .outer] with r w hc
  exact hc.diff_tangent t (r.len_win w) (r.stop_ne w) _ _

lemma changeOut (p : Stop g B u z .outer t t₀) {a : ℋ ℝ} {a₀ : ℝ}
    (q : Stop g B u z .outer a a₀) (h : Cv (bendJac g c .outer u t z v) v₀) :
    Cv (bendJac g c .outer u a z v)
      (fderiv ℝ (dflow (g₀ .outer) t₀ a₀) (dthrough g₀ .outer u₀ t₀ z₀) v₀) := by
  have cv := d.weakOut.linear_fixed_full (d.regular _) p.time q.time (d.cvDir p) (by
    evt [d.rides, p.win, q.win] with r w w'
    exact r.path w w') (fun _ _ => trivial) h
  refine cv.congr_ev ?_
  evt [d.rides, p.win, q.win] with r w w'
  rw [r.path_end w w', r.launch_change w w']

/-- Recover a corrected variation from two observations. -/
lemma detect (p : Stop g B u z .outer t t₀) {a : ℋ ℝ} {a₀ : ℝ}
    (q : Stop g B u z .outer a a₀)
    (rank : Projects 2 (prop (g₀ .outer) t₀ a₀ (dthrough g₀ .outer u₀ t₀ z₀) vertPlane))
    (x : Cv (bendJac g c .outer u t z v).1 (dirLaunch g₀ .outer u₀ t₀ z₀ v₀).1)
    (y : Cv (bendJac g c .outer u a z v).1 (dirLaunch g₀ .outer u₀ a₀ z₀ v₀).1) :
    Cv (bendJac g c .outer u t z v) (dirLaunch g₀ .outer u₀ t₀ z₀ v₀) := by
  have wp := d.win p
  have wq := d.win q
  have seg := (d.base.path wp wq).flows.to_dir
  apply cvLin
  intro k k₀ b hk hb
  have cv : Cv (bendJac g c .outer u t z (k • v)) b :=
    hb.congr_ev (by evt []; rw [bendJac_smul])
  have cv' := d.changeOut p q cv
  apply sub_eq_zero.mp
  refine axial_zero ?_ (Submodule.sub_mem _ (d.levelOut p cv)
    (Submodule.smul_mem _ _ (d.base.norm_linear_level wp v₀)))
  refine (prop_iff seg (lag_vert _)).mp rank _ ?_ ?_
  · exact sub_eq_zero.mpr (tendsto_nhds_unique hb.fst_nhds (hk.smul x))
  · rw [← dflow_fst seg, map_sub, map_smul, ← dthrough, d.base.norm_change wp wq]
    exact sub_eq_zero.mpr (cvEq cv'.fst_nhds (hk.smul y) (by evt []; rw [bendJac_smul]; rfl))

variable (hv : Cv (corrected (c .inner) u z v) v₀)
include hv

lemma linearIn (p : Stop g B u z .inner t t₀) :
    Cv (bendJac g c .inner u t z v) (dirLaunch g₀ .inner u₀ t₀ z₀ v₀) := by
  refine d.weakIn.linear_fixed_full (d.regular _) d.time p.time
    (d.phase.post (dir_reg d.base.nz).continuousAt) ?_ ?_ hv
  · evt [d.rides, p.win] with r w
    exact r.inner.mpr w
  · intro a ha
    have w : Window g₀ .inner u₀ a z₀ :=
      ha.2.trans (max_le d.base.exits.lt.le (d.win p))
    rw [(d.base.inner.mpr w).flows.dflow_dir]
    exact d.path a w

lemma observation (ht : TimeCv B t t₀) (f : Facet g₀ u₀ t₀ z₀) :
    Cv (bendJac g c .outer u (hinge g u t z) z v).1
      (dirLaunch g₀ .outer u₀ (hinge g₀ u₀ t₀ z₀) z₀ v₀).1 := by
  have p := d.insideStop (s := .inner) ht f.inside
  have q := d.hingeStop ht f
  rw [f.dir_observe]
  refine (project_cv (d.stop p).fst_nhds (d.linearIn hv p).fst_nhds
    (d.slope q) f.pos).congr_ev ?_
  evt [d.regular .inner, d.regular .outer, d.facet ht f] with i o x
  rw [x.ride.bendJac_fst i x.win, x.ride.bendJac_fst o x.out]
  exact (x.observe v).symm

/-- The derivative of a ride, after correction, compares to the derivative
(in direction variables) of the frozen ride. -/
lemma linear (p : Stop g B u z s t t₀) :
    Cv (bendJac g c s u t z v) (dirLaunch g₀ s u₀ t₀ z₀ v₀) := by
  cases s with
  | inner => exact d.linearIn hv p
  | outer =>
    obtain ⟨a, f⟩ := d.base.exists_facet
    obtain ⟨b, h, rk⟩ := f.second
    have x := TimeCv.at_ B a
    have y := TimeCv.at_ B b
    have q := d.hingeStop x f
    have cv := d.detect q (d.hingeStop y h) rk (d.observation hv x f) (d.observation hv y h)
    rw [← d.base.norm_change f.out (d.win p)]
    exact d.changeOut q p cv

end RideWeak

end Weak

/-! ## Vertical tests for one chart -/

variable {z v : ℋ (Phase 3)} {z₀ : Phase 3}

lemma probe_cv (hz : Cv z z₀) (hp : Ev (Probe z v)) :
    ∃ v₀, Cv v v₀ ∧ Probe z₀ v₀ := by
  obtain ⟨v₀, cv, -⟩ := cvUnit (hp.mono fun h => h.norm)
  exact ⟨v₀, cv, cvEqK cv.fst_nhds (hp.mono fun h => h.vertical),
    cvEqK (cv_dot hz.snd_nhds cv.snd_nhds) (hp.mono fun h => h.level),
    cvEqK cv.norm (hp.mono fun h => h.norm)⟩

namespace WeakCmp

variable {g : ℋ GField} {g₀ : GField} {A : ℋ ℝ} {c : ℋ Corr} {D : Set (ℝ × Phase 3)}
  {t : ℋ ℝ} {t₀ : ℝ}
  (h : WeakCmp g c A g₀ D) (hc : Ev (Corr.Regular 1 c))
  (ht : TimeCv A t t₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
include h hc ht hz hn

lemma probe (hx : Ev (z.1 ∈ ball 1)) (hp : Ev (Probe z v)) :
    ∃ w, Probe z₀ w ∧ Cv (corrected c t z v) (fderiv ℝ dir z₀ w) := by
  obtain ⟨w, cv, hw⟩ := probe_cv hz hp
  have hv := h.cv_vert hc ht hz hn hx cv.snd_nhds
  rw [show ((0, w.2) : Phase 3) = w from Prod.ext hw.vertical.symm rfl] at hv
  refine ⟨w, hw, hv.congr_ev ?_⟩
  evt [hp]
  rw [show ((0, v.2) : Phase 3) = v from Prod.ext hp.vertical.symm rfl]

/-- Sky-to-position rank transfers (single chart). -/
lemma vertical_projects {a : ℋ ℝ} {a₀ : ℝ} (ha : TimeCv A a a₀)
    (hs : Ev (Segment g t a z (tube 1)))
    (hD : ∀ b ∈ uIcc t₀ a₀, (b, dflow g₀ t₀ b (dir z₀)) ∈ D)
    (hr : Projects 2 (prop g₀ t₀ a₀ z₀ vertPlane)) :
    Ev (Projects 2 (prop g t a z vertPlane)) := by
  by_contra bad
  have he : Ev (∃ v, Probe z v ∧ (rayJac g t a z v).1 = 0) := by
    evt [Ev.not_iff.mpr bad, hs] with e s
    obtain ⟨v, hv, l, u, eq⟩ := (rayJac_can s.flows).witness (lag_vert _)
      (freq_pos.mp s.flows.freq_start) e
    exact ⟨v, ⟨hv, l, u⟩, eq⟩
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp he
  obtain ⟨w, p, cv⟩ := h.probe hc ht hz hn (hs.mono fun s => tube_mem_cons.mp s.start)
    (hv.mono fun x => x.1)
  have seg := (h.segment_full ht ha hz hn hs).1.flows
  have r := h.linear_fixed_full hc ht ha (hz.post (dir_reg hn).continuousAt) hs hD cv
  rw [dflow_dir_linear seg] at r
  refine p.ne (axial_zero ((prop_iff seg (lag_vert _)).mp hr _ p.vertical ?_) p.level)
  rw [← fderiv_dir_fst (freq_pos.mp seg.freq_pos)]
  refine cvEqK r.fst_nhds ?_
  evt [hc, hs, hv]
  exact (hc.diff_fst _ (tube_mem_cons.mp hs.symm.start)
    (freq_pos.mp hs.flows.freq_pos) _ _).trans hv.2

end WeakCmp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
