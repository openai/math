module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.BoxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box.CutOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Windows into the black interior

To get the large *enclosing* area of §21 we also need wedges extending
outward from strictly black points. We construct these in the *reference*
box. We do not need regular arcs or uniform estimates near a tie.

An inactive support in the fan gives an open cone into the black interior
at the corresponding corner (`Optic.Ok.window` uses this). Directions
between this cone and the earlier axial direction all have strict linear
clearance from the painted set. This gives a band: in stereo coordinates
at small depth `ε`, a disk of angles of radius `c ε`, starting black and
running out to arbitrarily early `t` in the retained tile.

With uncountably many eligible angles we can secure a common `c` on
arbitrarily many disjoint bands. Thus we will be able to accumulate large
enclosing area by the same projection principle as in 'Enclosing the event
horizon', paying here an order-one contribution per band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x v w : E} {s : Set E} {t : Set F}

/-- All sufficiently short positive steps, even with a little wiggle of direction,
land in the set. -/
def Enters (x : E) (s : Set E) (v : E) :=
  ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v, x + p.1 • p.2 ∈ s

private lemma Enters.approach (h : Enters x s v) {ι : Type} {l : Filter ι}
    {r : ι → ℝ} {u : ι → E} (hr : Tendsto r l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 v)) :
    ∀ᶠ i in l, x + r i • u i ∈ s :=
  (hr.prodMk hu).eventually h

private lemma Enters.pullback {f : E → F} {d : E →L[ℝ] F}
    (h : Enters (f x) t (d v)) (df : HasFDerivAt f d x) : Enters x (f ⁻¹' t) v := by
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v
  have ⟨hr, hp⟩ := tendsto_nhdsWithin_iff.mp
    (show Tendsto Prod.fst l (𝓝[>] 0) from tendsto_fst)
  have eq : ∀ᶠ p in l, p.1 ≠ 0 := hp.mono fun p hp => (mem_Ioi.mp hp).ne'
  have hd : Tendsto (fun p => p.1⁻¹ • (f (x + p.1 • p.2) - f x)) l (𝓝 (d v)) := by
    refine (hasFDerivWithinAt_univ.mpr df).lim ?_ (.of_forall fun _ => mem_univ _) ?_
    · simpa using hr.smul tendsto_snd
    · exact tendsto_snd.congr' (eq.mono fun p hp => (inv_smul_smul₀ hp _).symm)
  filter_upwards [h.approach tendsto_fst hd, eq] with p hm hp
  simpa [smul_inv_smul₀ hp] using hm

private lemma Enters.scale (h : Enters x s v) {c : ℝ} (hc : 0 < c) :
    Enters x s (c • v) := by
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (c • v)
  have hr : Tendsto (fun p => p.1 * c) l (𝓝[>] 0) := by
    have ⟨hr, hp⟩ := tendsto_nhdsWithin_iff.mp
      (show Tendsto Prod.fst l (𝓝[>] 0) from tendsto_fst)
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.mul_const c,
      hp.mono fun _ h => mul_pos h hc⟩
  have hu : Tendsto (fun p => c⁻¹ • p.2) l (𝓝 v) := by
    simpa [hc.ne'] using (show Tendsto Prod.snd l (𝓝 (c • v)) from tendsto_snd).const_smul c⁻¹
  filter_upwards [h.approach hr hu]
  simp [mul_smul, hc.ne']

/-- Clearance interpolates uniformly between the directions. Parameterize a
step by the sum of its two sizes, then apply compactness to their proportions. -/
private lemma clearance (h : ∀ u ∈ Icc (0 : ℝ) 1, Enters x s (u • v + (1 - u) • w)) :
    ∃ δ > 0, ∀ᶠ v' in 𝓝 v, ∀ a b : ℝ,
      0 < a → 0 ≤ b → a + b < δ → x + a • v' + b • w ∈ s := by
  have h' : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v, ∀ u ∈ Icc (0 : ℝ) 1,
      x + p.1 • (u • p.2 + (1 - u) • w) ∈ s :=
    eventually_forall_compact isCompact_Icc fun u hu =>
      (h u hu).approach tendsto_fst.fst ((tendsto_snd.smul tendsto_fst.snd).add
        ((tendsto_const_nhds.sub tendsto_snd).smul tendsto_const_nhds))
  obtain ⟨A, ha, B, hb, ev⟩ := eventually_prod_iff.mp h'
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
  refine ⟨δ, hδ, hb.mono fun v' hv a b ha hb hlt => ?_⟩
  have hs : 0 < a + b := add_pos_of_pos_of_nonneg ha hb
  have hu : a / (a + b) ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ha hs).le,
    (div_le_one hs).mpr (le_add_of_nonneg_right hb)⟩
  simpa [smul_add, smul_smul, mul_sub, mul_div_cancel₀ _ hs.ne', add_assoc]
    using ev (hd ⟨hs, hlt⟩) hv _ hu
end

/-! ## A corner criterion -/

variable {B : Box} {b : Bool}

/-- Axial direction at the corner: towards later times. -/
def axis (B : Box) (θ : sph 2) : V 4 :=
  deriv (fun t => B.face t θ) (B.cut θ)

/-- There is a direction opening into the black interior. We include
tangent-cone clearance from the paint between this and the earlier
axial direction (on the same angle). -/
def Window (B : Box) (θ : sph 2) :=
  ∃ d : V 4, d 0 = 1 ∧ Enters (B.corner θ) B.black d ∧
    ∀ u ∈ Icc (0 : ℝ) 1,
      Enters (B.corner θ) B.paintedᶜ (u • d + (1 - u) • (-B.axis θ))

variable [BoxTheory]

private lemma Good.bil_axis (h : B.Good) (b : Bool) (a : V 2) {v : V 4} (hv : v 0 = 1) :
    0 < bil (B.g.mat (B.pos b (B.phi b a, a))) v (B.axis ((sph.stereo b).symm a)) := by
  have ht := (h.cut_lt ((sph.stereo b).symm a)).le
  obtain ⟨c, hc, he⟩ := h.gen b (B.phi b a, a) ht
  have hp := (hasDerivAt_id (B.phi b a)).prodMk (hasDerivAt_const _ a)
  have hd := ((h.pos_cd b (B.phi b a, a) ht).differentiableAt (by decide)).hasFDerivAt
  have he' := (hd.comp_hasDerivAt (f := fun t => (t, a)) _ hp).deriv
  change B.axis ((sph.stereo b).symm a) = _ at he'
  have hm : B.pos b (B.phi b a, a) ∈ B.core := h.face_mem ht _
  rw [he', (h.atCore hm).dn.bil_comm, he, hv, mul_one]
  exact hc

omit [BoxTheory] in
private lemma Optic.Ok.enters {r : B.Optic b} (h : r.Ok) (a : V 2) (v : V 4)
    (hv : ∀ p ∈ r.active a, bil (B.g.mat (B.pos b (B.phi b a, a)))
      (r.vel (0, (B.phi b a, a), p)) v < 0) :
    Enters (B.corner ((sph.stereo b).symm a)) B.paintedᶜ v := by
  have ⟨hr, hp⟩ := tendsto_nhdsWithin_iff.mp
    (show Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 v) _ from tendsto_fst)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds hr)).eventually
    (h.clear a v hv), hp] with p he hp
  exact he hp

/-- Input a direction with strict slope clearance from all active incoming legs and
leading into the black interior. Intervals of directions back towards earlier axial
inherit the clearance: at depth one the leg pairs positively against the generator. -/
theorem Optic.Ok.window {r : B.Optic b} (h : r.Ok) (hB : B.Good) (a : V 2)
    (depth : ∀ p, r.vel (0, (B.phi b a, a), p) 0 = 1)
    (d : V 4) (hd : 0 < d 0)
    (hv : ∀ p ∈ r.active a, bil (B.g.mat (B.pos b (B.phi b a, a)))
      (r.vel (0, (B.phi b a, a), p)) d < 0)
    (hb : Enters (B.corner ((sph.stereo b).symm a)) B.black d) :
    B.Window ((sph.stereo b).symm a) := by
  refine ⟨(d 0)⁻¹ • d, inv_mul_cancel₀ hd.ne', hb.scale (inv_pos.mpr hd),
    fun u hu => h.enters a _ fun p hp => ?_⟩
  rw [bil_add_right, bil_smul_right, bil_smul_right, bil_smul_right, bil_neg_right]
  exact convex_Iio (0 : ℝ)
    (mul_neg_of_pos_of_neg (inv_pos.mpr hd) (hv p hp))
    (neg_lt_zero.mpr (hB.bil_axis b a (depth p)))
    hu.1 (sub_nonneg.mpr hu.2) (add_sub_cancel ..)

/-! ## A single band in stereo coordinates -/

/-- The raw angle is also the generator label. Needed only of the reference box. -/
def Straight (B : Box) :=
  ∀ p : ℝ × sph 2, p.1 ≤ B.last → B.label p = Real.exp (-p.1) • sph.incl p.2

omit [BoxTheory] in
private lemma Straight.face (h : B.Straight) {t : ℝ} (ht : t ≤ B.last) (b : Bool) (a : V 2) :
    Far.stereo b (tx 0 (tx t a)) = B.face t ((sph.stereo b).symm a) := by
  rw [Far.stereo, sp_tx, sp_tx, Box.face, h _ ht]
  rfl

omit [BoxTheory] in
private lemma stereo_direction (b : Bool) (z d : V 4) (hd : d 0 = 1) :
    ∃ τ v, fderiv ℝ (Far.stereo b) z (tx 1 (tx τ v)) = d := by
  let x := Far.stereo b z
  have hx : x ∈ Far.stereoDom b := Far.stereo_mem ..
  have df := ((Far.contDiffAt_toStereo hx).differentiableAt one_ne_zero).hasFDerivAt
  let w := fderiv ℝ (Far.toStereo b) x d
  have proj := (hasFDerivAt_apply (𝕜 := ℝ) 0 (Far.toStereo b x)).comp x df
  have hw : w 0 = d 0 := DFunLike.congr_fun (proj.unique (hasFDerivAt_apply 0 x)) d
  refine ⟨sp w 0, sp (sp w), ?_⟩
  have he := (((Far.contDiff_stereo b).differentiable one_ne_zero _).hasFDerivAt.comp x df).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq
      (mem_of_superset ((Far.isOpen_stereoDom b).mem_nhds hx) (fun _ h => Far.stereo_toStereo h)))
  rw [Far.toStereo_stereo] at he
  rw [tx_sp, ← hd, ← hw, tx_sp]
  exact DFunLike.congr_fun he d

private lemma Good.chart (h : B.Good) (hs : B.Straight)
    {a : V 2} (w : B.Window ((sph.stereo b).symm a)) :
    let z := tx 0 (tx (B.phi b a) a)
    ∃ τ v, Enters z (Far.stereo b ⁻¹' B.black) (tx 1 (tx τ v)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Enters z (Far.stereo b ⁻¹' B.paintedᶜ)
        (u • tx 1 (tx τ v) + (1 - u) • (-tx 0 (tx 1 0))) := by
  intro z
  obtain ⟨d, hd, hb, hc⟩ := w
  obtain ⟨τ, v, he⟩ := stereo_direction b z d hd
  have ht : B.phi b a < B.last := h.cut_lt _
  have hz : Far.stereo b z = B.corner ((sph.stereo b).symm a) := hs.face ht.le _ _
  have df := ((Far.contDiff_stereo b).differentiable one_ne_zero z).hasFDerivAt
  have dh := (hasDerivAt_const _ (0 : ℝ)).tx
    ((hasDerivAt_id (B.phi b a)).tx (hasDerivAt_const _ a))
  have ha : B.axis ((sph.stereo b).symm a) =
      fderiv ℝ (Far.stereo b) z (tx 0 (tx 1 0)) :=
    ((df.comp_hasDerivAt (B.phi b a) dh).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono (fun _ ht => (hs.face ht.le b a).symm))).deriv
  refine ⟨τ, v, .pullback ?_ df, fun u hu => .pullback ?_ df⟩
  · rwa [hz, he]
  · simp only [hz, map_add, map_smul, he, map_neg, ← ha]
    exact hc _ hu

private lemma Good.phi_le (h : B.Good) (hs : B.Straight) {t ε : ℝ} {a : V 2}
    (hp : Far.stereo b (tx ε (tx t a)) ∈ B.painted) :
    B.phi b a ≤ t := by
  have hc := mem_core_of_painted hp
  have ht : t ≤ B.last := by simpa only [Far.t_stereo] using! hc.2.2
  apply (h.painted_face ht _).mp
  refine painted_of_causal hp (h.causal_vertical hc (h.face_mem ht _) ?_ hc.2.1.1)
  rw [← hs.face ht b a, Far.sp_stereo, Far.sp_stereo, sp_tx, sp_tx]
  rfl

private def Start (B : Box) (b : Bool) (ε t : ℝ) (a : V 2) :=
  ‖a‖ ≤ 2 ∧ Far.stereo b (tx ε (tx t a)) ∈ B.black ∧
    ∀ s ≤ t, Far.stereo b (tx ε (tx s a)) ∈ B.retained

/-- In the pulled-back window, start a band at `corner + ε • (1, τ, v)`. We have
paint clearance when running out along the earlier axis up to fixed short distance `δ`.
This suffices for the entire band: paint would imply arrival on the face (vertical ray),
so by continuity of the cut the distance from start must be less than `δ`.
All this holds uniformly under small variations of `v`. -/
private lemma Good.start (h : B.Good) (hs : B.Straight) {a : V 2} (ha : ‖a‖ ≤ 1)
    (w : B.Window ((sph.stereo b).symm a)) :
    ∃ τ v, ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v,
      Start B b p.1 (B.phi b a + p.1 * τ) (a + p.1 • p.2) := by
  obtain ⟨τ, v, hb, hc⟩ := h.chart hs w
  refine ⟨τ, v, ?_⟩
  obtain ⟨δ, hδ, clear⟩ := clearance hc
  let l := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v
  have ⟨hr, hp⟩ := tendsto_nhdsWithin_iff.mp (show Tendsto Prod.fst l _ from tendsto_fst)
  have dv : Continuous (fun u : V 2 => tx 1 (tx τ u)) :=
    continuous_const.tx (continuous_const.tx continuous_id)
  have hv : Tendsto (fun p => tx 1 (tx τ p.2)) l _ := (dv.tendsto v).comp tendsto_snd
  have ang : Tendsto (fun p => a + p.1 • p.2) l (𝓝 a) := by
    simpa using (hr.smul tendsto_snd).const_add a
  have cut : Continuous (B.phi b) := h.continuous_cut.comp (sph.continuous_stereo_symm b)
  have gap : Tendsto (fun p => p.1 + (B.phi b a + p.1 * τ - B.phi b (a + p.1 • p.2))) l (𝓝 0) := by
    simpa using hr.add (((hr.mul_const τ).const_add (B.phi b a)).sub ((cut.tendsto a).comp ang))
  filter_upwards [hp, hb.approach tendsto_fst hv, hv.eventually clear,
    ang.norm.eventually (ge_mem_nhds (ha.trans_lt (by norm_num : (1 : ℝ) < 2))),
    gap.eventually (gt_mem_nhds hδ)] with p hp hb hc hn hg
  rw [← tx_smul, ← tx_smul, ← tx_add, ← tx_add, zero_add, mul_one, mem_preimage] at hb
  refine ⟨hn, hb, fun s hs' => ?_⟩
  have ht := hb.1.2.2.2
  rw [Far.t_stereo] at ht
  have ht' : Far.t (Far.stereo b (tx p.1 (tx s (a + p.1 • p.2)))) < B.last := by
    rw [Far.t_stereo]
    exact hs'.trans_lt ht
  refine ⟨⟨Far.sp_stereo_ne_zero _ _, hb.1.1.2.1, ht'.le⟩, fun hy => ?_, hp, ht'⟩
  have hh := hc _ _ hp (sub_nonneg.mpr hs') ((add_le_add_right
    (sub_le_sub_left (h.phi_le hs hy) _) _).trans_lt hg)
  simp [← tx_neg, ← tx_smul, ← tx_add] at hh
  exact hh hy

/-! ## Common aspect ratio -/

omit [BoxTheory] in
private lemma Good.small (h : B.Good) (hs : B.Straight) (θ : sph 2) :
    ∃ b a, ‖a‖ ≤ 1 ∧ (sph.stereo b).symm a = θ := by
  obtain ⟨b, z, he, hn⟩ := Far.stereo_cover (h.face_mem le_rfl θ).1
  have h0 : z 0 = 0 := congrFun he 0
  have h1 : sp z 0 = B.last := by
    change z 1 = _
    rw [← Far.t_stereo b z, he, h.t_face le_rfl]
  refine ⟨b, _, hn, (h.charts B.last le_rfl).injOn (mem_univ _) (mem_univ _) ?_⟩
  rw [← hs.face le_rfl, ← he, ← h0, ← h1, tx_sp, tx_sp]

private def viable (B : Box) (b : Bool) (c : ℝ) : Set (V 2) :=
  {a | ∃ τ v, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall (a + ε • v) (c * ε),
    Start B b ε (B.phi b a + ε * τ) z}

private lemma Good.infinite (h : B.Good) (hs : B.Straight)
    (many : ¬ {θ | B.Window θ}.Countable) :
    ∃ b, ∃ c > 0, (viable B b c).Infinite := by
  by_contra! hfin
  apply many
  have hct : (⋃ b, ⋃ q : ℚ, ⋃ _ : (0 : ℝ) < q, (sph.stereo b).symm '' viable B b q).Countable :=
    countable_iUnion fun b => countable_iUnion fun q => countable_iUnion fun hq =>
      (hfin b q hq).countable.image _
  apply hct.mono
  intro θ hw
  obtain ⟨b, a, ha, rfl⟩ := h.small hs θ
  obtain ⟨τ, v, hv⟩ := h.start hs ha hw
  obtain ⟨U, hU, W, hW, ev⟩ := eventually_prod_iff.mp hv
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, a, ⟨τ, v, ?_⟩, rfl⟩⟩⟩
  filter_upwards [hU, self_mem_nhdsWithin] with ε hu (hp : 0 < ε) z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = a + ε • w :=
    ⟨ε⁻¹ • (z - a), by simp [hp.ne']⟩
  have hd : dist w v ≤ (q : ℝ) := by
    rw [Metric.mem_closedBall, dist_add_left, dist_smul₀, Real.norm_of_nonneg hp.le,
      mul_comm _ ε] at hz
    exact le_of_mul_le_mul_left hz hp
  exact ev hu (hsub (Metric.mem_closedBall.mpr (hd.trans hqr.le)))

/-! ## Packing bands and stability -/

private lemma Good.open_room (h : B.Good) : IsOpen {p ∈ B.retained | p 0 < B.G} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨⟨⟨hx, -⟩, hn, hp, ht⟩, hg⟩
  filter_upwards [Far.isOpen_domain.mem_nhds hx,
    (continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds hp hg),
    (Far.differentiableAt_t hx).continuousAt.eventually (gt_mem_nhds ht),
    (isOpen_compl_iff.mpr h.compact_painted.isClosed).mem_nhds hn] with q hx hi ht hn
  exact ⟨⟨⟨hx, Ioo_subset_Icc_self hi, (mem_Iio.mp ht).le⟩, hn, hi.1, ht⟩, hi.2⟩

private lemma Good.open_base (h : B.Good) : IsOpen {p ∈ B.black | p 0 < B.G} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨⟨hr, hn⟩, hg⟩
  have ev : ∀ᶠ q in 𝓝 p, ∀ θ ∈ univ, ¬ B.Causal q (B.corner θ) :=
    eventually_forall_compact isCompact_univ fun θ _ =>
      (tendsto_fst.prodMk_nhds ((h.continuous_corner.tendsto θ).comp tendsto_snd)).eventually
        (show ∀ᶠ q in 𝓝 (p, B.corner θ), ¬ B.Causal q.1 q.2 from
          (isOpen_compl_iff.mpr h.closed_causal).mem_nhds (fun hc => hn ⟨_, hc⟩))
  filter_upwards [h.open_room.mem_nhds ⟨hr, hg⟩, ev] with q hq hn
  exact ⟨⟨hq.1, fun ⟨θ, h⟩ => hn θ trivial h⟩, hq.2⟩

private lemma Good.early (h : B.Good) :
    ∃ T < B.last, ∀ p ∈ B.painted, T < Far.t p := by
  obtain ⟨r, hr⟩ := h.compact_painted.bddBelow_image fun _ hp =>
    (Far.differentiableAt_t (mem_core_of_painted hp).1).continuousAt.continuousWithinAt
  obtain ⟨T, hT⟩ := exists_lt (min r B.last)
  exact ⟨T, (lt_min_iff.mp hT).2, fun p hp =>
    (lt_min_iff.mp hT).1.trans_le (hr (mem_image_of_mem _ hp))⟩

private lemma Converges.early {A : ℕ → Box} (h : Converges atTop A B) {T : ℝ}
    (ht : ∀ p ∈ B.painted, T < Far.t p) (hl : T < B.last) :
    ∀ᶠ n in atTop, ∀ p, sp p ≠ 0 → p 0 ∈ Ioc 0 B.G → Far.t p < T → p ∈ (A n).retained := by
  have ct : ContinuousOn Far.t {p | sp p ≠ 0} :=
    fun _ hp => (Far.differentiableAt_t hp).continuousAt.continuousWithinAt
  have op := ct.isOpen_inter_preimage Far.isOpen_domain (isOpen_Ioi' T)
  filter_upwards [h.upper_painted _ op (fun p hp => ⟨(mem_core_of_painted hp).1, ht p hp⟩),
    h.same] with n hn he p hx hp ht
  have hl : Far.t p < (A n).last := he.2.symm ▸ ht.trans hl
  exact ⟨⟨hx, he.1.symm ▸ Ioc_subset_Icc_self hp, hl.le⟩,
    fun hy => ht.not_gt (hn hy).2, hp.1, hl⟩

open Recut.Runway

private lemma Good.pack (h : B.Good) {T c : ℝ}
    (ht : ∀ p ∈ B.painted, T < Far.t p) (hc : 0 < c) (hi : (viable B b c).Infinite) (N : ℕ) :
    ∃ w : Wedge N, w.Ok B.G B.last T c ∧
      w.room = {p ∈ B.retained | p 0 < B.G} ∧ w.base = {p ∈ B.black | p 0 < B.G} := by
  let e := hi.natEmbedding _
  let a (i : Fin N) : V 2 := (e i).val
  have inj : Function.Injective a := fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  choose τ v hv using (show ∀ i, a i ∈ viable B b c from fun i => (e i).property)
  let t (ε : ℝ) (i) := B.phi b (a i) + ε * τ i
  let A (ε : ℝ) (i) := a i + ε • v i
  let l := 𝓝[>] (0 : ℝ)
  have hr : Tendsto (fun ε => ε) l (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have starts : ∀ᶠ ε in l, ∀ i, t ε i ∈ Ico T B.last := by
    refine eventually_all.mpr fun i => ?_
    let θ := (sph.stereo b).symm (a i)
    have tl : T < B.cut θ := (ht _ (h.corner_painted θ)).trans_eq (h.t_face (h.cut_lt θ).le θ)
    have hti : Tendsto (fun ε => t ε i) l (𝓝 (B.phi b (a i))) := by
      simpa using (hr.mul_const (τ i)).const_add (B.phi b (a i))
    exact hti.eventually (Ico_mem_nhds tl (h.cut_lt θ))
  have gaps : ∀ᶠ ε in l, ∀ i j, i ≠ j → c * ε + c * ε < dist (A ε i) (A ε j) := by
    have hA i : Tendsto (fun ε => A ε i) l (𝓝 (a i)) := by
      simpa using (hr.smul_const (v i)).const_add (a i)
    have h0 : Tendsto (fun ε => c * ε) l (𝓝 0) := by simpa using hr.const_mul c
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_imp_distrib_left.mpr fun hne => (h0.add h0).eventually_lt
        ((hA i).dist (hA j)) ?_
    rw [add_zero]
    exact dist_pos.mpr (inj.ne hne)
  have scale : ∀ᶠ ε in l, ε ∈ Ioo 0 B.G := Ioo_mem_nhdsGT h.G_pos
  obtain ⟨ε, hs, hd, he, hv⟩ :=
    (starts.and (gaps.and (scale.and (eventually_all.mpr hv)))).exists
  let w : Wedge N := ⟨⟨t ε, A ε, c * ε⟩, b, ε,
    {p ∈ B.retained | p 0 < B.G}, {p ∈ B.black | p 0 < B.G}⟩
  refine ⟨w, ⟨⟨mul_pos hc he.1, fun i j h => Metric.closedBall_disjoint_closedBall (hd i j h)⟩,
    he, rfl, fun i a ha => (hv i a ha).1, hs, ?_, ?_, fun _ h => ⟨h.1.1, h.2⟩,
    fun _ h => ⟨h.1.1.1, ⟨h.1.2.2.1, h.2⟩, h.1.2.2.2⟩, h.open_room, h.open_base⟩, rfl, rfl⟩
  · rintro p ⟨i, ht, ha⟩
    rw [← tx_sp p]
    exact ⟨(hv i _ ha).2.2 _ ht, he.2⟩
  · rintro p ⟨i, ht, ha⟩
    rw [← tx_sp p, ht]
    exact ⟨(hv i _ ha).2.1, he.2⟩

/-- Planned wedges are OK at the reference parameters and work in runs converging to it.
In the conclusion `R`, `K` can be larger regions of retention and strict
blackness, respectively; this accommodates the translation to the workspace. -/
def Planned (B : Box) [Wedges] :=
  Wedges.Ok B.G B.last ∧ ∀ {A : ℕ → Box}, Converges atTop A B →
    ∀ {R K : ℕ → Set (V 4)},
      (∀ᶠ n in atTop, (A n).retained ⊆ R n ∧ (A n).black ⊆ K n) →
        Wedges.Realized B.G B.last R K

/-- Plan wedge packings of arbitrarily many bands that persist at all
converging runs, from windows at uncountably many angles. -/
theorem Good.wedges (h : B.Good) (hs : B.Straight)
    (many : ¬ {θ | B.Window θ}.Countable) :
    ∃ _ : Wedges, B.Planned := by
  obtain ⟨T, hl, ht⟩ := h.early
  obtain ⟨b, c, hc, hi⟩ := h.infinite hs many
  choose w hw room base using h.pack ht hc hi
  let : Wedges := ⟨T, c, w⟩
  have ok : Wedges.Ok B.G B.last := ⟨hl, hc, hw⟩
  refine ⟨inferInstance, ok, fun {A} H {R K} sub => ?_⟩
  have nhds (p) (hx : p ∈ B.retained) (hp : p 0 < B.G) :
      𝓝[B.core] p = 𝓝 p :=
    nhdsWithin_eq_nhds.mpr (mem_of_superset (h.open_room.mem_nhds ⟨hx, hp⟩) (fun _ h => h.1.1))
  refine ⟨ok, ?_, ?_, ?_⟩
  · filter_upwards [H.early ht hl, sub] with n hn hs p hx hp ht
    exact hs.1 (hn p hx hp ht)
  · intro N p hp
    change p ∈ (w N).room at hp
    rw [room] at hp
    rw [← nhds p hp.1 hp.2]
    filter_upwards [H.stable_retained hp.1, tendsto_fst.eventually sub] with q h hs
    exact hs.1 h
  · intro N p hp
    change p ∈ (w N).base at hp
    rw [base] at hp
    rw [← nhds p hp.1.1 hp.2]
    filter_upwards [H.stable_black hp.1, tendsto_fst.eventually sub] with q h hs
    exact hs.2 h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Box
