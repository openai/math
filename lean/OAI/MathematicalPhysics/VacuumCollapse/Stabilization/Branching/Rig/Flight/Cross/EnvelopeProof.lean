module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMFlightEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross.Both
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross

/-!
# The flight envelope

Finish proving `EnvelopeAPI` (Mj, Ml, Xc).

After verifying tail hypotheses for sightings, give uniform growth
bills for actual launches near a sailed launch, and growth
and lens bills for fake tube launches. First work locally in the launch,
then on all scales by echoing.

For emitter uniqueness we use nearby emission points linked by a
chronological interval; in a challenge this interval pulls into the
chamber. Then invoke no-clash between two pictures.
-/

noncomputable section

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Geometry SmoothBranching.Geometry.Sector SmoothBranching.Bichar Set Filter Real
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances

/-! ## Sailing on the actual fabric -/

section
variable {g : Fabric} {s t u r : ℝ} {e : Phase} {x z : V 4} {p : V 3}
    {φ : Farm} {S : Shell}

lemma entry_smul {b : Bool} (ht : 0 < t) :
    Geo.entry g (x,t • p) b s = rescale t (Geo.entry g (x,p) b s) := by
  unfold Geo.entry
  rw [← Geo.unswing_rescale]
  congr 1
  change resize _ (ray _ _ (rescale t (sp x,p)) _) = _
  rw [ray_rescale ht, resize, resize, rescale, rescale, smul_comm _ t]
  rfl

lemma exit_rescale (h : Exit g r s e) (ht : 0 < t) :
    Exit g r s (rescale t e) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, (through_rescale ht).mpr h2, by rwa [ray_rescale ht, rescale_fst]⟩

lemma sails_ne (h : Sails S r x p) : p ≠ 0 :=
  h.exit.spec.2.1.lives.start.2

lemma sails_smul [Sheet.LabelAPI] (h : Sails S r x p) (ht : 0 < t) :
    Sails S r x (t • p) where
  exit := exit_rescale h.exit ht
  tail := by
    obtain ⟨s, hq, hx, hs, ha⟩ := h.tail
    refine ⟨s, hq, (through_rescale ht).mpr hx, ?_⟩
    have he : enter S.g s (x 0) (sp x, t • p) = rescale t (enter S.g s (x 0) (sp x, p)) := by
      change enter _ _ _ (rescale t (sp x, p)) = _
      rw [enter, ray_rescale ht, enter, inPhase, rescale, rescale, inPhase, smul_comm _ t]
    rw [he]
    exact ⟨hs, ha.approaches_rescale ht⟩
  other := h.other.mono fun τ ⟨hp,hs,ha⟩ => by
    refine ⟨(through_rescale ht).mpr hp, ?_⟩
    rw [entry_smul ht]
    exact ⟨hs, ha.approaches_rescale ht⟩

lemma sails_dir [Sheet.LabelAPI] : Sails S r x (dir p) ↔ Sails S r x p := by
  constructor
  · intro h
    have hp := dir_eq_zero.not.mp (sails_ne h)
    simpa only [rad_smul_dir] using sails_smul h (rad_pos_iff.mpr hp)
  · exact fun h => sails_smul h (inv_pos.mpr (rad_pos_iff.mpr (sails_ne h)))

lemma restart {b : Bool} {h : Sheet}
    (he : Entry b g h (tx s e.1) e.2 u)
    (ht : Through (met g) X s e t) :
    let d := ray (met g) s e t
    Entry b g h (tx t d.1) d.2 u := by
  intro d
  have hl := he.leg
  rw [tx_zero, sp_tx, Prod.mk.eta] at hl
  have eq : phase b g (tx t d.1) d.2 u = phase b g (tx s e.1) e.2 u := by
    unfold phase Geo.entry Stab.Port.Sky.phase Stab.Port.Sky.t
    simp only [d, tx_zero, sp_tx, Prod.mk.eta, ht.lives.comp hl.lives]
  exact ⟨he.toSide, by simpa using ht.changeStart hl, eq.symm ▸ he.small, eq.symm ▸ he.approaches⟩

section Actual

variable [SiteCore] (H : Header φ r S)
include H

variable [HeaderWorld] [ChangeAPI]

lemma transport_exit {d : Phase}
    (he : Exit S.g r (qTime s) (resize s e))
    (ht : Through S.i bay s e t)
    (hd : d = ray S.i s e t) :
    Exit S.g r (qTime t) (resize t d) := by
  subst d
  have hij := (through_resize H.live bay_in).mpr ht
  have hi := hij.mono ((bay_before H).trans before_subset)
  have hu := he.spec.2.1
  have hend := he.spec.2.2
  have gate := H.base.gate H.live (band H)
  rw [← ray_resize H.live bay_in ht]
  refine ⟨_, lt_of_le_of_ne (he.le_landing gate hi) ?_,
    hi.changeStart hu, by rwa [hi.lives.comp hu.lives]⟩
  intro he
  rw [← he] at hend
  exact ne_of_lt (bay_before H hij.finish).2 hend

variable [Sheet.LabelAPI] [BeamAPI] [HeaderFace] [Geo.API]

lemma sails_crossing (hs : Sight φ S z p)
    (ht : Through S.i (shell 0 R) (z 0) (sp z, p) t) :
    let d := ray S.i (z 0) (sp z, p) t
    rad d.1 < 0.114 → Sails S r (ofI (tx t d.1)) d.2 := by
  intro d hd
  have hz : z ∈ bay := hs.tube.trans_lt (H.farm.rho_lt.trans (by norm_num))
  have hz' : tx (z 0) (sp z) ∈ bay := by simpa
  have hy : tx t d.1 ∈ bay := by simpa [bay] using hd
  have hi : Through S.i bay (z 0) (sp z, p) t := by
    rcases le_total t (z 0) with h|h
    · exact barrier H.base ht.lives h hz'
    · simpa only [ht.lives.back] using (barrier H.base ht.lives.rev h hy).rev
  have he := (H.beams.visionX hs).exit
  rw [inside_place (bay_in hz), tx_zero, sp_tx] at he
  have he' : Exit S.g r (qTime t) (resize t d) :=
    transport_exit H (exit_rescale he (exp_pos _)) hi rfl
  rw [tx_resize hy]
  have hs' : Sails S r (tx (qTime t) (resize t d).1) (resize t d).2 := by
    constructor
    · simpa
    · refine ⟨t, ?_⟩
      rw [tx_zero, sp_tx, Prod.mk.eta, enter, show slice = qTime from rfl,
        ray_self, inPhase_eq, resize_neg_cancel]
      exact ⟨le_rfl, he'.spec.2.1.sub left_mem_uIcc, hd,
        (H.beams.visionI hs).approaches.approaches_ray ht.lives⟩
    · have hc : Geo.toCart S.g false (z,p) =
          (tx (qTime (z 0)) (resize (z 0) (sp z,p)).1, (resize (z 0) (sp z,p)).2) := by
        rw [Geo.cart_false H.live (bay_in hz), inside_place (bay_in hz)]
        rfl
      have hh := other_entry H (u := (z,p)) hs
      rw [hc] at hh
      filter_upwards [hh] with τ hτ
      have hij := ((through_resize H.live bay_in).mpr hi).mono core_X
      have h := restart hτ hij
      rw [ray_resize H.live bay_in hi] at h
      exact ⟨h.leg, h.small, h.approaches⟩
  simpa only [resize, inv_smul_smul₀ (exp_pos t).ne'] using
    sails_smul hs' (inv_pos.mpr (exp_pos t))

lemma sails_sight (hs : Sight φ S z p) : Sails S r (ofI z) p := by
  have h := sails_crossing H hs (H.beams.visionI hs).start.through
  rw [ray_self] at h
  simpa using h (hs.tube.trans_lt (H.farm.rho_lt.trans (by norm_num)))

end Actual
end

open SmoothBranching.Ultra

/-! ## Shrinking the stop level -/

section

variable {g : Fabric} {c d B : ℝ} {a : Half} {x y : V 4} {p v : V 3}

lemma segment_mono {q : ℝ} (h : Segment c (met g) a x p q) (hle : c ≤ d) :
    Segment d (met g) a x p q :=
  ⟨h.1, h.2.mono fun _ hx => ⟨hx.1, hx.2.trans hle⟩⟩

lemma unique_mono (h : Flight.Unique d B (met g) a x p y v) (hle : c ≤ d) :
    Flight.Unique c B (met g) a x p y v :=
  fun hn he q h₁ h₂ => h hn he q (segment_mono h₁ hle) (segment_mono h₂ hle)

end

/-! ## Actual launches: uniform flights -/

section
variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong]
    [ChangeAPI] [LensAPI] [Sheet.GentleHighAPI]

variable [Sheet.LabelAPI] {φ : Farm} {r : ℝ} {s : Shell} (H : Header φ r s)
    {x₀ : V 4} {p₀ : V 3} (hs : Sails s r x₀ p₀)
include H hs

lemma flights {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
    {x : Hy (V 4)} {p : Hy (V 3)} (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 (dir p₀)) (dir p))
    (hu : Ev (rad p * rad x = 1))
    {B : Hy ℝ} (hb : Near atTop B) :
    Ev (Flights φ t x p B) := by
  have hr : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using hs.exit.spec.2.1.start.1)
  let p' := (rad x₀)⁻¹ • dir p₀
  have hs' : Sails s r x₀ p' :=
    sails_smul (sails_dir.mpr hs) (inv_pos.mpr hr)
  have hp : Near (𝓝 p') p :=
    (((hx.map_nhds continuous_rad.continuousAt).inv hr.ne').smul hd).congr
      (hu.mono fun h => by rw [← eq_inv_of_mul_eq_one_left h, rad_smul_dir])
  have h : Ev (∀ b ≥ B, ∀ a, Good (cutAll 0.203) b (rate φ.θ.S) (met t.g) a x p) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun hb' => ?_
    have hb : Near atTop b := tendsto_atTop_mono' _ hb' hb.tendsto
    exact duet_actual H ht hb hx hp hs'
  exact h.mono fun h =>
    ⟨fun hc _ hb a =>
      shrink_full ((cutAll_pos _).le.trans hc.1) (cutAll_pos _).le (h _ hb a)⟩

lemma strong_flights {ι : Type} {l : Filter ι} {t : ι → Shell} (ht : StrongShell φ l t s) :
    ∃ B ≥ 1, ∃ u ∈ 𝓝 (x₀, dir p₀), ∀ᶠ i in l,
      ∀ x p, (x, dir p) ∈ u → rad p * rad x = 1 → Flights φ (t i) x p B := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  have h : ∀ᶠ w in (atTop : Filter ℝ) ×ˢ (L ×ˢ 𝓝 (x₀, dir p₀)),
      ∀ p, dir p = w.2.2.2 → rad p * rad w.2.2.1 = 1 →
        Flights φ (t w.2.1) w.2.2.1 p w.1 := by
    refine eventually_iff_near.mpr fun w hw => ev_forall.mpr fun p =>
      ev_imp.mpr fun hd => ev_imp.mpr fun hu => ?_
    have hx : Near (𝓝 (x₀, dir p₀)) w.2.2 := hw.tendsto.snd.snd
    exact flights H hs (ht.reindex hw.tendsto.snd.fst) hx.fst
      (hx.snd.congr (hd.mono fun h => h.symm)) hu hw.tendsto.fst
  obtain ⟨B, hB, h⟩ := ((eventually_ge_atTop 1).and h.curry).exists
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp h
  exact ⟨B, hB, V, hV, mem_of_superset (hle hU) fun i hi x p hv =>
    h (a := (i, x, dir p)) ⟨hi, hv⟩ p rfl⟩

end

/-! ## Fake launches -/

section
variable {φ : Farm} {r : ℝ} {s : Shell} {a : Half}
    {x₀ : V 4} {x : Hy (V 4)} {p : Hy (V 3)}

variable [SiteCore] [HeaderFace] (H : Header φ r s)
include H

lemma cone_at [HeaderWorld] [HeaderStrong] [LensAPI] [ChangeAPI]
    [Geo.API] [Sheet.GentleHighAPI]
    {t : Hy Shell} (ht : StrongShell φ uf (@t) s) {B : Hy ℝ} (hb : Near atTop B)
    (hx : Near (𝓝 x₀) x) (hx₀ : x₀ ∈ X) (h : Ev (TubeStart φ a x p)) :
    Ev (Flight.Cone (cutAll r) B (rate φ.θ.S) (met t.f) a x p) := by
  obtain ⟨p₀, hp, h₀⟩ := limit_start H hx hx₀ h
  exact duet_fake H ht hb hx hp h₀

end

/-! ## Uniqueness at a given limiting scale -/

section

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong]
    [ChangeAPI] [Geo.API] [Lor.PathTheory]
    {φ : Farm} {r : ℝ} {s : Shell} {a : Half} {x x' : Hy (V 4)} {x₀ : V 4} {p p' : Hy (V 3)}

lemma unique_at (H : Header φ r s) {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
    {B : Hy ℝ} (hb : Near atTop B)
    (hx : Near (𝓝 x₀) x) (hx₀ : x₀ ∈ X)
    (h : Ev (TubeStart φ a x p)) (h' : Ev (TubeStart φ a x' p')) :
    Ev (Flight.Unique (cutAll r) B (met t.f) a x p x' p') := by
  refine ev_imp.mpr fun hd => ev_imp.mpr fun hc => ev_forall.mpr fun q =>
    ev_imp.mpr fun hs => ev_imp.mpr fun hs' => ev_imp.mpr fun hn =>
      ev_imp.mpr fun hn' => ev_imp.mpr fun he => ?_
  have h₁ : Near (𝓝 0) (x' - x) := squeeze_zero_norm' hd
    ((hx.map_nhds continuous_rad.continuousAt).tendsto.div_atTop hb.tendsto)
  have hx' : Near (𝓝 x₀) x' := by simpa using h₁.add hx
  obtain ⟨p₀, hp, h₀⟩ := limit_start H hx hx₀ h
  have Ht := heat_fake H ht
  have hi := tube_core H.farm.rho_lt h₀.tube
  have hloc := shrink_chron Ht.plus.toLite.toBaseLimit hx hx' hx₀ (core_open.mem_nhds hi)
  have hall : Ev (Header φ r t) := H.strong' ht
  have rel := (((hall.and (h.and h')).and (hloc.and hc)).and
    ((hs.and hs').and (hn.and (hn'.and he))))
  refine rel.mono fun ⟨⟨⟨H,h,h'⟩,hloc,hc⟩,⟨hs,hs'⟩,hn,hn',he⟩ => ?_
  exact duet_clash H h h'
    (hc.imp_right fun hc => chamber_chron H.base_f (hloc hc))
    hs.1 hs'.1 hn hn' he

end

/-! ## Change of scale -/

section

variable {g : Met} {c B ν a : ℝ} {j : Half}
    {x y : V 4} {p v : V 3} {q : ℝ}
    (ha : 0 < a)

include ha

lemma start_scale {φ : Farm} (h : TubeStart φ j x p) :
    TubeStart φ j (a • x) (a⁻¹ • p) := by
  refine ⟨(mem_tube_smul ha).mpr h.tube, ?_, ?_⟩
  · rw [rad_smul, rad_smul, abs_inv, abs_of_pos ha,
      mul_mul_mul_comm, h.unit, mul_one, inv_mul_cancel₀ ha.ne']
  rw [sp_toI_smul ha h.tube.1, dir_smul (inv_pos.mpr ha)]
  exact h.sector

lemma age_scale : age (a • x) (a * q) = age x q := by
  unfold age
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, rad_smul,
    mul_div_mul_left _ _ (abs_pos.mpr ha.ne').ne']

lemma norm_scale (w : Phase) :
    phaseNorm (a • x) (rescale a⁻¹ (blow a w)) = phaseNorm x w := by
  simp only [phaseNorm, rad_smul, rescale, blow, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos ha, mul_div_mul_left _ _ ha.ne']
  rw [mul_mul_mul_comm, inv_mul_cancel₀ ha.ne', one_mul]

variable (he : dilate a g = g)
include he

lemma segment_scale :
    Segment c g j (a • x) (a⁻¹ • p) (a * q) ↔ Segment c g j x p q := by
  have hw : (a • ·) ⁻¹' work c = work c := by
    change (a • ·) ⁻¹' {x ∈ X | lat x ≤ c} = {x ∈ X | lat x ≤ c}
    exact Set.ext fun _ => and_congr (mem_X_smul_iff ha.ne') (by rw [lat_smul ha])
  unfold Segment
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm, mul_nonneg_iff_of_pos_left ha, sp_smul]
  rw [show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    through_rescale (inv_pos.mpr ha), ← through_dilate ha, hw, he]

lemma pos_scale :
    pos g (a • x) (a⁻¹ • p) (a * q) = a • pos g x p q := by
  rw [pos, sp_smul, Pi.smul_apply, smul_eq_mul,
    show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    ray_rescale (inv_pos.mpr ha), ray_dilate ha, he]
  exact tx_blow ..

lemma phase_scale (h : Lives g (x 0) (sp x, p) q) (w : Phase) :
    phaseD (ray g) ((a • x) 0) (sp (a • x), a⁻¹ • p) (a * q)
      (rescale a⁻¹ (blow a w)) =
      rescale a⁻¹ (blow a (phaseD (ray g) (x 0) (sp x, p) q w)) := by
  have h' : Lives g (a * x 0) (blow a (sp x, p)) (a * q) := (lives_dilate ha).mp (by rwa [he])
  rw [sp_smul, Pi.smul_apply, smul_eq_mul,
    show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    h'.phaseD_rescale (inv_pos.mpr ha), phaseD_dilate ha, he]

lemma cone_back (h : Flight.Cone c B ν g j (a • x) (a⁻¹ • p)) :
    Flight.Cone c B ν g j x p := by
  have hc (q : ℝ) : cost B ν (a • x) (a * q) = cost B ν x q := by
    rw [cost, age_scale ha]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hj q hq
    refine (segment_scale ha he).mp (h.segment hj _ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm]
    exact mul_nonneg ha.le hq
  · intro hd hj
    obtain ⟨q, hq, hq₁, hq₂⟩ := h.future hd hj
    obtain ⟨q, rfl⟩ := as_mul ha.ne' q
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, rad_smul, abs_of_pos ha,
      mul_left_comm B, mul_le_mul_iff_right₀ ha] at hq₁
    rw [pos_scale ha he, rad_smul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne'] at hq₂
    exact ⟨q, (segment_scale ha he).mp hq, hq₁, hq₂⟩
  · intro q hq
    obtain ⟨hl, hu, hf⟩ := h.bounds _ ((segment_scale ha he).mpr hq)
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, pos_scale ha he, rad_smul,
      rad_smul, abs_of_pos ha, ← mul_add, mul_left_comm B, mul_le_mul_iff_right₀ ha] at hl hu
    refine ⟨hl, hu, fun w => ?_⟩
    simpa only [phase_scale ha he hq.2.lives, pos_scale ha he, hc, norm_scale ha] using
      hf (rescale a⁻¹ (blow a w))
  · intro q hq w hw
    have hl := h.lens _ ((segment_scale ha he).mpr hq) (a⁻¹ • w)
      (by rw [smul_dotProduct, dotProduct_smul, hw, smul_zero, smul_zero])
    rw [show (0, a⁻¹ • w) = rescale a⁻¹ (blow a (0, w)) by simp [rescale, blow],
      phase_scale ha he hq.2.lives, pos_scale ha he, age_scale ha, hc] at hl
    simp only [rad_smul, rescale, blow_fst, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos ha, mul_div_mul_left _ _ ha.ne'] at hl
    rwa [mul_mul_mul_comm, mul_inv_cancel₀ ha.ne', one_mul] at hl

variable [Lor.PathTheory]

lemma chron_scale (h : (Lor.ofSlice g).Chron X x y) :
    (Lor.ofSlice g).Chron X (a • x) (a • y) := by
  refine h.map (F := (a • ·)) (fun _ => (mem_X_smul_iff ha.ne').mpr)
    (fun _ _ => cdAt_flat_iff.mpr (by fun_prop)) ?_
  intro z _ v hv
  rw [jac_flat_mulVec, (show HasFDerivAt (𝕜 := ℝ) (fun z => a • z) _ z
    from (hasFDerivAt_id _).const_smul a).fderiv]
  change (Cone.ofSlice (dilate a g z)).time (a • v)
  rw [he, Cone.ofSlice_time, bil_smul_left, bil_smul_right]
  have hv := (Cone.ofSlice_time ..).mp hv
  exact ⟨mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha hv.1), mul_pos ha hv.2⟩

lemma unique_back
    (h : Flight.Unique c B g j (a • x) (a⁻¹ • p) (a • y) (a⁻¹ • v)) :
    Flight.Unique c B g j x p y v := by
  intro hd hc q hs hs' hn hn' heq
  have hd' : ‖a • y - a • x‖ ≤ rad (a • x) / B := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, rad_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg a)
  obtain ⟨hx, hp⟩ := h hd' (hc.imp (congrArg _) (chron_scale ha he)) _
    ((segment_scale ha he).mpr hs) ((segment_scale ha he).mpr hs')
    ((mul_right_inj' ha.ne').not.mpr hn) ((mul_right_inj' ha.ne').not.mpr hn')
    (by rw [pos_scale ha he, pos_scale ha he, heq])
  exact ⟨smul_right_injective _ ha.ne' hx, smul_right_injective _ (inv_ne_zero ha.ne') hp⟩

end

/-! ## Global envelope -/

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong] [Lor.PathTheory]
  [ChangeAPI] [Geo.API] [LensAPI]
  [Sheet.GentleHighAPI]

section

def both (φ : Farm) (r : ℝ) (g : Met) (b : ℝ) (j : Half) : Prop :=
  ∀ x p y v, TubeStart φ j x p → TubeStart φ j y v →
    Flight.Cone (cutAll r) b (rate φ.θ.S) g j x p ∧ Flight.Unique (cutAll r) b g j x p y v

variable {φ : Farm} {r : ℝ} {s : Shell}
    (H : Header φ r s) {B : Hy ℝ}
include H

section
variable {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
include ht

lemma all_scales (hb : Near atTop B) (j : Half) : Ev (both φ r (met t.f) B j) := by
  have echo : Ev (Echo s.p t.f) :=
    ((H.strong' ht).and ht.same).mono fun _ h => h.2 ▸ h.1.echo_f
  have hc : Centers (fun τ => Ev (dilate (Real.exp τ)⁻¹ (met t.f) = met t.f)) := by
    refine Centers.echo H.p_pos fun k => echo.mono fun h => ?_
    rw [← met_dilate, exp_shift, ← zpow_neg, ← neg_mul, h.dilate_pow]
  refine ev_forall.mpr fun x => ev_forall.mpr fun p => ev_forall.mpr fun y =>
    ev_forall.mpr fun v => ev_imp.mpr fun hx => ev_imp.mpr fun hy => ?_
  obtain ⟨τ, hτ, z, hz, hxz⟩ := hc x (hx.mono fun h => domI_subset_X h.tube.1)
  let a : Hy ℝ := (Real.exp τ)⁻¹
  have ha [UIdx] : 0 < a := inv_pos.mpr (Real.exp_pos _)
  have hx' : Ev (TubeStart φ j (a • x) (a⁻¹ • p)) := hx.mono fun h => start_scale ha h
  have hy' : Ev (TubeStart φ j (a • y) (a⁻¹ • v)) := hy.mono fun h => start_scale ha h
  have h₁ := cone_at H ht hb hxz hz hx'
  have h₂ := unique_at H ht hb hxz hz hx' hy'
  exact (hτ.and (h₁.and h₂)).mono fun ⟨he, h₁, h₂⟩ => ⟨cone_back ha he h₁, unique_back ha he h₂⟩

lemma envelope (hb : Near atTop B) : Ev (Envelope φ r t.f B) := by
  have hh : Ev (∀ b ≥ B, ∀ j, both φ r (met t.f) b j) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun h => ?_
    have h' := all_scales H ht (tendsto_atTop_mono' _ h hb.tendsto)
    exact ((h' .past).and (h' .future)).mono fun ⟨hm, hp⟩ j => by cases j <;> assumption
  refine hh.mono fun h => ⟨?_, fun hc hb hx hy => unique_mono (h _ hb _ _ _ _ _ hx hy).2 hc.2⟩
  intro c b j x p hc hb hx
  have v := (h _ hb _ _ _ _ _ hx hx).1
  exact ⟨shrink_full ((cutAll_pos _).le.trans hc.1) (cutAll_pos _).le v.toGood,
    fun q hq => v.lens q (segment_mono hq hc.2)⟩

end

lemma strong_envelope {ι : Type} {l : Filter ι} {t : ι → Shell}
    (ht : StrongShell φ l t s) :
    ∃ B ≥ 1, ∀ᶠ i in l, Envelope φ r (t i).f B := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  have h : ∀ᶠ w in (atTop : Filter ℝ) ×ˢ L, Envelope φ r (t w.2).f w.1 :=
    eventually_iff_near.mpr fun _ hw => envelope H (ht.reindex hw.tendsto.snd) hw.tendsto.fst
  obtain ⟨B, hB, h⟩ := ((eventually_ge_atTop 1).and h.curry).exists
  exact ⟨B, hB, h.filter_mono hle⟩

end

public theorem makeEnvelopeAPI [BeamAPI] [Sheet.LabelAPI]
    [Sheet.BasinAPI] [Sheet.ArenaAPI] : EnvelopeAPI where
  central := central
  strong_envelope h ht := strong_envelope h ht
  uniform_short := uniform_short
  strong_flights h ht hs := strong_flights h hs ht
  sails_sight h := sails_sight h
  sails_crossing h := sails_crossing h
  sails_dir := sails_dir
  strong_high h ht := (heat_actual h ht).high
  strong_high_f h ht := (heat_fake h ht).high

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Flight.Cross.makeEnvelopeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross
