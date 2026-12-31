module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Persistent
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Spill.MomentumPicardStep
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Split
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.VorticityClearance.Spill

open Analysis.AsymptoticField MovingDomain Cadence Repinning StressInverse Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace Persist

-- Lemmas share the same setting and parameters.

variable [SeparatedParameters.Params] [Scale] [HarmonicTransfer.FarApart]
    [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Act] [GridOK] [Depth₁] [WindingPlacement.Interlude]

/-! ## Weight

On fore: inverse square of the **undipped** depth. On rear the
estimate is easier and we use weight one.
-/

abbrev first := t2.start nodeV
abbrev seam := t1.launch
abbrev D := d₂ true nodeV
abbrev w (t) := ((D t) ^ 2)⁻¹

omit [HarmonicTransfer.FarApart] [Depth₁] [WindingPlacement.Interlude] in
lemma site : nodeV ≤ t2.m := GridOK.v.lt.le

variable [Depth₂]

omit [HarmonicTransfer.FarApart] [Depth₁] in
lemma one (t) : 1 ≤ D t := (Depth₂.line true).one_le site t

variable [HarmonicTransfer.Material.Farm] [LaunchLabels.Address]

omit [HarmonicTransfer.FarApart] [Depth₁] in
lemma weight : Weight foyer w where
  nonneg _ _ := inv_nonneg.mpr (sq_nonneg _)
  unit t _ := inv_le_one_of_one_le₀ (one_le_pow₀ (one t))

omit [Depth₁] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] in
lemma w_floor (t) : (rate 812)⁻¹ ≤ w t := by
  trop [one t, (Depth₂.line true).ceiling site t, GridOK.v.hi]

variable [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
    [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway]

variable {s t a : 𝓡} {x : AsymptoticVector3}

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [Act] [GridOK] [Depth₁]
  [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma depth_le {c R d} (g : GaugeLine c R d) {i} (hi : i ≤ c.m)
    (h : Antitone (d i)) (ha : a ≤ c.gate i) (hs : s ∈ uIcc a t) :
    d i t ≤ d i s := by
  rcases mem_uIcc.mp hs with k | k
  · exact h k.2
  · exact (g.ceiling hi t).trans
      (g.toGate le_rfl hi (subset_thicken (Real.exp_pos _) (k.2.trans ha)))

omit [HarmonicTransfer.FarApart] [Depth₁] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma first_le (hs : s ∈ uIcc first t) : D t ≤ D s :=
  depth_le (Depth₂.line true) site (Depth₂.anti _) (GridOK.timed₂.laws.start_lt site).le hs

omit [HarmonicTransfer.FarApart] in
lemma seam_le (ht : t ∈ annex.time) (hs : s ∈ uIcc seam t) : D t ≤ D s := by
  have hs' := Annex.rear.ord.uIcc_subset Walkway.seam₂ ht hs
  have g := GridOK.timed₁.laws
  unfold D
  rw [Depth₂.late _ site ht.2, Depth₂.late _ site hs'.2]
  exact depth_le Depth₁.line (Nat.zero_le _) (Depth₁.anti _)
    (g.start_zero.symm.trans_le (g.start_lt (Nat.zero_le _)).le) hs

/-! ## Propagation estimates

First at a rough price everywhere. Then much cheaper on blue (lane B),
where the feedback occurs.
-/

/-- Rough price per propagation step. -/
abbrev price := rate 812.05

attribute [local trop_rule] norm_matMul_le

omit [Encore] [Act] [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] [Cleared]
  [HarmonicTransfer.BufferedCylinder.Signal] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma rough_paths {r : Room} {Y χ Z} (h : r.Ready Y χ Z) {σ}
    (hy : Roughly (r.book Z) (Y σ))
    {v} (hv : Weight r v) (floor : ∀ s, (rate 812)⁻¹ ≤ v s)
    (ha : a ∈ r.time) (hx : x ∈ r.W) :
    Paths r (Y σ) v a x price := by
  have ok := h.record.ledger
  have bound {t} (ht : t ∈ r.time) :
      ‖(MovingDomain.frame (Y σ) (t, x))⁻¹‖ ≤ rate 812 := hy.inv.bound ok ⟨ht, hx⟩
  constructor
  · intro t ht s hs
    have hs' := h.ord.uIcc_subset ha ht hs
    have mat := hy.mat.bound ok (p := (s, x)) ⟨hs', hx⟩
    unfold rel
    trop [bound ht, mat, floor t, hv.nonneg s hs', hv.unit s hs']
  · intro t ht u hu
    exact ((hy.mat (t, x) ⟨ht, hx⟩ u hu).matMul
      ((LineExtensionBound.const _ _).mono (bound ht))).mono
      (by tfast)

abbrev blue := front ∩ WindingPlacement.lanes true

section
open Geo

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] [FinalInsertion.InsertionBounds] [Walkway] in
lemma bars (σ) (ht : t ∈ foyer.time) (hx : x ∈ blue) :
    let F := bar (D t) (MovingDomain.frame (airing σ) (t, x))
    ‖F‖ ≤ rate 301 ∧ ‖F⁻¹‖ ≤ rate 301 := by
  obtain ⟨f, g⟩ := Annex.blue σ t ht x hx 0 ((clock_ok Annex.fore).zero ht)
  exact ⟨by simpa using f.bound MovingDomain.zero_mem_slit, by simpa using g.bound MovingDomain.zero_mem_slit⟩

omit [Depth₁] [FinalInsertion.InsertionBounds] [Walkway] in
lemma carries (σ) (ha : a ∈ foyer.time) (ht : t ∈ foyer.time)
    (hx : x ∈ blue) (h : ∀ s ∈ uIcc a t, D t ≤ D s) :
    Carries (airing σ) w a t x sharp := by
  intro s hs
  have cross := Atlas.cross_ratio (one_pos.trans_le (one s)) (one_pos.trans_le (one t))
    (MovingDomain.frame (airing σ) (s, x)) (MovingDomain.frame (airing σ) (t, x))
  unfold rel
  trop [cross, (bars σ (Annex.fore.ord.uIcc_subset ha ht hs) hx).1, (bars σ ht hx).2,
    h s hs, one t]

omit [Depth₁] in
lemma blue_paths (σ) (hx : x ∈ blue) : Paths foyer (airing σ) w first x sharp where
  carries _ ht := carries σ Walkway.start ht hx (fun _ => first_le)
  relative t ht u hu := by
    have f := (Annex.blue σ t ht x hx u hu).1
    have both := f.matMul ((LineExtensionBound.const _ _).mono (bars σ ht hx).2)
    refine (both.mono (by tfast)).congr (fun _ _ => ?_)
    exact (bar_ratio _ _ _).symm

end

abbrev omega : Film := fun σ => MovingDomain.curlY (airing σ) (MovingDomain.dot (airing σ))

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] [FinalInsertion.InsertionBounds] [Walkway] in
lemma quiet (σ) (hx : x ∈ front) (hn : x ∉ blue) (ht : t ∈ foyer.time) :
    omega σ (t, x) = 0 := by
  by_contra ne
  exact hn ⟨hx, (Annex.small σ).2 (t, x) ⟨ht, hx⟩ ne⟩

/-! ## Feedback hypotheses -/

omit [Depth₁] in
lemma early : Feedback foyer airing (ramp nodeV) ceiling w first omega price where
  ready := Annex.fore
  weight := weight
  mem := Walkway.start
  one := by tfast
  preserves := preserves_of_keeps Annex.keeps Annex.fore weight
  paths σ _ := rough_paths Annex.fore (Annex.rough σ) weight w_floor Walkway.start
  strain σ p hp u hu := ((Annex.rough σ).strain p hp u hu).mono (by tfast)
  vortex := cargo_curl Annex.fore
  cheap σ := (Annex.small σ).1
  active σ x hx := (em (x ∈ blue)).imp (blue_paths σ) fun hn _ => quiet σ hx hn

abbrev flat : 𝓡 → ℝ := fun _ => 1
omit [HarmonicTransfer.FarApart] [Encore] [GridOK] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma unit : Weight annex flat := ⟨fun _ _ => zero_le_one, fun _ _ => le_rfl⟩

omit [GridOK] [Depth₁] [Depth₂] in
lemma late : Feedback annex airing
    HarmonicTransfer.BufferedCylinder.Signal.shutter tower flat seam 0 price where
  ready := Annex.rear
  weight := unit
  mem := Walkway.seam₂
  one := by tfast
  preserves := preserves_of_trust Annex.trusted
  paths σ _ := rough_paths Annex.rear (Annex.also σ) unit (fun _ => by tfast) Walkway.seam₂
  strain σ p hp u hu := ((Annex.also σ).strain p hp u hu).mono (by tfast)
  vortex := .zero
  cheap _ _ _ _ _ := (LineExtensionBound.zero _).mono (by positivity)
  active _ _ _ := .inr fun _ _ => rfl

/-! ## Uniqueness at overlap -/

lemma quits [NearlyInternal.ColKernelTheory] {n} (hn : Source elbow foyer.K n)
    (law : EqOn (MovingDomain.haul here n) (MovingDomain.swirlDrive here (light elbow here n)) elbow)
    (zero : ∀ x ∈ front, n (seam, x) = 0) :
    EqOn n 0 elbow := by
  have e := Annex.fore
  have l := Annex.rear
  let overlap := foyer.time ∩ annex.time
  have eq : elbow = overlap ×ˢ front :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2.1⟩⟩
  have i : MovingDomain.Inlage overlap elbow (overlap ×ˢ inner) :=
    eq ▸ Inlage.prod (e.open_time.inter l.open_time) e.open_W e.inset
  have mov := (e.move 0).mono i.op inter_subset_left
  have star : MovingDomain.TimeStar elbow seam :=
    eq ▸ .prod (e.ord.inter l.ord) ⟨Walkway.seam₁, Walkway.seam₂⟩ _
  refine uniqueness (b := omega 0) mov i star (fun p hp => e.duration _ _ hp.1.1 Walkway.seam₁)
    ⟨_, by positivity, fun t _ => w_floor t⟩
    (fun p hp => (early.cheap 0).bound e.record.ledger hp.1) ?_
    ⟨hn.reg, fun _ hp ne => ⟨i.time hp, (hn.inside hp ne).2⟩⟩ law (fun x hx => zero x hx.1.2)
  intro p hp
  exact (em _).imp
    (fun hx => carries 0 Walkway.seam₁ hp.1.1 hx fun _ => seam_le hp.2.1)
    (fun hx s hs => quiet 0 hp.1.2 hx (star hp s hs).1.1)

/-! ## Taking a sharper width to the annex

We already have good slices on the front, through all angles,
at the ceiling rate V^4. We would like good slices in the larger
yard at V^2. Here V is depth at node V. Thus:

* Set up the lens at both widths.
* Extend at ceiling, using compact support. Regularity uses
  the open gap; filing uses that the front was already stable
  through these widths.
* Sharpen. We need only identify the quantity **at offset zero**
  with something filed on the K table at the time in question,
  to get the better vertical jets through all angles.
-/

section

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID] [HarmonicTransfer.Return.Baseline] [Annex]

lemma foyer_times : foyer.time ⊆ table.U := Walkway.cover.ge.trans' subset_union_left
lemma annex_times : annex.time ⊆ table.U := Walkway.cover.ge.trans' subset_union_right

lemma show_dates : table.U ⊆ (LaunchDepth.Track.screen t2) nodeV := Walkway.times.le

end

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] in
lemma front_lens : Eyepiece RP.banner front ceiling :=
  Annex.fore.record.lens seam Walkway.seam₁

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] in
lemma rear_width : Width RP.banner workspace tower :=
  Annex.rear.record.ok.width seam Walkway.seam₂

omit [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma ceiling_upper : ceiling ≤ rate 812 := by trop [GridOK.v.lo, GridOK.v.hi]

omit [Depth₁] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.Material.Farm]
  [LaunchLabels.Address] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds] [Walkway] in
lemma tower_le : tower ≤ ceiling := by
  change (R₂ nodeV) ^ 2 ≤ _
  trop [GridOK.v.lo]

wvariable Optics

section

omit [Depth₁] [Depth₂]

lemma second_lens : Eyepiece RP.banner workspace ceiling := by
  have k := rear_width
  have inv := one_div_le_one_div_of_le ((Real.exp_pos _).trans_le k.tall) tower_le
  refine Optics.lens front_lens.ticket ⟨k.tall.trans tower_le, k.sub, k.region, ?_⟩
  exact fun _ hx _ hv => k.move _ hx _ ⟨hv.1, hv.2.trans_le (by simpa using inv)⟩

lemma larger {f : Start}
    (hg : Good RP.banner front ceiling f)
    (hi : ∀ σ, MovingDomain.Inside univ inner (f σ)) :
    Good RP.banner workspace ceiling f := by
  have inset := Annex.fore.inset
  have zero {x} (hx : x ∉ inner) (θ) : seat RP.banner f (x, θ) = 0 :=
    (hi _).eq_zero trivial hx
  obtain ⟨A, ha⟩ := hg.filed
  refine ⟨.of_flick ?_, A, ha.refill front_lens.sheet second_lens.sheet
    (fun _ _ _ => subset_rfl) ?_ (fun _ _ e => zero (fun h => e ⟨inset.sub h, trivial⟩) _)⟩
  · intro x _ θ a hf
    by_cases hx : x ∈ inner
    · exact hg.tag.flick (inset.sub hx) hf
    · exact (zero hx _).trans (zero hx _).symm
  · obtain ⟨V, hv, cover, gap⟩ := inset.gap
    exact niOn_of_pull_cover₂ NearlyInternalOn.id.fst Annex.fore.open_W hv
      (fun _ _ => or_iff_not_imp_left.mpr fun h => cover h)
      (ha.ni.mono fun _ hp => ⟨hp.2, trivial⟩)
      ((NearlyInternalOn.const 0).congr fun _ hp => zero (gap hp.2) _)

lemma sharpen {f : Start} {n : Vec} (ht : t ∈ annex.time)
    (hg : Good RP.banner front ceiling f)
    (hi : ∀ σ, MovingDomain.Inside univ inner (f σ))
    (hn : MovingDomain.HasLineExtensionBound table.L n)
    (he : EqOn (f 0) (MovingDomain.freeze n t) front) :
    Good RP.banner workspace tower f := by
  have c := Walkway.climate
  obtain ⟨A, ha⟩ := hn
  have core (σ) : MovingDomain.Inside workspace inner (f σ) := (hi σ).mono (subset_univ _)

  refine second_lens.sharpen (larger hg hi) Annex.rear.inset core rear_width
    (A := A) (fun x hx s hs => ?_)
  by_cases h : x ∈ inner
  · have ht' := annex_times ht
    have on := Annex.fore.inset.sub h
    have jet := (ha.slice c.ok ht').cjet_slice c.ok ht' (Walkway.on_stage ht' on)
    have jets := jet.congr (he.eventuallyEq_of_mem (Annex.fore.open_W.isOpen.mem_nhds on))
    refine jets.mono_set (singleton_subset_iff.mpr ?_)
    have pos := table.tier.H_pos.trans_le (c.z_lb ht')
    refine (cap_upper table.tier.H_pos (c.z_lb ht') (s • asymptoticUnitVec 2)).trans ?_
    rw [norm_smul, norm_asymptoticUnitVec, mul_one, ← le_inv_mul_iff₀ pos, mul_one, Walkway.rate ht]
    exact hs
  · have e := (core 0).eventually_zero Annex.rear.open_side hx h
    exact ((JetBound.const 0).congr e).mono (by simpa using ha.nonneg)

end

/-! ## Stress, including the sharpened rate -/

wvariable Display Recorder

variable {S : News} {C : ℝ}

abbrev allDay : Emulsion := ⟨front, stage.clock, fun _ => ceiling⟩

omit [Optics] [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] in
lemma record : Recording RP.banner allDay :=
  Recorder.record ⟨front_lens.ticket, Annex.fore.record.ok.yaw, Display.ok.clock,
    fun _ _ => front_lens.width, fun _ _ => rfl, ⟨ceiling, fun _ _ => le_rfl⟩⟩

omit [Optics] [Display] [Recorder] [HarmonicTransfer.FarApart]
  [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline] [Annex] in
lemma stress_core (h : Report S C) (ht : t ∈ table.U) (σ) :
    MovingDomain.Inside univ inner (still S t σ) :=
  fun x _ => h.inside σ t (show_dates ht) x

omit [Optics] [Recorder] [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [Depth₂] in
lemma stress_timely (h : Report S C) (σ) (ht : t ∈ table.U)
    (x) (u) (hu : u ∈ RP.D.width t) :
    Fare (fun s => S σ (t + s * u, x)) C := by
  by_cases hx : x ∈ inner
  · exact timely_of_lineExtensionBound_roll h.price.loan Display.turned σ (t, x)
      ⟨show_dates ht, Annex.fore.inset.sub hx⟩ u hu
  · have k := Display.ok.clock
    refine LineExtensionBound.of_zero h.price.loan.nonneg
      (fun s hs => by_contra fun ne => hx ?_)
    exact h.inside σ _ (k.mem (show_dates ht) (k.same_slit (show_dates ht) hu hs)) x ne

omit [Optics] [Display] [Recorder] [HarmonicTransfer.FarApart]
  [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline] [Annex] in
lemma fore_stress (h : Report S C) : Fresh RP.banner (foyer.book ceiling) S :=
  h.price.fresh.mono (prod_mono (foyer_times.trans show_dates) subset_rfl)
    (fun _ _ => subset_rfl) (fun _ _ => subset_rfl)

omit [Depth₁] [Depth₂] in
lemma stress_good (h : Report S C) (ht : t ∈ annex.time) :
    Good RP.banner workspace tower (still S t) := by
  have stage_mem := annex_times ht
  have good := (record.book.rules h.price.fresh).good t (show_dates stage_mem)
  have row (i) : Good RP.banner workspace tower (fun σ x => still S t σ x i) := by
    refine sharpen ht ?_ ?_ (h.actual.rowApply i).filed (fun _ _ => rfl)
    · spool [good]
    · exact fun σ => (stress_core h stage_mem σ).of_imp fun _ _ h => congrFun h i
  have mat (f : Fin 3 → Start) (h : ∀ i, Good RP.banner workspace tower (f i)) :
      Good RP.banner workspace tower (fun σ x => Matrix.of (fun i j => f i σ x j)) := by
    spool [fun i => h i]
  exact mat _ row

omit [Depth₁] [Depth₂] in
lemma rear_stress (h : Report S C) : Fresh RP.banner (annex.book tower) S := by
  refine Annex.rear.record.book.build ?_
    (fun σ _ hp => stress_timely h σ (annex_times hp.1) _) (fun _ => stress_good h)
  -- Joint regularity, gluing across the gap.
  obtain ⟨V, hv, cover, gap⟩ := Annex.fore.inset.gap
  exact niOn_of_pull_cover₂ NearlyInternalOn.id.snd.snd Annex.fore.open_W hv
    (fun _ _ => or_iff_not_imp_left.mpr fun h => cover h)
    ((record.book.rules h.price.fresh).joint.ni.mono fun _ hp =>
      ⟨trivial, show_dates (annex_times hp.1.2.1), hp.2⟩)
    ((NearlyInternalOn.const 0).congr fun _ hp =>
      (stress_core h (annex_times hp.1.2.1) _).eq_zero trivial (gap hp.2))

/-! ## Force

The physical derivative is priced on the narrower spatial-width
ledger (taken across angles). Thus we can pay even the sharp time
tests with the crude rough rate.
-/

abbrev force (S : News) : Film := fun σ => -MovingDomain.sdivY (airing σ) (S σ)

omit [Optics] [Recorder] [GridOK] [Depth₁] [Depth₂] in
lemma load (h : Report S C) {r : Room} {Z χ v} (k : r.Ready airing χ Z)
    (core : inner ⊆ r.core) (times : r.time ⊆ table.U)
    (fr : Fresh RP.banner (r.book Z) S)
    (rough : ∀ σ, Roughly (r.book Z) (airing σ))
    (hz : rate 485 ≤ Z) (upper : Z ≤ rate 812)
    (floor : ∀ t, (rate 812)⁻¹ ≤ v t) :
    Load r Z v (force S) (price * C) := by
  have hc := h.price.loan.nonneg
  refine ⟨⟨?_, ?_⟩, mul_nonneg (by positivity) hc, fun σ => ?_⟩
  · change Fresh _ _ (fun σ p => -MovingDomain.sdivY _ (S σ) p)
    spool [Fresh.motion_sdiv (fresh_inv k) fr k.record]
  · intro σ
    have inside : MovingDomain.Inside r.S r.K (S σ) := fun _ hp ne =>
      ⟨hp.1, core (stress_core h (times hp.1) σ trivial ne)⟩
    exact (inside.sdivY k.outside).neg

  let L := (r.page Z).lines
  have ok : L.OK := k.record.lines
  have cap_bound (i t) : ‖L.cap t (asymptoticUnitVec i)‖ ≤ rate 812 :=
    (norm_cap_asymptoticUnitVec_le (by positivity) hz i).trans upper

  have stress : MovingDomain.LineExtensionBound L (S σ) C :=
    ((k.record.book.rules fr).filed σ).improve ok hc (fun _ hp =>
      stress_timely h σ (times hp.1) _)
  -- Timely sees only the temporal widths. Eta-expand here so the
  -- kernel need not compare the ledgers (caps would differ).
  have inv := ((k.record.book.rules (fresh_inv k)).filed σ).improve ok
    (Real.exp_pos _).le (fun _ hp => (rough σ).inv _ hp)
  have div : MovingDomain.LineExtensionBound L
    (MovingDomain.sdivY (airing σ) (S σ)) (C * rate 812 * rate 812) :=
    LineExtensionBound.pi (by positivity) fun i =>
      ((frame_lineExtensionBound ok (stress.rowApply i) (by positivity) (fun j s _ => cap_bound j s))
        |>.matMul inv).trace

  intro t ht x hx u hu
  exact (div.neg.timely ok (t, x) ⟨ht, hx⟩ u hu).mono (by trop [hc, floor t])

omit [Optics] [Recorder] [Depth₁] in
lemma fore_load (h : Report S C) :
    Load foyer ceiling w (force S) (price * C) :=
  load h Annex.fore subset_rfl foyer_times (fore_stress h) Annex.rough
    front_lens.width.tall ceiling_upper w_floor

omit [Depth₁] [Depth₂] in
lemma rear_load (h : Report S C) :
    Load annex tower flat (force S) (price * C) :=
  load h Annex.rear subset_rfl annex_times (rear_stress h) Annex.also
    rear_width.tall (tower_le.trans ceiling_upper) (fun _ => by tfast)

variable [EpochAPI]

omit [Optics] [Display] [Recorder] [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline] [Annex] in
lemma ship (h : Report S C) : table.Ship (force S 0) := by
  have c := Walkway.climate
  have stress : table.Ship (S 0) :=
    ⟨h.actual.filed, h.starry, fun _ hp ne =>
      Walkway.on_stage_core (c.time hp) (stress_core h (c.time hp) 0 trivial ne)⟩
  change table.Ship (-MovingDomain.sdivY here (S 0))
  rw [← Walkway.y]
  exact (stress.sdivY c).neg

/-! ## Sharpening at rear entry

Through the entry seam, a foyer arrival (from the Picard solve)
agrees with renewal at offset zero. Hence on that seam, the
renewal filing gives the better width. Use `sharpen` to grant it
through offsets.
-/

abbrev Inbound (S : News) (n : Film) :=
  Arrival foyer airing ceiling first 0 (force S + echo foyer airing omega n) n

variable {n : Film}

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [Optics] [Display] [Recorder] [EpochAPI] in
lemma foyer_start : table.launch ∈ foyer.time :=
  Walkway.launch ▸ Walkway.start

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁]
  [Depth₂] [Optics] [Display] [Recorder] [EpochAPI] in
lemma through_foyer : uIcc table.launch seam ⊆ foyer.time :=
  Annex.fore.ord.uIcc_subset foyer_start Walkway.seam₁

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [Optics] [Display] [Recorder] [EpochAPI] in
lemma on_front {p : StressInverse.ST} (hp : p ∈ table.D) (ht : p.1 ∈ foyer.time) :
    p ∈ foyer.S := ⟨ht, (Walkway.foyer_eq ht).le hp⟩

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁]
  [Depth₂] [Optics] [Display] [Recorder] [EpochAPI] in
lemma light_before {p : StressInverse.ST} (ht : p.1 ∈ foyer.time) (u : Vec) :
    table.light u p = light foyer.S here u p := by
  rw [ProbeBudget.light, light_eq, leray_eq (Annex.fore.move 0)]
  have eq : MovingDomain.fibre table.D p.1 = MovingDomain.fibre foyer.S p.1 :=
    (Walkway.foyer_eq ht).trans (Set.ext fun _ => ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩)
  change NearlyInternal.cLeray (MovingDomain.put (MovingDomain.fibre table.D p.1)
    (MovingDomain.freeze table.Y _) _) _ = _
  rw [eq, Walkway.y]

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Annex] [FinalInsertion.InsertionBounds] [Walkway] [Optics] [Display] [Recorder] [EpochAPI] in
lemma law (ha : Inbound S n) :
    EqOn (MovingDomain.haul here (n 0))
      (force S 0 + MovingDomain.swirlDrive here (light foyer.S here (n 0))) foyer.S :=
  (ha.law 0).law

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁]
  [Depth₂] [Optics] [Display] [Recorder] [EpochAPI] in
lemma drives (ha : Inbound S n) :
    table.Drives (n 0) (force S 0) (table.through seam) := by
  intro p hp
  have ht := through_foyer hp.2.1
  rewrite [light_before ht, ProbeBudget.B, Walkway.y, law ha (on_front hp.1 ht),
    Pi.add_apply, MovingDomain.swirlDrive_eq, Geo.skew, Matrix.sub_mulVec]
  rfl

omit [HarmonicTransfer.FarApart] [GridOK] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [HarmonicTransfer.BufferedCylinder.Signal]
  [HarmonicTransfer.Return.Baseline] [Annex] [Optics] [Display] [Recorder] [EpochAPI] in
lemma loaded (ha : Inbound S n) : table.Loaded (n 0) 0 := by
  intro x hx
  have hz : n 0 (table.launch, x) = 0 := by
    rw [Walkway.launch]
    exact ha.value 0 x ((Walkway.foyer_eq foyer_start).le hx)
  rw [MovingDomain.oneForm, hz, Matrix.mulVec_zero, Pi.zero_apply]

wvariable StressInverse.Driver

omit [GridOK] [Depth₁] [Depth₂] [Optics] [Display] [Recorder] in
lemma renewed (h : Report S C) (ha : Inbound S n) :
    ∃ u : Vec, MovingDomain.HasLineExtensionBound table.L u ∧ EqOn
      (MovingDomain.freeze (n 0) seam) (MovingDomain.freeze u seam) front := by
  have renew := Driver.renewable Walkway.climate Walkway.tier
  have seed : table.Seed 0 := ⟨(LineExtensionBound.zero _).filed, by simp⟩
  obtain ⟨u, hu⟩ := renew.renew seed (ship h)

  have he : EqOn (n 0) u (table.through seam) := by
    have sub : table.over foyer.time ⊆ foyer.S := fun _ hp => on_front hp.1 hp.2.1
    refine (renew.impulse hu (foyer_times Walkway.seam₁) (Walkway.taper Walkway.seam₁)
      Annex.fore.open_time through_foyer ((ha.law 0).reg.mono sub) ?_ (loaded ha) (drives ha)).1
    intro p hp ne
    exact Walkway.on_stage_core (foyer_times hp.2.1) (ha.inside 0 (sub hp) ne).2

  exact ⟨u, hu.ship.filed, fun _ hx =>
    he ⟨(Walkway.foyer_eq Walkway.seam₁).ge hx, right_mem_uIcc, trivial⟩⟩

def entry (n : Film) : Start := fun σ => front.indicator (still n seam σ)

omit [HarmonicTransfer.FarApart] [Encore] [GridOK] [Depth₁] [WindingPlacement.Interlude]
  [Depth₂] [Cleared] [HarmonicTransfer.BufferedCylinder.Signal] [RP.BannerID]
  [HarmonicTransfer.Return.Baseline] [Annex] [FinalInsertion.InsertionBounds]
  [Walkway] [Optics] [Display] [Recorder] [EpochAPI] [Driver] in
lemma entry_eq (σ) (hx : x ∈ front) : entry n σ x = n σ (seam, x) :=
  indicator_of_mem hx (still n seam σ)

omit [Depth₁] [Depth₂] [Display] [Recorder] in
lemma initial (h : Report S C) (ha : Inbound S n) :
    Initial annex tower (entry n) := by
  obtain ⟨u, hu, he⟩ := renewed h ha
  have good := (Annex.fore.record.book.rules ha.fresh).good seam Walkway.seam₁
  have inside (σ) : MovingDomain.Inside univ inner (entry n σ) :=
    Inside.indicator (fun _ hx ne => (ha.inside σ ⟨Walkway.seam₁, hx⟩ ne).2)
  refine ⟨sharpen Walkway.seam₂ (good.congr (fun σ _ => entry_eq σ)) inside hu ?_,
    fun σ => (inside σ).mono (subset_univ _)⟩
  exact fun _ hx => (entry_eq 0 hx).trans (he hx)

/-! ## Construction -/

wvariable Exposures
variable [NearlyInternal.ColKernelTheory]

omit [Depth₁] in
lemma persists (hc : 0 < C) (h : Report S C) :
    ∃ n m l, Remains S C n m l := by
  -- On fore: start at zero; solution n, at price B.
  have pos := mul_pos early.positive hc
  have zero : Initial foyer ceiling 0 := ⟨.const _, fun _ => .zero⟩
  obtain ⟨n, ha, hn, cn⟩ := early.solve zero (fore_load h)
    (fun _ _ _ => (norm_zero (E := AsymptoticVector3)).trans_le
      (mul_nonneg pos.le (weight.nonneg first Walkway.start)))

  let B := price ^ 3 * (price * C)
  -- On rear: also solve by the Picard lemma (though no feedback), with input price B.
  have le : price * C ≤ B := le_mul_of_one_le_left pos.le (one_le_pow₀ early.one)
  have start (σ) : ∀ x ∈ workspace, ‖entry n σ x‖ ≤ B * flat seam := by
    intro x _
    rw [flat, mul_one]
    by_cases hx : x ∈ front
    · rw [entry_eq σ hx]
      exact hn.bound weight Annex.fore σ ⟨Walkway.seam₁, hx⟩
    · rw [entry, indicator_of_notMem hx, norm_zero]
      exact pos.le.trans le
  obtain ⟨m, hb, hm, cm⟩ := late.solve (initial h ha) ((rear_load h).mono unit le)
    start

  have paid := hn.mono weight (P := residueCost * C) (by trop [hc])
  have paid' := hm.mono unit (P := residueCost * C) (by trop [hc])
  have e : echo annex airing 0 m = 0 := by funext σ p; simp [echo]
  rw [e, add_zero] at hb

  exact ⟨n 0, m 0, annex.lamp airing m, {
    ship := ship h
    fore := hn.source Annex.fore 0
    zero := ha.value 0
    law := law ha
    timely := (early.preserves paid 0).timely ceiling weight paid.nonneg
    rear := hm.source Annex.rear 0
    same := fun x hx => (hb.value 0 x hx.1).trans (entry_eq 0 hx)
    stopped := (hb.law 0).law
    light := fun _ _ => rfl
    fresh := Annex.rear.project hm.fresh hm.inside
    cost := fun σ => (late.preserves paid' σ).timely tower unit paid'.nonneg
    cash := ((cn 0).add (cm 0) Annex.fore.dial).mono (by trop [hc])
  }⟩

end Persist

public theorem persistent [EpochAPI] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart GridOK Depth₁ Depth₂
      Exposures StressInverse.Driver Optics Recorder Display Annex Walkway)
      (: Persistent) := by
  filter_upwards
  intros
  exact ⟨Persist.persists, Persist.quits⟩

end PressureFeedback.VorticityClearance.Spill

end

end OAI.MathematicalPhysics.NavierStokes
