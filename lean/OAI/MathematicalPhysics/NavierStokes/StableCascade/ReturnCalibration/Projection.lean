module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lights
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColInterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set
open scoped FastCol

section

/-!
## Inspection lemmas

Reading Fax is linear, almost internal, and inexpensive. We also
prove an internality lemma for inspection with a varying Fax
payload and a varying sharp time, including both endpoints. It
requires the chosen observation to descend through the
representatives **only at the points in question**.

For descent to sharp time we use a fixed selection of representative.
That selection needs no internality.
-/

variable [Scale] [p : Params]

open StableCascade.CapsuleExposure (Fax)

section
omit [Params]

/-- Push the right endpoint inwards by a rapid error. -/
private lemma lifts :
    ∃ τ : ℕ → ℝ → ℝ, ∀ (r : RepresentativeSequence ℝ) t, Represents r t → t ∈ spent →
      let z := Hyper.mk (fun i => τ i (r i))
      z ∈ Age.life ∧ z.col = t := by
  obtain ⟨d, hd, hᵣ⟩ := exists_pos_rapid
  refine ⟨fun i x => max 0 (min x (Age.R.last i - d i)), ?_⟩
  intro r t hr ht
  refine ⟨(Age.mem_life _).mpr ?_, ?_⟩
  · exact holds_of_all fun i => ⟨le_max_left .., max_lt (Age.R.good i).last_pos
      ((min_le_right ..).trans_lt (sub_lt_self _ (hd i)))⟩
  · apply Hyper.ProjectsTo.col
    apply Hyper.projectsTo_mk.mpr
    have h₀ : Represents d (0 : 𝓡) := Represents.zero.congr_rapid (hᵣ.sub Rapid.zero)
    have h₁ := Age.projectsTo_last
    rw [life_last, Age.last_eq, Hyper.projectsTo_mk] at h₁
    have h := Represents.zero.max (hr.min (h₁.sub h₀))
    rw [sub_zero, min_eq_left ht.2, max_eq_right ht.1] at h
    exact h

end

lemma pick {t} (ht : t ∈ spent) (f : CapsuleExposure.Fax.X) :
    ∃ s ∈ Age.life, s.col = t ∧ land f t = screen f s := by
  obtain ⟨τ, h⟩ := lifts
  obtain ⟨r, hr⟩ := exists_represents t
  have g := Classical.epsilon_spec (p := fun s => s ∈ Age.life ∧ s.col = t) ⟨_, h r t hr ht⟩
  exact ⟨shown t, g.1, g.2, by rw [land, max_eq_right ht.1]⟩

lemma land_max (f : CapsuleExposure.Fax.X) (t : 𝓡) : land f (max 0 t) = land f t := by
  rw [land, land, max_eq_right (le_max_left _ _)]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
  {f : X → CapsuleExposure.Fax.X} {y : X → AsymptoticVector3}

lemma on_screen (hf : NearlyInternalOn f S) {s : X → Tick}
    (hs : NearlyInternalOn s S) (hy : NearlyInternalOn y S) :
    NearlyInternalOn (fun x => screen (f x) (s x) (y x)) S :=
  (SolX.evalLift_ni
    (by decide)).after ((NearlyInternalOn.atCad (SmTime.trace_ni.after hf) hs).prod hy)

/-- Descent criterion for almost internal observations. -/
lemma on_show (hf : NearlyInternalOn f S) {t : X → 𝓡}
    (ht : NearlyInternalOn t S) (hy : NearlyInternalOn y S)
    (hd : MapsTo t S spent) {g : X → AsymptoticVector3}
    (h : ∀ x ∈ S, ∀ s ∈ Age.life, s.col = t x → screen (f x) s (y x) = g x) :
    NearlyInternalOn g S := by
  have h' : NearlyInternalOn (fun z : X × Tick => screen (f z.1) z.2 (y z.1)) (Prod.fst ⁻¹' S) :=
    on_screen (hf.comp NearlyInternalOn.id.fst (fun _ h => h)) NearlyInternalOn.id.snd
      (hy.comp NearlyInternalOn.id.fst (fun _ h => h))
  obtain ⟨F, hF⟩ := h'
  obtain ⟨τ, hτ⟩ := lifts
  obtain ⟨T, hT⟩ := ht
  refine ⟨fun i x => F i (x, τ i (T i x)), ?_⟩
  intro w x hx hw
  obtain ⟨hl, he⟩ := hτ _ _ (hT hx hw) (hd hx)
  rw [← h x hx _ hl he]
  have hrep : Represents (fun i => τ i (T i (w i))) (Hyper.mk _) := rfl
  exact hF (z := (x, _)) hx (hw.prod hrep)

end

lemma dark {f : CapsuleExposure.Fax.X} {t} (h : SmTime.trace f t = 0) :
    screen f t = 0 := by
  ext x : 1
  apply norm_le_zero_iff.mp
  refine (SolX.evalLift_bound (by decide) _ _).trans ?_
  rw [h, norm_zero]

lemma screen_add (f g : CapsuleExposure.Fax.X) : screen (f + g) = screen f + screen g := by
  ext t x : 2
  simp only [screen, map_add, MCad.add_apply]
  exact SolX.evalLift_add (by decide) _ _ x

lemma screen_smul (c : 𝓡) (f : CapsuleExposure.Fax.X) : screen (c • f) = c • screen f := by
  ext t x : 2
  simp only [screen, map_smul, MCad.smul_apply]
  exact SolX.evalLift_smul (by decide) _ _ x

lemma land_add (f g : CapsuleExposure.Fax.X) : land (f + g) = land f + land g := by
  unfold land
  rw [screen_add]
  rfl

lemma land_smul (c : 𝓡) (f : CapsuleExposure.Fax.X) : land (c • f) = c • land f := by
  unfold land
  rw [screen_smul]
  rfl

lemma land_sub (f g : CapsuleExposure.Fax.X) : land (f - g) = land f - land g :=
  eq_sub_of_add_eq (by rw [← land_add, sub_add_cancel])

lemma norm_screen (f : CapsuleExposure.Fax.X) (t x) : ‖screen f t x‖ ≤ ‖f‖ :=
  (SolX.evalLift_bound (by decide) _ x).trans
    ((MCad.norm_apply_le (SmTime.trace f) t).trans_eq (SmTime.norm_trace _))

lemma norm_land (f : CapsuleExposure.Fax.X) (t x) : ‖land f t x‖ ≤ ‖f‖ :=
  norm_screen ..

def stampEval (t : 𝓡) (x : AsymptoticVector3) : CapsuleExposure.Fax.X →L[𝓡] AsymptoticVector3 :=
  let e : CapsuleExposure.Fax.X →ₗ[𝓡] AsymptoticVector3 :=
    { toFun := fun f => land f t x
      map_add' := fun _ _ => by rw [land_add]; rfl
      map_smul' := fun _ _ => by rw [land_smul]; rfl }
  e.mkContinuous 1 (fun _ => by rw [one_mul]; exact norm_land ..)

lemma ni_land (t : 𝓡) :
    NearlyInternal (fun p : CapsuleExposure.Fax.X × AsymptoticVector3 => land p.1 t p.2) := by
  exact on_screen NearlyInternalOn.id.fst (NearlyInternalOn.const _) NearlyInternalOn.id.snd

lemma ni_stampEval (t : 𝓡) (x : AsymptoticVector3) : NearlyInternal ⇑(stampEval t x) := by
  have h : NearlyInternal (fun f : CapsuleExposure.Fax.X => (f, x)) :=
    NearlyInternalOn.id.prod (NearlyInternalOn.const x)
  have hh := (ni_land t).after h
  exact hh

lemma visible_land (f : CapsuleExposure.Fax.X) : Visible (land f) where
  send t _ :=
    have h : NearlyInternal sendAt := by unfold sendAt; fun_prop
    ((ni_land t).after ((NearlyInternalOn.const f).prod h)).mono (subset_univ _)
  receive t _ :=
    have h : NearlyInternal (receiveAt t) := by unfold receiveAt; fun_prop
    ((ni_land t).after ((NearlyInternalOn.const f).prod h)).mono (subset_univ _)

end

/-!
## Slot descent across the seam

We transition between the early reading and late reading on
overlapping windows. The late descent receipts work all the way
to the endpoint, unlike the assay for differentiated error.
-/

section

variable [Scale] [p : Params]

open Slot

lemma side_spent : swTime ⊆ spent :=
  Icc_subset_Icc (by norm_num [tTurn]) (watch.back_one.le.trans Slot.one_lt_last.le)

lemma parent_spent : Return.parentTimes ⊆ spent :=
  Icc_subset_Icc ((show 0 ≤ tTurn by norm_num [tTurn]).trans turn_lt_back.le)
    Slot.one_lt_last.le

lemma calm_last {t} (ht : t ∈ calm) : t ≤ Slot.last :=
  (calm_before ht).le.trans
    (((Slot.phi_mono.iterate _) Slot.one_lt_last.le).trans_eq (Slot.phi_iter_last _))

lemma calm_spent {t} (ht : t ∈ calm) (hp : 0 ≤ t) : t ∈ spent :=
  ⟨hp, calm_last ht⟩

lemma calm_checked : check ⊆ calm := by
  intro t ht
  have h : t ∈ hours := Icc_subset_hours ⟨ht.1,
    ht.2.trans (((Slot.phi_mono.iterate _) Slot.last_pos.le).trans_eq (Slot.phi_iter_last _))⟩
  exact ⟨h, .le ((Slot.psi_iter_le.mpr ht.2).trans (by norm_num))⟩

lemma first_checked : Icc 0 1 ⊆ check :=
  Icc_subset_Icc_right Slot.one_le_depth_zero

lemma first_calm : Icc 0 1 ⊆ calm :=
  first_checked.trans calm_checked

variable [Marker] [Verge]

open Marker

lemma dawn_lt {t} (ht : Fringe edge level t) :
    0.18 < t := by
  refine (ht.of_le Verge.range.1).lower (by norm_num) ?_
  have h : ‖(0.181 : 𝓡) - 0.18‖ = 1 := by norm_num
  rw [h]
  exact edge_le

lemma post_lit {s} (hs : s ∈ Age.life) (h : Fringe edge level s.col) :
    s ∈ Ico 0.18 Age.last :=
  ⟨((Hyper.projectsTo_ofScientific ..).lt (during hs) (dawn_lt h)).le, hs.2⟩

lemma cover {t : 𝓡} (h : 0 ≤ t) :
    t ∈ early level ∨ Fringe edge level t := by
  rcases le_total t level with a | a
  · have e : t ≤ 1 := le_trans (a.trans Verge.range.2) (by norm_num)
    exact .inl ⟨first_calm ⟨h, e⟩, .le a⟩
  exact .inr (.le a)

open StableCascade.CapsuleExposure (Fax)

variable [Return.Baseline] {f : CapsuleExposure.Fax.X} {b : TwoRegionControl.Wind}

lemma ComesDown.land_eq (h : ComesDown level f b) {t}
    (ht : t ∈ spent) (hl : Fringe edge level t) :
    EqOn (land f t) (b t) (watch t) := by
  obtain ⟨s, hs, rfl, eq⟩ := pick ht f
  rw [eq]
  exact h s (post_lit hs hl) hl

lemma ComesDown.descends (hl : ComesDown level f b) {t} (ht : t ∈ Age.life)
    (l : Fringe edge level t.col) :
    EqOn (screen f t) (land f t.col) (watch t.col) :=
  (hl _ (post_lit ht l) l).trans (hl.land_eq (during_slot ht) l).symm

lemma descends (hd : Dawn level f) (hl : ComesDown level f b) {t} (ht : t ∈ Age.life) :
    EqOn (screen f t) (land f t.col) (watch t.col) := by
  have live := during_slot ht
  rcases cover live.1 with e | l
  · obtain ⟨a, -, -, d⟩ := hd
    obtain ⟨s, u, h, eq⟩ := pick live f
    rw [eq]
    have g := d _ u (h.symm ▸ e)
    rw [h] at g
    exact (d _ ht e).trans g.symm
  · exact hl.descends ht l

omit [Verge] in
lemma off_down (h : EqOn (screen f) 0 (Ici 0.055)) : ComesDown level f 0 := by
  intro t ht _
  rw [h (show 0.055 ≤ t from le_trans (by norm_num) ht.1)]
  exact fun _ _ => rfl

omit [Marker] [Verge] [Return.Baseline] in
lemma off_land (h : EqOn (screen f) 0 (Ici 0.055))
    {t} (ht : t ∈ spent) (hl : 0.055 < t) : land f t = 0 := by
  obtain ⟨s, hs, rfl, eq⟩ := pick ht f
  exact eq.trans (h ((Hyper.projectsTo_ofScientific ..).lt (during hs) hl).le)

end

theorem highNoon : WStep (Verge Sunlight) (MainWind : MainProjection) := by
  filter_upwards
  intros
  let : MainWind := ⟨fun x => land (Sun.program x)⟩
  refine ⟨inferInstance, ⟨fun _ => rfl, ?_⟩⟩
  intro x hx t ht
  have h := Sunlight.play hx
  obtain ⟨_, g, _⟩ := h.endures
  exact descends h.dawn g ht

theorem twi : WStep (Verge Moonlight) (MinusWind : MinusProjection) := by
  filter_upwards
  intros
  let : MinusWind := ⟨fun x => land (Moon.program x)⟩
  refine ⟨inferInstance, ⟨fun _ => rfl, ?_⟩⟩
  intro x hx t ht
  exact descends (Moonlight.dawn hx) (off_down (Moonlight.off hx)) ht

/-!
## Sunprints

On both the parent pad and the side lens the Main diagnostic
is from vacuum velocities. Earn spatial stampability there (plus
joint NI from slot descent). It doesn't cost more than the report
budget, but the exact price here isn't important.
-/

section

variable [Scale] [p : Params]

/-- Interior Main light: Biot–Savart witnesses. -/
class Radiance [Width] [Coupon] [Coins] [Sun] [Guard.Rooms] : Prop where
  glows {x} : Ready x → CavityDisplay.Glows (Sun.program x)

open CavityDisplay Metric

variable [Guard.Rooms] [NearlyInternal.ColKernelTheory]

attribute [local irreducible] NearlyInternal.cBs

/-- Vacuum away from the source gives the whole spatial jet window. -/
private lemma swath {t f w} (h : SourceAt t f w) {A r : ℝ} {D : Set AsymptoticVector3}
    (hr : 0 < r) (bound : ∀ x, ‖f x‖ ≤ A)
    (clear : ∀ x ∈ D, ∀ y ∈ ball x r, ‖y‖ ≤ e 219 ∧ w y = 0) :
    Repinning.Window f D r A := by
  have b : BoundedSupport w :=
    ⟨_, fun _ hx => by_contra fun hn => hx.not_ge (h.small hn)⟩
  have v x hx : EqOn f (NearlyInternal.cBs w) (ball x r) :=
    fun y hy => h.view (clear x hx y hy).1
  have reg := NearlyInternal.cBs_op.reg h.reg b
  have div x (hx : x ∈ D) : ∀ y ∈ ball x r, cdiv univ f y = 0 := by
    intro y hy
    rw [cdiv_congr ((v x hx).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)),
      NearlyInternal.cdiv_cBs h.reg b]
    rfl
  constructor
  · exact (reg.mono (subset_univ _)).congr (fun x hx => v x hx (mem_ball_self hr))
  · exact fun x hx => div x hx x (mem_ball_self hr)
  · intro x hx
    refine NearlyInternal.cjet_vacuum hr ((reg.mono (subset_univ _)).congr (v x hx)) (div x hx)
      ?_ (fun y _ => bound y)
    intro y hy
    rw [ccurl_congr ((v x hx).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)),
      NearlyInternal.ccurl_cBs h.reg b,
      NearlyInternal.cLeray_of_cdiv_zero h.reg b h.sol]
    exact (clear x hx y hy).2

variable [FarApart] {t : 𝓡} {f : AsymptoticVector3 → AsymptoticVector3} {A : ℝ}

private lemma side_window (ht : t ∈ swTime) (h : Sourced t f) (bound : ∀ x, ‖f x‖ ≤ A) :
    Repinning.Window f (ofSide '' swBall) ‖rSide‖ A := by
  obtain ⟨w, hw⟩ := h
  refine swath hw (zero_lt_one.trans Assembly.norm_rSide) bound ?_
  rintro _ ⟨x, hx, rfl⟩ y hy
  have hx' := Assembly.norm_of_disk (mem_ball_zero_iff.mp hx)
  have d : ‖y‖ = ‖rSide‖ := by
    rw [← hx']
    apply norm_eq_of_near
    rwa [← dist_eq_norm, hx']
  refine ⟨by rw [d]; trop, ?_⟩

  by_contra hn
  have : Real.exp (Ex.Rc / 2) < ‖y‖ := by rw [d]; trop
  exact this.not_ge (hw.early hn ht.2)

variable [Return.Baseline] [Airspace.Lane]

private lemma parent_window (ht : t ∈ Return.parentTimes) (h : Sourced t f)
    (bound : ∀ x, ‖f x‖ ≤ A) :
    Repinning.Window f (parentPad t) pad A := by
  obtain ⟨w, hw⟩ := h
  have m : t ∈ Guard.dSpan :=
    ⟨le_trans (by norm_num [Guard.dStart, tReset]) (watch.reset_back.le.trans ht.1),
      (parent_spent ht).2⟩
  refine swath hw pad_pos bound ?_
  rintro x ⟨z, hz, hx⟩ y hy
  have mem : y ∈ parentPad t :=
    ⟨z, hz, (IsUltrametricDist.dist_triangle_max y x _).trans
      (max_le (mem_ball.mp hy).le hx)⟩
  have c := (Airspace.Lane.watch (.inr (.inr (.inr ⟨ht, mem⟩)))).center
  refine ⟨c.1.le.trans (by trop), ?_⟩
  by_contra hn
  have hd := hw.sealed hn
  rw [c.2 m] at hd
  norm_num at hd

end

section

wvariable MainProjection

variable {x : Address}

open Sun

private lemma visible (hx : Ready x) :
    NearlyInternalOn (Function.uncurry (land (program x))) {p | p.1 ∈ spent ∧ p.2 ∈ watch p.1} := by
  refine on_show (.const (program x)) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
    (fun _ h => h.1) ?_
  intro p hp s hs eq
  have h := MainProjection.light hx s hs
  rw [eq, MainProjection.source] at h
  exact h hp.2

wvariable Radiance FarApart Airspace.Lane

private theorem sunprints_proof [NearlyInternal.ColKernelTheory] : Sunprints := by
  constructor
  intro x hx
  have emits {t} (ht : t ∈ spent) : CavityDisplay.Sourced t (land (program x) t) := by
    obtain ⟨s, _, rfl, e⟩ := pick ht (program x)
    rw [e]
    exact Radiance.glows hx s
  exact ⟨_, small_emit (visible hx) (norm_nonneg (program x)) side_spent parent_spent
    (fun _ ht => side_window ht (emits (side_spent ht)) (norm_land _ _))
    (fun _ ht => parent_window ht (emits (parent_spent ht)) (norm_land _ _))⟩

end

theorem sunprints [NearlyInternal.ColKernelTheory] :
    WStep (MainProjection Radiance FarApart Airspace.Lane) (: Sunprints) := by
  filter_upwards
  intros
  exact sunprints_proof

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
