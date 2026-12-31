module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.HistoryPrice
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Wind tests on landing

Bridging the raw `Dawn`/`Late` certificates to actual measurement
curves. We only have the late descent (`ComesDown`) for a chamber
dot; we also have the early descent for primal chambers. Along the
late observation curves we can therefore also use joint NI with
a chord of dot emissions.

* `photometer`: assay of the main wind on start and chord; the
  descent caveat above is important here.
* `radiometer`: assay of the minus wind; dark late, early bills only.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Repinning Set MovingDomain
open scoped FastCol

open StableCascade.CapsuleExposure (Fax)

open Coupon Marker

/-! ## Tests on landing -/

section
variable [Scale] [p : Params]

section
variable [Marker] [Verge]

open Slot

private lemma late_spent {t} (ht : t ∈ late level) : t ∈ spent :=
  calm_spent ht.1 ((show (0 : 𝓡) ≤ 0.18 by norm_num).trans (dawn_lt ht.2).le)

variable [FarApart]

private lemma seen {t} (ht : t ∈ calm) :
    Slot.phi t ∈ spent ∧ Fringe edge level (Slot.phi t) := by
  have hp := half_lt_phi ht.1
  have hl := calm_last ht
  exact ⟨⟨le_trans (by norm_num) hp.le, (Slot.phi_mono hl).trans_eq Slot.phi_last⟩,
    .le (Verge.range.2.trans hp.le)⟩

variable [Return.Baseline]

variable {f : CapsuleExposure.Fax.X} {b : Wind}

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {F : X → CapsuleExposure.Fax.X} {t : X → 𝓡} {x : X → AsymptoticVector3}

omit [FarApart] in
lemma out_late_ni (hn : NearlyInternalOn F S) (hd : ∀ i ∈ S, ∃ b, ComesDown level (F i) b)
    (ht : NearlyInternalOn t S) (hx : NearlyInternalOn x S)
    (mt : MapsTo t S (late level)) (mx : MapsTo x S VJet.cshell) :
    NearlyInternalOn (fun i => out (land (F i)) (t i) (x i)) S := by
  refine on_show hn ht (y := Repinning.sendAt ∘ x) ?_ (fun _ hi => late_spent (mt hi)) ?_
  · exact NearlyInternalOn.smul (.const Repinning.radius) hx
  intro i hi s hs he
  obtain ⟨_, hb⟩ := hd i hi
  rw [← he]
  exact hb.descends hs (he.symm ▸ (mt hi).2) (.inl ⟨_, mx hi, rfl⟩)

lemma inn_late_ni (hn : NearlyInternalOn F S) (hd : ∀ i ∈ S, ∃ b, ComesDown level (F i) b)
    (ht : NearlyInternalOn t S) (hx : NearlyInternalOn x S)
    (mt : MapsTo t S calm) (mx : MapsTo x S VJet.cball) :
    NearlyInternalOn (fun i => inn (land (F i)) (t i) (x i)) S := by
  have hp : NearlyInternalOn (fun i => Slot.phi (t i)) S := Slot.regular_phi.ni.after ht
  refine on_show hn hp (y := fun i => Repinning.receiveAt (Slot.phi (t i)) (x i)) ?_
    (fun _ hi => (seen (mt hi)).1) ?_
  · unfold Repinning.receiveAt Slot.center
    fun_prop
  intro i hi s hs he
  obtain ⟨_, hb⟩ := hd i hi
  have h := hb.descends hs (he.symm ▸ (seen (mt hi)).2)
  rw [he] at h
  exact h (.inr (.inl ⟨mem_image_of_mem Slot.phi (mt hi).1, _, mx hi, rfl⟩))

end

lemma clear_on_landing (hd : Dawn level f) (hl : ComesDown level f b)
    (hr : ∃ A, Repinning.Small (Repinning.emit (land f)).2.2 A) : Clear level (land f) := by
  have d {t} := descends hd hl (t := t)
  obtain ⟨w, hw, hm, hc⟩ := hd
  have l : startup ≤ level := le_trans (by norm_num [startup]) Verge.range.1
  have he (t) (ht : t ∈ early level) : EqOn (out (land f) t) (out w t) VJet.cshell := by
    intro x hx
    have e (u) (hu : u ∈ early level) (hp : 0 ≤ u) :
        out (land f) u x = out w u x := by
      obtain ⟨s, hs, rfl, eq⟩ := pick (calm_spent hu.1 hp) f
      rw [out, eq]
      exact hc s hs hu (.inl ⟨x, hx, rfl⟩)
    rcases le_total 0 t with hp | hp
    · exact e t ht hp
    have z : 0 ∈ early level :=
      ⟨first_calm ⟨le_rfl, zero_le_one⟩, .le (startup_pos.le.trans l)⟩
    rw [hm t ht (hp.trans startup_pos.le) hx, out, ← land_max, max_eq_left hp]
    exact (e _ z le_rfl).trans (hm _ z startup_pos.le hx)
  have mute {t} (ht : t ∈ calm) (hs : t ≤ startup) :
      EqOn (out (land f) t) 0 VJet.cshell := by
    have e : t ∈ early level := ⟨ht, .le (hs.trans l)⟩
    exact (he t e).trans (hm t e hs)
  refine ⟨visible_land f, hr, ?_, ?_, mute, ?_⟩
  · refine on_show (.const f) ((NearlyInternalOn.const 0).max NearlyInternalOn.id.fst)
      (NearlyInternalOn.smul (.const Repinning.radius) NearlyInternalOn.id.snd) ?_ ?_
    · exact fun _ h => ⟨le_max_left .., max_le Slot.last_pos.le (calm_last h.1)⟩
    · intro z hz s hs heq
      refine (d hs (.inl ⟨_, hz.2, rfl⟩)).trans ?_
      rw [heq, land_max]
      rfl
  · exact inn_late_ni (.const f) (fun _ _ => ⟨_, hl⟩) NearlyInternalOn.id.fst NearlyInternalOn.id.snd
      (fun _ h => h.1) (fun _ h => h.2)
  · intro x hx
    obtain ⟨r, _, j⟩ := hw x hx
    exact ⟨r.congr (fun _ ht => he _ ht hx), _, fun t ht => (j t ht).congr
      (Filter.eventually_of_mem ((early_rep level).isOpen.mem_nhds ht)
        (fun _ hv => he _ hv hx))⟩

lemma late_landing {d : Dial} (hd : d.OK) {A} (hl : Late d level f b A) :
    Sharp d level (land f - b) A := by
  obtain ⟨w, down, h⟩ := hl
  constructor
  · intro t ht x hx
    refine Focus.congr (late_ok hd _) ht (h.outside t ht x hx) ?_
    intro u hu
    exact congrArg (· - b u _) (down.land_eq (late_spent hu) hu.2 (.inl ⟨x, hx, rfl⟩))
  · intro t ht x hx
    refine Focus.congr hd.calm_clock ht (h.inside t ht x hx) ?_
    intro u hu
    exact congrArg (· - b (Slot.phi u) _) (down.land_eq (seen hu).1 (seen hu).2
      (.inr (.inl ⟨mem_image_of_mem Slot.phi hu.1, x, hx, rfl⟩)))

omit [Marker] [Verge] [FarApart] in
lemma through_landing {A} (h : Soft f A) (hp : Post f b A) (hq : Quiet b A) :
    Through (land f - b) A := by
  intro t ht x hx
  obtain ⟨s, hs, rfl, e⟩ := pick ht f
  rw [Pi.sub_apply, e, Pi.sub_apply]
  rcases lt_or_ge s 0.18 with hl | hl
  · have he : s.col ≤ 0.18 := (during hs).le (Hyper.projectsTo_ofScientific ..) hl.le
    have hc := first_calm ⟨ht.1, he.trans (by norm_num)⟩
    rw [sub_eq_add_neg]
    have hv := h _ ⟨hs.1, hl⟩ x hx
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hv
      ((norm_neg _).trans_le (hq _ hc he x hx)))
  · exact hp _ ⟨hl, hs.2⟩ x hx

end

section
variable [Return.Baseline] [HarmFrame] {m : 𝓡} {a b : Wind}

lemma Clear.sub (ha : Clear m a) (hb : Clear m b) : Clear m (a - b) where
  visible := ha.visible.sub hb.visible
  recorded := by
    obtain ⟨_, ca⟩ := ha.recorded
    obtain ⟨_, cb⟩ := hb.recorded
    rw [Repinning.emit_sub ha.visible hb.visible]
    exact ⟨_, ca.sub cb⟩
  niOut := ha.niOut.sub hb.niOut
  niInn := ha.niInn.sub hb.niInn
  mute ht hs x hx := by
    change out a _ x - out b _ x = 0
    rw [ha.mute ht hs hx, hb.mute ht hs hx, sub_self]
  wide x hx := by
    obtain ⟨ra, _, ja⟩ := ha.wide x hx
    obtain ⟨rb, _, jb⟩ := hb.wide x hx
    exact ⟨ra.sub rb, _, fun t ht => (ja t ht).sub (jb t ht)⟩

lemma Clear.smul (ha : Clear m a) (z : 𝓡) : Clear m (z • a) where
  visible := ha.visible.smul z
  recorded := by
    obtain ⟨_, ca⟩ := ha.recorded
    rw [Repinning.emit_smul ha.visible]
    exact ⟨_, ca.smul z⟩
  niOut := .smul (.const _) ha.niOut
  niInn := .smul (.const _) ha.niInn
  mute ht hs x hx := by
    change z • out a _ x = 0
    rw [ha.mute ht hs hx, Pi.zero_apply, smul_zero]
  wide x hx := by
    obtain ⟨ra, _, ja⟩ := ha.wide x hx
    exact ⟨.smul (.const _) ra, _, fun t ht => .smul (.const _) (ja t ht)⟩

end

/-! ## Chord assay

Only two pieces require integration of dot prices here:
throughput and sharp late assays. In particular we do NOT
ask for the dot clip price or early arc assay of chord tangents.
-/

private lemma integrated {f : 𝓡 → CapsuleExposure.Fax.X} {a : Wind} {s : 𝓡}
    (hn : NearlyInternalOn f (Icc 0 1)) :
    land (s • intervalIntegral 0 1 f) - s • a = fun t x =>
      s • intervalIntegral 0 1 (fun z => (land (f z) - a) t x) := by
  funext t x
  rw [← uIcc_of_le zero_le_one] at hn
  have hi : NearlyInternalOn (fun z => land (f z) t x) (uIcc 0 1) :=
    (ni_stampEval t x).after hn
  have hm : intervalIntegral 0 1 (fun z => land (f z) t x) = land (intervalIntegral 0 1 f) t x :=
    intervalIntegral_map hn (ni_stampEval t x)
  rw [land_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, intervalIntegral_sub hi (.const (a t x)), hm,
    intervalIntegral_const, sub_zero, one_smul, smul_sub]

variable [Return.Baseline] [FarApart] [Marker] [Verge] [Coupon]

private lemma chord_lens {f : 𝓡 → CapsuleExposure.Fax.X} {a : Wind} {s : 𝓡} {A : ℝ}
    (hd : dial.OK) (ha : 0 ≤ A) (ca : Clear level a) (qa : Quiet a A)
    (hn : NearlyInternalOn f (Icc 0 1))
    (hf : ∀ z ∈ Icc 0 1, ClearDay dial level (f z) a A)
    (hc : Clear level (land (s • intervalIntegral 0 1 f) - s • a)) :
    Lens level (land (s • intervalIntegral 0 1 f) - s • a) (‖s‖ * A) := by
  refine ⟨mul_nonneg (norm_nonneg _) ha, hc, ?_, ?_⟩
  · intro t ht x hx
    rw [integrated hn, norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [← uIcc_of_le zero_le_one] at hn hf
    have hi : NearlyInternalOn (fun z => (land (f z) - a) t x) (uIcc 0 1) :=
      ((ni_stampEval t x).after hn).sub (NearlyInternalOn.const (a t x))
    simpa only [sub_zero, norm_one, one_mul] using norm_intervalIntegral_le hi
      (fun z hz => through_landing (hf z hz).soft (hf z hz).post qa t ht x hx)
  have drop (z) (hz : z ∈ Icc 0 1) : ∃ b, ComesDown level (f z) b := by
    obtain ⟨_, h, -⟩ := (hf z hz).late
    exact ⟨_, h⟩
  have sh := fun z hz => late_landing hd (hf z hz).late
  rw [integrated hn]
  constructor
  · intro t ht x hx
    refine focus_intervalIntegral (late_ok hd _) ha ?_
      (fun z hz u hu => (sh z hz).outside u hu x hx) s ht
    exact (out_late_ni (hn.comp NearlyInternalOn.id.snd fun _ h => h.2) (fun _ h => drop _ h.2)
      NearlyInternalOn.id.fst (.const x) (fun _ h => h.1) (fun _ _ => hx)).sub
      (ca.niOut.comp (NearlyInternalOn.id.fst.prod (.const x)) (fun _ h => ⟨h.1.1, hx⟩))
  · intro t ht x hx
    refine focus_intervalIntegral hd.calm_clock ha ?_
      (fun z hz u hu => (sh z hz).inside u hu x hx) s ht
    exact (inn_late_ni (hn.comp NearlyInternalOn.id.snd fun _ h => h.2) (fun _ h => drop _ h.2)
      NearlyInternalOn.id.fst (.const x) (fun _ h => h.1) (fun _ _ => hx)).sub
      (ca.niInn.comp (NearlyInternalOn.id.fst.prod (.const x)) (fun _ h => ⟨h.1, hx⟩))

end

/-! ## Main wind price -/

theorem photometer [HarmFrame] [HarmColShift] :
    WStep (FarApart Pillar SmallCoins Verge Sunlight MainProjection Sunprints Horizon)
      (: Control) := by
  filter_upwards
  intros
  have hd := Pillar.dial_ok
  have ready (x) (hx : Ready x) : Clear level (land (Sun.program x)) := by
    obtain ⟨hdawn, _, hdrop, -⟩ := Sunlight.play hx
    exact clear_on_landing hdawn hdrop (Sunprints.recorded hx)
  constructor
  · rw [MainProjection.source]
    have p := ready _ Ready.start
    have c := Sunlight.compare
    rw [← Repinning.emit_sub p.visible Horizon.state.visible]
    exact Lens.loss Verge.range.1 hd
      ⟨by trop, p.sub Horizon.state, through_landing c.soft c.post Horizon.soft,
        late_landing hd c.late⟩ (by trop)
  · intro x s c hx hs
    have p := ready x hx
    have q := ready _ (hx.extend c hs)
    have r := Horizon.column c
    have trail := Sunlight.unfolds c hx hs
    rw [movement, MainProjection.source,
      MainProjection.source, ← Repinning.emit_sub q.visible p.visible,
      ← Repinning.emit_smul r.visible, ← Repinning.emit_sub
        (q.visible.sub p.visible) (r.visible.smul _),
      ← land_sub, trail.integrates]
    refine Lens.loss Verge.range.1 hd
      (chord_lens hd (by trop) r (Horizon.dot c) trail.ni ?_ ?_) (by trop)
    · exact fun _ hz => Sunlight.dot c (hx.along c hs hz)
    · rw [← trail.integrates, land_sub]
      exact (q.sub p).sub (r.smul s)

/-! ## Moon: early and extinct -/

section
variable [Scale] [p : Params] [Return.Baseline] {f : CapsuleExposure.Fax.X}

private lemma blank (hoff : EqOn (screen f) 0 (Ici 0.055)) :
    (Repinning.emit (land f)).2.2 = 0 := by
  have h (t) (ht : t ∈ spent) (hl : tTurn ≤ t) : land f t = 0 :=
    off_land hoff ht (lt_of_lt_of_le (by norm_num [tTurn]) hl)
  rw [Repinning.emit_clip, ← Clip.trim_zero]
  refine Prod.ext (Repinning.trimWind_congr ?_) (Prod.ext (Repinning.trimWind_congr ?_) rfl)
  · intro t ht x _
    dsimp only
    rw [Repinning.side, h t (side_spent ht) ht.1, Pi.zero_apply, smul_zero]
    rfl
  · intro t ht x _
    dsimp only
    rw [h t (parent_spent ht) (turn_lt_back.le.trans ht.1)]
    rfl

variable [FarApart] [Marker] [Verge] [Coupon]

private lemma dim (hd : dial.OK) (hc : Clear level (land f))
    (hoff : EqOn (screen f) 0 (Ici 0.055)) {A} (h : ‖f‖ ≤ A) :
    Lens level (land f) A := by
  have ha := (norm_nonneg _).trans h
  refine ⟨ha, hc, fun _ _ _ _ => (norm_land ..).trans h, ?_⟩
  rw [← sub_zero (land f)]
  refine late_landing hd ⟨0, off_down hoff, ?_⟩
  rw [sub_zero]
  exact ⟨fun _ ht _ _ => of_history (late_ok hd _) ((PathExtensionBound.zero _).mono ha) ht,
    fun _ ht _ _ => of_history hd.calm_clock ((PathExtensionBound.zero _).mono ha) ht⟩

end

theorem radiometer [HarmFrame] [HarmColShift] :
    WStep (FarApart Voucher Verge Moonlight MinusProjection) (: Renewal) := by
  filter_upwards
  intros
  have hd := Voucher.dial_ok
  have clear (x) (hx : Bookable x) : Clear level (land (Moon.program x)) := by
    refine clear_on_landing (Moonlight.dawn hx) (off_down (Moonlight.off hx)) ?_
    rw [blank (Moonlight.off hx)]
    exact ⟨_, .zero le_rfl⟩
  constructor
  · intro x hx
    rw [extra, MinusProjection.source]
    exact (Lens.loss Verge.range.1 hd
      (dim hd (clear x hx) (Moonlight.off hx) (Moonlight.norm hx)) (by trop)).cost
  · intro x y δ hx hy hp hxy
    have ex (a b : CapsuleExposure.Fax.X) : screen (a - b) = screen a - screen b :=
      eq_sub_of_add_eq (by rw [← screen_add, sub_add_cancel])
    have u := clear x hx
    have v := clear y hy
    have w := v.sub u
    rw [← land_sub] at w
    have eqn : extra y - extra x = funds
      (Repinning.emit (land (Moon.program y - Moon.program x))) := by
      rw [extra, extra, MinusProjection.source, MinusProjection.source, land_sub,
        Repinning.emit_sub v.visible u.visible]
      rfl
    rw [eqn]
    refine (Lens.loss Verge.range.1 hd
      (dim hd w ?_ (Moonlight.diff hx hy hp hxy)) (by trop [hp])).cost
    intro t ht
    rw [ex, Pi.sub_apply, Moonlight.off hy ht, Moonlight.off hx ht, sub_self]
    rfl

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
