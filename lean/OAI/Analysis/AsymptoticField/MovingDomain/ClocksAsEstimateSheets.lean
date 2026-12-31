module

public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Normed.Group.FunctionSeries


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-!
## Clock loans
-/

section

theorem dirDerivWithin_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] (f : 𝓡 → E) :
    dirDerivWithin univ 1 f = deriv f :=
  (deriv_as_dirDerivWithin f).symm

variable {c d : Clock} {t s w : 𝓡}

theorem Clock.Sub.sheet (h : c.Sub d) : c.sheet.Sub d.sheet := ⟨h.dom, h.width⟩

theorem Clock.page_sub (c : Clock) (t : 𝓡) : (c.page t).Sub c.sheet :=
  ⟨fun _ hs => hs.1, fun _ => Subset.rfl⟩

namespace Clock.OK

open Filter Topology

theorem same_slit (h : c.OK) (ht : t ∈ c.dom) (hw : w ∈ c.width t)
    {a} (ha : a ∈ slit) : c.same t (t + a * w) := by
  rw [same, add_sub_cancel_left]
  exact um_mul_left (norm_le_of_slit ha) (h.norm_le ht hw)

theorem uniform_width (h : c.OK) : {w | ∀ t ∈ c.dom, w ∈ c.width t} ∈ 𝓝 0 :=
  let ⟨_, hr, hl⟩ := h.lower
  mem_of_superset (Metric.ball_mem_nhds (0 : 𝓡) hr) (fun _ hw t ht =>
    h.small ht ((mem_ball_zero_iff.mp hw).trans_le (hl t ht)))

theorem sheet (h : c.OK) : c.sheet.OK where
  open_dom := h.openRep.isOpen
  zero := h.zero
  move ht hw _ ha :=
    let hs := h.same_slit ht hw ha; ⟨h.mem ht hs, h.width_eq ht hs⟩
  span := span_nhds h.uniform_width

theorem page_mem (h : c.OK) (ht : t ∈ c.dom) : t ∈ (c.page t).dom :=
  ⟨ht, h.refl ht⟩

theorem same_nhds (h : c.OK) (ht : t ∈ c.dom) :
    ∀ᶠ s in 𝓝 t, c.same t s :=
  (Metric.eventually_nhds_iff_ball.mpr ⟨_, h.pos ht,
    fun _ hs => (by rw [same, ← dist_eq_norm]; exact (Metric.mem_ball.mp hs).le)⟩)

theorem page (h : c.OK) (ht : t ∈ c.dom) : (c.page t).OK := by
  refine h.sheet.restrict ?_ (c.page_sub t).dom fun _ _ hs hw _ ha => ?_
  · exact isOpen_iff_mem_nhds.mpr fun _ hs => (h.same_nhds hs.1).mono fun _ hu =>
      ⟨h.mem hs.1 hu, h.trans ht hs.2 hu⟩
  · have hu := h.same_slit hs.1 hw ha
    exact ⟨h.mem hs.1 hu, h.trans ht hs.2 hu⟩

theorem page_eq (h : c.OK) (ht : t ∈ c.dom) (hs : c.same t s) : c.page s = c.page t := by
  simp [Clock.page, h.same_iff ht hs]

end Clock.OK

theorem Clock.same.uIcc (hs : c.same t s) {u} (hu : u ∈ uIcc t s) : c.same t u :=
  (col_step hu).trans hs

theorem Clock.OK.page_interval (h : c.OK) (ht : t ∈ c.dom) : (c.page t).dom.OrdConnected :=
  .mk fun _ ha _ hb _ hu =>
    have hs := h.trans ht ha.2 (((h.same_iff ht ha.2).mpr hb.2).uIcc (Icc_subset_uIcc hu))
    ⟨h.mem ht hs, hs⟩

theorem Clock.OK.thick_page (h : c.OK) (ht : t ∈ c.dom) :
    JetThick (c.page t).dom {v | ‖v‖ ≤ c.span t} := by
  intro s hs v hv a ha
  have hw : ‖a • v‖ < c.span s := by
    rw [norm_smul, h.span_eq ht hs.2]
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (h.pos ht) ha)
  exact ⟨h.add_mem hs.1 (h.small hs.1 hw),
    h.trans ht hs.2 (h.same_add hs.1 (h.small hs.1 hw))⟩

theorem Clock.OK.span_le_of_diam (h : c.OK) (ht : t ∈ c.dom) {R : ℝ}
    (hd : ∀ s ∈ c.dom, ‖s - t‖ ≤ R) : c.span t ≤ R := by
  obtain ⟨w, -, he⟩ := exists_billet (h.pos ht)
  have hs : c.same t (t + w) := by rw [Clock.same, add_sub_cancel_left, he]
  simpa [he] using hd _ (h.mem ht hs)

theorem Clock.OK.span_le (h : c.OK) (ht : t ∈ c.dom) {R : ℝ}
    (hd : ∀ s ∈ c.dom, ‖s‖ ≤ R) : c.span t ≤ R :=
  h.span_le_of_diam ht fun _ hs => um_sub (hd _ hs) (hd _ ht)

/-! ### Page estimates -/

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

variable {f g : 𝓡 → Y} {A B : ℝ}

theorem LineExtensionBound.page (hf : LineExtensionBound c f A)
    (t : 𝓡) : LineExtensionBound (c.page t) f A :=
  hf.restrict (c.page_sub t)

theorem HasLineExtensionBound.page (hf : HasLineExtensionBound c f)
    (t : 𝓡) : HasLineExtensionBound (c.page t) f :=
  (hf.loan.page t).filed

theorem LineExtensionBound.clock_sub (hf : LineExtensionBound c f A)
    (hs : d.Sub c) : LineExtensionBound d f A :=
  hf.restrict hs.sheet

theorem HasLineExtensionBound.clock_sub (hf : HasLineExtensionBound c f)
    (hs : d.Sub c) : HasLineExtensionBound d f :=
  (hf.loan.clock_sub hs).filed

theorem LineExtensionBound.clock_fare (hf : LineExtensionBound c f A)
    (h : c.OK) (ht : t ∈ c.dom) (hw : w ∈ c.width t) :
    Fare (fun a => f (t + a * w)) A :=
  hf.fare (h.sheet.ray ht hw)

theorem LineExtensionBound.page_fare (hf : LineExtensionBound (c.page t) f A)
    (h : c.OK) (ht : t ∈ c.dom)
    (hw : w ∈ c.width t) : Fare (fun a => f (t + a * w)) A :=
  hf.fare ((h.page ht).ray (h.page_mem ht) hw)

theorem LineExtensionBound.of_clock (h : c.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f c.dom)
    (hb : ∀ t ∈ c.dom, ∀ w ∈ c.width t, Fare (fun a => f (t + a * w)) A) :
    LineExtensionBound c f A :=
  LineExtensionBound.mk' ha hn fun t w hr => hb t hr.mem w (hr.mem_dir h.sheet)

theorem LineExtensionBound.of_pages (h : c.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f c.dom)
    (hf : ∀ t ∈ c.dom, LineExtensionBound (c.page t) f A) :
    LineExtensionBound c f A :=
  .of_clock h ha hn fun t ht _ => (hf t ht).page_fare h ht

theorem lineExtensionBound_id_clock (h : c.OK) (ha : 0 ≤ A) (hb : ∀ t ∈ c.dom, ‖t‖ ≤ A) :
    LineExtensionBound c.sheet (fun t => t) A := by
  refine LineExtensionBound.of_clock h ha NearlyInternalOn.id fun t ht w hw =>
    ((LineExtensionBound.const _ t).add (LineExtensionBound.fare_id.mul (.const _ w))).mono
      (max_le (hb t ht) ?_)
  rw [one_mul]
  exact (h.norm_le ht hw).trans (h.span_le ht hb)

theorem hasLineExtensionBound_id_clock (h : c.OK) : HasLineExtensionBound c.sheet (fun t => t) :=
  let ⟨_, hb⟩ := h.bounded
  (lineExtensionBound_id_clock h (le_max_left ..) (fun t ht => le_max_of_le_right (hb t ht))).filed

variable [ModelVectorSpace Y Y₀] [ColFD Y]

theorem LineExtensionBound.dirDerivWithin_page (hf : LineExtensionBound (c.page t) f A)
    (h : c.OK) (ht : t ∈ c.dom) (v : 𝓡) :
    LineExtensionBound (c.page t) (AsymptoticField.dirDerivWithin univ v f)
      (A * (‖v‖ / c.span t)) := by
  refine hf.dirDerivWithin_price (h.page ht) (div_nonneg (norm_nonneg _) (h.pos ht).le)
    (fun _ ha _ hs => h.small hs.1 ?_)
  rwa [← mul_div_assoc, div_lt_one (h.pos ht), ← norm_smul, ← h.span_eq ht hs.2] at ha

theorem LineExtensionBound.dirDerivWithin_page_mem
    (hf : LineExtensionBound (c.page t) f A) (h : c.OK) (ht : t ∈ c.dom) {v : 𝓡}
    (hv : ‖v‖ ≤ c.span t) : LineExtensionBound (c.page t)
      (AsymptoticField.dirDerivWithin univ v f) A :=
  (hf.dirDerivWithin_page h ht v).mono
    (mul_le_of_le_one_right hf.nonneg ((div_le_one (h.pos ht)).mpr hv))

theorem LineExtensionBound.cjet_page (hf : LineExtensionBound (c.page t) f A)
    (h : c.OK) (ht : t ∈ c.dom)
    (hs : s ∈ (c.page t).dom) : JetBound {v | ‖v‖ ≤ c.span t} f s A :=
  hf.cjet_of (h.page ht) hs fun _ hg _ hv => hg.dirDerivWithin_page_mem h ht hv

theorem LineExtensionBound.cjet_clock (hf : LineExtensionBound c f A) (h : c.OK) (ht : t ∈ c.dom) :
    JetBound {v | ‖v‖ ≤ c.span t} f t A :=
  (hf.page t).cjet_page h ht (h.page_mem ht)

theorem LineExtensionBound.deriv_page (hf : LineExtensionBound (c.page t) f A)
    (h : c.OK) (ht : t ∈ c.dom) :
    LineExtensionBound (c.page t) (deriv f) (A / c.span t) := by
  simpa only [dirDerivWithin_deriv, norm_one, ← mul_div_assoc, mul_one] using
    hf.dirDerivWithin_page h ht 1

theorem LineExtensionBound.deriv_clock (hf : LineExtensionBound c f A) (h : c.OK) (hb : 0 ≤ B)
    (hp : ∀ t ∈ c.dom, A / c.span t ≤ B) :
    LineExtensionBound c (deriv f) B := by
  refine LineExtensionBound.of_pages h hb ?_ fun t ht => ((hf.page t).deriv_page h ht).mono (hp t ht)
  rw [← dirDerivWithin_deriv]
  exact (hf.filed.cd h.sheet 1).ni

theorem HasLineExtensionBound.deriv_clock (hf : HasLineExtensionBound c f)
    (h : c.OK) : HasLineExtensionBound c (deriv f) := by
  simpa only [dirDerivWithin_deriv] using hf.cd h.sheet 1

theorem HasLineExtensionBound.cjet_page
    (hf : HasLineExtensionBound (c.page t) f) (h : c.OK) (ht : t ∈ c.dom)
    (hb : ∀ s ∈ (c.page t).dom, ‖f s‖ ≤ A) (hs : s ∈ (c.page t).dom) :
    JetBound {v | ‖v‖ ≤ c.span t} f s A :=
  (hf.reg (h.page ht)).interp (h.page ht).open_dom Subset.rfl (h.thick_page ht).step
    (fun _ => hf.loan.cjet_page h ht) hb _ hs

theorem HasLineExtensionBound.fare_narrow
    (hf : HasLineExtensionBound (c.page t) f) (h : c.OK) (ht : t ∈ c.dom)
    (hb : ∀ s ∈ (c.page t).dom, ‖f s‖ ≤ A) (hw : ‖w‖ < c.span t) :
    Fare (fun a => f (t + a * w)) A := by
  obtain ⟨d, hd, hwd⟩ := exists_dilator hw
  have ray := (h.page ht).ray (h.page_mem ht) (h.small ht hw)
  exact fare_of_cjet (hf.reg (h.page ht)) (h.page ht).open_dom ray.stays
    (fun _ ha => hf.cjet_page h ht hb (ray.stays _ ha)) hd
    (show ‖d • w‖ ≤ c.span t by rw [norm_smul]; exact hwd.le)

/-! ### Primitives -/

theorem LineExtensionBound.fare_prim_width (hf : Fare (fun a => f (t + a * w)) A) {S : Set 𝓡}
    (hn : NearlyInternalOn g S) (hd : ∀ s ∈ S, HasDerivAt g (f s) s)
    (hm : ∀ a ∈ slit, t + a * w ∈ S) :
    Fare (fun a => g (t + a * w)) (max ‖g t‖ (‖w‖ * A)) := by
  have hn' : NearlyInternalOn (fun a => g (t + a * w)) slit := hn.comp (by fun_prop) hm
  simpa using ((LineExtensionBound.const _ w).smul hf).fare_of_deriv hn' (fun a ha =>
    (hd _ (hm _ ha)).scomp a (dc_affine ..))

theorem LineExtensionBound.prim_page (hf : LineExtensionBound (c.page t) f A)
    (h : c.OK) (ht : t ∈ c.dom)
    (hn : NearlyInternalOn g (c.page t).dom) (hd : ∀ s ∈ (c.page t).dom, HasDerivAt g (f s) s) :
    LineExtensionBound (c.page t) g (max ‖g t‖ (c.span t * A)) := by
  refine LineExtensionBound.mk' (le_max_of_le_left (norm_nonneg _)) hn fun s w hr =>
    ((hf.fare hr).fare_prim_width hn hd hr.stays).mono (max_le ?_ (le_max_of_le_right ?_))
  · have hs := hr.mem
    have hi := (h.page_interval ht).uIcc_subset (h.page_mem ht) hs
    have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    exact um_transfer (le_max_left ..)
      ((hn.mono hi).norm_sub_le' (fun _ hu => (hd _ (hi hu)).hasDerivWithinAt)
        (fun _ hu => hf.bound (hi hu)))
      (le_max_of_le_right (mul_le_mul_of_nonneg_right hs.2 hf.nonneg))
  · rw [← h.span_eq ht hr.mem.2]
    exact mul_le_mul_of_nonneg_right (h.norm_le hr.mem.1 (hr.mem_dir (h.page ht))) hf.nonneg

theorem LineExtensionBound.prim_clock (hf : LineExtensionBound c f A) (h : c.OK)
    (hn : NearlyInternalOn g c.dom) (hd : ∀ t ∈ c.dom, HasDerivAt g (f t) t)
    (hb : 0 ≤ B) (hv : ∀ t ∈ c.dom, ‖g t‖ ≤ B) (hp : ∀ t ∈ c.dom, c.span t * A ≤ B) :
    LineExtensionBound c g B :=
  .of_pages h hb hn fun t ht =>
    ((hf.page t).prim_page h ht (hn.mono (c.page_sub t).dom) (fun _ hs => hd _ hs.1)).mono
      (max_le (hv t ht) (hp t ht))

theorem HasLineExtensionBound.prim_clock (hf : HasLineExtensionBound c f) (h : c.OK)
    (hn : NearlyInternalOn g c.dom) (hd : ∀ t ∈ c.dom, HasDerivAt g (f t) t)
    (hv : ∀ t ∈ c.dom, ‖g t‖ ≤ B) :
    HasLineExtensionBound c g := by
  obtain ⟨A, hf⟩ := hf
  obtain ⟨R, hR⟩ := h.upper
  refine ⟨max 0 (max B (R * A)), hf.prim_clock h hn hd (le_max_left ..)
    (fun t ht => le_max_of_le_right (le_max_of_le_left (hv t ht))) ?_⟩
  exact fun t ht => le_max_of_le_right
    (le_max_of_le_right (mul_le_mul_of_nonneg_right (hR t ht) hf.nonneg))

theorem LineExtensionBound.intervalIntegral_clock
    (hf : LineExtensionBound c f A) (h : c.OK) (hi : c.dom.OrdConnected)
    (ht : t ∈ c.dom) {R : ℝ} (hl : ∀ s ∈ c.dom, ‖s - t‖ ≤ R) :
    LineExtensionBound c.sheet (fun s => AsymptoticField.intervalIntegral t s f) (R * A) := by
  refine hf.prim_clock h (hf.ni.intervalIntegral_right hi ht) ?_ ?_ ?_ ?_
  · exact fun _ hs => (hasDerivWithinAt_intervalIntegral hi hf.ni ht hs).hasDerivAt
      (h.sheet.open_dom.mem_nhds hs)
  · exact mul_nonneg ((norm_nonneg _).trans (hl t ht)) hf.nonneg
  · intro s hs
    have hi' := hi.uIcc_subset ht hs
    exact (norm_intervalIntegral_le (hf.ni.mono hi') (fun _ hu => hf.bound (hi' hu))).trans
      (mul_le_mul_of_nonneg_right (hl s hs) hf.nonneg)
  · intro s hs
    exact mul_le_mul_of_nonneg_right
      (h.span_le_of_diam hs (fun _ hu => um_trans' (hl _ hu) (hl s hs))) hf.nonneg

theorem HasLineExtensionBound.intervalIntegral_clock
    (hf : HasLineExtensionBound c f) (h : c.OK) (hi : c.dom.OrdConnected)
    (ht : t ∈ c.dom) :
    HasLineExtensionBound c.sheet (fun s => AsymptoticField.intervalIntegral t s f) := by
  obtain ⟨R, hR⟩ := h.bounded
  exact (hf.loan.intervalIntegral_clock h hi ht (fun _ hs => um_sub (hR _ hs) (hR _ ht))).filed

end

/-!
## Algebra of histories
-/

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {c d : Clock} {f g : 𝓡 → Y} {A B : ℝ}

namespace PathExtensionBound

theorem nonneg (hf : PathExtensionBound c f A) : 0 ≤ A := hf.val.nonneg

theorem mono (hf : PathExtensionBound c f A) (h : A ≤ B) : PathExtensionBound c f B :=
  ⟨hf.val.mono h, hf.dot.mono h⟩

theorem congr (hf : PathExtensionBound c f A) (hc : c.OK)
    (h : EqOn g f c.dom) : PathExtensionBound c g A :=
  ⟨hf.val.congr h, hf.dot.congr (h.deriv hc.sheet.open_dom)⟩

theorem restrict (hf : PathExtensionBound c f A) (h : d.Sub c) : PathExtensionBound d f A :=
  ⟨hf.val.clock_sub h, hf.dot.clock_sub h⟩

theorem const (c : Clock) (a : Y) : PathExtensionBound c (fun _ => a) ‖a‖ :=
  ⟨LineExtensionBound.const .., .of_zero (norm_nonneg a) fun _ _ => deriv_const ..⟩

theorem zero (c : Clock) : PathExtensionBound c (fun _ => (0 : Y)) 0 :=
  (const c 0).mono (by simp)

variable [ModelVectorSpace Y Y₀]

theorem const_smul (hf : PathExtensionBound c f A) (a : 𝓡) :
    PathExtensionBound c (fun t => a • f t) (‖a‖ * A) :=
  ⟨(LineExtensionBound.const _ a).smul hf.val, ((LineExtensionBound.const _ a).smul hf.dot).congr
    fun _ _ => deriv_const_smul_field ..⟩

theorem neg (hf : PathExtensionBound c f A) : PathExtensionBound c (fun t => -f t) A := by
  simpa using hf.const_smul (-1)

variable [ColFD Y]

theorem diff (hf : PathExtensionBound c f A) (hc : c.OK) {t} (ht : t ∈ c.dom) :
    DifferentiableAt 𝓡 f t := hf.val.diff hc.sheet ht

theorem add (hf : PathExtensionBound c f A) (hg : PathExtensionBound c g B) (hc : c.OK) :
    PathExtensionBound c (fun t => f t + g t) (max A B) :=
  ⟨hf.val.add hg.val, (hf.dot.add hg.dot).congr fun _ ht =>
    deriv_add (hf.diff hc ht) (hg.diff hc ht)⟩

theorem sub (hf : PathExtensionBound c f A) (hg : PathExtensionBound c g B) (hc : c.OK) :
    PathExtensionBound c (fun t => f t - g t) (max A B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hc

theorem add_same (hf : PathExtensionBound c f A) (hg : PathExtensionBound c g A) (hc : c.OK) :
    PathExtensionBound c (fun t => f t + g t) A := (hf.add hg hc).mono (max_le le_rfl le_rfl)

theorem sub_same (hf : PathExtensionBound c f A) (hg : PathExtensionBound c g A) (hc : c.OK) :
    PathExtensionBound c (fun t => f t - g t) A := (hf.sub hg hc).mono (max_le le_rfl le_rfl)

theorem smul {f : 𝓡 → 𝓡} (hf : PathExtensionBound c f A) (hg : PathExtensionBound c g B) (hc : c.OK) :
    PathExtensionBound c (fun t => f t • g t) (A * B) :=
  ⟨hf.val.smul hg.val, ((hf.val.smul hg.dot).add_same (hf.dot.smul hg.val)).congr fun _ ht =>
    deriv_smul (hf.diff hc ht) (hg.diff hc ht)⟩

end PathExtensionBound

namespace Hist2

theorem pack (h : LineExtensionBound c f A) (hd : PathExtensionBound c (deriv f) A) : Hist2 c f A :=
  ⟨⟨h, hd.val⟩, hd.dot⟩

theorem mono (hf : Hist2 c f A) (h : A ≤ B) : Hist2 c f B :=
  .pack (hf.val.mono h) (hf.pathExtensionBound_dot.mono h)

theorem restrict (hf : Hist2 c f A) (h : d.Sub c) : Hist2 d f A :=
  .pack (hf.val.clock_sub h) (hf.pathExtensionBound_dot.restrict h)

theorem const (c : Clock) (a : Y) : Hist2 c (fun _ => a) ‖a‖ := by
  refine .pack (LineExtensionBound.const ..) ?_
  rw [show deriv (fun _ : 𝓡 => a) = fun _ => 0 from funext fun _ => deriv_const ..]
  exact (PathExtensionBound.zero _).mono (norm_nonneg _)

theorem zero (c : Clock) : Hist2 c (fun _ => (0 : Y)) 0 :=
  (const c 0).mono (by simp)

variable [ModelVectorSpace Y Y₀]

theorem const_smul (hf : Hist2 c f A) (a : 𝓡) : Hist2 c (fun t => a • f t) (‖a‖ * A) := by
  refine .pack ((LineExtensionBound.const _ a).smul hf.val) ?_
  rw [show deriv (fun t => a • f t) = _ from funext fun _ => deriv_const_smul_field a f]
  exact hf.pathExtensionBound_dot.const_smul a

theorem neg (hf : Hist2 c f A) : Hist2 c (fun t => -f t) A := by
  simpa using hf.const_smul (-1)

variable [ColFD Y]

theorem add (hf : Hist2 c f A) (hg : Hist2 c g B) (hc : c.OK) :
    Hist2 c (fun t => f t + g t) (max A B) :=
  .pack (hf.val.add hg.val)
    ((hf.pathExtensionBound_dot.add hg.pathExtensionBound_dot hc).congr hc fun _ ht =>
    deriv_add (hf.diff hc ht) (hg.diff hc ht))

end Hist2

end

/-!
## Closure for histories

Closed-ball histories are complete under uniform convergence
**of values**; derivative convergence follows by page jet interpolation.
In particular we can take sums.
-/

section

open Filter Topology

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [ModelVectorSpace Y Y₀] [ColFD Y]
variable {c : Clock} {f : 𝓡 → Y} {A : ℝ}

theorem HasLineExtensionBound.norm_deriv (hf : HasLineExtensionBound c f) (hc : c.OK) {r : ℝ}
    (hb : ∀ t ∈ c.dom, ‖f t‖ ≤ A)
    {t} (ht : t ∈ c.dom) (hr : 0 < r) (hl : r ≤ c.span t) :
    ‖deriv f t‖ ≤ A / r := by
  have hj := (hf.page t).cjet_page hc ht (fun _ hs => hb _ hs.1) (hc.page_mem ht)
  simpa only [norm_one, one_mul, dirDerivWithin_deriv] using
    (hj.dirDerivWithin_of_ball_subset hr
      (fun _ hw => (mem_closedBall_zero_iff.mp hw).trans hl) 1).norm

variable {ι : Type*} {u : ι → 𝓡 → Y} {b : ι → ℝ} {l : Filter ι}

theorem HasLineExtensionBound.deriv_uniform (hf : HasLineExtensionBound c f) (hc : c.OK)
    (h : ∀ᶠ i in l, HasLineExtensionBound c (u i))
    (ht : TendstoUniformlyOn u f l c.dom) :
    TendstoUniformlyOn (fun i => deriv (u i)) (deriv f) l c.dom := by
  obtain ⟨r, hr, hl⟩ := hc.lower
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (mul_pos hε hr)
  filter_upwards [h, ht δ hδ] with i hi hd t hmem
  have hd' := (hf.loan.sub hi.loan).filed.norm_deriv hc
    (fun _ hs => (dist_eq_norm ..).symm.trans_le (hd _ hs).le) hmem hr (hl _ hmem)
  rw [deriv_fun_sub (hf.loan.diff hc.sheet hmem) (hi.loan.diff hc.sheet hmem)] at hd'
  rw [dist_eq_norm]
  exact hd'.trans_lt ((div_lt_iff₀ hr).mpr hδ')

theorem PathExtensionBound.close [l.NeBot] (hc : c.OK)
    (h : ∀ᶠ i in l, PathExtensionBound c (u i) (b i))
    (ht : TendstoUniformlyOn u f l c.dom) (hb : Tendsto b l (𝓝 A)) :
    PathExtensionBound c f A := by
  have hv := LineExtensionBound.close (h.mono (fun _ hi => hi.val)) ht hb
  exact ⟨hv, LineExtensionBound.close (h.mono fun _ hi => hi.dot)
    (hv.filed.deriv_uniform hc (h.mono fun _ hi => hi.val.filed) ht) hb⟩

theorem Hist2.close [l.NeBot] (hc : c.OK)
    (h : ∀ᶠ i in l, Hist2 c (u i) (b i))
    (ht : TendstoUniformlyOn u f l c.dom) (hb : Tendsto b l (𝓝 A)) :
    Hist2 c f A := by
  have hv := LineExtensionBound.close (h.mono (fun _ hi => hi.val)) ht hb
  exact .pack hv (PathExtensionBound.close hc (h.mono fun _ hi => hi.pathExtensionBound_dot)
    (hv.filed.deriv_uniform hc (h.mono fun _ hi => hi.val.filed) ht) hb)

theorem PathExtensionBound.sum (hc : c.OK) {s : Finset ι}
    (ha : 0 ≤ A) (hu : ∀ i ∈ s, PathExtensionBound c (u i) A) :
    PathExtensionBound c (fun t => ∑ i ∈ s, u i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (PathExtensionBound.zero c (Y := Y)).mono ha
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add_same
      (ih fun _ hj => hu _ (Finset.mem_insert_of_mem hj)) hc

theorem PathExtensionBound.tsum (hc : c.OK) (ha : 0 ≤ A) (hb : Summable b)
    (hbound : ∀ i, b i ≤ A) (hu : ∀ i, PathExtensionBound c (u i) (b i)) :
    PathExtensionBound c (fun t => ∑' i, u i t) A :=
  letI := FiniteDimensional.complete 𝓡 Y
  PathExtensionBound.close hc
    (.of_forall fun _ => PathExtensionBound.sum hc ha fun i _ => (hu i).mono (hbound i))
    (tendstoUniformlyOn_tsum hb (fun i _ ht => (hu i).val.bound ht))
    tendsto_const_nhds

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
