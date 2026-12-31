module

public import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets
import OAI.Analysis.AsymptoticField.NI


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-!
## Ledger geometry
-/

namespace Ledger

variable {X : Type} [NormedAddCommGroup X]
variable {L : Ledger X} {p q r v : 𝓡 × X} {x y u : X} {t s w : 𝓡}

theorem day_sub (L : Ledger X) (t) : (L.day t).sheet.Sub L.sheet :=
  ⟨fun _ hp => hp.1, fun _ => Subset.rfl⟩

theorem patch_day (L : Ledger X) (p) : (L.patch p).sheet.Sub (L.day p.1).sheet :=
  ⟨fun _ hq => ⟨hq.1, hq.2.1⟩, fun _ => Subset.rfl⟩

theorem patch_sub (L : Ledger X) (p) : (L.patch p).sheet.Sub L.sheet :=
  ⟨fun _ hp => hp.1, fun _ => Subset.rfl⟩

variable [NormedSpace 𝓡 X]
namespace OK

theorem cap_zero (h : L.OK) (ht : t ∈ L.clock.dom) : L.cap t 0 = 0 :=
  (h.linear ht).map_zero

theorem same_time (h : L.OK) (hp : p ∈ L.dom) (hs : L.clock.same p.1 s) :
    L.same p (s, p.2) :=
  ⟨hs, by simp [h.cap_zero (h.time hp)]⟩

theorem time_mem (h : L.OK) (hp : p ∈ L.dom) (hs : L.clock.same p.1 s) :
    (s, p.2) ∈ L.dom :=
  h.mem hp (h.same_time hp hs)

theorem refl (h : L.OK) (hp : p ∈ L.dom) : L.same p p :=
  h.same_time hp (h.clock.refl (h.time hp))

theorem day_mem (h : L.OK) (hp : p ∈ L.dom) : p ∈ (L.day p.1).dom :=
  ⟨hp, (h.refl hp).1⟩

theorem patch_mem (h : L.OK) (hp : p ∈ L.dom) : p ∈ (L.patch p).dom :=
  ⟨hp, h.refl hp⟩

theorem same_add (h : L.OK) (hp : p ∈ L.dom) (hu : ‖L.cap p.1 u‖ < 1) :
    L.same p (p.1, p.2 + u) :=
  ⟨(h.refl hp).1, by simpa⟩

theorem add_mem (h : L.OK) (hp : p ∈ L.dom) (hu : ‖L.cap p.1 u‖ < 1) :
    (p.1, p.2 + u) ∈ L.dom :=
  h.mem hp (h.same_add hp hu)

theorem time_iff (h : L.OK) (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    (s, x) ∈ L.dom ↔ (t, x) ∈ L.dom :=
  ⟨fun hx => h.time_mem hx (h.clock.symm ht hs), fun hx => h.time_mem hx hs⟩

theorem symm (h : L.OK) (hp : p ∈ L.dom) (hq : L.same p q) : L.same q p := by
  have ht := h.time hp
  refine ⟨h.clock.symm ht hq.1, ?_⟩
  rw [h.cap_eq ht hq.1, ← neg_sub, (h.linear ht).map_neg, norm_neg]
  exact hq.2

theorem restrict (h : L.OK) {D : Set (𝓡 × X)} (hd : D ⊆ L.dom)
    (hm : ∀ ⦃p q⦄, p ∈ D → L.same p q → q ∈ D) :
    (L.restrict D).OK :=
  ⟨h.clock, fun hp => h.time (hd hp), fun hp => hm hp, h.cap_eq, h.linear, h.upper, h.lower⟩

theorem day (h : L.OK) (ht : t ∈ L.clock.dom) : (L.day t).OK :=
  h.restrict (L.day_sub t).dom fun _ _ hp hq => ⟨h.mem hp.1 hq, h.clock.trans ht hp.2 hq.1⟩

theorem day_eq (h : L.OK) (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) : L.day s = L.day t := by
  simp only [Ledger.day, h.clock.same_iff ht hs]

theorem slice_eq (h : L.OK) (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    L.slice s = L.slice t := by
  simp only [slice, h.time_iff ht hs, h.cap_eq ht hs]

theorem dirs_eq (h : L.OK) (ht : t ∈ L.clock.dom) (hs : L.clock.same t s) :
    L.dirs s = L.dirs t := by
  simp only [dirs, h.clock.span_eq ht hs, h.cap_eq ht hs]

section
variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀]
include X₀

theorem trans (h : L.OK) (hp : p ∈ L.dom) (hq : L.same p q) (hr : L.same q r) :
    L.same p r := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  have ht := h.time hp
  refine ⟨h.clock.trans ht hq.1 hr.1, ?_⟩
  rw [← sub_add_sub_cancel r.2 q.2 p.2, (h.linear ht).map_add]
  refine um_add_lt ?_ hq.2
  rw [← h.cap_eq ht hq.1]
  exact hr.2

theorem same_iff (h : L.OK) (hp : p ∈ L.dom) (hq : L.same p q) :
    L.same q r ↔ L.same p r :=
  ⟨h.trans hp hq, h.trans (h.mem hp hq) (h.symm hp hq)⟩

theorem patch (h : L.OK) (hp : p ∈ L.dom) : (L.patch p).OK :=
  h.restrict (L.patch_sub p).dom fun _ _ hq hr => ⟨h.mem hq.1 hr, h.trans hp hq.2 hr⟩

theorem patch_eq (h : L.OK) (hp : p ∈ L.dom) (hq : L.same p q) : L.patch q = L.patch p := by
  simp only [Ledger.patch, h.same_iff hp hq]

end

open Filter Topology

theorem uniform_cap (h : L.OK) :
    {u | ∀ t ∈ L.clock.dom, ‖L.cap t u‖ < 1} ∈ 𝓝 (0 : X) := by
  obtain ⟨C, hC⟩ := h.upper
  have hl : Tendsto (fun u => C * ‖u‖) (𝓝 (0 : X)) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_norm).tendsto (0 : X)
  exact (hl.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hu t ht => (hC t ht _).trans_lt hu

theorem same_nhds (h : L.OK) (hp : p ∈ L.dom) : ∀ᶠ q in 𝓝 p, L.same p q := by
  have ht := h.time hp
  have hx : Tendsto (fun q => q.2 - p.2) (𝓝 p) (𝓝 0) := by
    simpa using (continuous_snd.tendsto p).sub_const p.2
  filter_upwards [(continuous_fst.tendsto p).eventually (h.clock.same_nhds ht),
    hx h.uniform_cap] with _ hs hu using ⟨hs, hu p.1 ht⟩

theorem open_dom (h : L.OK) : IsOpen L.dom :=
  isOpen_iff_mem_nhds.mpr fun _ hp => (h.same_nhds hp).mono fun _ => h.mem hp

theorem dir_eq (h : L.OK) (hp : p ∈ L.dom) (hs : L.clock.same p.1 q.1) :
    L.sheet.dir q = L.sheet.dir p := by
  have ht := h.time hp
  simp only [sheet, h.cap_eq ht hs, h.clock.width_eq ht hs]

theorem same_dir (h : L.OK) (hp : p ∈ L.dom) (hv : v ∈ L.sheet.dir p)
    {a} (ha : a ∈ slit) : L.same p (p + a • v) := by
  have ht := h.time hp
  rcases v with ⟨w, u⟩
  change L.same p (p.1 + a * w, p.2 + a • u)
  rcases hv with ⟨(rfl : u = 0), hw⟩ | ⟨(rfl : w = 0), hu⟩
  · simpa using h.same_time hp (h.clock.same_slit ht hw ha)
  · simpa using h.same_add hp (cap_move (h.linear ht) hu ha)

theorem sheet (h : L.OK) : L.sheet.OK where
  open_dom := h.open_dom
  zero hp := .inl ⟨rfl, h.clock.zero (h.time hp)⟩
  move hp hv _ ha := let hs := h.same_dir hp hv ha; ⟨h.mem hp hs, h.dir_eq hp hs.1⟩
  span := by
    apply span_full
    refine mem_of_superset (prod_mem_nhds h.clock.uniform_width h.uniform_cap) ?_
    rintro ⟨w, u⟩ ⟨hw, hu⟩
    rw [show (w, u) = (w, 0) + (0, u) by ext <;> simp]
    exact Submodule.add_mem _
      (Submodule.subset_span fun _ hp => .inl ⟨rfl, hw _ (h.time hp)⟩)
      (Submodule.subset_span fun _ hp => .inr ⟨rfl, hu _ (h.time hp)⟩)

theorem time_ray (h : L.OK) (hp : p ∈ L.dom) (hw : w ∈ L.clock.width p.1) :
    Ray L p (w, 0) :=
  h.sheet.ray hp (.inl ⟨rfl, hw⟩)

theorem space_ray (h : L.OK) (hp : p ∈ L.dom) (hu : ‖L.cap p.1 u‖ < 1) :
    Ray L p (0, u) :=
  h.sheet.ray hp (.inr ⟨rfl, hu⟩)

theorem slice (h : L.OK) (ht : t ∈ L.clock.dom) : (L.slice t).OK :=
  plate_ok (mem_of_superset h.uniform_cap (fun _ hu => hu t ht))
    (fun _ hx _ hu _ ha => h.add_mem hx (cap_move (h.linear ht) hu ha))

theorem same_dirs (h : L.OK) (hp : p ∈ L.dom) (hv : v ∈ L.dirs p.1)
    {a : 𝓡} (ha : ‖a‖ < 1) : L.same p (p + a • v) := by
  constructor
  · change ‖p.1 + a * v.1 - p.1‖ ≤ _
    rw [add_sub_cancel_left]
    exact um_mul_left ha.le hv.1
  · change ‖L.cap p.1 (p.2 + a • v.2 - p.2)‖ < 1
    rw [add_sub_cancel_left, (h.linear (h.time hp)).map_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv.2).trans_lt ha

theorem thick_day (h : L.OK) (ht : t ∈ L.clock.dom) :
    JetThick (L.day t).dom (L.dirs t) := by
  intro _ hp _ hv _ ha
  rw [← h.dirs_eq ht hp.2] at hv
  exact (h.day ht).mem hp (h.same_dirs hp.1 hv ha)

theorem dirs_nhds (h : L.OK) (ht : t ∈ L.clock.dom) : L.dirs t ∈ 𝓝 0 :=
  mem_of_superset (prod_mem_nhds h.clock.uniform_width h.uniform_cap) fun _ hv =>
    ⟨h.clock.norm_le ht (hv.1 _ ht), (hv.2 _ ht).le⟩

theorem dir_sub (h : L.OK) (hp : p ∈ L.dom) : L.sheet.dir p ⊆ L.dirs p.1 := by
  have ht := h.time hp
  intro v hv
  rcases hv with ⟨e, hw⟩ | ⟨e, hu⟩
  · exact ⟨h.clock.norm_le ht hw, by simp [e, h.cap_zero ht]⟩
  · exact ⟨by simpa [e] using (h.clock.pos ht).le, hu.le⟩

variable {X₀ : ℕ → Type} [Model X X₀]

theorem maps_page (h : L.OK) (hp : p ∈ L.dom) :
    (L.clock.page p.1).Maps L (fun s => (s, p.2)) where
  ni := NearlyInternalOn.id.prod (.const _)
  maps _ hs := h.time_mem hp hs.2
  dir _ w hr :=
    ⟨(w, 0), .inl (.inl ⟨rfl, hr.mem_dir (h.clock.page (h.time hp))⟩), fun _ _ => by ext <;> simp⟩

theorem maps_slice (h : L.OK) (ht : t ∈ L.clock.dom) :
    (L.slice t).Maps L (fun x => (t, x)) where
  ni := (NearlyInternalOn.const _).prod NearlyInternalOn.id
  maps _ hx := hx
  dir _ u hr :=
    ⟨(0, u), .inl (.inr ⟨rfl, hr.mem_dir (h.slice ht)⟩), fun _ _ => by ext <;> simp⟩

theorem maps_clock (h : L.OK) : L.sheet.Maps L.clock Prod.fst where
  ni := NearlyInternalOn.id.fst
  maps _ hp := h.time hp
  dir _ v hr :=
    ⟨v.1, (hr.mem_dir h.sheet).imp And.right And.left, fun _ _ => rfl⟩

theorem maps_day_slice (h : L.OK) (ht : t ∈ L.clock.dom) :
    (L.day t).sheet.Maps (L.slice t) Prod.snd where
  ni := NearlyInternalOn.id.snd
  maps _ hp := (h.time_iff ht hp.2).mp hp.1
  dir _ v hr := by
    refine ⟨v.2, ?_, fun _ _ => rfl⟩
    rcases hr.mem_dir (h.day ht).sheet with hv | hv
    · exact .inr hv.1
    · exact .inl (show ‖L.cap t v.2‖ < 1 by rw [← h.cap_eq ht hr.mem.2]; exact hv.2)

end Ledger.OK

/-!
## Ledger estimates
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {L : Ledger X} {p : 𝓡 × X} {t s w : 𝓡} {x v : X}
  {f g : 𝓡 × X → Y} {A B : ℝ}

/-- Pure time test, with no joint conditions or even sign of price. -/
def Timely (L : Ledger X) (f : 𝓡 × X → Y) (A : ℝ) : Prop :=
  ∀ p ∈ L.dom, ∀ w ∈ L.clock.width p.1, Fare (fun a => f (p.1 + a * w, p.2)) A

theorem LineExtensionBound.timely (hf : LineExtensionBound L f A) (h : L.OK) : Timely L f A := by
  rintro ⟨t, x⟩ hp w hw
  simpa using hf.fare (h.time_ray hp hw)

theorem LineExtensionBound.time_fare (hf : LineExtensionBound L f A) (h : L.OK)
    (hp : p ∈ L.dom) (hw : w ∈ L.clock.width p.1) :
    Fare (fun a => f (p.1 + a * w, p.2)) A :=
  hf.timely h p hp w hw

theorem LineExtensionBound.time_page (hf : LineExtensionBound L f A) (h : L.OK) (hp : p ∈ L.dom) :
    LineExtensionBound (L.clock.page p.1) (fun s => f (s, p.2)) A :=
  hf.comp (h.maps_page hp)

omit [Model X X₀] in
theorem Timely.bound (ht : Timely L f A) (h : L.OK) (hp : p ∈ L.dom) : ‖f p‖ ≤ A := by
  simpa using (ht p hp 0 (h.clock.zero (h.time hp))).bound zero_mem_slit

theorem LineExtensionBound.day (hf : LineExtensionBound L f A)
    (t : 𝓡) : LineExtensionBound (L.day t) f A :=
  hf.restrict (L.day_sub t)

theorem HasLineExtensionBound.day (hf : HasLineExtensionBound L f)
    (t : 𝓡) : HasLineExtensionBound (L.day t) f :=
  (hf.loan.day t).filed

theorem LineExtensionBound.patch (hf : LineExtensionBound L f A)
    (p : 𝓡 × X) : LineExtensionBound (L.patch p) f A :=
  hf.restrict (L.patch_sub p)

theorem HasLineExtensionBound.patch (hf : HasLineExtensionBound L f)
    (p : 𝓡 × X) : HasLineExtensionBound (L.patch p) f :=
  (hf.loan.patch p).filed

theorem LineExtensionBound.of_patches (h : L.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f L.dom)
    (hf : ∀ p ∈ L.dom, LineExtensionBound (L.patch p) f A) : LineExtensionBound L f A :=
  ⟨ha, hn, fun p _ hr => (hf p hr.mem).extends' ⟨hr.dir, fun t ht =>
    ⟨hr.stays t ht, h.same_dir hr.mem (hr.mem_dir h.sheet) ht⟩⟩⟩

theorem LineExtensionBound.of_days (h : L.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f L.dom)
    (hf : ∀ t ∈ L.clock.dom, LineExtensionBound (L.day t) f A) : LineExtensionBound L f A :=
  .of_patches h ha hn (fun p hp => (hf _ (h.time hp)).restrict (L.patch_day p))

theorem LineExtensionBound.slice (hf : LineExtensionBound L f A) (h : L.OK) (ht : t ∈ L.clock.dom) :
    LineExtensionBound (L.slice t) (fun x => f (t, x)) A :=
  hf.comp (h.maps_slice ht)

theorem HasLineExtensionBound.slice (hf : HasLineExtensionBound L f)
    (h : L.OK) (ht : t ∈ L.clock.dom) :
    HasLineExtensionBound (L.slice t) (fun x => f (t, x)) :=
  (hf.loan.slice h ht).filed

theorem LineExtensionBound.space_fare (hf : LineExtensionBound L f A)
    (h : L.OK) (hp : p ∈ L.dom) (hv : ‖L.cap p.1 v‖ < 1) :
    Fare (fun a => f (p.1, p.2 + a • v)) A :=
  have ht := h.time hp
  (hf.slice h ht).fare ((h.slice ht).ray hp hv)

theorem LineExtensionBound.of_both (h : L.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f L.dom)
    (ht : Timely L f A)
    (hx : ∀ p ∈ L.dom, ∀ v, ‖L.cap p.1 v‖ < 1 → Fare (fun a => f (p.1, p.2 + a • v)) A) :
    LineExtensionBound L f A := by
  refine LineExtensionBound.mk' ha hn ?_
  rintro ⟨t, x⟩ ⟨w, v⟩ hr
  rcases hr.mem_dir h.sheet with ⟨(rfl : v = 0), hw⟩ | ⟨(rfl : w = 0), hv⟩
  · simpa using ht _ hr.mem w hw
  · simpa using hx _ hr.mem v hv

theorem LineExtensionBound.from_clock {g : 𝓡 → Y} (hg : LineExtensionBound L.clock g A) (h : L.OK) :
    LineExtensionBound L.sheet (fun p => g p.1) A :=
  hg.comp h.maps_clock

theorem HasLineExtensionBound.from_clock {g : 𝓡 → Y}
    (hg : HasLineExtensionBound L.clock g) (h : L.OK) :
    HasLineExtensionBound L.sheet (fun p => g p.1) :=
  hg.comp h.maps_clock

theorem LineExtensionBound.from_slice {g : X → Y}
    (hg : LineExtensionBound (L.slice t) g A) (h : L.OK) (ht : t ∈ L.clock.dom) :
    LineExtensionBound (L.day t).sheet (fun p => g p.2) A :=
  hg.comp (h.maps_day_slice ht)

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [ColFD X] [ColFD Y]

theorem HasLineExtensionBound.improve_slice {g : X → Y}
    (hg : HasLineExtensionBound (L.slice t) g) (h : L.OK) (ht : t ∈ L.clock.dom)
    (ha : 0 ≤ A) (hb : ∀ x ∈ (L.slice t).dom, ‖g x‖ ≤ A) :
    LineExtensionBound (L.slice t) g A :=
  HasLineExtensionBound.improve_plate hg (h.slice ht) (cap_dilates (h.linear ht)) ha hb

/-- Spatial admissibility + time price. Slice bounds need not be uniform. -/
theorem LineExtensionBound.of_slice (h : L.OK) (ha : 0 ≤ A) (hn : NearlyInternalOn f L.dom)
    (hx : ∀ t ∈ L.clock.dom, HasLineExtensionBound (L.slice t) (fun x => f (t, x)))
    (ht : Timely L f A) :
    LineExtensionBound L f A := by
  refine LineExtensionBound.of_both h ha hn ht fun _ hp v hv => ?_
  have hs := h.time hp
  exact ((hx _ hs).improve_slice h hs ha (fun _ hq => ht.bound h hq)).fare ((h.slice hs).ray hp hv)

theorem HasLineExtensionBound.improve (hf : HasLineExtensionBound L f)
    (h : L.OK) (ha : 0 ≤ A) (ht : Timely L f A) :
    LineExtensionBound L f A :=
  .of_slice h ha hf.ni (fun _ => hf.slice h) ht

theorem LineExtensionBound.cjet_slice {g : X → Y} (hg : LineExtensionBound (L.slice t) g A) (h : L.OK)
    (ht : t ∈ L.clock.dom) (hx : x ∈ (L.slice t).dom) :
    JetBound {v | ‖L.cap t v‖ ≤ 1} g x A :=
  LineExtensionBound.cjet_cap hg (h.slice ht) (h.linear ht) hx

omit [ColFD X] in
theorem LineExtensionBound.slice_of_cjet {g : X → Y} (h : L.OK) (ht : t ∈ L.clock.dom)
    (ha : 0 ≤ A) (hr : RegularOn g (L.slice t).dom)
    (hb : ∀ x ∈ (L.slice t).dom, JetBound {v | ‖L.cap t v‖ ≤ 1} g x A) :
    LineExtensionBound (L.slice t) g A :=
  lineExtensionBound_plate_of_cjet (h.slice ht) (cap_dilates (h.linear ht)) ha hr
    (fun x hx => (hb x hx).mono_set (fun v hv => show ‖L.cap t v‖ ≤ 1 from le_of_lt hv))

/-- Pointwise value bounds over petite displacements pay for all spatial derivatives. -/
theorem HasLineExtensionBound.local_jetNorm (hf : HasLineExtensionBound L f)
    (h : L.OK) (hp : p ∈ L.dom) (ha : 0 ≤ A)
    (hb : ∀ v, ‖L.cap p.1 v‖ < 1 → ‖f (p + (0, v))‖ ≤ A) :
    JetBound {v | ‖L.cap p.1 v‖ ≤ 1} (fun x => f (p.1, x)) p.2 A := by
  have k := h.patch hp
  have ht := h.time hp
  refine (((hf.patch p).slice k ht).improve_slice k ht ha ?_).cjet_slice k ht (h.patch_mem hp)
  intro x hx
  cases p
  simpa using hb _ hx.2.2

/-! ### Joint derivatives -/

theorem LineExtensionBound.dirDerivWithin_space_day (hf : LineExtensionBound (L.day t) f A) (h : L.OK)
    (ht : t ∈ L.clock.dom) (v : X) :
    LineExtensionBound (L.day t) (AsymptoticField.dirDerivWithin univ (0, v) f) (A * ‖L.cap t v‖) :=
  hf.dirDerivWithin_price (h.day ht).sheet (norm_nonneg _) (fun c hc p hp => .inr ⟨by simp,
    show ‖L.cap p.1 (c • v)‖ < 1 by rwa [h.cap_eq ht hp.2, (h.linear ht).map_smul, norm_smul]⟩)

theorem LineExtensionBound.dirDerivWithin_space_mem (hf : LineExtensionBound (L.day t) f A) (h : L.OK)
    (ht : t ∈ L.clock.dom) (hv : ‖L.cap t v‖ ≤ 1) :
    LineExtensionBound (L.day t) (AsymptoticField.dirDerivWithin univ (0, v) f) A :=
  (hf.dirDerivWithin_space_day h ht v).mono (mul_le_of_le_one_right hf.nonneg hv)

theorem LineExtensionBound.dirDerivWithin_time_day (hf : LineExtensionBound (L.day t) f A) (h : L.OK)
    (ht : t ∈ L.clock.dom) (w : 𝓡) :
    LineExtensionBound (L.day t) (AsymptoticField.dirDerivWithin univ (w, 0) f)
      (A * (‖w‖ / L.clock.span t)) := by
  refine hf.dirDerivWithin_price (h.day ht).sheet (div_nonneg (norm_nonneg _) (h.clock.pos ht).le)
    (fun c hc p hp => .inl ⟨by simp, h.clock.small (h.time hp.1) ?_⟩)
  change ‖c • w‖ < L.clock.span p.1
  rwa [← mul_div_assoc, div_lt_one (h.clock.pos ht), ← norm_smul,
    ← h.clock.span_eq ht hp.2] at hc

theorem LineExtensionBound.dot_day (hf : LineExtensionBound (L.day t) f A)
    (h : L.OK) (ht : t ∈ L.clock.dom) :
    LineExtensionBound (L.day t)
      (AsymptoticField.dirDerivWithin univ (1, 0) f) (A / L.clock.span t) := by
  simpa only [norm_one, ← mul_div_assoc, mul_one] using hf.dirDerivWithin_time_day h ht 1

theorem LineExtensionBound.dirDerivWithin_day_mem (hf : LineExtensionBound (L.day t) f A) (h : L.OK)
    (ht : t ∈ L.clock.dom) {u} (hu : u ∈ L.dirs t) :
    LineExtensionBound (L.day t) (AsymptoticField.dirDerivWithin univ u f) A := by
  have gw := (hf.dirDerivWithin_time_day h ht u.1).mono (mul_le_of_le_one_right hf.nonneg
    ((div_le_one (h.clock.pos ht)).mpr hu.1))
  refine (gw.add_same (hf.dirDerivWithin_space_mem h ht hu.2)).congr fun _ _ => ?_
  simp [← dirDerivWithin_add_dir]

theorem LineExtensionBound.cds_day (hf : LineExtensionBound (L.day t) f A)
    (h : L.OK) (ht : t ∈ L.clock.dom)
    {vs} (hv : ∀ u ∈ vs, u ∈ L.dirs t) :
    LineExtensionBound (L.day t) (AsymptoticField.cds univ vs f) A :=
  hf.cds_of hv fun _ hg _ => hg.dirDerivWithin_day_mem h ht

theorem LineExtensionBound.cjet_day (hf : LineExtensionBound (L.day t) f A) (h : L.OK)
    (ht : t ∈ L.clock.dom) (hp : p ∈ (L.day t).dom) :
    JetBound (L.dirs t) f p A :=
  hf.cjet_of (h.day ht).sheet hp (fun _ hg _ => hg.dirDerivWithin_day_mem h ht)

theorem LineExtensionBound.cjet_ledger (hf : LineExtensionBound L f A) (h : L.OK) (hp : p ∈ L.dom) :
    JetBound (L.dirs p.1) f p A :=
  (hf.day _).cjet_day h (h.time hp) (h.day_mem hp)

theorem HasLineExtensionBound.cjet_day (hf : HasLineExtensionBound (L.day t) f)
    (h : L.OK) (ht : t ∈ L.clock.dom)
    (hb : ∀ p ∈ (L.day t).dom, ‖f p‖ ≤ A) (hp : p ∈ (L.day t).dom) :
    JetBound (L.dirs t) f p A :=
  (hf.reg (h.day ht).sheet).interp (h.day ht).open_dom Subset.rfl (h.thick_day ht).step
    (fun _ => hf.loan.cjet_day h ht) hb _ hp

omit [ModelVectorSpace X X₀] [ColFD X] in
theorem HasLineExtensionBound.time_narrow (hf : HasLineExtensionBound L f) (h : L.OK) (hp : p ∈ L.dom)
    (hb : ∀ s ∈ (L.clock.page p.1).dom, ‖f (s, p.2)‖ ≤ A)
    (hw : ‖w‖ < L.clock.span p.1) :
    Fare (fun a => f (p.1 + a * w, p.2)) A :=
  (hf.loan.time_page h hp).filed.fare_narrow h.clock (h.time hp) hb hw

/-! ### Time derivative -/

theorem HasLineExtensionBound.hasDerivAt (hf : HasLineExtensionBound L f)
    (h : L.OK) (hp : p ∈ L.dom) :
    HasDerivAt (fun s => f (s, p.2)) (AsymptoticField.dirDerivWithin univ (1, 0) f p) p.1 :=
  hasDerivAt_dirDerivWithin_left (hf.loan.diff h.sheet hp)

omit [ModelVectorSpace X X₀] [ColFD X] in
/-- Primitive: local temporal price transfer. -/
theorem Timely.prim (ht : Timely L f A) (h : L.OK) (hn : NearlyInternalOn g L.dom)
    (hd : ∀ p ∈ L.dom, HasDerivAt (fun s => g (s, p.2)) (f p) p.1)
    (hv : ∀ p ∈ L.dom, ‖g p‖ ≤ B) (hb : ∀ p ∈ L.dom, L.clock.span p.1 * A ≤ B) :
    Timely L g B := by
  intro p hp w hw
  have hg : NearlyInternalOn (fun s => g (s, p.2)) {s | (s, p.2) ∈ L.dom} :=
    hn.comp (NearlyInternalOn.id.prod (.const _)) (fun _ hs => hs)
  refine ((ht p hp w hw).fare_prim_width hg (fun _ hs => hd _ hs) (fun _ ha =>
    h.time_mem hp (h.clock.same_slit (h.time hp) hw ha))).mono (max_le (hv p hp) ?_)
  exact (mul_le_mul_of_nonneg_right (h.clock.norm_le (h.time hp) hw)
    (ht p hp w hw).nonneg).trans (hb p hp)

theorem HasLineExtensionBound.lineExtensionBound_of_dot (hf : HasLineExtensionBound L f) (h : L.OK)
    (hd : LineExtensionBound L (AsymptoticField.dirDerivWithin univ (1, 0) f) A)
    (ha : 0 ≤ B) (hv : ∀ p ∈ L.dom, ‖f p‖ ≤ B) (hb : ∀ p ∈ L.dom, L.clock.span p.1 * A ≤ B) :
    LineExtensionBound L f B :=
  hf.improve h ha ((hd.timely h).prim h hf.ni (fun _ => hf.hasDerivAt h) hv hb)

theorem HasLineExtensionBound.day_of_dot (hf : HasLineExtensionBound (L.day t) f)
    (h : L.OK) (ht : t ∈ L.clock.dom)
    (hd : LineExtensionBound (L.day t) (AsymptoticField.dirDerivWithin univ (1, 0) f) A)
    (hv : ∀ p ∈ (L.day t).dom, ‖f p‖ ≤ B) (hb : L.clock.span t * A ≤ B) :
    LineExtensionBound (L.day t) f B := by
  refine hf.lineExtensionBound_of_dot (h.day ht) hd
    ((mul_nonneg (h.clock.pos ht).le hd.nonneg).trans hb)
    hv fun p hp => ?_
  change L.clock.span p.1 * _ ≤ _
  rwa [h.clock.span_eq ht hp.2]

/-- To admit a primitive, spatial admissibility and a value bound suffice. -/
theorem HasLineExtensionBound.prim (hf : HasLineExtensionBound L f)
    (h : L.OK) (hn : NearlyInternalOn g L.dom)
    (hd : ∀ p ∈ L.dom, HasDerivAt (fun s => g (s, p.2)) (f p) p.1)
    (hv : ∀ p ∈ L.dom, ‖g p‖ ≤ B)
    (hx : ∀ t ∈ L.clock.dom, HasLineExtensionBound (L.slice t) (fun x => g (t, x))) :
    HasLineExtensionBound L g := by
  obtain ⟨R, hR⟩ := h.clock.upper
  obtain ⟨A, ha⟩ := hf
  refine ⟨max 0 (max B (R * A)), ?_⟩
  exact LineExtensionBound.of_slice h (le_max_left ..) hn hx ((ha.timely h).prim h hn hd
    (fun p hp => le_max_of_le_right (le_max_of_le_left (hv p hp)))
    (fun p hp => le_max_of_le_right (le_max_of_le_right
      (mul_le_mul_of_nonneg_right (hR _ (h.time hp)) ha.nonneg))))

end

/-!
## Composition of Loans by small perturbations

Use `Carries` to pull Loans along maps. It includes no NI
condition on the map itself. `Nudge` is a direction of cost 1.

The main lemma: Given a base map that `Carries`, we can modify
it by any small Loan in nudge directions, normalized by
a linear placement.
-/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Map of sheets allowing cost-free pullback. -/
structure Carries (S : Sheet X) (T : Sheet Y) (φ : X → Y) : Prop where
  maps : MapsTo φ S.dom T.dom
  pull {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [ColFD Z]
    {f : Y → Z} {A : ℝ} : LineExtensionBound T f A → LineExtensionBound S (fun x => f (φ x)) A

/-- Alternative map; pullback difference costs at most factor r. -/
structure Offset (S : Sheet X) (T : Sheet Y) (φ ψ : X → Y) (r : ℝ) : Prop where
  maps : MapsTo ψ S.dom T.dom
  diff {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [ColFD Z]
    {f : Y → Z} {A : ℝ} : LineExtensionBound T f A →
      LineExtensionBound S (fun x => f (ψ x) - f (φ x)) (A * r)

/-- We can differentiate in direction v at no cost, and small movements stay inside.
This makes arbitrary small shifts along v affordable (Taylor). -/
structure Nudge (T : Sheet Y) (v : Y) : Prop where
  isOpen : IsOpen T.dom
  move : ∀ y ∈ T.dom, ∀ a : 𝓡, ‖a‖ < 1 → y + a • v ∈ T.dom
  prop {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [ColFD Z]
    {f : Y → Z} {A : ℝ} : LineExtensionBound T f A → RegularOn f T.dom ∧
      LineExtensionBound T (dirDerivWithin univ v f) A

variable {S : Sheet X} {T : Sheet Y} {φ ψ χ : X → Y} {r : ℝ} {v : Y}

theorem Carries.id (S : Sheet X) : Carries S S (fun x => x) :=
  ⟨fun _ hx => hx, fun hf => hf⟩

theorem Sheet.Maps.carries (h : S.Maps T φ) : Carries S T φ :=
  ⟨h.maps, fun hf => hf.comp h⟩

theorem Sheet.Sub.carries {U : Sheet X} (h : S.Sub U) : Carries S U (fun x => x) :=
  ⟨h.dom, fun hf => hf.restrict h⟩

theorem Carries.congr (h : Carries S T φ) (he : EqOn ψ φ S.dom) : Carries S T ψ :=
  ⟨fun _ hx => (he hx).symm ▸ h.maps hx, fun hf =>
    (h.pull hf).congr (fun _ hx => congrArg _ (he hx))⟩

theorem Offset.carries (h : Offset S T φ ψ r) (hb : Carries S T φ) (hr : r ≤ 1) :
    Carries S T ψ :=
  ⟨h.maps, fun hf => (((h.diff hf).mono (mul_le_of_le_one_right hf.nonneg hr)).add_same
    (hb.pull hf)).congr fun _ _ => (sub_add_cancel ..).symm⟩

theorem Offset.trans (h : Offset S T φ ψ r) (k : Offset S T ψ χ r) : Offset S T φ χ r :=
  ⟨k.maps, fun hf => ((k.diff hf).add_same (h.diff hf)).congr fun _ _ =>
    (sub_add_sub_cancel ..).symm⟩

theorem Offset.congr (h : Offset S T φ ψ r) (he : EqOn χ ψ S.dom) : Offset S T φ χ r :=
  ⟨fun _ hx => (he hx).symm ▸ h.maps hx, fun hf =>
    (h.diff hf).congr fun _ hx => by simp only [he hx]⟩

theorem Ray.carries {y : Y} (h : Ray T y v) : Carries solo T (fun t => y + t • v) :=
  ⟨fun _ ht => h.stays _ ht, fun hf => hf.fare h⟩

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

theorem Carries.comp {U : Sheet Z} {g : Y → Z} (hg : Carries T U g)
    (h : Carries S T φ) : Carries S U (fun x => g (φ x)) :=
  ⟨fun _ hx => hg.maps (h.maps hx), fun hf => h.pull (hg.pull hf)⟩

section
variable [ModelVectorSpace Z Z₀] [ColFD Z] {f : Y → Z} {A : ℝ}

theorem Nudge.repeat (h : Nudge T v) (hf : LineExtensionBound T f A) (n : ℕ) :
    LineExtensionBound T (cds univ (List.replicate n v) f) A := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [List.replicate_succ]; exact (h.prop ih).2

private theorem offset_diff [ModelVectorSpace Y Y₀]
    (h : Nudge T v) (hb : Carries S T φ) {g : X → 𝓡} (hg : LineExtensionBound S g r) (hr : r < 1)
    (hf : LineExtensionBound T f A) :
    LineExtensionBound S (fun x => f (φ x + g x • v) - f (φ x)) (A * r) := by
  refine LineExtensionBound.of_approx fun ε he => ?_
  obtain ⟨_ | n, hn, hpow⟩ := exists_power_small hg.nonneg hr A he
  · exact (lt_irrefl _ hn).elim
  let a (k : ℕ) (x) := (g x ^ k / k.factorial) • cds univ (List.replicate k v) f (φ x)
  refine ⟨fun x => ∑ k ∈ Finset.range n, a (k + 1) x, ?_, ?_⟩
  · refine (LineExtensionBound.sum (mul_nonneg hf.nonneg hg.nonneg) ?_).mono
      (le_add_of_nonneg_right he.le)
    intro k hk
    simp only [a, div_eq_mul_inv]
    refine (((hg.pow _).mul (.const _ _)).smul (hb.pull (h.repeat hf _))).mono ?_
    rw [norm_factorial_inv, mul_one, mul_comm A, pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hg.nonneg (pow_le_one₀ hg.nonneg hr.le)) hf.nonneg
  · intro x hx
    have seg := fun s hs => h.move _ (hb.maps hx) s
      ((dc_norm_step hs).trans_lt ((hg.bound hx).trans_lt hr))
    have ht := (h.prop hf).1.taylor_le_open h.isOpen (n + 1) seg
      (fun _ hs => (h.repeat hf _).bound (seg _ hs))
    change ‖_ - ∑ k ∈ Finset.range (n + 1), a k x‖ ≤ _ at ht
    have a0 : a 0 x = f (φ x) := by simp [a, cds_nil]
    rw [Finset.sum_range_succ', a0, add_comm _ (f (φ x)), ← sub_sub] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hg.bound hx) _) hf.nonneg).trans hpow)

end

variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] [ColFD Z]

theorem Nudge.offset (h : Nudge T v) (hb : Carries S T φ)
    {g : X → 𝓡} (hg : LineExtensionBound S g r) (hr : r < 1) :
    Offset S T φ (fun x => φ x + g x • v) r :=
  ⟨fun _ hx => h.move _ (hb.maps hx) _ ((hg.bound hx).trans_lt hr),
    fun hf => offset_diff h hb hg hr hf⟩

/-- Place a vector perturbation with a linear map sending unit vectors
into nudge directions of the target. The result `Offset` estimates differences
and allows obtaining `Carries` again. -/
theorem Carries.offset (hb : Carries S T φ) {k : Z → Y} (hk : IsLinearMap 𝓡 k)
    (hv : ∀ z, ‖z‖ ≤ 1 → Nudge T (k z)) {g : X → Z} (hg : LineExtensionBound S g r) (hr : r < 1) :
    Offset S T φ (fun x => φ x + k (g x)) r := by
  -- Decompose the displacement by resolving the identity of Z. Uniformly in
  -- the initial carrying map so that we can compose successive perturbations.
  refine resolve_moving (F := fun _ => k) (f := g)
    (fun a => ∀ φ, Carries S T φ → Offset S T φ (fun x => φ x + a x) r)
    (fun _ => hk) ?_ ?_ φ hb
  · intro _ _ a b ψ hψ
    have h := a ψ hψ
    exact (h.trans (b _ (h.carries hψ hr.le))).congr fun _ _ => (add_assoc ..).symm
  · intro z hz l hl ψ hψ
    have a := (hg.clm l).mono (mul_le_of_le_one_left hg.nonneg hl)
    exact (hv z hz).offset hψ a hr

variable [ColFD Y]

theorem Sheet.OK.nudge (h : T.OK)
    (hv : ∀ c : 𝓡, ‖c‖ < 1 → ∀ y ∈ T.dom, c • v ∈ T.dir y) : Nudge T v where
  isOpen := h.open_dom
  move y hy a ha := by
    obtain ⟨c, hc, hca⟩ := exists_dilator ha
    have hs := slit_of_norm_lt (x := c⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
    have hca' : ‖c * a‖ < 1 := (norm_mul ..).trans_lt hca
    simpa [← smul_assoc, ← mul_assoc, show c ≠ 0 from norm_pos_iff.mp (zero_lt_one.trans hc)] using
      (h.move hy (hv _ hca' y hy) _ hs).1
  prop hf := ⟨hf.reg h, (hf.dirDerivWithin_price h zero_le_one
    (fun c hc => hv c (by simpa using hc))).mono
    (by simp)⟩

variable {L : Ledger Y} {t : 𝓡}

theorem Ledger.OK.nudge_day (h : L.OK) (ht : t ∈ L.clock.dom) {u} (hu : u ∈ L.dirs t) :
    Nudge (L.day t).sheet u where
  isOpen := (h.day ht).open_dom
  move _ hy _ ha := h.thick_day ht _ hy _ hu _ ha
  prop hf := ⟨hf.reg (h.day ht).sheet, hf.dirDerivWithin_day_mem h ht hu⟩

section
omit [Model Y Y₀] [ModelVectorSpace Y Y₀]

namespace Ledger.OK

omit [ColFD Y] in
theorem cap_inj (h : L.OK) (ht : t ∈ L.clock.dom) : Function.Injective (L.cap t) :=
  fun _ _ he => by
    obtain ⟨C, hC⟩ := h.lower
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine (hC _ ht _).trans ?_
    rw [(h.linear ht).map_sub, he, sub_self, norm_zero, mul_zero]

/-- Cap as linear isomorphism. -/
def capEquiv (h : L.OK) (ht : t ∈ L.clock.dom) : Y ≃ₗ[𝓡] Y :=
  LinearEquiv.ofBijective (IsLinearMap.mk' _ (h.linear ht))
    ⟨h.cap_inj ht, LinearMap.injective_iff_surjective.mp (h.cap_inj ht)⟩

theorem cap_symm (h : L.OK) (ht : t ∈ L.clock.dom) (y : Y) :
    L.cap t ((h.capEquiv ht).symm y) = y :=
  (h.capEquiv ht).apply_symm_apply y

end Ledger.OK
end

theorem Carries.offset_day {φ : X → 𝓡 × Y} (hb : Carries S (L.day t) φ)
    (h : L.OK) (ht : t ∈ L.clock.dom) {g : X → Y}
    (hg : LineExtensionBound S (fun x => L.cap t (g x)) r) (hr : r < 1) :
    Offset S (L.day t) φ (fun x => ((φ x).1, (φ x).2 + g x)) r := by
  have hk : IsLinearMap 𝓡 (fun y => ((0 : 𝓡), (h.capEquiv ht).symm y)) :=
    ⟨by intros; ext <;> simp, by intros; ext <;> simp⟩
  refine (hb.offset hk (fun y hy => h.nudge_day ht
    ⟨by simpa using (h.clock.pos ht).le, by simpa only [h.cap_symm]⟩) hg hr).congr ?_
  intro x _
  have e : (h.capEquiv ht).symm (L.cap t (g x)) = g x :=
    (h.capEquiv ht).symm_apply_apply _
  ext <;> simp [e]

theorem Carries.shift_day {φ : X → 𝓡 × Y} (hb : Carries S (L.day t) φ)
    (h : L.OK) (ht : t ∈ L.clock.dom) {g : X → Y}
    (hg : LineExtensionBound S (fun x => L.cap t (g x)) r) (hr : r < 1) :
    Carries S (L.day t) (fun x => ((φ x).1, (φ x).2 + g x)) :=
  (hb.offset_day h ht hg hr).carries hb hr.le

theorem LineExtensionBound.shift_day {f : 𝓡 × Y → Z} {A : ℝ} (hf : LineExtensionBound (L.day t) f A)
    (h : L.OK) (ht : t ∈ L.clock.dom) {g : 𝓡 × Y → Y}
    (hg : LineExtensionBound (L.day t).sheet (fun p => L.cap t (g p)) r) (hr : r < 1) :
    LineExtensionBound (L.day t).sheet (fun p => f (p.1, p.2 + g p)) A :=
  ((Carries.id (L.day t).sheet).shift_day h ht hg hr).pull hf

theorem LineExtensionBound.shift_day_sub {f : 𝓡 × Y → Z}
    {A : ℝ} (hf : LineExtensionBound (L.day t) f A)
    (h : L.OK) (ht : t ∈ L.clock.dom) {g : 𝓡 × Y → Y}
    (hg : LineExtensionBound (L.day t).sheet (fun p => L.cap t (g p)) r) (hr : r < 1) :
    LineExtensionBound (L.day t).sheet (fun p => f (p.1, p.2 + g p) - f p) (A * r) :=
  ((Carries.id (L.day t).sheet).offset_day h ht hg hr).diff hf

theorem Ledger.OK.carries_shift (h : L.OK) {g : 𝓡 × Y → Y} (hn : NearlyInternalOn g L.dom)
    (hg : ∀ t ∈ L.clock.dom, ∃ r < 1, LineExtensionBound (L.day t).sheet (fun p => L.cap t (g p)) r) :
    Carries L.sheet L (fun p => (p.1, p.2 + g p)) := by
  have hm : MapsTo (fun p => (p.1, p.2 + g p)) L.dom L.dom := by
    intro p hp
    obtain ⟨_, hr, ha⟩ := hg _ (h.time hp)
    exact h.add_mem hp ((ha.bound (h.day_mem hp)).trans_lt hr)
  exact ⟨hm, fun hf => LineExtensionBound.of_days h hf.nonneg
    (hf.ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add hn)) hm)
    (fun t ht => let ⟨_, hr, ha⟩ := hg t ht; (hf.day t).shift_day h ht ha hr)⟩

theorem LineExtensionBound.time_fare_shift {f : 𝓡 × Y → Z}
    {A : ℝ} (hf : LineExtensionBound (L.day t) f A)
    (h : L.OK) {y : Y} (hp : (t, y) ∈ L.dom) {w} (hw : w ∈ L.clock.width t)
    {g : 𝓡 → Y} (hg : Fare (fun a => L.cap t (g a)) r) (hr : r < 1) :
    Fare (fun a => f (t + a * w, y + g a)) A := by
  have ht : t ∈ L.clock.dom := h.time hp
  simpa using (((h.day ht).time_ray (h.day_mem hp) hw).carries.shift_day h ht hg hr).pull hf

omit [ModelVectorSpace Y Y₀] [ColFD Y] in
theorem Carries.of_rays (hn : NearlyInternalOn φ S.dom)
    (hb : ∀ ⦃x v⦄, Ray S x v → Carries solo T (fun a => φ (x + a • v))) :
    Carries S T φ :=
  have hm : MapsTo φ S.dom T.dom := fun _ hx => by simpa using (hb (Ray.zero hx)).maps zero_mem_slit
  ⟨hm, fun hf => LineExtensionBound.mk' hf.nonneg (hf.ni.comp hn hm) fun _ _ hr => (hb hr).pull hf⟩

end

end AsymptoticField.MovingDomain

end

end OAI.Analysis
