module

public import OAI.NumberTheory.BSD.C07.Pair.BoxLaw
public import OAI.NumberTheory.BSD.C07.Pair.Base
public import OAI.NumberTheory.BSD.Prob.Label.Cell

/-!
# Band stability

Under the subbox law, there are projections for all binary splits on log-frequency.
A stable cut splits along each such decomposition. Its length has a Lipschitz CDF.
Moreover, the slot cuts can all be expressed as intersections of these projections'
images with the age filtration.
-/

@[expose] public section
noncomputable section

open Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

/-- Restriction to the whole band and an age prefix (clamped). -/
def ageCut {L : Type*} [Bot L] (B : Box) (slot : Box → L) (u : ℝ) : L :=
  if hu : 0 < u then slot ⟨B.band, min B.h u, lt_min B.pos hu⟩ else ⊥

section
variable {L : Type*} [Bot L] {B : Box} {slot : Box → L} {u : ℝ}

theorem ageCut_of_nonpos (hu : u ≤ 0) : ageCut B slot u = ⊥ :=
  dite_eq_right hu.not_gt

@[simp] theorem ageCut_zero : ageCut B slot 0 = ⊥ :=
  ageCut_of_nonpos le_rfl

theorem ageCut_of_le (hu : 0 < u) (hu' : u ≤ B.h) :
    ageCut B slot u = slot ⟨B.band, u, hu⟩ := by
  rw [ageCut, dite_eq_left hu]
  exact congrArg slot (Box.ext rfl (min_eq_right hu'))

@[simp] theorem ageCut_height : ageCut B slot B.h = slot B :=
  ageCut_of_le B.pos le_rfl

end

variable {L : Type*} [RankLat L] {B b c l r : Box} {slot : Box → L}
  {x y : L} {u t : ℝ}

namespace BoxLaw

variable (hs : BoxLaw B slot)
include hs

theorem ageCut_mono : Monotone (ageCut B slot) := by
  intro u v huv
  rcases le_or_gt u 0 with hu | hu
  · rw [ageCut_of_nonpos hu]
    exact bot_le
  rw [ageCut, ageCut, dite_eq_left hu, dite_eq_left (hu.trans_le huv)]
  exact hs.mono ⟨le_rfl, min_le_min_left _ huv⟩ ⟨le_rfl, min_le_left _ _⟩

theorem len_ageCut (u : ℝ) :
    len (ageCut B slot u) = total L * (min B.h (max u 0) / B.h) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ageCut_of_nonpos hu, len_bot, max_eq_right hu, min_eq_right B.pos.le,
      zero_div, mul_zero]
  rw [ageCut, dite_eq_left hu, hs.law, max_eq_left hu.le, Box.m, Box.m]
  · dsimp only
    rw [mul_div_mul_right _ _ B.band.ell_pos.ne']
  · exact ⟨le_rfl, min_le_left _ _⟩

/-- Age filtration. -/
def age : C07.Age L :=
  ⟨B.h, B.pos, ageCut B slot, hs.ageCut_mono, hs.len_ageCut⟩

@[simp] theorem age_height : hs.age.height = B.h := rfl
@[simp] theorem age_boxlet : hs.age.boxlet = ageCut B slot := rfl

theorem slot_le_ageCut (hb : b ≤ B) : slot b ≤ ageCut B slot b.h := by
  rw [ageCut_of_le b.pos hb.2]
  exact hs.mono ⟨hb.1, le_rfl⟩ ⟨le_rfl, hb.2⟩

theorem sup_slot (hb : b ≤ B) (h : BandPair b l r) : slot l ⊔ slot r = slot b := by
  have hl := h.left_le.trans hb
  have hr := h.right_le.trans hb
  refine eq_of_len_eq (sup_le (hs.mono h.left_le hb) (hs.mono h.right_le hb)) ?_
  have hv := len_val (slot l) (slot r)
  rw [(hs.apart hl hr h.apart).eq_bot, len_bot, zero_add] at hv
  rw [hv, hs.law hl, hs.law hr, hs.law hb, ← mul_add, ← add_div, h.m_add]

end BoxLaw

namespace BandPair

theorem mem (h : BandPair B l r) : l.band.hi ∈ B.band.Ioo :=
  ⟨h.left ▸ l.band.lt, by rw [h.seam, ← h.right]; exact r.band.lt⟩

def west (B : Box) (t : ℝ) (h : t ∈ B.band.Ioo) : Box :=
  ⟨⟨_, _, h.1, (sub_le_sub_right h.2.le _).trans B.band.short⟩, B.h, B.pos⟩

def east (B : Box) (t : ℝ) (h : t ∈ B.band.Ioo) : Box :=
  ⟨⟨_, _, h.2, (sub_le_sub_left h.1.le _).trans B.band.short⟩, B.h, B.pos⟩

theorem west_east (h : t ∈ B.band.Ioo) : BandPair B (west B t h) (east B t h) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem exists_at (h : t ∈ B.band.Ioo) :
    ∃ l r, BandPair B l r ∧ t = l.band.hi :=
  ⟨_, _, west_east h, rfl⟩

end BandPair

theorem freq_trichotomy (B : Box) (t : ℝ) :
    t ≤ B.band.lo ∨ B.band.hi ≤ t ∨ ∃ l r, BandPair B l r ∧ t = l.band.hi := by
  rcases le_or_gt t B.band.lo with h | h
  · exact .inl h
  rcases le_or_gt B.band.hi t with k | k
  · exact .inr (.inl k)
  exact .inr (.inr (BandPair.exists_at ⟨h, k⟩))

open Classical in
/-- Split at a log-frequency; `yes` for the lower frequencies. -/
def freqCell (B : Box) (slot : Box → L) (t : ℝ) : Cell L :=
  if t ≤ B.band.lo then ⊥ else
    if h : t ∈ B.band.Ioo then
      Cell.split (slot (BandPair.west B t h)) (slot (BandPair.east B t h))
    else ⊤

theorem freqCell_of_le (h : t ≤ B.band.lo) : freqCell B slot t = ⊥ :=
  ite_eq_left h

theorem freqCell_of_ge (h : B.band.hi ≤ t) : freqCell B slot t = ⊤ := by
  rw [freqCell, ite_eq_right (B.band.lt.trans_le h).not_ge, dite_eq_right (fun k => h.not_gt k.2)]

@[simp] theorem freqCell_lo : freqCell B slot B.band.lo = ⊥ :=
  freqCell_of_le le_rfl

@[simp] theorem freqCell_hi : freqCell B slot B.band.hi = ⊤ :=
  freqCell_of_ge le_rfl

theorem BandPair.freqCell_eq (h : BandPair B l r) :
    freqCell B slot l.band.hi = Cell.split (slot l) (slot r) := by
  rw [freqCell, ite_eq_right h.mem.1.not_ge, dite_eq_left h.mem]
  have e₁ : BandPair.west B l.band.hi h.mem = l :=
    Box.ext (Band.ext h.left.symm rfl) h.height_left.symm
  have e₂ : BandPair.east B l.band.hi h.mem = r :=
    Box.ext (Band.ext h.seam h.right.symm) h.height_right.symm
  rw [e₁, e₂]

namespace BoxLaw

variable (hs : BoxLaw B slot)
include hs

theorem freqCell_yes (h : BandPair B l r) :
    (freqCell B slot l.band.hi).yes = slot l := by
  rw [h.freqCell_eq]
  exact Cell.yes_split (h.isCompl hs)

theorem freqCell_no (h : BandPair B l r) :
    (freqCell B slot l.band.hi).no = slot r := by
  rw [h.freqCell_eq]
  exact Cell.no_split (h.isCompl hs)

theorem slot_le_freqCell_yes (hb : b ≤ B) (ht : b.band.hi ≤ t) :
    slot b ≤ (freqCell B slot t).yes := by
  rcases freq_trichotomy B t with h | h | ⟨l, r, h, rfl⟩
  · exact (b.band.lt.not_ge (ht.trans (h.trans hb.1.1))).elim
  · rw [freqCell_of_ge h]; exact le_top
  · rw [hs.freqCell_yes h]
    exact hs.mono ⟨⟨h.left.le.trans hb.1.1, ht⟩, hb.2.trans h.height_left.ge⟩ h.left_le

theorem slot_le_freqCell_no (hb : b ≤ B) (ht : t ≤ b.band.lo) :
    slot b ≤ (freqCell B slot t).no := by
  rcases freq_trichotomy B t with h | h | ⟨l, r, h, rfl⟩
  · rw [freqCell_of_le h]; exact le_top
  · exact (b.band.lt.not_ge (hb.1.2.trans (h.trans ht))).elim
  · rw [hs.freqCell_no h]
    exact hs.mono
      ⟨⟨h.seam.ge.trans ht, hb.1.2.trans h.right.ge⟩, hb.2.trans h.height_right.ge⟩ h.right_le

theorem freqCell_mono : Monotone (freqCell B slot) := by
  intro s t h
  constructor
  · rcases freq_trichotomy B s with k | k | ⟨l, r, k, rfl⟩
    · rw [freqCell_of_le k]; exact bot_le
    · rw [freqCell_of_ge (k.trans h)]; exact le_top
    · rw [hs.freqCell_yes k]
      exact hs.slot_le_freqCell_yes k.left_le h
  · rcases freq_trichotomy B t with k | k | ⟨l, r, k, rfl⟩
    · rw [freqCell_of_le (h.trans k)]; exact le_top
    · rw [freqCell_of_ge k]; exact bot_le
    · rw [hs.freqCell_no k]
      exact hs.slot_le_freqCell_no k.right_le (h.trans k.seam.le)

theorem freqCell_comm (s t : ℝ) : (freqCell B slot s).Comm (freqCell B slot t) := by
  rcases le_total s t with h | h
  · exact Cell.comm_of_le (hs.freqCell_mono h)
  · exact (Cell.comm_of_le (hs.freqCell_mono h)).symm

theorem bandStable_iff :
    BandStable B slot x ↔ ∀ t, (freqCell B slot t).Preserves x := by
  constructor
  · intro hx t
    rcases freq_trichotomy B t with h | h | ⟨l, r, h, rfl⟩
    · rw [freqCell_of_le h]; exact Cell.bot_preserves _
    · rw [freqCell_of_ge h]; exact Cell.top_preserves _
    · rw [Cell.Preserves, hs.freqCell_yes h, hs.freqCell_no h]
      exact hx l r h
  · intro hx l r h
    rw [← hs.freqCell_yes h, ← hs.freqCell_no h]
    exact hx _

theorem bandStable_slot (hb : b ≤ B) : BandStable B slot (slot b) := by
  rw [hs.bandStable_iff]
  intro t
  rcases freq_trichotomy b t with h | h | ⟨l, r, h, rfl⟩
  · exact Cell.preserves_of_le_no (hs.slot_le_freqCell_no hb h)
  · exact Cell.preserves_of_le_yes (hs.slot_le_freqCell_yes hb h)
  · rw [← hs.sup_slot hb h]
    exact Cell.preserves_sup (hs.slot_le_freqCell_yes (h.left_le.trans hb) le_rfl)
      (hs.slot_le_freqCell_no (h.right_le.trans hb) h.seam.le)

theorem bandStable_ageCut (u : ℝ) : BandStable B slot (ageCut B slot u) := by
  rw [ageCut]
  split
  · exact hs.bandStable_slot ⟨le_rfl, min_le_left _ _⟩
  · exact bandStable_bot

theorem bandStable_yes (t : ℝ) : BandStable B slot (freqCell B slot t).yes :=
  hs.bandStable_iff.mpr fun s => (hs.freqCell_comm s t).1

theorem bandStable_no (t : ℝ) : BandStable B slot (freqCell B slot t).no :=
  hs.bandStable_iff.mpr fun s => (hs.freqCell_comm s t).2

end BoxLaw

namespace BandStable
variable {ι : Sort*}

theorem iSup {f : ι → L} (h : ∀ i, BandStable B slot (f i)) :
    BandStable B slot (⨆ i, f i) := by
  intro l r hlr
  refine le_antisymm (sup_le inf_le_left inf_le_left) (iSup_le fun i => ?_)
  calc
    f i = _ := (h i l r hlr).symm
    _ ≤ _ := sup_le_sup (inf_le_inf_right _ (le_iSup f i)) (inf_le_inf_right _ (le_iSup f i))

theorem sup (hx : BandStable B slot x) (hy : BandStable B slot y) :
    BandStable B slot (x ⊔ y) := by
  rw [sup_eq_iSup]
  exact BandStable.iSup (Bool.forall_bool.mpr ⟨hy, hx⟩)

theorem finset_sup {α : Type*} {s : Finset α} {f : α → L}
    (h : ∀ i ∈ s, BandStable B slot (f i)) :
    BandStable B slot (s.sup f) := by
  rw [Finset.sup_eq_iSup]
  exact BandStable.iSup fun i => BandStable.iSup (h i)

theorem preserves (hx : BandStable B slot x) (hs : BoxLaw B slot) (t : ℝ) :
    (freqCell B slot t).Preserves x :=
  hs.bandStable_iff.mp hx t

theorem inf (hs : BoxLaw B slot) (hx : BandStable B slot x) (hy : BandStable B slot y) :
    BandStable B slot (x ⊓ y) :=
  hs.bandStable_iff.mpr fun t => (hx.preserves hs t).inf (hy.preserves hs t)

theorem iInf (hs : BoxLaw B slot) {f : ι → L} (h : ∀ i, BandStable B slot (f i)) :
    BandStable B slot (⨅ i, f i) := by
  rw [hs.bandStable_iff]
  intro t
  rw [Cell.preserves_iff_image]
  exact le_iInf fun i =>
    ((freqCell B slot t).image_mono (iInf_le f i)).trans ((h i).preserves hs t).image_le

theorem finset_inf (hs : BoxLaw B slot) {α : Type*} {s : Finset α} {f : α → L}
    (h : ∀ i ∈ s, BandStable B slot (f i)) :
    BandStable B slot (s.inf f) := by
  rw [Finset.inf_eq_iInf]
  exact BandStable.iInf hs fun i => BandStable.iInf hs (h i)

end BandStable

theorem isClosed_bandStable : IsClosed {x | BandStable B slot x} := by
  simp only [BandStable, ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_eq (by fun_prop) continuous_id

/-- Cumulative length along log-frequency. -/
def freqCDF (B : Box) (slot : Box → L) (x : L) (t : ℝ) : ℝ :=
  len (x ⊓ (freqCell B slot t).yes)

@[simp] theorem freqCDF_lo : freqCDF B slot x B.band.lo = 0 := by
  simp [freqCDF]

@[simp] theorem freqCDF_hi : freqCDF B slot x B.band.hi = len x := by
  simp [freqCDF]

namespace BoxLaw

variable (hs : BoxLaw B slot)
include hs

theorem freqCDF_mono (x : L) : Monotone (freqCDF B slot x) :=
  fun _ _ h => len_mono (inf_le_inf_left _ (hs.freqCell_mono h).1)

theorem freqCDF_sub (hx : BandStable B slot x) {s t : ℝ} (hst : s ≤ t) :
    freqCDF B slot x t - freqCDF B slot x s =
      len (x ⊓ (freqCell B slot t).yes ⊓ (freqCell B slot s).no) := by
  have h := ((hx.preserves hs s).inf (hs.freqCell_comm s t).1).len_eq
  rw [inf_assoc x _ (freqCell B slot s).yes,
    inf_eq_right.mpr (hs.freqCell_mono hst).1] at h
  rw [freqCDF, freqCDF, h, add_sub_cancel_left]

theorem freqCDF_slot (hb : b ≤ B) (t : ℝ) :
    freqCDF B slot (slot b) t =
      total L * (b.h * (max b.band.lo (min b.band.hi t) - b.band.lo) / B.m) := by
  unfold freqCDF
  rcases freq_trichotomy b t with h | h | ⟨l, r, h, rfl⟩
  · rw [inf_comm, Cell.disjoint_of_le le_rfl (hs.slot_le_freqCell_no hb h), len_bot,
      max_eq_left ((min_le_right _ _).trans h), sub_self, mul_zero, zero_div, mul_zero]
  · rw [inf_eq_left.mpr (hs.slot_le_freqCell_yes hb h), hs.law hb,
      min_eq_left h, max_eq_right b.band.lt.le]
    rfl
  · rw [min_eq_right h.mem.2.le, max_eq_right h.mem.1.le, ← hs.sup_slot hb h,
      Cell.sup_inf_yes (hs.slot_le_freqCell_yes (h.left_le.trans hb) le_rfl)
        (hs.slot_le_freqCell_no (h.right_le.trans hb) h.seam.le),
      hs.law (h.left_le.trans hb), ← h.left, ← h.height_left]
    rfl

theorem len_freqCell_yes (t : ℝ) :
    len (freqCell B slot t).yes =
      (total L / B.band.ell) * (max B.band.lo (min B.band.hi t) - B.band.lo) := by
  have h := hs.freqCDF_slot le_rfl t
  rw [freqCDF, hs.self, top_inf_eq] at h
  rw [h, Box.m, mul_div_mul_left _ _ B.pos.ne']
  ring

theorem slot_decomp (hb : b ≤ B) :
    slot b = ageCut B slot b.h ⊓ (freqCell B slot b.band.hi).yes ⊓
      (freqCell B slot b.band.lo).no := by
  apply eq_of_len_eq (le_inf (le_inf (hs.slot_le_ageCut hb)
    (hs.slot_le_freqCell_yes hb le_rfl)) (hs.slot_le_freqCell_no hb le_rfl))
  let c : Box := ⟨B.band, b.h, b.pos⟩
  have hc : c ≤ B := ⟨le_rfl, hb.2⟩
  rw [ageCut_of_le b.pos hb.2, ← hs.freqCDF_sub (hs.bandStable_slot hc) b.band.lt.le,
    hs.freqCDF_slot hc, hs.freqCDF_slot hc, hs.law hb]
  dsimp only [c]
  rw [min_eq_right hb.1.2, min_eq_right (b.band.lt.le.trans hb.1.2),
    max_eq_right hb.1.1, max_eq_right (hb.1.1.trans b.band.lt.le), Box.m, Band.ell]
  ring

theorem slot_decomp_full (hb : b ≤ B) (he : b.h = B.h) :
    slot b = (freqCell B slot b.band.hi).yes ⊓ (freqCell B slot b.band.lo).no := by
  rw [hs.slot_decomp hb, he, ageCut_height, hs.self, top_inf_eq]

theorem freqCDF_sub_band (hx : BandStable B slot x) (hb : b ≤ B) (he : b.h = B.h) :
    freqCDF B slot x b.band.hi - freqCDF B slot x b.band.lo = len (x ⊓ slot b) := by
  rw [hs.freqCDF_sub hx b.band.lt.le, hs.slot_decomp_full hb he, inf_assoc]

theorem freqCell_lipschitz :
    LipschitzWith (total L / B.band.ell).toNNReal (freqCell B slot) := by
  refine .of_dist_le_mul fun s t => ?_
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    apply this
    exact le_of_not_ge h
  have hnn := div_nonneg (total_nonneg L) B.band.ell_pos.le
  let clip (t : ℝ) := max B.band.lo (min B.band.hi t)
  have hc : LipschitzWith 1 clip := by
    simpa using (LipschitzWith.const B.band.lo).max
      ((LipschitzWith.const B.band.hi).min (LipschitzWith.id (α := ℝ)))
  rw [(hs.freqCell_comm s t).dist_eq, dist_rank_of_le (hs.freqCell_mono h).1,
    hs.len_freqCell_yes, hs.len_freqCell_yes, ← mul_sub, sub_sub_sub_cancel_right,
    Real.coe_toNNReal _ hnn]
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hnn
  rw [dist_comm, ← Real.dist_eq]
  simpa using hc.dist_le_mul t s

theorem freqCDF_lipschitz (x : L) :
    LipschitzWith (total L / B.band.ell).toNNReal (freqCDF B slot x) := by
  refine .of_dist_le_mul fun s t =>
    le_trans ?_ ((Cell.dist_yes_le ..).trans (hs.freqCell_lipschitz.dist_le_mul s t))
  refine le_trans ?_ (dist_inf_left_le x _ _)
  simpa [freqCDF] using rankLen_lipschitz.dist_le_mul
    (x ⊓ (freqCell B slot s).yes) (x ⊓ (freqCell B slot t).yes)

end BoxLaw

/-- Projection to a band. -/
def bandCell (B : Box) (slot : Box → L) (I : Band) : Cell L :=
  (freqCell B slot I.hi).meet (freqCell B slot I.lo)ᶜ

theorem BandStable.preserves_band (hx : BandStable B slot x) (hs : BoxLaw B slot) (I : Band) :
    (bandCell B slot I).Preserves x :=
  (hx.preserves hs _).meet (hx.preserves hs _).compl (hs.freqCell_comm ..).compl_right

namespace BoxLaw
variable (hs : BoxLaw B slot)
include hs

theorem bandCell_yes (I : Band) :
    (bandCell B slot I).yes = (freqCell B slot I.hi).yes ⊓ (freqCell B slot I.lo).no :=
  (hs.freqCell_comm ..).compl_right.yes_meet

theorem bandCell_no (I : Band) :
    (bandCell B slot I).no = (freqCell B slot I.hi).no ⊔ (freqCell B slot I.lo).yes :=
  (hs.freqCell_comm ..).compl_right.no_meet

theorem slot_eq_bandCell (hb : b ≤ B) (he : b.h = B.h) :
    slot b = (bandCell B slot b.band).yes := by
  rw [hs.bandCell_yes]
  exact hs.slot_decomp_full hb he

theorem sup_inf_slot (hx : BandStable B slot x) (hy : BandStable B slot y)
    (hb : b ≤ B) (he : b.h = B.h) :
    (x ⊔ y) ⊓ slot b = (x ⊓ slot b) ⊔ (y ⊓ slot b) := by
  rw [hs.slot_eq_bandCell hb he]
  exact (hx.preserves_band hs _).sup_inf_yes (hy.preserves_band hs _)

theorem iSup_inf_slot {ι : Sort*} {f : ι → L} (h : ∀ i, BandStable B slot (f i))
    (hb : b ≤ B) (he : b.h = B.h) :
    (⨆ i, f i) ⊓ slot b = ⨆ i, f i ⊓ slot b := by
  rw [hs.slot_eq_bandCell hb he, ← ((BandStable.iSup h).preserves_band hs _).image_eq,
    (bandCell ..).image_gc.l_iSup]
  exact iSup_congr fun i => ((h i).preserves_band hs _).image_eq

theorem slot_inf_slot (hb : b ≤ B) (hc : c ≤ B) (d : Box)
    (h₁ : d.band.lo = max b.band.lo c.band.lo)
    (h₂ : d.band.hi = min b.band.hi c.band.hi)
    (h₃ : d.h = min b.h c.h) :
    slot b ⊓ slot c = slot d := by
  have hdb : d ≤ b :=
    ⟨⟨by simp [h₁], by simp [h₂]⟩, by simp [h₃]⟩
  have hy : Monotone fun t => (freqCell B slot t).yes :=
    fun _ _ h => (hs.freqCell_mono h).1
  have hn : Antitone fun t => (freqCell B slot t).no :=
    fun _ _ h => (hs.freqCell_mono h).2
  rw [hs.slot_decomp hb, hs.slot_decomp hc, hs.slot_decomp (hdb.trans hb),
    h₁, h₂, h₃, hs.ageCut_mono.map_inf, hy.map_inf, hn.map_sup]
  ac_rfl

theorem exists_slot_inf_slot (hb : b ≤ B) (hc : c ≤ B) (h : ¬ b.Apart c) :
    ∃ d ≤ b, d ≤ c ∧ b.Ioc ∩ c.Ioc = d.Ioc ∧ slot b ⊓ slot c = slot d := by
  have h₁ : c.band.lo < b.band.hi := not_le.mp fun k => h (.inl k)
  have h₂ : b.band.lo < c.band.hi := not_le.mp fun k => h (.inr k)
  let d : Box :=
    ⟨⟨max b.band.lo c.band.lo, min b.band.hi c.band.hi,
      max_lt (lt_min b.band.lt h₂) (lt_min h₁ c.band.lt),
      (sub_le_sub (min_le_left ..) (le_max_left ..)).trans b.band.short⟩,
      min b.h c.h, lt_min b.pos c.pos⟩
  refine ⟨d, ⟨⟨le_max_left .., min_le_left ..⟩, min_le_left ..⟩,
    ⟨⟨le_max_right .., min_le_right ..⟩, min_le_right ..⟩,
    ?_, hs.slot_inf_slot hb hc d rfl rfl rfl⟩
  rw [Box.Ioc, Box.Ioc, prod_inter_prod, Band.Ioc, Band.Ioc,
    Ioc_inter_Ioc, Ioc_inter_Ioc, sup_idem]
  rfl

theorem slot_inf_slot_cases (hb : b ≤ B) (hc : c ≤ B) :
    slot b ⊓ slot c = ⊥ ∨ ∃ d ≤ b, d ≤ c ∧ slot b ⊓ slot c = slot d := by
  by_cases h : b.Apart c
  · exact .inl (hs.apart hb hc h).eq_bot
  obtain ⟨d, hd, hd', _, he⟩ := hs.exists_slot_inf_slot hb hc h
  exact .inr ⟨d, hd, hd', he⟩

end BoxLaw

open MeasureTheory

theorem IsBoxMass.inf_slot {μ : Measure (ℝ × ℝ)}
    (h : IsBoxMass B slot x μ) (hs : BoxLaw B slot) (hb : b ≤ B) :
    IsBoxMass B slot (x ⊓ slot b) (μ.restrict b.Ioc) := by
  have := h.finite
  refine ⟨inferInstance, ae_restrict_of_ae h.ae, ?_⟩
  intro c hc
  rw [inf_assoc, Measure.real, Measure.restrict_apply c.measurableSet_Ioc_box, inter_comm]
  by_cases hd : b.Apart c
  · have hempty : b.Ioc ∩ c.Ioc = ∅ := by
      rw [Box.Ioc, Box.Ioc, prod_inter_prod,
        Set.disjoint_iff_inter_eq_empty.mp (Band.disjoint_Ioc.mpr hd), empty_prod]
    rw [hempty, measure_empty, ENNReal.toReal_zero, (hs.apart hb hc hd).eq_bot,
      inf_bot_eq, len_bot]
  · obtain ⟨d, hdb, _, he, he'⟩ := hs.exists_slot_inf_slot hb hc hd
    rw [he, he']
    exact h.law (hdb.trans hb)

end OAI.NumberTheory.BSD
