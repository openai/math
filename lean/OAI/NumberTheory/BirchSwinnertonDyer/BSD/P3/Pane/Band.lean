module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Crop

/-!
# Cropping of bands

Recall we present a one-place band `[a,b)` (say `a ≤ b`) by
the wire on `-a v + b u`, where `u` is the auxiliary place of `v`.
We have evident inclusive functoriality, and two readings,
as `v`-slot and as `u`-slot. Together these give an additive
crop-system structure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Set P2 Rect

variable (v : Place ℚ)
variable {a b c d e f l r : ℝ}

/-- Monotonicity when one nonempty band is included in another. -/
lemma band_mono (h : c ≤ a) (k : a ≤ b) (g : b ≤ d) :
    (band v a b).τ ≤ (band v c d).τ := by
  rw [band_τ, band_τ, max_eq_right k]
  exact add_le_add
    (smul_le_smul_of_nonneg_right (neg_le_neg h) (Pole.atBase_nonneg _))
    (smul_le_smul_of_nonneg_right (g.trans (le_max_right ..)) (Pole.atBase_nonneg _))

lemma below_band (h : c ≤ a) : (band v c d).Below (band v a b).τ :=
  fun x _ => by simpa

lemma blind_band (h : d ≤ a) (k : c ≤ a) : (band v c d).Blind (band v a b).τ :=
  fun x _ => by simp [h, k]

lemma canMove_band (h : c ≤ a) (k : d ≤ b) : (band v a b).CanMove 0 (band v c d) := by
  constructor
  · simp
  · intro x _; simpa
  · intro x _
    simpa using max_le_max h k

/-- The other reading of a band, as a slot at the auxiliary place. -/
abbrev back (a b : ℝ) : Lens Pole where
  top := (band v a b).τ
  depth := (b-a)⁺ • Pole.atBase (aux v)
  nonneg := smul_nonneg (posPart_nonneg _) (Pole.atBase_nonneg _)
  mass_top := by simp

lemma back_top : (back v a b).top = (band v a b).τ := rfl
lemma back_depth : (back v a b).depth = (b-a)⁺ • Pole.atBase (aux v) := rfl

lemma τ_aux (x : PlaceOver (aux v)) : (band v a b).τ x.lab = max a b := by
  simp [band_τ, x.atBase_lab_of_ne (ne_aux v).symm]

lemma fits_back_of_le {p : Pole} (h : ∀ x : PlaceOver (aux v), p x.lab ≤ max c d) :
    (back v c d).Fits p := by
  unfold Lens.Fits
  ext x
  induction x using PlaceOver.lab_cases (aux v) with
  | onLab x =>
    rw [Pole.inf_apply, Pole.posPart_apply, Pole.sub_apply, back_top,
      τ_aux, posPart_eq_zero.mpr (sub_nonpos.mpr (h x))]
    exact inf_eq_left.mpr ((back v c d).nonneg _)
  | off x hx =>
    simp [Pole.atBase_apply, hx]

lemma fits_back (h : max a b ≤ max c d) : (back v c d).Fits (band v a b).τ :=
  fits_back_of_le v (fun _ => by rwa [τ_aux])

lemma blind_back (h : max a b ≤ c) : (back v c d).Blind (band v a b).τ := by
  apply fits_back_of_le
  intro x
  rw [Pole.add_apply, τ_aux, back_depth, Pole.smul_apply, x.atBase_lab, mul_one,
    posPart_def, add_sup]
  exact max_le (by linarith [le_max_right c d]) (by simpa using h.trans (le_max_left c d))

lemma mid_fit : (back v c d).Fits (band v (min a d) (min b d)).τ :=
  fits_back v ((max_le (min_le_right ..) (min_le_right ..)).trans (le_max_right ..))

variable {C : Type*} [Category* C] [Preadditive C]

/-- Crop `[a,b)` to `[c,d)`: read at the band place to shrink the end
(if necessary), then at the auxiliary place to fit the target. -/
def crop (W : Pole ⥤ C) (a b c d : ℝ) :
    (band v a b).obj W ⟶ (band v c d).obj W :=
  (band v (min a d) (min b d)).read W _ ≫ (back v c d).read W _

variable {W : Pole ⥤ C} (hW : Binary 0 W)
include hW

lemma isZero_band (h : b ≤ a) : IsZero ((band v a b).obj W) :=
  hW.zero _ (by simp [h])

lemma duo_band (h : a ≤ b) (k : b ≤ c) :
    Duo (W.go (band_mono v le_rfl h k)) (W.go (band_mono v h k le_rfl)) := by
  let S := band v a b
  let p := (band v a c).τ
  have hp : S.Fits p := (below_band v le_rfl).fits
  have he : p - S.depth = (band v b c).τ := by
    simp only [p, S, band_τ, depth, band_hi, band_lo, max_eq_right h,
      max_eq_right (h.trans k), max_eq_right k]
    abel
  suffices ∀ q, p - S.depth = q → ∀ g : q ≤ p,
      Duo (W.go (band_mono v le_rfl h k)) (W.go g) from this _ he _
  rintro q rfl _
  exact Lens.duo hW hp.lens _

private lemma crop_hit
    (h : a ≤ l) (k : l ≤ r) (t : r ≤ b) (g : c ≤ l) (m : r ≤ d) :
    W.go (band_mono v h k t) ≫ crop v W a b c d = W.go (band_mono v g k m) := by
  have he : min a d ≤ a := min_le_left ..
  rw [crop, go_read_assoc hW (below_band v he).fits,
    read_eq_go hW (band_mono v (he.trans h) k (le_min t m)), Lens.go_read hW (mid_fit v)]
  exact (Lens.go_read hW (back v c d).fits_top (band_mono v g k m)).symm.trans
    (by rw [Lens.read_top hW, Category.comp_id])

private lemma crop_miss
    (h : a ≤ l) (k : l < r) (t : r ≤ b) (disj : Disjoint (Ico l r) (Ico c d)) :
    W.go (band_mono v h k.le t) ≫ crop v W a b c d = 0 := by
  rcases le_or_gt d c with hdc | hcd
  · exact (isZero_band v hW hdc).eq_of_tgt _ _
  have he : min a d ≤ a := min_le_left ..
  rw [crop, go_read_assoc hW (below_band v he).fits]
  have djs : d ≤ l ∨ r ≤ c := by
    simpa [Ico_disjoint_Ico, min_le_iff, le_max_iff, k.not_ge, hcd.not_ge, or_comm]
      using disj
  rcases djs with m | m
  · rw [read_zero hW (blind_band v ((min_le_right b d).trans m) (he.trans h)), zero_comp]
  · rw [read_eq_go hW (band_mono v (he.trans h) k.le (le_min t (m.trans hcd.le))),
      Lens.go_read hW (mid_fit v)]
    exact Lens.read_zero hW (blind_back v (by simpa [max_eq_right k.le]))

lemma band_cut_ext (h : a ≤ b) (k : b ≤ c) {X : C}
    {F G : (band v a c).obj W ⟶ X}
    (h₁ : W.go (band_mono v le_rfl h k) ≫ F = W.go (band_mono v le_rfl h k) ≫ G)
    (h₂ : W.go (band_mono v h k le_rfl) ≫ F = W.go (band_mono v h k le_rfl) ≫ G) :
    F = G := by
  obtain ⟨_, _, d⟩ := duo_band v hW h k
  rw [← Category.id_comp F, ← Category.id_comp G, ← d.total, Preadditive.add_comp,
    Preadditive.add_comp]
  simp only [Category.assoc, h₁, h₂]

/-- Detect arrows out of a band on subintervals respecting a list of cuts. -/
lemma band_ext (cuts : List ℝ) {X : C} {F G : (band v a b).obj W ⟶ X}
    (eqn : ∀ l r (h : a ≤ l) (k : l < r) (t : r ≤ b),
      (∀ x ∈ cuts, x ≤ l ∨ r ≤ x) →
      W.go (band_mono v h k.le t) ≫ F = W.go (band_mono v h k.le t) ≫ G) :
    F = G := by
  induction cuts with
  | nil =>
    rcases le_or_gt b a with h | h
    · exact (isZero_band v hW h).eq_of_src _ _
    · simpa using eqn a b le_rfl h le_rfl (by simp)
  | cons c cuts ih =>
    apply ih
    intro l r h k t avoid
    by_cases cut : c ≤ l ∨ r ≤ c
    · exact eqn l r h k t (List.forall_mem_cons.mpr ⟨cut, avoid⟩)
    push Not at cut
    apply band_cut_ext v hW cut.1.le cut.2.le
    · rw [W.go_go_assoc, W.go_go_assoc]
      exact eqn _ _ h cut.1 (cut.2.le.trans t) (List.forall_mem_cons.mpr
        ⟨.inr le_rfl, fun x hx => (avoid x hx).imp_right (cut.2.le.trans ·)⟩)
    · rw [W.go_go_assoc, W.go_go_assoc]
      exact eqn _ _ (h.trans cut.1.le) cut.2 t (List.forall_mem_cons.mpr
        ⟨.inl le_rfl, fun x hx => (avoid x hx).imp_left (·.trans cut.1.le)⟩)

lemma crop_go (h : c ≤ a) (k : a ≤ b) (g : b ≤ d) :
    crop v W a b c d = W.go (band_mono v h k g) := by
  simpa using crop_hit v hW le_rfl k le_rfl h g

lemma crop_id (a b : ℝ) : crop v W a b a b = 𝟙 _ := by
  rcases le_total b a with h | h
  · exact (isZero_band v hW h).eq_of_src _ _
  · rw [crop_go v hW le_rfl h le_rfl, W.go_refl]

lemma crop_zero (disj : Disjoint (Ico a b) (Ico c d)) : crop v W a b c d = 0 := by
  rcases le_or_gt b a with h | h
  · exact (isZero_band v hW h).eq_of_src _ _
  · simpa using crop_miss v hW le_rfl h le_rfl disj

omit hW in
private lemma cut_dichotomy (hc : c ≤ l ∨ r ≤ c) (hd : d ≤ l ∨ r ≤ d) :
    (c ≤ l ∧ r ≤ d) ∨ Disjoint (Ico l r) (Ico c d) := by
  simp only [Ico_disjoint_Ico, min_le_iff, le_max_iff]
  tauto

lemma crop_comp (through : Ico a b ∩ Ico e f ⊆ Ico c d) :
    crop v W a b c d ≫ crop v W c d e f = crop v W a b e f := by
  apply band_ext v hW [c,d,e,f]
  intro l r h k t avoid
  rw [← Category.assoc]
  rcases cut_dichotomy (avoid c (by simp)) (avoid d (by simp)) with ⟨g,m⟩ | disj
  · rw [crop_hit v hW h k.le t g m]
    rcases cut_dichotomy (avoid e (by simp)) (avoid f (by simp)) with ⟨i,j⟩ | disj
    · rw [crop_hit v hW g k.le m i j, crop_hit v hW h k.le t i j]
    · rw [crop_miss v hW g k m disj, crop_miss v hW h k t disj]
  · have dj : Disjoint (Ico l r) (Ico e f) := disjoint_left.mpr fun _ x y =>
      disjoint_left.mp disj x (through ⟨Ico_subset_Ico h t x, y⟩)
    rw [crop_miss v hW h k t disj, zero_comp, crop_miss v hW h k t dj]

lemma crop_cut (h : a ≤ b) (k : b ≤ c) :
    crop v W a c a b ≫ crop v W a b a c +
      crop v W a c b c ≫ crop v W b c a c = 𝟙 _ := by
  have l : Ico a b ⊆ Ico a c := Ico_subset_Ico le_rfl k
  have r : Ico b c ⊆ Ico a c := Ico_subset_Ico h le_rfl
  have dj : Disjoint (Ico a b) (Ico b c) := by simp
  apply band_cut_ext v hW h k
  · rw [← crop_go v hW le_rfl h k, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      crop_comp v hW (inter_subset_left.trans l), crop_comp v hW (inter_subset_left.trans l),
      crop_zero v hW dj, zero_comp, crop_id v hW, Category.id_comp, add_zero, Category.comp_id]
  · rw [← crop_go v hW h k le_rfl, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
      crop_comp v hW (inter_subset_left.trans r), crop_comp v hW (inter_subset_left.trans r),
      crop_zero v hW dj.symm, zero_comp, crop_id v hW, Category.id_comp, zero_add, Category.comp_id]

/-- Bands with crops, packaged. -/
def bands : CropSystem C where
  piece a b := (band v a b).obj W
  crop := crop v W
  crop_id := crop_id v hW
  crop_comp := crop_comp v hW
  crop_zero := crop_zero v hW
  cut := crop_cut v hW

/-- Crops moving the start earlier are given by the forward reading. -/
lemma crop_move (g : c ≤ a) :
    crop v W a b c d = (band v a b).move (band v c d) W := by
  apply band_ext v hW [d]
  intro l r h k t avoid
  rw [move, go_read hW (below_band v g).fits]
  rcases avoid d (by simp) with i | i
  · rw [crop_miss v hW h k t _, read_zero hW (blind_band v i (g.trans h))]
    simp [Ico_disjoint_Ico, i]
  · rw [crop_hit v hW h k.le t (g.trans h) i,
      read_eq_go hW (band_mono v (g.trans h) k.le i)]

/-- Naturality when moving both dates earlier. -/
@[reassoc]
lemma read_crop {p : Pole} (g : c ≤ a) (m : d ≤ b) (hp : (band v a b).Below p) :
    (band v a b).read W p ≫ crop v W a b c d = (band v c d).read W p := by
  rw [crop_move v hW g, read_move hW (canMove_band v g m) hp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane
