module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LC.LCDefs

/-!
# Sector masks

Restriction to clopen sectors; complementary restrictions split the slot
and the masks are finitely additive. They commute with natural shifts
(including shifts which are affordable only thanks to sector restriction).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

namespace BSD.P3.Pane

open P2 Rect SharedCat

variable {v : Place ℚ} (S : Pane v) (U : Clopens (PlaceOver v))

/-- Restrict to sectors. The high endpoint stays fixed; depth is cut to zero
outside `U`. -/
def trim : Pane v where
  lo := S.hi - Pole.sector v U * S.depth
  hi := S.hi
  le := sub_le_self _ (fun x => mul_nonneg (Pole.sector_nonneg v U x) (S.depth_nonneg x))
  lo_off _ h := by simp [S.hi_off h, S.depth_off h]
  hi_off := S.hi_off
  region := S.region ∩ U
  closed := S.closed.inter U.isClopen.isClosed
  mem_region x h := by
    by_cases hx : x ∈ U
    · exact ⟨S.mem_region x (by simpa [Pole.sector_lab, hx, depth] using h), hx⟩
    · simp [Pole.sector_lab, hx] at h

@[simp] lemma trim_region : (S.trim U).region = S.region ∩ U := rfl

@[simp] lemma trim_hi : (S.trim U).hi = S.hi := rfl

lemma trim_lo : (S.trim U).lo = S.hi - Pole.sector v U * S.depth := rfl

lemma trim_depth : (S.trim U).depth = Pole.sector v U * S.depth := by
  rw [depth, trim_hi, trim_lo, sub_sub_cancel]

open Classical in
lemma trim_lo_lab (x : PlaceOver v) :
    (S.trim U).lo x.lab = if x ∈ U then S.lo x.lab else S.hi x.lab := by
  by_cases h : x ∈ U <;> simp [trim_lo, Pole.sector_lab, h, depth]

open Classical in
lemma trim_depth_lab (x : PlaceOver v) :
    (S.trim U).depth x.lab = if x ∈ U then S.depth x.lab else 0 := by
  by_cases h : x ∈ U <;> simp [trim_depth, Pole.sector_lab, h]

@[simp] lemma trim_top : S.trim ⊤ = S := by
  apply Pane.ext
  · ext x
    induction x using PlaceOver.lab_cases v with
    | onLab x => rw [trim_lo_lab, _root_.ite_eq_left]; trivial
    | off x h => rw [(S.trim _).lo_off h, S.lo_off h]
  · rfl
  · exact Set.inter_univ _

lemma trim_trim (V : Clopens (PlaceOver v)) : (S.trim U).trim V = S.trim (U ⊓ V) := by
  apply Pane.ext
  · ext x
    induction x using PlaceOver.lab_cases v with
    | onLab x =>
      have : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
      by_cases h : x ∈ V <;> by_cases g : x ∈ U <;> simp [trim_lo_lab, this, h, g]
    | off x h => rw [((S.trim _).trim _).lo_off h, (S.trim _).lo_off h]
  · rfl
  · exact Set.inter_assoc ..

lemma trim_depth_add_compl :
    (S.trim U).depth + (S.trim Uᶜ).depth = S.depth := by
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    have : x ∈ Uᶜ ↔ x ∉ U := Iff.rfl
    by_cases h : x ∈ U <;> simp [trim_depth_lab, this, h]
  | off x h => rw [Pole.add_apply, (S.trim _).depth_off h, (S.trim _).depth_off h, S.depth_off h, add_zero]

lemma trim_depth_le : (S.trim U).depth ≤ S.depth :=
  (le_add_of_nonneg_right (S.trim Uᶜ).depth_nonneg).trans (S.trim_depth_add_compl U).le

lemma canMove_trim : S.CanMove 0 (S.trim U) where
  sub := Set.inter_subset_left
  hi _ _ := by simp
  lo x h := by simp [trim_lo_lab, show x ∈ U from h.2]

lemma CanMove.trim {S T : Pane v} {k} (h : S.CanMove k T) (U : Clopens (PlaceOver v)) :
    (S.trim U).CanMove k (T.trim U) where
  sub := Set.inter_subset_inter_left _ h.sub
  hi x hx := h.hi x hx.1
  lo x hx := by simpa [trim_lo_lab, show x ∈ U from hx.2] using h.lo x hx.1

/-- Uniform dates, over one clopen sector. -/
def sector (v : Place ℚ) (U : Clopens (PlaceOver v)) (a b : ℝ) : Pane v :=
  (band v a b).trim U

section
variable (v) (U : Clopens (PlaceOver v)) (a b : ℝ)

@[simp] lemma sector_region : (sector v U a b).region = U := Set.univ_inter _

@[simp] lemma sector_hi : (sector v U a b).hi = -a • Pole.atBase v := rfl

lemma sector_lo_lab {x : PlaceOver v} (h : x ∈ U) :
    (sector v U a b).lo x.lab = -max a b := by
  simp [sector, trim_lo_lab, h]

lemma sector_depth : (sector v U a b).depth = (b-a)⁺ • Pole.sector v U := by
  rw [sector, trim_depth, band_depth]
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x => simp [mul_comm]
  | off x h => simp [Pole.sector_off v U h]

end

lemma trim_match : (S.trim U).Matches S.τ := fun x _ => S.τ_lab x

lemma trim_cover : (S.trim U).lens.Cover (S.trim Uᶜ).lens S.τ where
  left := (trim_match _ _).lens
  right := (trim_match _ _).lens
  mass_eq := by
    simp only [Pole.mass_eq_width, Pole.width_sub, width_τ, lens_depth]
    rw [← trim_depth_add_compl S U, Pole.width_add, add_sub_cancel_right]
  disj := by
    simp only [lens_depth, ← Pole.apart_iff (depth_nonneg _) (depth_nonneg _)]
    intro x
    induction x using PlaceOver.lab_cases v with
    | onLab x =>
      by_cases h : x ∈ U
      · left; rw [trim_depth_lab, _root_.ite_eq_right (show x ∉ Uᶜ from not_not.mpr h)]
      · right; rw [trim_depth_lab, _root_.ite_eq_right h]
    | off x h => left; exact depth_off _ h

variable {C : Type*} [Category* C] [Preadditive C]
variable {U}

/-- Clopen projection. -/
def proj (W : Pole ⥤ C) (U : Clopens (PlaceOver v)) : S.obj W ⟶ (S.trim U).obj W :=
  S.move (S.trim U) W

/-- Clopen inclusion. -/
def incl (W : Pole ⥤ C) (U : Clopens (PlaceOver v)) : (S.trim U).obj W ⟶ S.obj W :=
  (S.trim_cover U).inc W

/-- Clopen idempotent. -/
def mask (W : Pole ⥤ C) (U : Clopens (PlaceOver v)) : S.obj W ⟶ S.obj W :=
  S.proj W U ≫ S.incl W U

variable {S} {V W : Pole ⥤ C}

private lemma inc_congr {a b c : Lens Pole} {x : Pole}
    (h : a.Cover b x) (g : a.Cover c x) (e : b = c) :
    h.inc W = g.inc W := by cases e; rfl

variable (hW : Binary 0 W)
include hW

lemma sums (S : Pane v) (U : Clopens (PlaceOver v)) :
    Sums (S.incl W U) (S.incl W Uᶜ) (S.proj W U) (S.proj W Uᶜ) := by
  have e : S.incl W Uᶜ = (S.trim_cover U).flip.inc W := inc_congr _ _ (by rw [compl_compl])
  rw [e]
  exact (S.trim_cover U).sums hW

lemma mask_compl (S : Pane v) (U : Clopens (PlaceOver v)) :
    S.mask W U + S.mask W Uᶜ = 𝟙 _ := (sums hW S U).total

lemma proj_ext (U : Clopens (PlaceOver v)) {X : C} {f g : X ⟶ S.obj W}
    (l : f ≫ S.proj W U = g ≫ S.proj W U)
    (r : f ≫ S.proj W Uᶜ = g ≫ S.proj W Uᶜ) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← (sums hW S U).total,
    Preadditive.comp_add, Preadditive.comp_add]
  simp only [← Category.assoc, l, r]

@[reassoc]
lemma mask_proj (S : Pane v) (U : Clopens (PlaceOver v)) :
    S.mask W U ≫ S.proj W U = S.proj W U := by
  rw [mask, Category.assoc, (sums hW S U).ll, Category.comp_id]

@[reassoc]
lemma mask_proj_compl (S : Pane v) (U : Clopens (PlaceOver v)) :
    S.mask W U ≫ S.proj W Uᶜ = 0 := by
  rw [mask, Category.assoc, (sums hW S U).lr, comp_zero]

lemma mask_zero (disj : ∀ x ∈ S.region, x ∉ U) :
    S.mask W U = 0 := by
  have hb : (S.trim U).Blind S.τ := by
    intro x hx
    have hx' := (S.trim U).mem_region x hx
    exact (disj x hx'.1 hx'.2).elim
  rw [mask, proj, move, read_zero hW hb, zero_comp]

lemma mask_id (sub : ∀ x ∈ S.region, x ∈ U) :
    S.mask W U = 𝟙 _ := by
  rw [← mask_compl hW S U, mask_zero hW (U := Uᶜ) (fun x hx => not_not.mpr (sub x hx)), add_zero]

end BSD.P3.Pane

namespace BSD.SharedCat.Sat

open P2 Rect P3

variable {v : Place ℚ} {S T : Pane v} {k : Pole}
variable {C : Type*} [Category* C] [Preadditive C]
variable {V W : Pole ⥤ C} (hV : Binary 0 V) (hW : Binary 0 W)
variable (f : Sat V W k) (h : S.CanMove k T) (U : Clopens (PlaceOver v))
include hV hW h

@[reassoc]
lemma onPane_proj :
    f.onPane S T ≫ T.proj W U = S.proj V U ≫ f.onPane (S.trim U) (T.trim U) := by
  rw [Pane.proj, Pane.proj, onPane_move hW f h (T.canMove_trim U),
    move_onPane hV hW f (S.canMove_trim U) (h.trim U)]

@[reassoc]
lemma onPane_mask :
    f.onPane S T ≫ T.mask W U = S.mask V U ≫ f.onPane S T := by
  apply Pane.proj_ext hW U
  · rw [Category.assoc, Category.assoc, Pane.mask_proj hW, onPane_proj hV hW f h,
      Pane.mask_proj_assoc hV]
  · rw [Category.assoc, Category.assoc, Pane.mask_proj_compl hW, comp_zero,
      onPane_proj hV hW f h, Pane.mask_proj_compl_assoc hV, zero_comp]

@[reassoc]
lemma incl_onPane :
    S.incl V U ≫ f.onPane S T = f.onPane (S.trim U) (T.trim U) ≫ T.incl W U := by
  apply Pane.proj_ext hW U
  · rw [Category.assoc, Category.assoc, (Pane.sums hW T U).ll, Category.comp_id,
      onPane_proj hV hW f h, ← Category.assoc, (Pane.sums hV S U).ll, Category.id_comp]
  · rw [Category.assoc, Category.assoc, (Pane.sums hW T U).lr, comp_zero,
      onPane_proj hV hW f h, ← Category.assoc, (Pane.sums hV S U).lr, zero_comp]

end BSD.SharedCat.Sat

namespace BSD.P3.Pane

open P2 Rect SharedCat

variable {v : Place ℚ} {S T : Pane v}
variable {C : Type*} [Category* C] [Preadditive C]
variable {W : Pole ⥤ C} (hW : Binary 0 W)
include hW

@[reassoc]
lemma move_mask (h : S.CanMove 0 T) (U : Clopens (PlaceOver v)) :
    S.move T W ≫ T.mask W U = S.mask W U ≫ S.move T W := by
  simpa only [Sat.onPane_id] using Sat.onPane_mask hW hW (Sat.id W) h U

@[reassoc]
lemma mask_proj_naturality (S : Pane v) (U V : Clopens (PlaceOver v)) :
    S.mask W U ≫ S.proj W V = S.proj W V ≫ (S.trim V).mask W U :=
  (move_mask hW (S.canMove_trim V) U).symm

lemma mask_congr {U V : Clopens (PlaceOver v)} (eqn : ∀ x ∈ S.region, x ∈ U ↔ x ∈ V) :
    S.mask W U = S.mask W V := by
  apply proj_ext hW U
  · rw [mask_proj hW, mask_proj_naturality hW, mask_id hW, Category.comp_id]
    exact fun x hx => (eqn x hx.1).mp hx.2
  · rw [mask_proj_compl hW, mask_proj_naturality hW, mask_zero hW, comp_zero]
    exact fun x hx h => hx.2 ((eqn x hx.1).mpr h)

@[reassoc]
lemma mask_mask (S : Pane v) (U V : Clopens (PlaceOver v)) :
    S.mask W U ≫ S.mask W V = S.mask W (U ⊓ V) := by
  apply proj_ext hW V
  · rw [Category.assoc, mask_proj hW, mask_proj_naturality hW,
      mask_proj_naturality hW S (U ⊓ V), mask_congr hW (U := U) (V := U ⊓ V)]
    exact fun x hx => ⟨fun h => ⟨h,hx.2⟩, fun h => h.1⟩
  · rw [Category.assoc, mask_proj_compl hW, comp_zero,
      mask_proj_naturality hW, mask_zero hW, comp_zero]
    exact fun x hx h => hx.2 h.2

lemma mask_sup (S : Pane v) {U V : Clopens (PlaceOver v)} (h : Disjoint U V) :
    S.mask W (U ⊔ V) = S.mask W U + S.mask W V := by
  apply proj_ext hW U
  · rw [Preadditive.add_comp, mask_proj hW, mask_proj_naturality hW,
      mask_id hW (U := U ⊔ V), Category.comp_id, mask_proj_naturality hW,
      mask_zero hW, comp_zero, add_zero]
    · exact fun x hx => (Clopens.coe_disjoint.mpr h).notMem_of_mem_left hx.2
    · exact fun x hx => Or.inl hx.2
  · rw [Preadditive.add_comp, mask_proj_compl hW, zero_add, mask_proj_naturality hW,
      mask_proj_naturality hW S V, mask_congr hW (U := U ⊔ V) (V := V)]
    exact fun x hx => ⟨fun h => Or.resolve_left h hx.2, fun h => Or.inr h⟩

/-- Clopen measure of idempotents. -/
def measure (S : Pane v) : LC.Measure (PlaceOver v) (End (S.obj W)) where
  val U := S.mask W U
  bot := mask_zero hW (fun _ _ => id)
  sup := mask_sup hW S

lemma measure_one (S : Pane v) : (S.measure hW).val ⊤ = 1 :=
  mask_id hW (fun _ _ => trivial)

lemma measure_mul (S : Pane v) : (S.measure hW).Multiplicative := by
  intro U V
  rw [inf_comm]
  exact (mask_mask hW S V U).symm

end BSD.P3.Pane

end OAI.NumberTheory.BirchSwinnertonDyer
