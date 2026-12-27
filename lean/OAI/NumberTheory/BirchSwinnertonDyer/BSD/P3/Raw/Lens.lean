module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wavelength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Looking through a zone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Cabin
open SharedCat P2 P4

/-- The part of a mark in a zone. -/
def part (v : Place ℚ) (U : Zones v) (t : ℝ) : Cut Pole :=
  ⟨max t 0 • Pole.sector v U, smul_nonneg (le_max_right ..) (Pole.sector_nonneg _ _)⟩

lemma part_le (v : Place ℚ) (U : Zones v) (t : ℝ) :
    part v U t ≤ mark v t :=
  smul_le_smul_of_nonneg_left (Pole.sector_le v U) (le_max_right t 0)

variable {C : Context} (b : Cabin C) (D : Sheet C) (a : Spokes) (M : FAb)

/-- Looking closer in the band formula, on a zone. -/
abbrev zoom (v : Place ℚ) (U : Zones v) (k l : ℝ) : Folio b.T :=
  b.marked D a (Finsupp.single v (-k)) (part v U (l-k))

lemma stamp_mono : Monotone (b.stamp a) :=
  fun _ _ h => (Twist.unary_le_unary ..).mpr h

lemma marked_anti (o) : Antitone (b.marked D a o) := by
  intro p p' e
  refine Folio.le_of_part le_rfl ?_
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact ⟨_,List.mem_cons_self,b.stamp_mono _ e⟩
  · exact ⟨q,List.mem_cons_of_mem _ hq,le_rfl⟩

lemma slice_zoom (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    b.slice D a v k l ≤ b.zoom D a v U k l :=
  b.marked_anti _ _ _ (part_le _ _ _)

namespace Covers
variable {b D a}

def look (h : b.Covers D a) (M : FAb) (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    ((D.wide a M).band v).B k l ⟶ b.val M (b.zoom D a v U k l) :=
  (h.tape M v k l).inv ≫ b.res M (b.slice_zoom ..)

@[reassoc]
lemma tape_look (h : b.Covers D a) (M : FAb) (v : Place ℚ) (U : Zones v) (k l : ℝ) :
    (h.tape M v k l).hom ≫ h.look M v U k l =
      b.res M (b.slice_zoom ..) := by simp [look]

end Covers

@[simp] lemma part_top (v : Place ℚ) (t) : part v ⊤ t = mark v t :=
  Subtype.ext (by simp [part,mark])

@[simp] lemma part_bot (v : Place ℚ) (t) : part v ⊥ t = 0 :=
  Subtype.ext (by simp [part])

lemma part_zone_mono (v : Place ℚ) (t) :
    Monotone (fun U => part v U t) := by
  intro U V h
  change max t 0 • Pole.sector v U ≤ max t 0 • Pole.sector v V
  apply smul_le_smul_of_nonneg_left _ (le_max_right t 0)
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    by_cases hx : x ∈ U
    · simp [Pole.sector_lab, hx, h hx]
    · rw [Pole.sector_lab, ite_eq_right hx]; exact Pole.sector_nonneg v V _
  | off x hx => rw [Pole.sector_off _ _ hx, Pole.sector_off _ _ hx]

lemma part_mono (v : Place ℚ) (U) : Monotone (part v U) :=
  fun _ _ h => smul_le_smul_of_nonneg_right (max_le_max h le_rfl)
    (Pole.sector_nonneg v U)

lemma part_add_compl (v : Place ℚ) (U) (t) :
    part v U t + part v Uᶜ t = mark v t := by
  rw [← part_top]
  apply Subtype.ext
  change _ • _ + _ • _ = _ • _
  rw [← smul_add]
  congr 1
  ext x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    rw [Pole.add_apply, Pole.sector_lab, Pole.sector_lab, Pole.sector_lab]
    have cn : x ∈ Uᶜ ↔ x ∉ U := Iff.rfl
    have hx : x ∈ (⊤ : Zones v) := trivial
    by_cases hu : x ∈ U <;> simp [cn, hx, hu]
  | off x hx => simp only [Pole.add_apply,Pole.sector_off _ _ hx,add_zero]

lemma part_isPin (v : Place ℚ) (U) (t) : (part v U t).val.IsPin := by
  intro z
  apply le_antisymm _ ((part v U t).property _)
  simpa [mark] using part_le v U t (.inr z)

lemma part_apart {v : Place ℚ} {U V : Zones v} (h : Disjoint U V)
    (t t') : Apart.apart (part v U t).val (part v V t').val := by
  intro x
  induction x using PlaceOver.lab_cases v with
  | onLab x =>
    by_cases hx : x ∈ U
    · have hn : x ∉ V := (h.le_compl_right) hx
      right; simp [part,Pole.sector_lab,hn]
    · left; simp [part,Pole.sector_lab,hx]
  | off x hx =>
    left; simp [part,Pole.sector_off _ _ hx]

lemma zoom_le (v : Place ℚ) {U V : Zones v} (h : V ≤ U) (k l : ℝ) :
    b.zoom D a v U k l ≤ b.zoom D a v V k l :=
  b.marked_anti _ _ _ (part_zone_mono v _ h)

@[simp]
lemma zoom_top (v : Place ℚ) (k l : ℝ) :
    b.zoom D a v ⊤ k l = b.slice D a v k l := by
  simp [zoom,slice]

lemma Covers.iso_look_top {b : Cabin C} {D a} (h : b.Covers D a)
    (M : FAb) (v) (k l) : IsIso (h.look M v ⊤ k l) := by
  have : IsIso (b.res M (b.slice_zoom D a v ⊤ k l)) :=
    Folio.Sends.res_iso _ (Folio.sends _ (b.zoom_top ..).le)
  unfold look; infer_instance

@[reassoc] lemma Covers.look_zoom {b : Cabin C} {D a} (h : b.Covers D a)
    (M : FAb) (v) {U V} (e : V ≤ U) (k l) :
    h.look M v U k l ≫ b.res M (b.zoom_le _ _ _ e _ _) = h.look M v V k l := by
  rw [look,Category.assoc,Folio.Sends.res_comp]
  rfl

end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw

open P2

open Classical in
/-- Zone projector written as a paint-label operation, on axis i. -/
def spot (M : FAb) (v : Place ℚ) (U : Zones v) (i : ℝ) (x : Paint) : M ⟶ M :=
  if x i • PlaceOver.origin v ∈ U then 𝟙 M else 0

open Filter Topology in
lemma spot_label (M : FAb) (v : Place ℚ) (U : Zones v) {s : Finset ℝ} {i}
    (hi : i ∈ s) :
    (Node.laur v).Label s (spot M v U i) := by
  constructor
  · have hf : Continuous (fun x : Paint => x i • PlaceOver.origin v) :=
      (continuous_paint i).smul continuous_const
    have g := U.isClopen.preimage hf
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x i • PlaceOver.origin v ∈ U
    · filter_upwards [g.isOpen.mem_nhds hx] with y hy
      rw [spot, ite_eq_left (show y i • PlaceOver.origin v ∈ U from hy), spot, ite_eq_left hx]
    · filter_upwards [g.compl.isOpen.mem_nhds hx] with y hy
      rw [spot, ite_eq_right (show y i • PlaceOver.origin v ∉ U from hy), spot, ite_eq_right hx]
  · rintro x y ⟨d,hd,h⟩
    unfold spot
    rw [← Node.Agree.laur_iff.mp (h i hi), mul_smul, PlaceOver.smul_origin_eq_iff.mpr hd]

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
