module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.Geometry.Langlands.DilationRecognition
public import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Generic score coordinates

For an indicator realization `I`, `I.pack` views points as scores on subobjects.
Use with `[RecognitionAPI.{0}]`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Indicators

open Geometry.Langlands Langlands

variable {C : Ac.{0}} {S : Scene C} (I : S.Indicators) (X : C)

section
variable [LampOK (S.P X)]

/-- From lamps to subobjects. -/
def ofLamp : RankHom (Lamp (S.P X)) (Sb (I.gen X)) where
  toBoundedLatticeHom := (I.lamp X).symm
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    change (len _).sb ((I.lamp X).symm x) = _
    rw [← I.rk_lamp, OrderIso.apply_symm_apply, one_mul]

/-- From subobjects to lamps. -/
def toLamp : RankHom (Sb (I.gen X)) (Lamp (S.P X)) where
  toBoundedLatticeHom := I.lamp X
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' u := by rw [one_mul]; exact I.rk_lamp u

@[simp] theorem scale_ofLamp : (I.ofLamp X).scale = 1 := rfl
@[simp] theorem scale_toLamp : (I.toLamp X).scale = 1 := rfl

variable {X}

@[simp] theorem ofLamp_toLamp (u : Sb (I.gen X)) : I.ofLamp X (I.toLamp X u) = u :=
  (I.lamp X).symm_apply_apply u

@[simp] theorem toLamp_ofLamp (x : Lamp (S.P X)) : I.toLamp X (I.ofLamp X x) = x :=
  (I.lamp X).apply_symm_apply x

theorem ofLamp_toLamp_mapScore2 (F : Score2 (Sb (I.gen X))) :
    (I.ofLamp X).mapScore2 ((I.toLamp X).mapScore2 F) = F := by
  ext t; simp

theorem toLamp_ofLamp_mapScore2 (F : Score2 (Lamp (S.P X))) :
    (I.toLamp X).mapScore2 ((I.ofLamp X).mapScore2 F) = F := by
  ext t; simp

end

variable [RecognitionAPI.{0}] [S.IsCone] {X}

/-- Generic score. -/
def pack (x : S.P X) : Score2 (Sb (I.gen X)) :=
  (I.ofLamp X).mapScore2 (scanLamp _ x)

theorem toLamp_pack (x : S.P X) :
    (I.toLamp X).mapScore2 (I.pack x) = scanLamp _ x :=
  I.toLamp_ofLamp_mapScore2 _

@[simp] theorem pack_zero : I.pack (0 : S.P X) = 0 := by
  apply Score2.toScore_injective
  simp [pack]

theorem pack_shift (x : S.P X) (t : ℝ) :
    I.pack (shift x t) = (I.pack x).addConst t := by
  apply Score2.toScore_injective
  simp [pack, scanLamp_shift]

theorem pack_anchor (t : ℝ) : I.pack (S.anchor X t) = .constant t := by
  rw [anchor, pack_shift, pack_zero]
  apply Score2.toScore_injective
  simp [Score.addConst_eq_add]

@[simp] theorem pack_sup (x y : S.P X) : I.pack (x ⊔ y) = I.pack x ⊔ I.pack y := by
  apply Score2.toScore_injective
  simp [pack]

@[simp] theorem pack_inf (x y : S.P X) : I.pack (x ⊓ y) = I.pack x ⊓ I.pack y := by
  apply Score2.toScore_injective
  simp [pack]

@[simp] theorem pack_read (u : Sb (I.gen X)) : I.pack (I.lens.read u) = .ind u := by
  rw [pack, ← show (I.toLamp X u).val = I.lens.read u from rfl, scanLamp_lamp]
  apply Score2.toScore_injective
  simp

theorem law_pack (x : S.P X) : (I.pack x).law = displacement 0 x := by
  simp [pack, law_scanLamp]

theorem mean_pack (x : S.P X) : (I.pack x).mean = rk x := by
  simp [pack, mean_scanLamp, S.rk_zero]

@[simp] theorem dist_pack (x y : S.P X) : dist (I.pack x) (I.pack y) = dist x y := by
  rw [Score2.dist_eq, pack, pack, RankHom.toScore_mapScore2, RankHom.toScore_mapScore2,
    RankHom.d2_mapScore, scale_ofLamp, Real.sqrt_one, one_mul,
    ← Score2.dist_eq, dist_scanLamp]

theorem isometry_pack : Isometry (I.pack (X := X)) :=
  isometry_iff_dist_eq.mpr I.dist_pack

theorem pack_injective : Function.Injective (I.pack (X := X)) :=
  I.isometry_pack.injective

@[simp] theorem pack_le_pack {x y : S.P X} : I.pack x ≤ I.pack y ↔ x ≤ y := by
  rw [← inf_eq_left, ← pack_inf, I.pack_injective.eq_iff, inf_eq_left]

theorem inRange_pack {x : S.P X} {a b : ℝ} :
    (I.pack x).InRange a b ↔ S.anchor X a ≤ x ∧ x ≤ S.anchor X b := by
  change (Score2.constant a ≤ I.pack x ∧ I.pack x ≤ .constant b) ↔ _
  rw [← I.pack_anchor, ← I.pack_anchor, pack_le_pack, pack_le_pack]

theorem bounded_pack {x : S.P X} :
    (I.pack x).Bounded ↔ ∃ a b, S.anchor X a ≤ x ∧ x ≤ S.anchor X b := by
  simp only [Score.Bounded, inRange_pack]

theorem pair_pack (x y : S.P X) :
    (I.pack x).pair (I.pack y) = pairing x y := by
  rw [← Score2.pairing_eq, I.isometry_pack.pairing I.pack_zero]

theorem pack_dilate (x : S.P X) (t : ℝ) :
    I.pack (dilate t x) = (I.pack x).scale t := by
  rw [I.isometry_pack.dilate I.pack_zero, Score2.dilate_eq]

theorem pack_coneAdd (x y : S.P X) :
    I.pack (coneAdd x y) = I.pack x + I.pack y := by
  rw [I.isometry_pack.coneAdd I.pack_zero, Score2.coneAdd_eq]

theorem exists_pack {F : Score2 (Sb (I.gen X))} (h : F.Bounded) :
    ∃ x, I.pack x = F := by
  obtain ⟨x, e⟩ := isRecognition_scanLamp.covers
    ((I.toLamp X).mapScore2 F) (h.mapScore (I.toLamp X))
  exact ⟨x, by rw [pack, e, ofLamp_toLamp_mapScore2]⟩

variable [CompleteSpace (S.P X)]

theorem surjective_pack : Function.Surjective (I.pack (X := X)) := by
  intro F
  obtain ⟨x, e⟩ := Recognized.onto _ isRecognition_scanLamp ((I.toLamp X).mapScore2 F)
  exact ⟨x, by rw [pack, e, ofLamp_toLamp_mapScore2]⟩

variable (X)

/-- Coordinates as an order isomorphism when metrically complete. -/
def packEquiv : S.P X ≃o Score2 (Sb (I.gen X)) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff I.pack (fun _ _ => I.pack_le_pack))
    I.surjective_pack

theorem packEquiv_apply (x : S.P X) : I.packEquiv X x = I.pack x := rfl

@[simp] theorem pack_symm (F : Score2 (Sb (I.gen X))) :
    I.pack ((I.packEquiv X).symm F) = F :=
  (I.packEquiv X).apply_symm_apply _

@[simp] theorem symm_pack (x : S.P X) :
    (I.packEquiv X).symm (I.pack x) = x :=
  (I.packEquiv X).symm_apply_apply _

end OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
