module

public import OAI.NumberTheory.Langlands.BTLamp
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Recognition by dilation — interface

P7 wave-transverse `Recognition by dilation` for a complete BT cone
(without boundedness hypothesis). For such a cone X we obtain an
order isomorphism `recognition X` onto scored flags in `Lamp X`.
If complete only on intervals (`RankCC`), use `scanLamp X`, an order
embedding whose image includes all bounded flags.

For downstream users: take `[RecognitionAPI.{u}]` for X in `Type u`, and
assume the BT cone hypotheses as usual. Instances `LampOK` and `Recognized`
are automatic (`Scannable` instead of `Recognized` for `RankCC`). In a closure file use `recognitionAPI` in
`OAI.Geometry.Langlands.RecognitionClosure`.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

universe u

variable {X : Type u} [Lattice X] [Ranked X] [BT X] [Zero X] [LampOK X]

/-- Characteristic properties of the recognition map. -/
structure IsRecognition (f : X → Score2 (Lamp X)) : Prop where
  map_zero : f 0 = 0
  map_shift (x t) : f (shift x t) = (f x).addConst t
  map_lamp (a : Lamp X) : f a.val = Score2.ind a
  mean_eq (x) : (f x).mean = rk x - rk (0 : X)
  dist_eq (x y) : dist (f x) (f y) = d₂ x y
  law_eq (x) : (f x).law = displacement 0 x
  map_sup (x y) : f (x ⊔ y) = f x ⊔ f y
  map_inf (x y) : f (x ⊓ y) = f x ⊓ f y
  covers (F : Score2 (Lamp X)) : F.Bounded → ∃ x, f x = F

variable (X) in
/-- Recognition embedding exists and covers bounded flags. -/
class Scannable : Prop where
  exists_scan : ∃ f : X ↪o Score2 (Lamp X), IsRecognition f

variable (X) in
/-- The recognition map (covers bounded flags). -/
def scanLamp [Scannable X] : X ↪o Score2 (Lamp X) :=
  (Scannable.exists_scan (X := X)).choose

theorem isRecognition_scanLamp [Scannable X] : IsRecognition (scanLamp X) :=
  (Scannable.exists_scan (X := X)).choose_spec

variable (X) in
/-- Recognition embedding exists and is onto. -/
class Recognized : Prop extends Scannable X where
  onto : ∀ f : X ↪o Score2 (Lamp X), IsRecognition f → Function.Surjective f

/-- Recognition theorem interface. -/
class RecognitionAPI : Prop extends LampAPI.{u} where
  scannable_rankCC (Y : Type u) [Lattice Y] [Ranked Y] [BT Y] [Zero Y] [LampOK Y]
    [MetricSpace Y] [BTMetric Y] [RankCC Y] [BTCone Y] : Scannable Y
  recognized_btic (Y : Type u) [Lattice Y] [Ranked Y] [BT Y] [Zero Y] [LampOK Y]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y] [BTCone Y] : Recognized Y

attribute [instance low] RecognitionAPI.scannable_rankCC
attribute [instance] RecognitionAPI.recognized_btic

section Scan
variable [Scannable X]

@[simp] theorem scanLamp_zero : scanLamp X 0 = 0 :=
  isRecognition_scanLamp.map_zero

theorem scanLamp_shift (x : X) (t : ℝ) :
    scanLamp X (shift x t) = (scanLamp X x).addConst t :=
  isRecognition_scanLamp.map_shift x t

@[simp] theorem scanLamp_lamp (a : Lamp X) : scanLamp X a.val = Score2.ind a :=
  isRecognition_scanLamp.map_lamp a

@[simp] theorem scanLamp_sup (x y : X) : scanLamp X (x ⊔ y) = scanLamp X x ⊔ scanLamp X y :=
  isRecognition_scanLamp.map_sup x y

@[simp] theorem scanLamp_inf (x y : X) : scanLamp X (x ⊓ y) = scanLamp X x ⊓ scanLamp X y :=
  isRecognition_scanLamp.map_inf x y

theorem mean_scanLamp (x : X) : (scanLamp X x).mean = rk x - rk (0 : X) :=
  isRecognition_scanLamp.mean_eq x

theorem law_scanLamp (x : X) : (scanLamp X x).law = displacement 0 x :=
  isRecognition_scanLamp.law_eq x

variable [MetricSpace X] [BTMetric X]

@[simp] theorem dist_scanLamp (x y : X) :
    dist (scanLamp X x) (scanLamp X y) = dist x y :=
  (isRecognition_scanLamp.dist_eq x y).trans (dist_eq_d₂ ..).symm

theorem isometry_scanLamp : Isometry (scanLamp X) :=
  isometry_iff_dist_eq.mpr dist_scanLamp

end Scan

variable [Recognized X]

variable (X) in
/-- Recognition as flags in the lamp lattice. -/
def recognition : X ≃o Score2 (Lamp X) :=
  OrderIso.ofSurjective (scanLamp X) (Recognized.onto _ isRecognition_scanLamp)

theorem isRecognition : IsRecognition (recognition X) :=
  isRecognition_scanLamp

theorem recognition_apply (x : X) : recognition X x = scanLamp X x := rfl

@[simp] theorem recognition_zero : recognition X 0 = 0 :=
  isRecognition.map_zero

theorem recognition_shift (x : X) (t : ℝ) :
    recognition X (shift x t) = (recognition X x).addConst t :=
  isRecognition.map_shift x t

@[simp] theorem recognition_lamp (a : Lamp X) : recognition X a.val = Score2.ind a :=
  isRecognition.map_lamp a

theorem mean_recognition (x : X) : (recognition X x).mean = rk x - rk (0 : X) :=
  isRecognition.mean_eq x

theorem law_recognition (x : X) : (recognition X x).law = displacement 0 x :=
  isRecognition.law_eq x

@[simp] theorem recognition_symm_zero : (recognition X).symm 0 = 0 := by
  apply (recognition X).injective
  rw [recognition_zero, OrderIso.apply_symm_apply]

theorem recognition_symm_addConst (F : Score2 (Lamp X)) (t : ℝ) :
    (recognition X).symm (F.addConst t) = shift ((recognition X).symm F) t := by
  apply (recognition X).injective
  rw [OrderIso.apply_symm_apply, recognition_shift, OrderIso.apply_symm_apply]

@[simp] theorem recognition_symm_ind (a : Lamp X) :
    (recognition X).symm (Score2.ind a) = a.val := by
  apply (recognition X).injective
  rw [OrderIso.apply_symm_apply, recognition_lamp]

theorem rk_recognition_symm (F : Score2 (Lamp X)) :
    rk ((recognition X).symm F) = F.mean + rk (0 : X) := by
  rw [← sub_eq_iff_eq_add, ← mean_recognition, OrderIso.apply_symm_apply]

variable [MetricSpace X] [BTMetric X]

@[simp] theorem dist_recognition (x y : X) :
    dist (recognition X x) (recognition X y) = dist x y :=
  (isRecognition.dist_eq x y).trans (dist_eq_d₂ ..).symm

@[simp] theorem dist_recognition_symm (F G : Score2 (Lamp X)) :
    dist ((recognition X).symm F) ((recognition X).symm G) = dist F G := by
  rw [← dist_recognition, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem isometry_recognition : Isometry (recognition X) :=
  isometry_iff_dist_eq.mpr dist_recognition

theorem isometry_recognition_symm : Isometry (recognition X).symm :=
  isometry_iff_dist_eq.mpr dist_recognition_symm

-- Check interface uses
example [RecognitionAPI.{u}] (Y : Type u) [Lattice Y] [Ranked Y] [BT Y] [Zero Y]
    [MetricSpace Y] [BTMetric Y] [RankCC Y] [BTCone Y] : Y ↪o Score2 (Lamp Y) :=
  scanLamp Y

example [RecognitionAPI.{u}] (Y : Type u) [Lattice Y] [Ranked Y] [BT Y] [Zero Y]
    [MetricSpace Y] [BTMetric Y] [CompleteSpace Y] [BTCone Y] : Y ≃o Score2 (Lamp Y) :=
  recognition Y

end OAI.Geometry.Langlands
