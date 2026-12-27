module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BaseEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.TateMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.ClassOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Handle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.MapOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pulse

/-! # Heart of the loop algebra -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

open CategoryTheory


open Function Cord Common TruncPath
open scoped Common.Analytic TensorProduct

namespace QP
variable {k V : Type} [Field k]
variable (X : QP k) [X.AffCurve] (b : V → k →+* Qbar) (d : ℕ) (x : X.Seat)

/-- The mixed-Tate kernel on paths from x to x. -/
abbrev heart := (X.path b d x x).core (fun _ => comp)

abbrev Heart := (X.path b d x x).Core (fun _ => comp)

theorem hom_heart : (X.Heart b d x).Hom (X.path b d x x)
    (fun v => (X.heart b d x v).subtype) :=
  Cord.hom_core ..


abbrev lieHeart (v) := X.heart b d x v ⊓ Adams.lie

theorem stable_lieHeart : (X.path b d x x).Stable (X.lieHeart b d x) :=
  (Cord.stable_core ..).inf (X.path_lie ..)

abbrev LieHeart := (X.path b d x x).sub _ (X.stable_lieHeart b d x)

abbrev heartIn (v) : X.lieHeart b d x v →ₗ[ℚ] X.heart b d x v :=
  Submodule.inclusion inf_le_left

lemma hom_heartIn : (X.LieHeart b d x).Hom (X.Heart b d x) (X.heartIn b d x) :=
  (X.hom_heart b d x).of_injective (fun _ => Subtype.val_injective)
    (X.stable_lieHeart b d x).subtype


variable {X b d x}

theorem heart_bi {v} (p q)
    (hq : q ∈ X.heart b d x v) :
    comp p q ∈ X.heart b d x v ∧ comp q p ∈ X.heart b d x v :=
  Cord.bi_core _ _ _ _ _ hq

theorem heart_aug {v} (p) (hp : p ∈ X.heart b d x v) : aug p = 0 :=
  Cord.core_aug (X.path_aug b d x x) (fun _ => aug_comp) _ _ hp


variable (X b d x)

lemma path_parity (v) :
    Involutive ((X.path b d x x).fly (v := v) (.loop .parity)) := by
  obtain ⟨H,h⟩ := X.path_hasMH b d x x v
  intro y
  have hp : (H.pulse .parity).comp (H.pulse .parity) = .id :=
    h.good.op_comp_id (fun n p => by simp [Hodge.parity, ← mul_zpow])
  rw [h.loop_apply, h.loop_apply]
  exact DFunLike.congr_fun hp y

variable {X x} {Y : QP k} [Y.AffCurve] (f : X ⟶ Y) {y : Y.Seat}

abbrev heartMap (d) (hf : x ≫ f = y) (v) :
    X.heart b d x v →ₗ[ℚ] Y.heart b d y v :=
  ((mapTo (f.pt _).hom (f.tip_eq hf _) (f.tip_eq hf _)) ∘ₗ
    (X.heart b d x v).subtype).codRestrict _ (by
    intro p
    change mapTo (f.pt _).hom (f.tip_eq hf _) (f.tip_eq hf _) p.val ∈ Y.heart b d y v
    apply (f.path b d hf hf).core (m := fun _ => TruncPath.comp)
    · intro v; exact mapTo_comp (f.pt _).hom (f.tip_eq hf _) (f.tip_eq hf _) (f.tip_eq hf _)
    · exact p.property)

theorem heartMap_hom (d) (hf : x ≫ f = y) :
    (X.Heart b d x).Hom (Y.Heart b d y) (heartMap b f d hf) := by
  apply (Y.hom_heart b d y).of_injective (fun _ => Subtype.val_injective)
  exact (f.path b d hf hf).comp (X.hom_heart ..)

end QP
end BSD.Plate

/-! # Auxiliary path curves -/

namespace BSD.Plate

open CategoryTheory


open Common TruncPath Cord
open scoped Common.Analytic

/-- An auxiliary affine curve over ℚ with two distinct marked points. -/
structure Shuttle where
  C : QP ℚ
  [curve : C.AffCurve]
  x : C.Seat
  y : C.Seat
  apart : x ≠ y

namespace Shuttle

attribute [instance] curve

variable (A : Shuttle)

abbrev base := A.C.bc (placeQ ())

abbrev cord (d : ℕ) : Cord meshAlg :=
  A.base.path placeAlg d (A.x.bc _) (A.y.bc _)

abbrev rat (d : ℕ) : Cord meshQ :=
  A.C.pathQ d A.x A.y

theorem cord_aug (d : ℕ) : (A.cord d).Hom (unit meshAlg) (fun _ => aug) :=
  A.base.path_aug ..


theorem transition (d) : ∃ f, (A.rat d).algRes.Hom (A.cord d) f ∧
    ∀ v z, aug (f v z) = aug z :=
  ⟨_,(A.C.path_toQ (placeQ ()) placeAlg d A.x A.y).symm,
    fun _ _ => aug_mapTo ..⟩

end Shuttle

namespace QP

variable (Y : QP Qbar)

/-- Homology-one cord on the algebraic mesh. -/
abbrev rudder := (Y.cordN placeAlg 1).dual

variable {Y} {X : QP Qbar} [X.AffCurve]
variable (f : X ⟶ Y) (x : X.Seat) {d : ℕ} (hd : 1 ≤ d)

/-- From loops upstairs, read the length-one class downstairs. -/
abbrev bearing (f : X ⟶ Y) (x : X.Seat) {d : ℕ} (hd : 1 ≤ d) (v) :
    X.path placeAlg d x x v →ₗ[ℚ] Y.rudder v :=
  (f.pullHOne (arch (placeAlg v))).dualMap ∘ₗ Sing.head _ hd

theorem bearing_hom :
    (X.path placeAlg d x x).Hom Y.rudder (bearing f x hd) :=
  (f.cord_bPull_slice placeAlg 1).dualMap.comp (X.path_head placeAlg x hd).curry

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
