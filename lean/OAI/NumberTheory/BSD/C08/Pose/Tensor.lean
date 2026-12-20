module

public import OAI.NumberTheory.BSD.C08.Pose.Add
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.C03.TensPi
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C03.TensorStrict

/-!
# Tensor of poses (generic stage)

We use full cylinders from lower endpoints. Thus we are *not* clipping
the tensor interval to the box of the upper endpoints. The upper endpoint
is that box plus the two bottom cylinders.

Here the stage is flat; analogous formulas then apply on generic
fibers of bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {C : Stage} [C.Tensor] [C.TensorFlat]
variable {A B D X Y Z : C.Obj} (P : A.Pose X) (Q : B.Pose Y) (R : D.Pose Z)

@[implicit_reducible] def tens : (A ⊗ₒ B).Pose (X ⊗ₒ Y) where
  bar := P.bar ⊗ₒ Q.bar
  π := P.π ⊗ₕ Q.π
  ι := P.ι ⊗ₕ Q.ι
  surjective := Hom.tens_surjective P.surjective Q.surjective
  injective := Hom.tens_injective P.injective Q.injective

theorem pre_tens (U : X.Cut) (V : Y.Cut) :
    (P.tens Q).pre (U ⊗ₛ V) = (P.tens Q).lo ⊔ P.pre U ⊗ₛ Q.pre V := by
  rw [pre, ← ker_π]
  change (P.π ⊗ₕ Q.π).comap ((P.ι ⊗ₕ Q.ι).map _) = _
  rw [Hom.map_tens, ← map_pre, ← map_pre, ← Hom.map_tens, Hom.comap_map]
  rfl

theorem tens_lo :
    (P.tens Q).lo = P.lo.cross Q.lo := by
  rw [← ker_π, ← ker_π, ← ker_π]
  exact Hom.ker_tens_of_surjective P.surjective Q.surjective

theorem tens_hi :
    (P.tens Q).hi = (P.tens Q).lo ⊔ P.hi ⊗ₛ Q.hi := by
  simpa only [Cut.top_tens_top, pre_top] using P.pre_tens Q ⊤ ⊤

theorem DescIso.assoc :
    ((P.tens Q).tens R).DescIso (P.tens (Q.tens R))
      (A.assoc B D) (X.assoc Y Z) :=
  .of_square (P.bar.assoc Q.bar R.bar)
    (assoc_nat P.π Q.π R.π).symm (assoc_nat P.ι Q.ι R.ι).symm

theorem DescIso.braid :
    (P.tens Q).DescIso (Q.tens P) (A.braid B) (X.braid Y) :=
  .of_square (P.bar.braid Q.bar)
    (braid_nat P.π Q.π).symm (braid_nat P.ι Q.ι).symm

theorem DescIso.unitLeft :
    ((Pose.full C.unit).tens P).DescIso P A.unitLeft X.unitLeft :=
  .of_square P.bar.unitLeft
    (unitLeft_nat P.π).symm (unitLeft_nat P.ι).symm

theorem DescIso.unitRight :
    (P.tens (Pose.full C.unit)).DescIso P A.unitRight X.unitRight :=
  .of_square P.bar.unitRight
    (unitRight_nat P.π).symm (unitRight_nat P.ι).symm

@[simp] theorem full_tens_full (A B : C.Obj) :
    (full A).tens (full B) = full (A ⊗ₒ B) := by
  unfold tens full
  simp

variable {P Q} {A' B' X' Y' : C.Obj} {P' : A'.Pose X'} {Q' : B'.Pose Y'}

theorem Desc.tens {f : A ⟶ₒ A'} {u : X ⟶ₒ X'} {g : B ⟶ₒ B'} {v : Y ⟶ₒ Y'}
    (d : P.Desc P' f u) (d' : Q.Desc Q' g v) :
    (P.tens Q).Desc (P'.tens Q') (f ⊗ₕ g) (u ⊗ₕ v) := by
  obtain ⟨j,hf,hu⟩ := d.square
  obtain ⟨k,hg,hv⟩ := d'.square
  exact .of_square (j ⊗ₕ k) (Sq.tens ⟨hf⟩ ⟨hg⟩).w (Sq.tens ⟨hu⟩ ⟨hv⟩).w

theorem DescIso.tens {f : A ≅ₒ A'} {u : X ≅ₒ X'} {g : B ≅ₒ B'} {v : Y ≅ₒ Y'}
    (d : P.DescIso P' f u) (d' : Q.DescIso Q' g v) :
    (P.tens Q).DescIso (P'.tens Q') (f.tens g) (u.tens v) where
  hom := d.hom.tens d'.hom
  inv := by rw [Iso.tens_symm, Iso.tens_symm]; exact d.inv.tens d'.inv

variable (P Q)

theorem DescIso.prodTens :
    ((P.prod Q).tens R).DescIso ((P.tens R).prod (Q.tens R))
      (A.prodTens B D) (X.prodTens Y Z) where
  hom := ((Desc.fst P Q).tens (.id R)).prod ((Desc.snd P Q).tens (.id R))
  inv := by
    apply Desc.of_inl_inr
    · rw [prodTens_symm_inl, prodTens_symm_inl]
      exact (Desc.inl P Q).tens (.id R)
    · rw [prodTens_symm_inr, prodTens_symm_inr]
      exact (Desc.inr P Q).tens (.id R)

theorem DescIso.tensProd :
    (P.tens (Q.prod R)).DescIso ((P.tens Q).prod (P.tens R))
      (A.tensProd B D) (X.tensProd Y Z) where
  hom := ((Desc.id P).tens (.fst Q R)).prod ((Desc.id P).tens (.snd Q R))
  inv := by
    apply Desc.of_inl_inr
    · rw [tensProd_symm_inl, tensProd_symm_inl]
      exact (Desc.id P).tens (.inl Q R)
    · rw [tensProd_symm_inr, tensProd_symm_inr]
      exact (Desc.id P).tens (.inr Q R)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

/-!
# Tensor of bundle poses

All generic formulas apply. In particular the lower endpoint is the join
of the two lower cylinders (not clipped).
-/

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle.Pose

variable {C : AC} [C.Tensor]
variable {A B D X Y Z : C.Bundle} (P : A.Pose X) (Q : B.Pose Y) (R : D.Pose Z)

theorem tens_data :
    Surjective (P.π ⊗ₕᵦ Q.π).obj ∧
    Injective (P.ι ⊗ₕᵦ Q.ι).obj ∧
    TF (P.ι ⊗ₕᵦ Q.ι).obj.range.quot :=
  ⟨Hom.tens_surjective P.surjective Q.surjective,
   Hom.tens_injective P.injective Q.injective,
   Hom.IsStrict.tens P.strict Q.strict⟩

@[implicit_reducible] def tens : (A ⊗ᵦ B).Pose (X ⊗ᵦ Y) where
  bar := P.bar ⊗ᵦ Q.bar
  π := P.π ⊗ₕᵦ Q.π
  ι := P.ι ⊗ₕᵦ Q.ι
  surjective := (P.tens_data Q).1
  injective := (P.tens_data Q).2.1
  strict := (P.tens_data Q).2.2

theorem tens_fiber : (P.tens Q).fiber = P.fiber.tens Q.fiber := rfl

theorem pre_tens (U : X.Cut) (V : Y.Cut) :
    (P.tens Q).pre (U ⊗ₛ V) = (P.tens Q).lo ⊔ P.pre U ⊗ₛ Q.pre V :=
  P.fiber.pre_tens Q.fiber U V

theorem tens_lo :
    (P.tens Q).lo = P.lo.cross Q.lo :=
  P.fiber.tens_lo Q.fiber

theorem tens_hi :
    (P.tens Q).hi = (P.tens Q).lo ⊔ P.hi ⊗ₛ Q.hi :=
  P.fiber.tens_hi Q.fiber

theorem DescIso.assoc :
    ((P.tens Q).tens R).DescIso (P.tens (Q.tens R))
      (A.assoc B D) (X.assoc Y Z) :=
  .of_fiber (.assoc P.fiber Q.fiber R.fiber)

theorem DescIso.braid :
    (P.tens Q).DescIso (Q.tens P) (A.braid B) (X.braid Y) :=
  .of_fiber (.braid P.fiber Q.fiber)

theorem DescIso.unitLeft :
    ((Pose.full C.unit).tens P).DescIso P A.unitLeft X.unitLeft :=
  .of_fiber (.unitLeft P.fiber)

theorem DescIso.unitRight :
    (P.tens (Pose.full C.unit)).DescIso P A.unitRight X.unitRight :=
  .of_fiber (.unitRight P.fiber)

@[simp] theorem full_tens_full (A B : C.Bundle) :
    (full A).tens (full B) = full (A ⊗ᵦ B) := by
  unfold tens full
  simp

variable {P Q} {A' B' X' Y' : C.Bundle} {P' : A'.Pose X'} {Q' : B'.Pose Y'}

theorem Desc.tens {f : A ⟶ᵦ A'} {u : X ⟶ᵦ X'} {g : B ⟶ᵦ B'} {v : Y ⟶ᵦ Y'}
    (d : P.Desc P' f u) (d' : Q.Desc Q' g v) :
    (P.tens Q).Desc (P'.tens Q') (f ⊗ₕᵦ g) (u ⊗ₕᵦ v) :=
  ⟨d.fiber.tens d'.fiber⟩

theorem DescIso.tens {f : A ≅ᵦ A'} {u : X ≅ᵦ X'} {g : B ≅ᵦ B'} {v : Y ≅ᵦ Y'}
    (d : P.DescIso P' f u) (d' : Q.DescIso Q' g v) :
    (P.tens Q).DescIso (P'.tens Q') (f.tens g) (u.tens v) :=
  .of_fiber (d.fiber.tens d'.fiber)

variable (P Q)

theorem DescIso.prodTens :
    ((P.prod Q).tens R).DescIso ((P.tens R).prod (Q.tens R))
      (A.prodTens B D) (X.prodTens Y Z) :=
  .of_fiber (.prodTens P.fiber Q.fiber R.fiber)

theorem DescIso.tensProd :
    (P.tens (Q.prod R)).DescIso ((P.tens Q).prod (P.tens R))
      (A.tensProd B D) (X.tensProd Y Z) :=
  .of_fiber (.tensProd P.fiber Q.fiber R.fiber)

end OAI.NumberTheory.BSD.AC.Bundle.Pose
