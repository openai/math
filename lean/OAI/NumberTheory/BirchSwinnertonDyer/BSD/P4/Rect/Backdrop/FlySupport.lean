module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air.Gust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Over

/-!
# Support of arithmetic residue maps

Support is local on each footprint halo. Witnesses of splitting properties
are available over any roomy set of axes containing the halo.
Here the `inf` and `sub` hypotheses in the splitting API are in fact
redundant; `Air` lemmas use just support containment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log Wide

variable {C : Context}

namespace Backdrop

variable (D : Backdrop C) (Y : Primary)

variable {D Y} {E : Backdrop C} {p q : Packet} {Z : Primary}

theorem fly_over (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q) :
    (fly b Y h).over (C.inBlockQ (C.halo (D.foot p.face ∪ E.foot q.face))) := by
  exact Air.fly_over b Y h


variable (D)

theorem send_over (j : Y ⟶ Z) (p) :
    (D.send j p).over (C.inBlockQ (C.halo (D.foot p.face))) := by
  exact Air.send_over D j p


variable {S : Set ℝ}

theorem designated_over : (inf : S.Infinite) → (sub : S ⊆ C.model.axes) → ∀ p,
    (mem : C.halo (D.foot p.face) ⊆ S) →
    ∀ {W : Primary} {i : Y ⟶ Z} {j : Z ⟶ W}, (h : Coeff.Designated i.hom j.hom) →
    ∃ w : Splitting (D.send i p) (D.send j p), w.Over (C.inBlockQ S) := by
  intro _ _ p mem W i j h
  exact Air.designated_over D p mem h

variable (Y)

theorem go_over (h : Contact Y.height p q) :
    (D.go Y h).over (C.inBlockQ (C.halo (D.foot q.face))) := by
  have := fly_over (le_refl D) Y h
  rwa [Set.union_eq_self_of_subset_left (D.foot_mono h.face)] at this

theorem show_splitEpi_over : (inf : S.Infinite) → (sub : S ⊆ C.model.axes) →
    ∀ {s B} (b : Thick Y.height s B), (mem : C.halo (D.foot B.face) ⊆ S) →
    ∃ f, f ≫ D.showCell Y b = 𝟙 _ ∧ f.over (C.inBlockQ S) := by
  intro _ _ s B b mem
  exact Air.show_splitEpi_over D Y b mem

theorem cell_split_over : (inf : S.Infinite) → (sub : S ⊆ C.model.axes) →
    ∀ (A : Plate), (mem : C.halo (D.foot A.face) ⊆ S) → ∀ i, (hi : i ∈ A.face) → ∀ c,
    BisectOver (D.act Y (A.le_left i c)) (D.act Y (A.le_right i c)) (C.inBlockQ S) := by
  intro _ _ A mem i hi c
  exact Air.cell_split_over D Y A mem i hi c

theorem step_split_over : (inf : S.Infinite) → (sub : S ⊆ C.model.axes) →
    ∀ (s : Scene), (mem : C.halo (D.foot s.face) ⊆ S) → ∀ (I : Slab) c,
    BisectOver (D.turn Y (.self s (I.le_left c))) (D.turn Y (.self s (I.le_right c)))
      (C.inBlockQ S) := by
  intro _ _ s mem I c
  exact Air.step_split_over D Y s mem I c

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
