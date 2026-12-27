module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Tentpole
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Core

/-!
# Existence of awnings
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory P3.Stars
open Backdrop Seat

namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary) (P : Pool C) {Q : Pool C}

theorem awning_exists : ∃ H, Nonempty (D.Awning Y P H) := by
  exact D.has_awning P Y

end Backdrop

section
variable {C : Context} (P : Pool C) (Y : Primary)

/-- Nominal awning with blank value the horizontal Lie quotient. -/
noncomputable def truss : (nominal C).Awning Y P (P.J Y) := by
  exact (Nominal.realization P Y).model

end

/-- Nominal activation from horizontal Lie quotient to singleton step.
Characterized when the axis is present and disjoint from the pool. -/
noncomputable def ignite {C : Context} (P : Pool C) (Y : Primary) (i : ℝ) (I : Slab) :
    (payQ C).obj (P.J Y) ⟶ (Backdrop.nominal C).step Y (Aster.single i) I := by
  exact (truss P Y).point (.single i I) ≫ (nominal C).skim Y (gen_single i I)


variable {C : Context} {P : Pool C} (Y : Primary)

attribute [local instance_reducible] Plate.single

@[reassoc] theorem point_skim (i I)
    (_ok : (nominal C).Aloft P (.placed (.single i I))) :
    (truss P Y).point (.single i I) ≫ (nominal C).skim Y (gen_single i I) =
      ignite P Y i I := by
  exact Eq.refl _

@[reassoc] theorem ignite_show (i I)
    (ok : (nominal C).Aloft P (.placed (.single i I))) :
    ignite P Y i I ≫ (nominal C).showCell Y (thick_single i I) =
      (truss P Y).point (.single i I) := by
  rw [← point_skim Y i I ok, Category.assoc, skim_show]
  exact Category.comp_id _

variable {Y} {Z : Primary}


@[reassoc] theorem truss_up_send (j : Y ⟶ Z) {a b}
    (h : a ≤ b) (ok : (nominal C).Aloft P b) :
    (truss P Y).up h ≫ (nominal C).seatSend j (P.mapJ j) b =
    (nominal C).seatSend j (P.mapJ j) a ≫ (truss P Z).up h := by
  exact Nominal.up_send j h ok


@[reassoc] theorem truss_undo_send (j : Y ⟶ Z) {Q i I a b}
    (d : Drop i I a b) (ok : (nominal C).Span P Q i I b) :
    (truss P Y).undo Q i I a b ≫ (nominal C).seatSend j (P.mapJ j) a =
    (nominal C).seatSend j (P.mapJ j) b ≫ (truss P Z).undo Q i I a b := by
  exact Nominal.undo_send j d ok

@[reassoc] theorem truss_point_send (j : Y ⟶ Z) {A}
    (ok : (nominal C).Aloft P (.placed A)) :
    (truss P Y).point A ≫ (nominal C).send j (.cell A) =
    (payQ C).map (P.mapJ j) ≫ (truss P Z).point A :=
  truss_up_send j (blank_le _) ok

@[reassoc] theorem ignite_send (j : Y ⟶ Z) (i I)
    (ok : (nominal C).Aloft P (.placed (.single i I))) :
    ignite P Y i I ≫ (nominal C).send j (.step (Aster.single i) I) =
    (payQ C).map (P.mapJ j) ≫ ignite P Z i I := by
  rw [← point_skim Y i I ok, ← point_skim Z i I ok, ← Category.assoc _ ((truss P Z).point _),
    ← truss_point_send j ok, Category.assoc,Category.assoc]
  rw [show (nominal C).skim Z _ = (nominal C).go Z (.skim (gen_single i I)) from rfl,
    send_go _ _ (.skim (gen_single i I))]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
