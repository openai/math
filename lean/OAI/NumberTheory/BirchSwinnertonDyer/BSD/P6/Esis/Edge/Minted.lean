module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Precious
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Mirror

/-!
# Minted classes

The Betti analogue of minted forms. A condition stated purely
in terms of cups of units and sign projections on restriction
to the mirror complement; this is our interface with PathMark.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing Edge
open scoped BSD.Common.Analytic

namespace Edge

variable {X : QP ℚ}

abbrev gmUnit (X : QP ℚ) (u : X.space ⟶ (Common.GS.Gm ℚ).space) : X ⟶ QP.gm ℚ := ⟨u⟩

/-- Rational winding class of a unit. -/
def unitBetti (X : QP ℚ) (u : X.space ⟶ (Common.GS.Gm ℚ).space) : X.B here ℚ :=
  (gmUnit X u).B here ℚ ((QP.gmMark here).winding ℚ)

theorem precious_unit (u) : Precious X 1 (unitBetti X u) :=
  Precious.pull (gmUnit X u) (.gm ((QP.gmMark here).deg_winding))

/-- Ordered cup product, from the leftmost index to the rightmost. -/
def unitCup (X : QP ℚ) :
    {n : ℕ} → (Fin n → (X.space ⟶ (Common.GS.Gm ℚ).space)) → X.B here ℚ
  | 0, _ => bOne _ ℚ
  | _+1, u => bCup _ ℚ (unitBetti X (u 0)) (unitCup X fun i ↦ u i.succ)

theorem precious_cup {n : ℕ} (u : Fin n → (X.space ⟶ (Common.GS.Gm ℚ).space)) :
    Precious X n (unitCup X u) := by
  induction n with
  | zero => exact .one X
  | succ n ih =>
    simpa [unitCup,add_comm 1 n] using (precious_unit (X := X) (u 0)).cup (ih fun i ↦ u i.succ)

namespace Family

variable {D t : ℕ} [NeZero D] {B : Scene (X.pt here)}
  {b : Book D t B} (fam : Family X b)

/-- We use *average*, not sum. -/
def mintCoin (a : Token D t) : fam.mint.B here ℚ :=
  tiltB Swirl.sign fam.twirl (unitCup fam.mint (fam.unit a))

theorem precious_coin (a) : Precious fam.mint (t+1) (fam.mintCoin a) :=
  (precious_cup _).tilt _ _

structure Minted (x : X.B here ℚ) : Prop where
  signed (g : Swirl D t) : (fam.spin g).B here ℚ x = Swirl.sign g • x
  span : fam.enter.B here ℚ x ∈ Submodule.span ℚ (Set.range fam.mintCoin)

def mintedB : Submodule ℚ (X.B here ℚ) where
  carrier := {x | fam.Minted x}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {x y} (hx : fam.Minted x) (hy : fam.Minted y) :=
    ⟨fun g ↦ by rw [map_add,hx.signed,hy.signed,smul_add],
      by rw [map_add]; exact add_mem hx.span hy.span⟩
  smul_mem' q x (hx : fam.Minted x) :=
    ⟨fun g ↦ by rw [map_rat_smul,hx.signed,smul_comm],
      by rw [map_rat_smul]; exact Submodule.smul_mem _ _ hx.span⟩

variable {fam} {x : X.B here ℚ}

lemma Minted.fixed (h : fam.Minted x) :
    tiltB Swirl.sign fam.spin x = x :=
  (tilt_congr _ h.signed).trans (tilt_signed _ x)

lemma Minted.turn (h : fam.Minted x) (g : Signed t) :
    (fam.turn g).B here ℚ x = Signed.sign g • x :=
  h.signed _

/-- Minted classes are automatically Tate: this only needs
detection after removing the mirrors. -/
theorem Minted.precious (h : fam.Minted x) : Precious X (t+1) x := by
  have hspan : Submodule.span ℚ (Set.range fam.mintCoin) ≤ Precious.space fam.mint (t+1) :=
    Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact fam.precious_coin a)
  exact Precious.detect (i := fam.enter) fam.hinge.detect h.fixed (hspan h.span)

theorem Minted.deg (h : fam.Minted x) : (X.B here ℚ).Deg ((t+1 : ℕ) : ℤ) x :=
  h.precious.deg

end Family
end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
