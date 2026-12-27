module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Precious
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphResonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Arrows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist

/-!
# Precious classes give cord morphisms

The key step is cancellation along an injection.
Use the Tate twist by degree throughout.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing Cord

namespace Precious
open scoped BSD.Common.Analytic

variable {X Y : QP ℚ} {n : ℕ}

private theorem cord_pull (f : Y ⟶ X) (n : ℕ) :
    (X.cordQ.twist n).HomQ (Y.cordQ.twist n) (f.B here ℚ).overQ :=
  (f.cord_bPull placeQ).twist n

private theorem cord_detect {G : Type} [Group G] [Fintype G] {χ : G →* ℤˣ}
    {p : G → (X ⟶ X)} {i : Y ⟶ X} (hd : Detect χ p i)
    {x} (ht : tiltB χ p x = x)
    (hi : (Y.cordQ.twist n).FixedQ (i.B here ℚ x)) :
    (X.cordQ.twist n).FixedQ x := by
  have hp : (X.cordQ.twist n).HomQ (X.cordQ.twist n) (tiltB χ p) := by
    rw [tiltB_eq]
    exact hom_sum_apply fun g _ ↦ (cord_pull (p g) n).smul _
  apply (((hp.sub (hom_id _)).prod (cord_pull i n)).fixed_iff (fun _ ↦ hd.inj) _).mp
  change ((X.cordQ.twist n).prod (Y.cordQ.twist n)).FixedQ
    (tiltB χ p x - x, i.B here ℚ x)
  rw [ht, sub_self]
  exact (hom_inr (X.cordQ.twist n) _).fixed hi

private theorem cord_cup {m : ℕ} {x y}
    (hx : (X.cordQ.twist m).FixedQ x) (hy : (X.cordQ.twist n).FixedQ y) :
    (X.cordQ.twist (m+n : ℕ)).FixedQ (bCup _ ℚ x y) :=
  ((X.cord_bCup placeQ).twist m n (m+n : ℕ) (by omega)).fixed hx hy

private theorem cord_gm_slice (x : (QP.gm ℚ).cordOne.space) :
    ((QP.gm ℚ).cordOne.twist 1).FixedQ x := by
  obtain ⟨q,rfl⟩ := ((QP.gmMark here).windingIso ℚ).surjective x
  have h : ((tate meshQ (-1)).twist 1).FixedQ q :=
    (Over.twist_cancel (unit meshQ) (-1) 1 (by decide)).symm.fixed (fixed_const meshQ q)
  exact ((QP.cord_gm_winding placeQ).twist 1).fixed h

private theorem cord_gm {x} (h : ((QP.gm ℚ).B here ℚ).Deg 1 x) :
    ((QP.gm ℚ).cordQ.twist 1).FixedQ x :=
  (((QP.gm ℚ).cordKit placeQ).incl 1).twist 1 |>.fixed (cord_gm_slice ⟨x,h⟩)

theorem fixed {x} (h : Precious X n x) :
    (X.cordQ.twist n).FixedQ x := by
  induction h with
  | zero => exact fixed_zero _
  | add _ _ ix iy => exact ix.add iy
  | smul q _ ix => exact ix.smul q
  | one X => exact X.cordQ.over_twist_zero.symm.fixed (X.cord_bOne placeQ)
  | cup _ _ ix iy => exact cord_cup ix iy
  | pull f _ ix => exact (cord_pull f _).fixed ix
  | gm h => exact cord_gm h
  | detect hd ht _ ih => exact cord_detect hd ht ih

theorem cord {x} (h : Precious X n x) :
    (unit meshQ).HomQ (X.cordQ.twist n) (LinearMap.toSpanSingleton ℚ _ x) :=
  h.fixed.hom

theorem mem_F {x} (h : Precious X n x) :
    ExtQ.emb ℂ x ∈ (X.realize (placeQ ())).F n := by
  have hm := ((Dia.of X).cord_mh placeQ ()).twist n
  have h1 := mh_unit placeQ ()
  have hf := h.cord.filtered h1 hm
  have e := hf.f 0 (x := ExtQ.emb ℂ (1 : ℚ)) (by simp [Hodge.tate,Hodge.spot])
  rw [ExtQ.baseChange_emb] at e
  change ExtQ.emb ℂ ((1:ℚ) • x) ∈ (X.realize (placeQ ())).F (0 + n) at e
  rwa [one_smul,zero_add] at e

end Precious
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
