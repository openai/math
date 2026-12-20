module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Tile
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs

/-!
# Interleaving full and band jets

We keep a common margin R*b on the pre-push side. On the post-push side
this becomes an aligned tuple of margins equal to b or b+1 (carry).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open Surf Jet

variable {k : Type} [Field k]


variable {S I : Type} (R : ℕ) [NeZero R] {n : ℕ}

private def packing {w : Option ℕ} :
    (Digit R × I → Jet k S n w) ≃ₗ[k] (I → Jet k S (R*n) (grow R w)) where
  toFun z i := tile R (fun j ↦ z (j,i))
  map_add' z y := funext fun _ ↦ map_add (tile R) (fun j ↦ z (j,_)) (fun j ↦ y (j,_))
  map_smul' r z := funext fun _ ↦ map_smul (tile R) r (fun j ↦ z (j,_))
  invFun v p := (tile R).symm (v p.2) p.1
  left_inv z := funext fun p ↦ congrFun ((tile R).symm_apply_apply (fun j ↦ z (j,p.2))) p.1
  right_inv v := funext fun i ↦ (tile (d := n) (w := w) R).apply_symm_apply (v i)

/-- Interleave. -/
@[no_expose] def pack :
    (Digit R × I → Jet k S n) ≃ₗ[k] (I → Jet k S (R*n)) :=
  packing R

/-- Outer chart: split a band into digits. -/
@[no_expose] def splitBand (n w : ℕ) :
    (I → Band k S (R*n) (R*w)) ≃ₗ[k] (Digit R × I → Band k S n w) :=
  (packing (w := some w) R).symm

lemma pack_apply (z : Digit R × I → Jet k S n) (i : I) :
    pack R z i = tile R (fun j ↦ z (j,i)) := by rfl

/-- Margin in an aligned post-push chart. -/
def digitMargin (b : ℕ) (p : Digit R × I) : ℤ := b + Digit.carry p.1

omit [NeZero R] in
lemma digitMargin_margins (b : ℕ) : Margins b (digitMargin (I := I) R b) := by
  intro p
  unfold digitMargin
  have := Digit.carry_bounds p.1
  omega

omit [NeZero R] in
lemma digitMargin_match [Fintype I] (b : ℕ) :
    Matching (digitMargin (I := Unit) R b) (digitMargin (I := I) R b) :=
  ⟨I, inferInstance, ⟨fun p ↦ (p.1.1,p.2), fun p ↦ ((p.1,()),p.2), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ ↦ rfl⟩

lemma pack_smul (u : Jet k S n) (z : Digit R × I → Jet k S n) :
    pack R (u • z) = (boost R u : Jet k S (R*n)) • pack R z :=
  funext fun i ↦ tile_mul R u (fun j ↦ z (j,i))

lemma pack_vertical {z : Digit R × I → Jet k S n} :
    pack R z ∈ vertical ↔ z ∈ vertical := by
  simp_rw [mem_vertical, pack_apply]
  have t := vert_tile (k := k) (S := S) (d := n) R 0
  rw [mul_zero] at t
  simp_rw [t]
  rw [Prod.forall]; exact forall_comm

lemma pack_inside (b : ℕ) {z : Digit R × I → Jet k S n} :
    pack R z ∈ inside (fun _ ↦ (R:ℤ)*b) ↔ z ∈ inside (digitMargin R b) := by
  simp only [mem_inside, pack_apply, ← mul_neg, digitMargin]
  simp_rw [hor_tile R, show ∀ x y : ℤ, -x-y = -(x+y) by intros; omega]
  rw [Prod.forall]
  exact forall_comm

variable {w : ℕ}

private lemma splitBand_symm_apply (z : Digit R × I → Band k S n w) (i : I) :
    (splitBand R n w).symm z i = tile R (fun j ↦ z (j,i)) := by rfl

lemma splitBand_smul (c : Band k S n w) (x : I → Band k S (R*n) (R*w)) :
    splitBand R n w ((boost R c : Band k S (R*n) (R*w)) • x) = c • splitBand R n w x := by
  obtain ⟨z,rfl⟩ := (splitBand R n w).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  exact funext fun i ↦ (tile_mul R c (fun j ↦ z (j,i))).symm

lemma splitBand_tip (b : ℕ) (w : ℕ) (z : Digit R × I → Jet k S n) :
    splitBand R n w (tip (fun _ ↦ (R:ℤ)*b) (R*w) (pack R z)) =
      tip (digitMargin R b) w z := by
  rw [← LinearEquiv.eq_symm_apply]
  funext i
  rw [tip_apply, pack_apply, paint_tile, splitBand_symm_apply]
  rfl

lemma splitBand_vertical (b : ℕ) (x : I → Band k S (R*n) (R*w)) :
    splitBand R n w x ∈ vertSide (digitMargin R b) w ↔ ∀ i, (x i).Vert ((R:ℤ)*b) := by
  rw [← vertSide_iff, mem_vertSide, mem_vertSide]
  constructor
  · rintro ⟨z,vz,e⟩
    exact ⟨pack R z, (pack_vertical R).mpr vz,
      (splitBand R n w).injective (by rw [splitBand_tip, e])⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨z,rfl⟩ := (pack R (n := n)).surjective v
    exact ⟨z, (pack_vertical R).mp hv, (splitBand_tip ..).symm⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
