module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse

/-!
# Endpoint labels

Transform a ticket to a vector in an arbitrary path lattice quotient.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common TruncPath Module
open scoped Analytic _root_.Matrix

variable (D : Desk)

abbrev EndLabel (ι : Shape) := Label D.d D.src D.tgt ι

section
variable (R : Type) [CommRing R]

abbrev PathEnd := P R D.d D.src D.tgt

/-- Sector identification at final vertex. -/
@[expose] def gateway (γ : ArchSector) :
    D.PathEnd R ≃ₗ[R] SectP D.XΩ R D.d D.aΩ D.bΩ (em γ) :=
  mapEquiv _ (D.sect_src γ) (D.sect_tgt γ)

/-- Integral basis at tip p. -/
def seat (p : D.Way) : Basis D.ι R (D.PathEnd R) :=
  (D.basis R).map (append p)

lemma seat_apply (p : D.Way) (i) :
    D.seat R p i = append p (D.basis R i) :=
  Basis.map_apply ..

lemma seat_base (p : D.Way) :
    D.seat R p D.height.base = cls _ _ p := by
  rw [seat_apply, basis_base, append_apply, one_comp]

lemma seat_extend (p : D.Way) (i) :
    D.seat R p i = extend R (D.seat ℤ p i) := by
  rw [seat_apply, seat_apply, D.basis_apply R, D.basis_int]
  simp [append_apply, extend_comp]

lemma seat_aug (p : D.Way) (i) :
    aug (D.seat ℤ p i) = if i = D.height.base then 1 else 0 := by
  rw [seat_apply, append_apply, aug_comp, aug_cls, mul_one, D.basis_int, ← D.rungs.augment,
    Basis.repr_self, Finsupp.single_apply]

end

section Galois

variable (m : ℕ) [NeZero m] (γ : ArchSector)

/-- Sector action on the path module. -/
@[expose] def voyage : Module.End (ZMod m) (D.PathEnd (ZMod m)) :=
  (D.gateway _ γ).symm.toLinearMap.comp <|
    (galM ..).comp (D.gateway _ 1).toLinearMap

abbrev G (p : D.Way) :=
  D.H m (D.tip_spot p 1) (D.tip_spot p γ)

lemma move_append (p : D.Way) (u) :
    D.voyage m γ (append p u) =
      append p (D.move m (D.tip_spot p 1) (D.tip_spot p γ) u) := by
  have board (τ : ArchSector) (x) :
      D.gateway (ZMod m) τ (append p x) = D.board _ (D.tip_spot p τ) x := by
    rw [board_apply, gateway, mapEquiv_apply]
  apply (D.gateway _ γ).injective
  rw [board, board_move, ← board]
  rw [voyage, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

lemma voyage_seat (p : D.Way) (i) :
    D.voyage m γ (D.seat _ p i) =
    ∑ j, D.G m γ p i j • D.seat _ p j := by
  simp_rw [seat_apply]
  rw [D.move_append]
  exact (D.sum_display _ i (append p).toLinearMap).symm

end Galois

section Label

variable {ι : Shape} (L : D.EndLabel ι) (p : D.Way)

/-- Label map to target coordinates, expressed at a chosen tip. -/
def receipt : Matrix D.ι ι ℤ :=
  Matrix.of fun i => L.z (D.seat ℤ p i)

lemma receipt_base :
    Pi.single D.height.base 1 ᵥ* D.receipt L p = L.z (cls _ _ p) := by
  rw [Matrix.single_vecMul, one_smul]
  change L.z (D.seat ℤ p D.height.base) = _
  rw [seat_base]

lemma receipt_mulVec (b : ι → ℤ) (c : ℤ) (h : ∀ q, L.z (cls _ _ q) ⬝ᵥ b = c) :
    D.receipt L p *ᵥ b = Pi.single D.height.base c := by
  have key x : L.z x ⬝ᵥ b = aug x * c := by
    induction x with
    | zero => simp
    | cls => simp [h]
    | add _ _ ha hb => rw [map_add, add_dotProduct, ha, hb, map_add, add_mul]
    | smul _ _ ha => rw [map_smul, smul_dotProduct, ha, map_smul, smul_mul_assoc]
  ext i
  change L.z (D.seat ℤ p i) ⬝ᵥ b = _
  rw [key, seat_aug, Pi.single_apply]
  split <;> simp

lemma read_seat (R : Type) [CommRing R] (i j) :
    L.read R (D.seat R p i) j = ((D.receipt L p).castInt R) i j := by
  rw [seat_extend, Label.read_extend_int, Matrix.castInt_apply]; rfl

/-- The receipt intertwines sector actions. -/
lemma receipt_gauge_iff (m : ℕ) [NeZero m] (γ : ArchSector)
    (K : Matrix ι ι (ZMod m)) :
    D.G m γ p * (D.receipt L p).castInt (ZMod m) = (D.receipt L p).castInt (ZMod m) * K ↔
      ∀ x, L.read _ (D.voyage m γ x) = L.read _ x ᵥ* K := by
  let f := (L.read _).comp (D.voyage m γ)
  let g := K.vecMulLinear.comp (L.read _)
  change _ ↔ ∀ x, f x = g x
  have h : f = g ↔ ∀ i, f (D.seat _ p i) = g (D.seat _ p i) :=
    ⟨fun e _ => e ▸ rfl, (D.seat _ p).ext⟩
  rw [← LinearMap.ext_iff, h, ← Matrix.ext_iff]
  refine forall_congr' fun i => ?_
  rw [funext_iff]
  simp only [f, g, LinearMap.comp_apply, voyage_seat, Matrix.vecMulLinear_apply, map_sum,
    Finset.sum_apply, Matrix.vecMul, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul,
    read_seat, Matrix.mul_apply]

end Label

/-- Full endpoint labels in seat coordinates. -/
def manifest (p : D.Way) : D.EndLabel D.ι :=
  ⟨(D.seat ℤ p).equivFun.toLinearMap⟩

lemma manifest_surj (p : D.Way) : Function.Surjective (D.manifest p).z :=
  (D.seat ℤ p).equivFun.surjective

lemma receipt_manifest (p : D.Way) :
    D.receipt (D.manifest p) p = 1 := by
  ext i j; rw [Matrix.one_apply]
  exact Basis.equivFun_self ..

lemma manifest_voyage (p : D.Way) (m : ℕ) [NeZero m] (γ : ArchSector) :
    ∀ x, (D.manifest p).read _ (D.voyage m γ x) =
      (D.manifest p).read _ x ᵥ* D.G m γ p := by
  rw [← D.receipt_gauge_iff _ p, receipt_manifest, Matrix.castInt_one, mul_one, one_mul]

/-- Sector paths expressed at a chosen tip. -/
abbrev sectorRep (p : D.Way) : Columns.SectorRep where
  ι := D.ι
  G _ _ γ := D.G _ γ p
  unit _ _ _ := D.H_unit ..
  lc _ _ := D.H_tip_lc _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
