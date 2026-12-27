module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalAlt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Winding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action

/-!
Galois compatibility of Betti realization in cycle coordinates.

Proof for `skim`: modulo prime powers, use evaluation on period loops
and lift through multiplication by that prime power. Their endpoints
transform under the action in the definition of `cof`, so
`QP.gal_evalLoop` applies. This suffices for adic and other
coefficients by generation.

Passage from `skim` to `fetch` uses the similitude property `luff_act`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD Plate Sing CategoryTheory
open _root_.Matrix Matrix

public noncomputable section
namespace BSD.Common
open scoped Analytic
open GS

namespace AV
variable (E : AV ℚ) (b : ℚ →+* ℂ)

/-- Endpoint upon dividing a period representative. -/
def endB (n : ℕ) (x : E.cofShape → ℤ) : E.pt b :=
  E.expB b ((n : ℂ)⁻¹ • E.perZ x)

lemma nsmul_endB (n : ℕ) [NeZero n] (x) : n • E.endB b n x = 0 := by
  rw [endB, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_inv_smul₀ (by exact_mod_cast NeZero.ne n), expB_perZ]

lemma map_endpointB (h : qbarComplex.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) = b)
    (n x) :
    E.map _ h (E.emptyMotive.endpoint n x) = E.endB b n x := by
  obtain rfl := Subsingleton.elim b (algebraMap ℚ ℂ)
  rw [endB,expB_algebraMap]
  exact E.emptyMotive.map_endpoint ..

@[expose] def ladder (n : ℕ) : E.qp ⟶ E.qp := ⟨(n • 𝟙 E.toGS).space⟩

lemma ladder_app (n : ℕ) (x : E.pt b) :
    (E.ladder n).hom.app b x = n • x := rfl

/-- Lift the period loop through multiplication by n. -/
lemma lift_perLoop (n : ℕ) [NeZero n] (x)
    (s t : E.pt b) (hs : s = 0) (ht : t = E.endB b n x) :
    ∃ p : Path (0 : E.pt b) 0, PathQ.mk p = E.perLoop b x ∧
      ∃ q : Path s t, ∀ u, n • q u = p u := by
  subst s t
  refine ⟨_,rfl, ?_⟩
  let y := (n : ℂ)⁻¹ • E.perZ x
  have hy : n • y = E.perZ x := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_inv_smul₀ (by exact_mod_cast NeZero.ne n) _
  refine ⟨((Path.segment 0 y).map (E.expB_isCoveringMap b).continuous).cast
    (map_zero _).symm rfl, fun u ↦ ?_⟩
  change n • E.expB b (Path.segment 0 y u) = E.expB b (Path.segment 0 _ u)
  simp [Path.segment_apply, AffineMap.lineMap_apply]
  rw [← map_nsmul, smul_comm n, hy]

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : ℚ →+* Ω) (σ τ : Ω →+* ℂ)

private lemma gal_perLoop (n : ℕ) [NeZero n] {x y}
    (h : E.emptyMotive.Transform (swapGal σ τ) n x y)
    {a : E.qp.B (σ.comp r) (ZMod n)} (ha : (E.qp.B (σ.comp r) (ZMod n)).Deg 1 a) :
    evalLoop (E.perLoop (τ.comp r) y) (E.qp.gal (ZMod n) r σ τ a) =
      evalLoop (E.perLoop (σ.comp r) x) a := by
  let z : E.pt r := E.map (liftQbar σ) (Subsingleton.elim _ _) (E.emptyMotive.endpoint n x)
  have hσ : E.map σ rfl z = E.endB (σ.comp r) n x := by
    rw [← E.map_endpointB _ (Subsingleton.elim _ _), GS.map_map]
    exact E.map_congr (RingHom.ext (apply_liftQbar σ)) _
  have hτ : E.map τ rfl z = E.endB (τ.comp r) n y := by
    rw [← E.map_endpointB _ (Subsingleton.elim _ _), GS.map_map, h.endpoint]
    let g := swapGal σ τ
    change _ = E.map _ _ (E.map g.toAlgHom.toRingHom (Subsingleton.elim _ _) _)
    rw [GS.map_map]
    exact E.map_congr (RingHom.ext (swapGal_spec σ τ)).symm _
  obtain ⟨p,hpx,hp⟩ := E.lift_perLoop _ n _ _ _ (map_zero (E.map σ rfl)) hσ
  obtain ⟨q,hqy,hq⟩ := E.lift_perLoop _ n _ _ _ (map_zero (E.map τ rfl)) hτ
  rw [← hpx, ← hqy]
  refine QP.gal_evalLoop (E.ladder n) r σ τ (0 : E.pt r) z ?_ p q hp hq a ?_
  · change n • (0 : E.pt r) = n • E.map _ _ _
    rw [smul_zero, ← map_nsmul, OneMotive.smul_endpoint _ (NeZero.ne _),
      Subsingleton.elim (E.emptyMotive.proj x) 0, map_zero,map_zero,map_zero]
  · refine (E.bPull_nsmul _ n ha).trans ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

private lemma z_skim_gal_perDual (p : Nat.Primes) (j i) :
    E.skim (τ.comp r) ℤ_[p]
      (E.qp.gal ℤ_[p] r σ τ (E.perDual (σ.comp r) ℤ_[p] j)) i =
    E.cof.act p (swapGal τ σ) j i := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  let n := p.val ^ k
  let f := PadicInt.toZModPow (p := p) k
  let a := E.perDual (σ.comp r) ℤ_[p] j
  obtain ⟨X,hX⟩ := E.emptyMotive.exists_transformMat (swapGal τ σ) (NeZero.ne n)
  rw [skim_apply]
  change f.toAddMonoidHom (evalLoop _ (E.qp.gal _ _ _ _ a)) =
    ((E.emptyMotive.cof.act p (swapGal τ σ)).map f) j i
  erw [← evalLoop_bCoeff, E.qp.bCoeff_gal _ _ _ f, bCoeff_perDual _ _ f,
    ← E.gal_perLoop r τ σ n (hX.col i)
      ((E.qp.gal _ r σ τ).deg₀ (E.deg_perDual ..)),
    E.qp.gal_inverse, evalLoop_perDual, OneMotive.act_red hX]
  simp

variable (p : Nat.Primes) {A : Type} [CommRing A] [GalTag A] (f : ℤ_[p] →+* A)

private lemma skim_gal_perDual (j i) :
    E.skim (τ.comp r) A
      (E.qp.gal A r σ τ (E.perDual (σ.comp r) A j)) i =
    f (E.cof.act p (swapGal τ σ) j i) := by
  erw [← E.z_skim_gal_perDual r σ τ, ← bCoeff_perDual _ _ f,
    ← E.qp.bCoeff_gal _ _ _ f, skim_bCoeff]
  rfl

theorem skim_gal (a) :
    E.skim (τ.comp r) A (E.qp.gal A r σ τ a) =
      ((E.cof.act p (swapGal τ σ)).map f)ᵀ *ᵥ E.skim (σ.comp r) A a := by
  ext i
  have h := E.skim_part (τ.comp r) 1 (E.qp.gal A r σ τ a)
  rw [_root_.ite_eq_left rfl] at h
  erw [← h, DG.Hom.part_apply, sub_zero, ← sum_skim_perDual, map_sum,map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  erw [E.qp.gal_smul, skim_smul, Pi.smul_apply, E.skim_gal_perDual r σ τ p f]
  exact mul_comm ..

end AV

namespace EC
variable (E : EC ℚ) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (r : ℚ →+* Ω) (σ τ : Ω →+* ℂ)
  (p : Nat.Primes) {A : Type} [CommRing A] [GalTag A] (f : ℤ_[p] →+* A)

private lemma orient (g : GalAbs ℚ) :
    E.luff.castInt A * ((E.cof.act p g⁻¹).map f)ᵀ =
      ((cycl A g)⁻¹).val • ((E.cof.act p g).map f * E.luff.castInt A) := by
  let J := E.luff.castInt ℤ_[p]
  have h : J * (E.cof.act p g⁻¹)ᵀ =
      ((cycl ℤ_[p] g)⁻¹).val • (E.cof.act p g * J) := by
    have h₁ : (E.cof.act p g⁻¹)ᵀ * J * E.cof.act p g⁻¹ =
        (cycl ℤ_[p] g⁻¹).val • J := E.luff_act ..
    have h₂ := congrArg (· * E.cof.act p g) h₁
    rw [Matrix.mul_assoc, ← map_mul (E.cof.act p), inv_mul_cancel,
      map_one (E.cof.act p), Matrix.mul_one, Matrix.smul_mul, map_inv (cycl ℤ_[p])] at h₂
    have h₃ := congrArg (fun x ↦ J * x * J) h₂
    rw [← Matrix.mul_assoc, Matrix.mul_assoc, E.mul_self_luff_cast,
      Matrix.mul_neg, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      E.mul_self_luff_cast, Matrix.neg_mul, Matrix.one_mul, smul_neg,
      Matrix.neg_mul, Matrix.smul_mul] at h₃
    exact neg_injective h₃
  have jm : J.map f = E.luff.castInt A := by ext; simp [J]
  ext i j
  rw [← jm, ← transpose_map, ← f.map_matrix_mul, h, Matrix.smul_apply,
    smul_eq_mul, _root_.map_mul, map_cycl_inv, f.map_matrix_mul]
  rfl

theorem fetch_gal (x) :
    E.fetch (τ.comp r) A (E.qp.gal A r σ τ x) =
      ((cycl A (swapGal σ τ))⁻¹).val •
        ((E.cof.act p (swapGal σ τ)).map f *ᵥ E.fetch (σ.comp r) A x) := by
  rw [fetch_apply,fetch_apply,E.skim_gal r σ τ p f,
    ← inv_swapGal σ τ, mulVec_mulVec, orient, smul_mulVec, mulVec_mulVec]

theorem fetch_galAt {a b} (ha : σ.comp r = a) (hb : τ.comp r = b) (x) :
    E.fetch b A (E.qp.galAt A r σ τ ha hb x) =
      ((cycl A (swapGal σ τ))⁻¹).val •
        ((E.cof.act p (swapGal σ τ)).map f *ᵥ E.fetch a A x) := by
  subst a b; exact E.fetch_gal ..

theorem fetch_gact (r : ℚ →+* Qbar) (g : GalAbs ℚ) (x) :
    E.fetch (arch r) A (E.qp.gact r A g x) =
      ((cycl A g)⁻¹).val •
        ((E.cof.act p g).map f *ᵥ E.fetch (arch r) A x) := by
  have hg : g ∈ fixer r := by exact Subsingleton.elim ..
  rw [← QP.galAt_eq_gact _ _ _ hg,
    E.fetch_galAt _ _ _ p f, show swapGal _ _ = g from swapGal_qbar g]

end EC
end BSD.Common

end
end OAI.NumberTheory.BirchSwinnertonDyer
