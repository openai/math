module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm

/-!
# Classical frame axiography for positive samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P4 Hodge Module CategoryTheory
open scoped _root_.Matrix ComplexConjugate

/-- Signed archimedean Tate period. We use the sign corresponding to
the choice of primitive in the p-adic logarithm convention:
the inverse period should project to the *same rational Lie vector*
archimedeanly as p-adically. -/
def framePeriod : ℂ := -(2 * Real.pi * Complex.I)

/-- Phase of the period determinant at p. It is different from 1
only in the Rose case, which brings in the Gaussian sign line with
the chosen period `-i`. -/
def turnP (Y : SampleSeed) (p : Nat.Primes) : BDR p :=
  match Y with
  | .rose => -algebraMap (PadicAlgCl p) _ ((ratPlace p).prolong iQbar)
  | _ => 1

/-- Phase of the period determinant at infinity. -/
def turnC : SampleSeed → ℂ
  | .rose => -Complex.I
  | _ => 1

lemma turnP_four (Y : SampleSeed) (p : Nat.Primes) : Y.turnP p ^ 4 = 1 := by
  cases Y <;> simp only [turnP, one_pow]
  have h : (-iQbar) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, iQbar_sq, neg_one_sq]
  simpa only [map_pow, map_neg, map_one] using
    congrArg (fun z => algebraMap (PadicAlgCl p) (BDR p) ((ratPlace p).prolong z)) h

lemma turnP_ne (Y : SampleSeed) (p : Nat.Primes) : Y.turnP p ≠ 0 := by
  intro h
  simpa [h] using turnP_four Y p

lemma norm_turnC (Y : SampleSeed) : ‖Y.turnC‖ = 1 := by cases Y <;> simp [turnC]

/-- A normalized local frame at every place. For positive twists. -/
structure LocalFrame (Y : SampleSeed) (n : ℕ) where
  bp (p : Nat.Primes) : Basis Y.coeff.ι ℚ_[p] (DR (base p) ((Y.obj n).localRep p).V)
  bc : Matrix Y.coeff.ι Y.coeff.ι ℂ
  bp_norm (p : Nat.Primes) :
    (((Y.obj n).localRep p).columns .dr (base p) (bp p)).det * (BDR.t p) ^ (Y.w n) = Y.turnP p
  bc_real (i : Y.coeff.ι) :
    (Y.obj n).conj.castInt ℂ *ᵥ (bc.col i) = fun j => conj (bc.col i j)
  bc_norm : bc.det * framePeriod ^ (Y.w n) = Y.turnC

/-- Period coordinates of a p-adic column. -/
abbrev LocalFrame.cp {Y : SampleSeed} {n : ℕ} (X : LocalFrame Y n)
    (p : Nat.Primes) (i : Y.coeff.ι) : Y.coeff.ι → BDR p :=
  Periods.col p (X.bp p i).val

/-- Coordinate tensor notation. -/
abbrev grid {ι κ R : Type} [Mul R] (x : ι → R) (y : κ → R)
    (i : ι × κ) : R := x i.1 * y i.2

/-- Common rational Lie generator for the Tate columns. -/
structure FrameTate (T : LocalFrame tate 0) where
  gen : Basis Unit ℚ (GS.Gm ℚ).Lie
  project_c :
    (GS.Gm ℚ).per (GS.Gm.cofIso.hom.matrix.castInt ℂ *ᵥ T.bc.col ()) =
      (GS.Gm ℚ).lieExtend ℂ (gen ())
  project_p (p : Nat.Primes) :
    (GS.Gm ℚ).cofLieChart p (Tangent.mk _ _ (
      DR.map (base p) (GS.Gm.cofIso.hom.localV p) (T.bp p ()))) =
      (GS.Gm ℚ).lieExtend ℚ_[p] (gen ())

/-- Elliptic polarization: frames (in some order) adapted to
the projection onto Lie, with a *common* orientation for all places.
Here the arrows are integral Galois-equivariant maps intertwining
wedge form and Tate line. We give only the identities needed. -/
structure FrameEll {E : EC ℚ}
    (T : LocalFrame tate 0) (X : LocalFrame (ell E) 0) where
  gen : Basis Unit ℚ E.Lie
  e : Fin 2 ≃ E.cof.ι
  pair : E.cof.tensor E.cof ⟶ Coeff.tate
  copair : Coeff.tate ⟶ E.cof.tensor E.cof
  project_c : E.per (X.bc.col (e 0)) = E.lieExtend ℂ (gen ())
  project_c_zero : E.per (X.bc.col (e 1)) = 0
  project_p (p : Nat.Primes) :
    E.cofLieChart p (Tangent.mk _ _ (X.bp p (e 0))) = E.lieExtend ℚ_[p] (gen ())
  project_p_zero (p : Nat.Primes) :
    E.cofLieChart p (Tangent.mk _ _ (X.bp p (e 1))) = 0
  pair_c : pair.matrix.castInt ℂ *ᵥ grid (X.bc.col (e 0)) (X.bc.col (e 1)) = T.bc.col ()
  pair_c_zero : pair.matrix.castInt ℂ *ᵥ grid (X.bc.col (e 1)) (X.bc.col (e 1)) = 0
  pair_p (p : Nat.Primes) :
    pair.matrix.castInt (BDR p) *ᵥ grid (X.cp p (e 0)) (X.cp p (e 1)) = T.cp p ()
  pair_p_zero (p : Nat.Primes) :
    pair.matrix.castInt (BDR p) *ᵥ grid (X.cp p (e 1)) (X.cp p (e 1)) = 0
  copair_p (p : Nat.Primes) :
    copair.matrix.castInt (BDR p) *ᵥ (T.cp p ()) =
      grid (X.cp p (e 0)) (X.cp p (e 1)) +
        grid (Periods.col p (-X.bp p (e 1)).val) (X.cp p (e 0))

/-- Compatibility on taking one more twist. -/
structure Rises {Y : SampleSeed} {n : ℕ}
    (X : LocalFrame Y n) (X' : LocalFrame Y (n+1)) : Prop where
  ord_c : X'.bc = framePeriod⁻¹ • X.bc
  ord_p (p : Nat.Primes) (i : Y.coeff.ι) :
    X'.cp p i = (BDR.t p)⁻¹ • X.cp p i

/-- A whole system of polarized frames. -/
structure FramePack where
  atSeed (Y : SampleSeed) (n : ℕ) : LocalFrame Y n
  ord (Y : SampleSeed) (n : ℕ) : Rises (atSeed Y n) (atSeed Y (n+1))
  tateBase : FrameTate (atSeed tate 0)
  ellBase (E : EC ℚ) : FrameEll (atSeed tate 0) (atSeed (ell E) 0)

lemma framePeriod_ne : framePeriod ≠ 0 := by
  simp [framePeriod, Real.pi_ne_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
