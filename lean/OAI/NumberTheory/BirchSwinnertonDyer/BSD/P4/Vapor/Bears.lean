module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Precip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume.Dew
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro

/-!
# Column calculus

A BDR column is certified by a Vapor column when, on every phase and
in-band leg, in disk basis coordinates the BDR column has entries in BDR+
lifting the jet read from Vapor. These readings are unique and
compatible with tensor products and integral coefficient maps (with dew data).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common.Hodge Disk P3 CategoryTheory _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix Kronecker
variable {p : Nat.Primes} {a b : ℝ} {τ : ℕ} {I J : Type}
variable {x y : Wrd I}

/-- Evaluated right-from-white basis at leg i. -/
def panel (x : Wrd I) (q : Phase p) (i : ℤ) :=
  (x.diskBasis p fun j => freq p j.2 q).map (Mer.eval p i)

def Bears (x : Wrd I) (P : Matrix x.ι J (BDR p))
    (v : Matrix x.ι J (Vapor p a b τ)) : Prop :=
  ∀ q i hi, ∃ C : Matrix x.ι J (BDRPlus p),
    C.map (incPlus p) = (panel x q i).inv * P ∧
    C.map (algebraMap _ _) = v.map (eval q i hi)

namespace Bears
variable {P : Matrix x.ι J (BDR p)} {v : Matrix x.ι J (Vapor p a b τ)}

lemma unique (h : Bears x P v) {w : Matrix x.ι J (Vapor p a b τ)} (h' : Bears x P w) :
    v = w := by
  refine matrix_ext fun q i hi => ?_
  obtain ⟨C,c,j⟩ := h q i hi
  obtain ⟨D,d,k⟩ := h' q i hi
  rw [← j,← k,Matrix.map_injective (BDRPlus.inj p) (c.trans d.symm)]

lemma sum {K : Type*} (s : Finset K) {P : K → Matrix x.ι J (BDR p)}
    {v : K → Matrix x.ι J (Vapor p a b τ)} (h : ∀ k, Bears x (P k) (v k)) :
    Bears x (∑ k ∈ s, P k) (∑ k ∈ s, v k) := by
  intro q i hi
  choose C hc hj using fun k => h k q i hi
  refine ⟨∑ k ∈ s, C k, ?_, ?_⟩
  · rw [Matrix.mul_sum]
    ext
    simp [Matrix.sum_apply, ← hc]
  · ext j l
    simp [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun m => m j l) (hj k)

lemma submatrix {K : Type} (h : Bears x P v) (f : K → J) :
    Bears x (P.submatrix id f) (v.submatrix id f) := by
  intro q i hi
  obtain ⟨C,hc,hj⟩ := h q i hi
  refine ⟨C.submatrix id f, ?_, ?_⟩
  · exact Matrix.ext fun j k => congrArg (fun m => m j (f k)) hc
  · exact Matrix.ext fun j k => congrArg (fun m => m j (f k)) hj

private lemma cross {k l m n R S F : Type} [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S]
    (P : Matrix k l R) (Q : Matrix m n R) (f : F) :
    (P ⊗ₖ Q).map f = P.map f ⊗ₖ Q.map f := Matrix.ext fun _ _ => map_mul f _ _

lemma tensor {K : Type} {Q : Matrix y.ι K (BDR p)} {w : Matrix y.ι K (Vapor p a b τ)}
    (h : Bears x P v) (h' : Bears y Q w) :
    Bears (x*y) (P ⊗ₖ Q) (v ⊗ₖ w) := by
  intro q i hi
  obtain ⟨C,hc,hj⟩ := h q i hi
  obtain ⟨D,hd,hk⟩ := h' q i hi
  refine ⟨C ⊗ₖ D, ?_, ?_⟩
  · rw [panel, WW.diskBasis_mul, MIso.map_tensor,cross,hc,hd,Matrix.mul_kronecker_mul]
    rfl
  · rw [cross,hj,hk,cross]

lemma single (A : Primary) {c : ℝ} (hb : b ≤ c) (u : A.dR p) (j : I) :
    Bears (.ins (.plus A) j c) (A.periodCol u) (col A a b τ c u) := by
  intro q i hi
  exact ⟨_, A.map_jetCol (lt_freq hb q i hi) u, (eval_col ..).symm⟩

lemma map (h : Bears x P v) (f : x.coeff ⟶ y.coeff)
    {T : Matrix y.ι x.ι (Brume p)} (t : Brume.Dew p x y f.matrix T) :
    Bears y (f.matrix.castInt (BDR p) * P) (T.map (of p a b τ) * v) := by
  intro q i hi
  obtain ⟨C,hc,hj⟩ := h q i hi
  let B := (T.map (Brume.eval q)).map (legPlus p i)
  have lift : B.map (incPlus p) =
      (panel y q i).inv * f.matrix.castInt (BDR p) * (panel x q i).val := by
    have e : B.map (incPlus p) = ((T.map (Brume.eval q)).map (Mer.of p)).map (Mer.eval p i) :=
      Matrix.ext fun _ _ => (Mer.eval_of ..).symm
    have cast : ((f.matrix.castInt ℤ_[p]).map (algebraMap _ (Mer p))).map (Mer.eval p i)
        = f.matrix.castInt (BDR p) := by ext; simp
    rw [e, t q, WW.atlas_transition, Coeff.Hom.act, Matrix.mul_assoc (f.matrix.castInt _),
      ← map_mul, inv_mul_cancel,map_one,Matrix.mul_one,Matrix.map_mul,Matrix.map_mul,cast]
    rfl
  have jet : B.map (algebraMap _ (Jet p τ)) = (T.map (of p a b τ)).map (eval q i hi) :=
    Matrix.ext fun _ _ => (eval_of ..).symm
  refine ⟨B * C, ?_, ?_⟩
  · rw [Matrix.map_mul, lift,hc, Matrix.mul_assoc, MIso.val_inv_mul, Matrix.mul_assoc]
  · rw [Matrix.map_mul, jet,hj, Matrix.map_mul]

end Bears
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
