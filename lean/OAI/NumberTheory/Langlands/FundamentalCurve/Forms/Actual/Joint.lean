module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.HeightProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Access

/-!
# Detecting classes on product factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open Trop _root_.CategoryTheory

variable {k : Type} [Field k] {ι : Type} [Fintype ι]
  {R : CommAlgCat.{0} k} {B : ι → CommAlgCat.{0} k}

private lemma princ (f : ∀ i, R ⟶ B i)
    (hf : Function.Bijective (fun r : R => fun i => f i r)) (D : Trop k R)
    (h : ∀ i, Trop.map (f i).hom D ∈ principals k (B i)) :
    D ∈ principals k R := by
  change ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ u, n • Trop.map (f i).hom D = prin k u at h
  choose n hn u hu using h
  let N := ∏ i, n i
  have dvd (i) : n i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let v i := (u i) ^ (N / n i)
  obtain ⟨x, hx⟩ := hf.2 (fun i => v i)
  obtain ⟨y, hy⟩ := hf.2 (fun i => ((v i)⁻¹ : (B i)ˣ))
  have hxy : x * y = 1 := by
    apply hf.1
    funext i
    change (f i).hom (x*y) = (f i).hom 1
    rw [map_mul, map_one, show (f i).hom x = _ from congrFun hx i,
      show (f i).hom y = _ from congrFun hy i, Units.mul_inv]
  refine ⟨N, Finset.prod_pos (fun i _ => hn i), Units.mkOfMulEqOne x y hxy,
    eq_of_joint (fun i => (f i).hom) hf.1 (fun i => ?_)⟩
  have e : Units.map (f i).hom.toMonoidHom (Units.mkOfMulEqOne x y hxy) =
      (u i) ^ (N / n i) := Units.ext (congrFun hx i)
  rw [map_nsmul, map_prin, e, prin_pow, ← hu i, ← mul_smul, Nat.div_mul_cancel (dvd i)]

variable (k) in
theorem jointClass : JointClass k where
  ext {ι} _ {R B} f hf {D E} h := by
    let := Fintype.ofFinite ι
    obtain ⟨d, hd⟩ := (principals k R).mkQ_surjective (D - E)
    rw [← sub_eq_zero, ← hd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine princ f hf d fun i => ?_
    have : classMap (f i) (cl d) = 0 := by rw [hd, map_sub, h, sub_self]
    rw [classMap_cl] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
