module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Ops
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBBasis
import OAI.RingTheory.Frobenius.Localization
import OAI.RingTheory.Frobenius.AlgebraicIndependence

/-!
# Unit p-bases in Laurent rings

Global Laurent ring: by localization in p-basis theory.
Local: read p-coordinates by series contraction.
For the geometric boundary rings (not completed), use
periodicity under coefficient Frobenius.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La

open Syn LaurentPolynomial

variable (p : ℕ) [Fact p.Prime]

section
variable (R : Type*) [CommRing R] [CharP R p] [PerfectRing R p]

open OAI.RingTheory.Frobenius

lemma pbLaurent : PB p (T 1 : LaurentPolynomial R) := by
  refine ⟨isUnit_T 1, OAI.NumberTheory.Transcendence.fro_char C (CharP.cast_eq_zero R p), ?_⟩
  have h : IsPBasis p (fun _ : Unit => (Polynomial.X : Polynomial R)) := by
    simpa using (isPBasis_mvPolynomial_X p R Unit).map
      (MvPolynomial.uniqueAlgEquiv R Unit) (MvPolynomial.uniqueAlgEquiv R Unit).bijective
  rw [← Polynomial.toLaurent_X]
  exact h.localization (Submonoid.powers Polynomial.X) (LaurentPolynomial R)

open LaurentSeries

variable {R} (v : Bool)

omit [PerfectRing R p] in
private lemma coeff_sum (c : Fin p → LaurentSeries R) (i : Fin p) (j : ℤ) :
    (PB.sum p (ι v (T 1)) c).coeff (p * j + sgn v * i.val) = (c i).coeff j ^ p := by
  rw [PB.sum, HahnSeries.coeff_sum]
  simp only [← map_pow, T_pow]
  simp only [mul_one, ι_T, HahnSeries.coeff_mul_single]
  rw [Finset.sum_eq_single i, add_sub_cancel_right, ← Lσ_frobenius, coeff_Lσ_mul]
  · rfl
  · intro k _ ne
    rw [← Lσ_frobenius, coeff_Lσ, ite_eq_right]
    rw [add_sub_assoc, dvd_add_right (dvd_mul_right ..), ← mul_sub]
    have h : IsUnit (sgn v) := by cases v <;> simp [sgn]
    rw [h.dvd_mul_left, ← Int.modEq_iff_dvd, Int.ModEq,
        Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · simp

private lemma index (n : ℤ) : ∃ j : ℤ, ∃ i : Fin p, (p : ℤ) * j + sgn v * i.val = n := by
  obtain ⟨⟨j,i⟩,h⟩ := (Int.divModEquiv p).symm.surjective (sgn v * n)
  change j * (p:ℤ) + i.val = _ at h
  refine ⟨sgn v * j, i, ?_⟩
  rw [mul_left_comm, ← mul_add, mul_comm (p : ℤ), h, sgntwist]

variable (R) in
lemma pbSeries : PB p (ι v (T 1) : LaurentSeries R) := by
  refine PB.of_sum ((isUnit_T 1).map _) (OAI.NumberTheory.Transcendence.fro_char (ι v) (pbLaurent p R).char)
    ⟨?_,?_⟩
  · intro c d h
    ext i j
    refine (PerfectRing.bijective_frobenius (p := p)).injective ?_
    rw [← coeff_sum p v, ← coeff_sum p v, h]
  · intro x
    let q : ℕ+ := ⟨p, NeZero.pos p⟩
    refine ⟨fun i => Lequiv (frobeniusEquiv R p).symm
      (contract q (x * HahnSeries.single (-(sgn v * i.val)) 1)), ?_⟩
    ext n
    obtain ⟨j,i,rfl⟩ := index p v n
    rw [coeff_sum, coeff_Lequiv, frobeniusEquiv_symm_pow_p,
        coeff_contract, HahnSeries.coeff_mul_single, sub_neg_eq_add, mul_one]
    rfl

lemma coeff_π_series (x : LaurentSeries R) (j : ℤ) :
    ((pbSeries p R v).π x).coeff j ^ p = x.coeff (p * j) := by
  rw [PB.π_apply, ← coeff_sum p v, PB.sum_coeff]
  simp

lemma coeff_π_laurent (x : LaurentPolynomial R) (j : ℤ) :
    ((pbLaurent p R).π x).coeff j ^ p = x.coeff (p * j) := by
  have h := coeff_π_series p false (ι false x) j
  rw [(pbLaurent p R).π_map _ _ rfl] at h
  simpa [coeff_ι, sgn] using h

omit [CharP R p] [PerfectRing R p] in
lemma Gδ_t_forPB : Gδ (T 1 : LaurentPolynomial R) = T 1 := by
  ext
  rw [coeff_Gδ]
  simp only [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split <;> subst_vars <;> simp

lemma δ_laurent (x : LaurentPolynomial R) : (pbLaurent p R).δ x = Gδ x :=
  DFunLike.congr_fun ((pbLaurent p R).eq_δ (D := Gδ) Gδ_t_forPB).symm x

lemma δ_series (x : LaurentSeries R) : (pbSeries p R v).δ x = Lδ v x :=
  DFunLike.congr_fun ((pbSeries p R v).eq_δ (D := Lδ v)
    ((ι_Gδ v (T 1)).symm.trans (congrArg (ι v) Gδ_t_forPB))).symm x

end

lemma pbG : PB p (T 1 : G p) := pbLaurent _ _
lemma pbL (v : Bool) : PB p (ι v (T 1) : L p) := pbSeries _ _ _
lemma pbGg : PB p (T 1 : Gg p) := pbLaurent _ _

lemma pbLg (v : Bool) : PB p (ιg v (T 1) : Lg p) := by
  let f := (lg p).subtype
  have inj : Function.Injective f := Subtype.val_injective
  have h := pbSeries p (k p) v
  have eq : f (ιg v (T 1)) = ι v (T 1) := rfl
  refine PB.of_sum ((isUnit_T 1).map _) (OAI.NumberTheory.Transcendence.fro_char (ιg v) (pbGg p).char)
    ⟨?_,?_⟩
  · intro c d e
    apply_fun f at e
    rw [PB.sum_map, PB.sum_map, eq] at e
    exact funext fun i => inj (congrFun (h.bijective.injective e) i)
  · intro x
    have mem i : h.coeff (f x) i ∈ lg p := by
      refine Returns.map x.property (fun y => h.coeff y i) ?_
      exact fun y => h.coeff_map (Lequiv (ak p)).toRingHom h
        ((Lequiv_ι _ _ _).trans (congrArg _ (Gmap_T _ _))) y i
    refine ⟨fun i => ⟨_,mem i⟩, inj ?_⟩
    rw [PB.sum_map, eq]
    exact h.sum_coeff _

lemma coeff_π_Lg (v : Bool) (x : Lg p) (j : ℤ) :
    ((pbLg p v).π x).val.coeff j ^ p = x.val.coeff (p * j) := by
  have h := coeff_π_series p v ((lg p).subtype x) j
  rw [(pbLg p v).π_map (lg p).subtype (pbSeries p _ v) rfl] at h
  exact h

lemma val_δ_Lg (v : Bool) (x : Lg p) :
    ((pbLg p v).δ x).val = Lδ v x.val :=
  ((pbLg p v).δ_map (lg p).subtype (pbSeries p _ v) rfl x).symm.trans
    (δ_series p v _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
