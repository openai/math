module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.PolyRep
public import OAI.NumberTheory.BirchSwinnertonDyer.exteriorPower.Exterior

/-!
# Exterior powers as polynomial representations

Packages minors as polynomial representations and collects character
identities to be used for the Adams operation and the weight bound.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace PolyRep

open Set Matrix Polynomial

variable {A : Type} [CommRing A] {n m k : ℕ}

section

variable (e : Fin m ≃ powersetCard (Fin n) k)

def minors (g : Mat A n) : Mat A m :=
  Matrix.of fun i j =>
    (g.submatrix (powersetCard.ofFinEmbEquiv.symm (e i))
      (powersetCard.ofFinEmbEquiv.symm (e j))).det

private theorem minors_eq (b : Module.Basis (Fin n) A (Fin n → A)) (g : Mat A n) :
    minors e g =
      (LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (Matrix.toLin b b g))).submatrix e e := by
  ext
  rw [submatrix_apply, exteriorPower.toMatrix_map_apply, LinearMap.toMatrix_toLin]
  rfl

def extPower : PolyRep n m where
  run := {
    toFun := minors e
    map_one' := by
      rw [minors_eq _ (Pi.basisFun _ _), Matrix.toLin_one, exteriorPower.map_id,
        LinearMap.toMatrix_id, submatrix_one_equiv]
    map_mul' := by
      intro g h
      simp only [minors_eq _ (Pi.basisFun _ _)]
      rw [Matrix.toLin_mul _ (Pi.basisFun ..), exteriorPower.map_comp,
        submatrix_mul_equiv, ← LinearMap.toMatrix_comp] }
  transpose := by
    intro g
    change minors e (gᵀ) = (minors e g)ᵀ
    ext
    simp only [minors, transpose_apply, of_apply]
    rw [← transpose_submatrix, det_transpose]
  natural := by
    intro _ _ _ _ f g
    change minors e (g.map f) = (minors e g).map f
    ext
    simp only [minors, map_apply, of_apply, RingHom.map_det]
    rfl

def detSeries (g : Mat ℚ n) : ℚ[X] :=
  det (1 + (X : ℚ[X]) • g.map C)

theorem char_extPower (g : Mat ℚ n) :
    (extPower e).char g = (detSeries g).coeff k := by
  change (minors e g).trace = _
  let b := Pi.basisFun ℚ (Fin n)
  rw [minors_eq _ b, trace_sub, ← LinearMap.trace_eq_matrix_trace,
    exteriorPower.trace_map_eq_coeff b, LinearMap.toMatrix_toLin]
  rfl

end

def lambda (n k : ℕ) := extPower (Fintype.equivFin (powersetCard (Fin n) k)).symm

theorem char_lambda (g : Mat ℚ n) :
    (lambda n k).char g = (detSeries g).coeff k :=
  char_extPower _ _

def pairEmb (n : ℕ) : WedgeIndex n ≃ (Fin 2 ↪o Fin n) where
  toFun p := OrderEmbedding.ofStrictMono ![p.val.1,p.val.2]
    (Fin.strictMono_iff_lt_succ.mpr fun i => by
      rw [Subsingleton.elim i 0]
      exact p.prop)
  invFun e := ⟨(e 0,e 1), e.strictMono (by decide)⟩
  left_inv _ := rfl
  right_inv e := by ext i; fin_cases i <;> rfl

def wedge (n : ℕ) : PolyRep n (wedgeRank n) :=
  extPower ((wedgeEquiv n).symm.trans ((pairEmb n).trans powersetCard.ofFinEmbEquiv))

theorem wedge_entry (g : Mat A n) (i j : WedgeIndex n) :
    (wedge n).run g (wedgeEquiv n i) (wedgeEquiv n j) =
      g i.val.1 j.val.1 * g i.val.2 j.val.2 -
      g i.val.1 j.val.2 * g i.val.2 j.val.1 := by
  simp [wedge, extPower, minors, det_fin_two]
  rfl

theorem char_adams (g : Mat ℚ n) :
    (tensor n).char g - 2 * (wedge n).char g = (g * g).trace := by
  let d : Fin n × Fin n → ℚ := fun p =>
    g p.1 p.1 * g p.2 p.2 - g p.1 p.2 * g p.2 p.1
  let l := fun p => if p.1 < p.2 then d p else 0
  let σ := Equiv.prodComm (Fin n) (Fin n)
  have h₁ : (wedge n).char g = ∑ p, l p := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p => p.1 < p.2) l,
      Finset.sum_eq_zero (f := fun p : {p // ¬p.1 < p.2} => l p.val)
        (fun p _ => _root_.ite_eq_right p.prop), add_zero]
    symm
    exact Fintype.sum_equiv (wedgeEquiv n) _ ((wedge n).run g).diag
      (fun p => (_root_.ite_eq_left p.prop).trans (wedge_entry g p p).symm)
  have h₂ (p) : l p + l (σ p) = d p := by
    rcases p with ⟨i,j⟩
    rcases lt_trichotomy i j with h|rfl|h
    · simp [l, σ, h, not_lt.mpr h.le]
    · simp [l, d, σ]
    · simp [l, σ, h, not_lt.mpr h.le, d, mul_comm]
  have h₃ : (∑ p, d p) = g.trace * g.trace - (g * g).trace := by
    simp [d, Fintype.sum_prod_type, trace, mul_apply, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  have h₄ : (∑ p, l p) + ∑ p, l (σ p) = ∑ p, d p := by
    simp only [← Finset.sum_add_distrib, h₂]
  rw [σ.sum_comp l] at h₄
  rw [char_tensor, h₁, two_mul, h₄, h₃, sub_sub_cancel]

def coeff (n k : ℕ) : Fun n := fun g => (detSeries g).coeff k

theorem coeff_lambda (n k : ℕ) :
    coeff n k = (lambda n k).char :=
  funext fun g => (char_lambda g).symm

def value (n : ℕ) (a : ℚ) : Fun n :=
  fun g => det (1 + a • g)

theorem value_eval (a : ℚ) (g : Mat ℚ n) :
    value n a g = (detSeries g).eval a := by
  change (1 + a • g).det = evalRingHom a ((1 + (X : ℚ[X]) • g.map C).det)
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply]
  rw [mul_comm]
  split <;> simp

theorem value_at_one (n : ℕ) (a : ℚ) :
    value n a 1 = (1+a)^n := by
  unfold value
  rw [show (1 : Mat ℚ n) + a • 1 = (1+a) • 1 by rw [add_smul, one_smul], det_smul]
  simp

theorem coeff_zero (n : ℕ) : coeff n 0 = 1 := by
  funext g
  simpa [coeff,value, ← Polynomial.coeff_zero_eq_eval_zero] using (value_eval 0 g).symm

theorem coeff_one (n : ℕ) : coeff n 1 = (std n).char :=
  funext fun g => Matrix.coeff_det_one_add_X_smul_one g

theorem coeff_high (h : n < k) : coeff n k = 0 := by
  funext g
  unfold coeff detSeries
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Finset.powersetCard_eq_empty.mpr (by simpa), Finset.sum_empty]
  rfl

theorem value_sum (n : ℕ) (a : ℚ) :
    value n a = ∑ i ∈ Finset.range (n+1), (a^i) • coeff n i := by
  funext g
  have hd : (detSeries g).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k h => congrFun (coeff_high h) g
  rw [value_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def sq (n : ℕ) : Fun n →ₗ[ℚ] Fun n where
  toFun f g := f (g*g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sq_char (ρ : PolyRep n m) :
    sq n ρ.char = ((tensor m).comp ρ).char - (2 : ℚ) • ((wedge m).comp ρ).char := by
  funext g
  change (ρ.run (g*g)).trace = _ - _
  rw [map_mul]
  exact (char_adams _).symm

theorem sq_value (n : ℕ) (a : ℚ) :
    sq n (value n (-(a^2))) = value n a * value n (-a) := by
  funext g
  change det (1 + _ • (g*g)) = det (1 + a • g) * det (1 + (-a) • g)
  rw [← det_mul, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
    add_mul, mul_sub (a • g), one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_smul, pow_two,
    ← add_sub_assoc, sub_add_cancel]

/-- Operations of the K-source. -/
def operations (A : Type) [CommRing A] : Operations A where
  pad := SquareGL.pad A
  tensor n := (tensor n).gl A
  wedge n := (wedge n).gl A
  pad_entry h g i j := Mat.pad_entry h g.val i j
  tensor_entry g i j := tensor_entry g.val i j
  wedge_entry g i j := wedge_entry g.val i j

end PolyRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
