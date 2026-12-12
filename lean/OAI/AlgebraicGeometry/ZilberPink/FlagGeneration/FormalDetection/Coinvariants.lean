module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Residue
import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramReindexing
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Comparison data on residue coinvariants
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems

open Availability Function

section
variable {I J L k : Type} [Fintype I] [Fintype J] [Fintype L] [Field k]

lemma cok (A : Matrix I I k) (h : Fintype.card I - A.rank = Fintype.card J) :
    ∃ q : Matrix J I k, Exact A.mulVec q.mulVec ∧ Surjective q.mulVec := by
  have d := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Aᵀ.rank + _ = _ at d
  rw [Matrix.rank_transpose, Module.finrank_fintype_fun_eq_card] at d
  obtain ⟨B,i,e⟩ := exists_minj_range (n := J) Aᵀ.mulVecLin.ker (by omega)
  refine ⟨Bᵀ, ?_, msurj_transpose.mpr i⟩
  rw [← mat_exact_transpose, transpose_transpose, mat_exact_iff]
  exact e.symm

public lemma factor_cok {A : Matrix I I k} {q : Matrix J I k} (hq : Exact A.mulVec q.mulVec)
    {m : Matrix L I k} (h : m*A = 0) : ∃ f, f*q = m := by
  refine mat_ker_le_iff_exists_mul.mp (fun x hx => ?_)
  obtain ⟨v,rfl⟩ := (hq x).mp hx
  change m *ᵥ _ = 0
  rw [mulVec_mulVec, h, zero_mulVec]

variable [DecidableEq J]

lemma routes {A A' : Matrix I I k} {q q' : Matrix J I k} (hq : Exact A.mulVec q.mulVec)
    (hq' : q'*A' = 0) (hq'e : Surjective q'.mulVec)
    [DecidableEq I] {g : GL I k} {c : k} (h : g.val*A = c • (A'*g.val)) :
    ∃ g' : GL J k, q'*g.val = g'.val*q := by
  obtain ⟨g', e⟩ := factor_cok hq (m := q'*g.val) (by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, hq', Matrix.zero_mul, smul_zero])
  have u : IsUnit g' := by
    refine mulVec_surjective_iff_isUnit.mp fun y => ?_
    obtain ⟨x,hx⟩ := hq'e y
    obtain ⟨w,rfl⟩ := msurj_gl g x
    exact ⟨q *ᵥ w, by rw [mulVec_mulVec, e, ← mulVec_mulVec, hx]⟩
  exact ⟨u.unit, e.symm⟩

end

variable {R : Diagram}
variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq L] [Fintype L]
variable {X : ComparisonFamily R I} {C : Matrix I I R.K} {N : Matrix I I ℚ}

lemma ResidueCompatibility.rank (m : ResidueCompatibility X C N) (p : R.Pick) : C.rank = N.rank := by
  obtain ⟨t,t0,e⟩ := m.compare p
  rw [← Matrix.mul_smul] at e
  have g := ((Matrix.isUnit_iff_isUnit_det _).mp (X.P p).isUnit)
  have h := congrArg Matrix.rank e
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ g, Matrix.rank_map,
      Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_map] at h
  · exact h
  · rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr t0).pow _).mul g

public lemma ResidueCompatibility.quotient (m : ResidueCompatibility X C N) (p₀ : R.Pick) :
    ∃ (n : ℕ) (Y : ComparisonFamily R (Fin n)) (q : Matrix (Fin n) I R.K),
      Surjective q.mulVec ∧ Exact C.mulVec q.mulVec ∧ X.GoodMap Y q ∧ Y.Still := by
  let n := Fintype.card I - N.rank
  obtain ⟨b,ex,epi⟩ := cok (J := Fin n) N (by rw [Fintype.card_fin])
  obtain ⟨q,exq,epiq⟩ := cok (J := Fin n) C (by rw [Fintype.card_fin, m.rank p₀])
  have c := (mat_exact_scalar (Rat.castHom R.C) ..).mpr ex
  have d := (mat_exact_scalar (Rat.castHom R.D) ..).mpr ex
  have ce := (surjective_mulVec_map_iff b (Rat.castHom R.C)).mpr epi
  have de := (surjective_mulVec_map_iff b (Rat.castHom R.D)).mpr epi
  choose t _ ht using m.compare
  choose P hP using fun p => routes ((mat_exact_scalar (R.σ p) ..).mpr exq)
    (mat_exact_mul c) ce (ht p)
  choose H hH using fun p => routes c (mat_exact_mul c) ce (m.act p)
  choose t' _ ht' using m.move
  choose A hA using fun p n => routes d (mat_exact_mul d) de (ht' p n)
  refine ⟨n, ⟨P,H,fun _ _ => 1,A⟩, q, epiq, exq, ⟨fun _ => b, b.map (Rat.castHom R.D),
    hP, hH, ?_, hA⟩, ⟨fun _ _ => rfl, ?_⟩⟩
  · intro p τ
    obtain ⟨M,h⟩ := m.spin_sub p τ
    dsimp only [Units.val_one]
    rw [Matrix.one_mul, sub_eq_iff_eq_add.mp h, Matrix.mul_add, Matrix.mul_one,
      ← Matrix.mul_assoc, mat_exact_mul c, Matrix.zero_mul, zero_add]
  · intro p i j
    obtain ⟨M,h⟩ := m.move_sub p i j
    change A p i = A p j
    apply Units.ext
    apply mat_cancel_right de
    rw [← hA, ← hA, ← sub_eq_zero, ← Matrix.mul_sub, h, ← Matrix.mul_assoc, mat_exact_mul d,
      Matrix.zero_mul]

variable {Y : ComparisonFamily R J} {Z : ComparisonFamily R L}

lemma msurj_step {k : Type} [Field k] {f : Matrix J I k} {d : Matrix J I k}
    {X : GL I k} {Y : GL J k}
    (h : f * X.val = Y.val * d) (e : Surjective f.mulVec) :
    Surjective d.mulVec := by
  rwa [← msurj_mul_iff_right (mbij_gl Y), ← h, msurj_mul_iff_left (msurj_gl X)]

/-- If good after composing with a good epi then good. -/
public lemma desc_good {q : Matrix J I R.K} (hq : X.GoodMap Y q) (epi : Surjective q.mulVec)
    {g : Matrix L J R.K} (h : X.GoodMap Z (g*q)) : Y.GoodMap Z g := by
  let b := X.rat Y q
  obtain ⟨d,a⟩ := hq.realizes
  obtain ⟨b',d',a'⟩ := h
  have eq p : (b' p).map (Rat.castHom R.C) =
      Y.betti Z g p * (b p).map (Rat.castHom R.C) := by
    rw [a'.betti, a.betti]
    unfold ComparisonFamily.betti
    rw [Matrix.map_mul]
    simp [Matrix.mul_assoc]
  choose s hs using fun p =>
    mulVec_surjective_iff_exists_right_inverse.mp ((hq.msurj p).mpr epi)
  let c p := b' p * s p
  have ec p : (c p).map (Rat.castHom R.C) = Y.betti Z g p := by
    rw [Matrix.map_mul, eq, Matrix.mul_assoc, ← Matrix.map_mul, hs, Matrix.map_one,
      Matrix.mul_one] <;> simp
  have ec' p : c p * b p = b' p := by
    apply Matrix.map_injective (Rat.castHom R.C).injective
    simp only [Matrix.map_mul, ec, eq]
  have sb p := (surjective_mulVec_map_iff (b p) (Rat.castHom R.C)).mpr ((hq.msurj p).mpr epi)
  let t : Matrix I J R.D := Classical.epsilon fun t => d*t = 1
  refine ⟨c, d'*t, fun p => ?_, fun p => ?_, fun p τ => ?_, fun p n => ?_⟩
  · rw [ec, ComparisonFamily.betti, Matrix.mul_assoc]
    simp
  · apply mat_cancel_right (sb p)
    rw [Matrix.mul_assoc, ← a.H, ← Matrix.mul_assoc, Matrix.mul_assoc (Z.H p).val,
      ← Matrix.map_mul, ec', a'.H]
  · apply mat_cancel_right (sb p)
    rw [Matrix.mul_assoc, ← a.spin, ← Matrix.mul_assoc, Matrix.mul_assoc (Z.spin p τ).val,
      ← Matrix.map_mul, ec', a'.spin]
  · have et : d*t = 1 :=
      Classical.epsilon_spec (mulVec_surjective_iff_exists_right_inverse.mp
        (msurj_step (a.move p n) ((surjective_mulVec_map_iff ..).mpr ((hq.msurj p).mpr epi))))
    symm
    rw [← Matrix.mul_assoc, ← a'.move, ← ec', Matrix.map_mul,
        Matrix.mul_assoc _ _ (X.move p n).val, a.move]
    simp [Matrix.mul_assoc, et]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
