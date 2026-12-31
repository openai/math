module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteLocal

/-!
# Primitive pairs

Our sites have a primitive pair of natural numbers and a torsion twist.
This gives a simple height formula, and also enables archimedean
matrix constructions with rounding over ℤ instead of 𝓞.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open _root_.NumberField
variable {F : LField}

namespace DyadRoot
variable {ζ : DyadRoot}

lemma Over.pow_eq_one (h : Over ζ F) {m : ℕ} (hm : ζ ∈ grid m) :
    eval' F ζ ^ (2 ^ m : ℕ) = 1 := by
  apply RingOfIntegers.ext; apply F.emb.injective
  simp [h.emb_eval', mem_grid_iff.mp hm]

lemma Over.isUnit (h : Over ζ F) : IsUnit (eval' F ζ) := by
  obtain ⟨m, hm⟩ := exists_mem_grid ζ
  apply IsUnit.of_pow_eq_one (h.pow_eq_one hm)
  positivity

lemma Over.abv_eval' (h : Over ζ F) (v : AbsoluteValue F ℝ) : v (eval' F ζ) = 1 := by
  obtain ⟨m, hm⟩ := exists_mem_grid ζ
  apply pow_left_strictMonoOn₀ (n := 2 ^ m) (by positivity) |>.injOn (v.nonneg _) zero_le_one
  dsimp only
  rw [one_pow, ← map_pow]
  simpa using congrArg (fun x : 𝓞 F => v x) (h.pow_eq_one hm)

@[simp] lemma over_one : Over 1 F := by
  rw [Over, map_one]
  exact F.subfield.one_mem

@[simp] lemma eval'_one (F) : eval' F 1 = 1 := by
  apply RingOfIntegers.ext; apply F.emb.injective
  simp [over_one.emb_eval']

end DyadRoot

namespace Site
variable {P : Site}

def phase : Site → DyadRoot
  | unit _ ζ => ζ
  | _ => 1

def nNum : Site → ℕ
  | origin => 0
  | infinity => 1
  | unit q _ => q.val.num.natAbs

def nDen : Site → ℕ
  | origin => 1
  | infinity => 0
  | unit q _ => q.val.den

lemma coprime (P) : Nat.Coprime (nNum P) (nDen P) := by
  cases P with
  | unit _ _ => exact Rat.reduced _
  | _ => simp [nNum, nDen]

lemma over_phase : DyadRoot.Over (phase P) F ↔ P.Over F := by
  cases P <;> simp [phase]

lemma Over.phase (h : P.Over F) : DyadRoot.Over P.phase F := over_phase.mpr h

private lemma cast_nNum (q : {q : ℚ // 0 < q}) (R : Type) [Ring R] :
    (q.val.num.natAbs : R) = (q.val.num : R) := by
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr q.property).le]

lemma num'_eq (P) : num' F P = nNum P * DyadRoot.eval' F P.phase := by
  cases P with
  | unit _ _ => rw [num', phase, nNum, cast_nNum]
  | _ => simp [num', phase, nNum]

lemma den'_eq (P) : den' F P = nDen P := by
  cases P <;> simp [den', nDen]

lemma exp_height (P) : Real.exp (height P) = max (nNum P : ℝ) (nDen P) := by
  cases P with
  | unit q _ =>
    have h : 0 < (q.val.den : ℝ) := by positivity
    rw [height, Real.exp_log (h.trans_le (le_max_right _ _)), nNum, nDen, cast_nNum]
  | _ => simp [height, nNum, nDen]

lemma Over.infinite (h : P.Over F) (v : InfinitePlace F) :
    max (v (P.num' F)) (v (P.den' F)) = Real.exp P.height := by
  rw [num'_eq, den'_eq, exp_height]
  have : v (DyadRoot.eval' F P.phase) = 1 := h.phase.abv_eval' v.val
  simp [this]

lemma Over.isCoprime (h : P.Over F) : IsCoprime (num' F P) (den' F P) := by
  rw [num'_eq, den'_eq]
  apply IsCoprime.mul_left
  · simpa using P.coprime.isCoprime.map (Int.castRingHom (𝓞 F))
  · obtain ⟨u, hu⟩ := h.phase.isUnit
    rw [← hu]
    exact ⟨↑u⁻¹, 0, by simp⟩

end Site
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
