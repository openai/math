module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive

/-! Uniform expansions at all translates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich

open BSD.Modular Auto CongruenceSubgroup Function.Periodic
open scoped UpperHalfPlane MatrixGroups ModularForm Real

def reduce (N : ℕ) : SL(2,ℤ) →* SL(2,ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

/-- Uniformly bounded expansion of translated primitives (up to constant). -/
structure Shelter (N : ℕ) (F : ℍ → ℂ) where
  periodic : Period 1 F
  bound : ℝ
  nn : 0 ≤ bound
  b : SL(2,ℤ) → ℕ → ℂ
  small (γ : SL(2,ℤ)) (n : ℕ) : ‖b γ n‖ ≤ bound
  at_zero (γ : SL(2,ℤ)) : b γ 0 = 0
  congr {γ δ : SL(2,ℤ)} : reduce N γ = reduce N δ → b γ = b δ
  expand (γ : SL(2,ℤ)) (z w : ℍ) :
    HasSum (fun n => b γ n * (qParam N z ^ n - qParam N w ^ n)) (F (γ • z) - F (γ • w))

variable {N : ℕ} [NeZero N] {f F : ℍ → ℂ}

private def primCoeff (N : ℕ) (f : ℍ → ℂ) (n : ℕ) :=
  qcoef N f n / n * ((N:ℝ):ℂ)

private lemma bound (hf : IsCuspForm (Gamma N) 2 f) :
    ∃ B, ∀ n, ‖primCoeff N f n‖ ≤ B := by
  obtain ⟨C,hC⟩ := hf.bound_two
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  refine ⟨max 0 (Real.exp (2*π/N) * C * N), ?_⟩
  intro n
  rcases n.eq_zero_or_pos with rfl|h
  · simp [primCoeff]
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  apply le_trans _ (le_max_right _ _)
  rw [primCoeff, norm_mul,norm_div, Complex.norm_natCast, Complex.norm_of_nonneg hN.le]
  apply mul_le_mul_of_nonneg_right _ hN.le
  rw [div_le_iff₀ hn, mul_assoc]
  have key := hf.controlled.qcoef_le (B:=C*n) hN hf.invariant.period n (inv_pos.mpr hn)
  rw [mul_inv_cancel₀ hn.ne',mul_one] at key
  apply key
  intro z hz
  rw [← div_inv_eq_mul, le_div_iff₀ (inv_pos.mpr hn), ← hz]
  exact hC z

lemma shelter (hf : IsCuspForm (Gamma N) 2 f) (h : IsPrimitive f F) (per : Period 1 F) :
    Nonempty (Shelter N F) := by
  let b (γ : SL(2,ℤ)) := primCoeff N (f ∣[(2:ℤ)] γ)
  have cong {γ δ : SL(2,ℤ)} (e : reduce N γ = reduce N δ) : b γ = b δ := by
    have mem : γ * δ⁻¹ ∈ Gamma N := by
      change reduce N (γ*δ⁻¹) = 1
      rw [map_mul, map_inv,e,mul_inv_cancel]
    dsimp only [b]
    rw [← inv_mul_cancel_right γ δ, SlashAction.slash_mul, hf.invariant _ mem]
  let rep (x : Set.range (reduce N)) := x.property.choose
  choose C hC using fun x => bound (hf.slash_gamma (rep x))
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨⟨per, max 0 B, le_max_left .., b, ?_, ?_, cong, ?_⟩⟩
  · intro γ n
    let x : Set.range (reduce N) := ⟨_, γ, rfl⟩
    rw [cong (δ := rep x) x.property.choose_spec.symm]
    exact (hC x n).trans ((hB (Set.mem_range_self x)).trans (le_max_right ..))
  · simp [b,primCoeff]
  intro γ z w
  have hf' := hf.slash_gamma γ
  have qs := hf'.form.qseries
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨G,hG,qG,-⟩ := qs.primitive hN hf'.controlled
    ((qs.vanishes_iff hN).mp hf'.vanishing.vanishes)
  have hc := h.comp (GQ.int γ)
  rw [GQ.real_int,GQ.slash_int] at hc
  obtain ⟨c,e⟩ := hc.sub_const hG
  have ee : F (γ • z) - F (γ • w) = G z - G w :=
    sub_eq_sub_iff_sub_eq_sub.mpr ((e z).trans (e w).symm)
  rw [ee]
  simp_rw [mul_sub]
  exact (qG z).sub (qG w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Rohrlich
