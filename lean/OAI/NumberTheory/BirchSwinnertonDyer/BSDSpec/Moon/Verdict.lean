module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Arithmetic.Number
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Constant.Constant

/-! Verdicts: shrink, push, base. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory Abelian Trace

variable {k K : Type} [Field k] [Field K]
  {V : Rho (Galois k)} {W : Rho (Galois K)} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {X B : Scheme.{0}} {Λ : Factors X} {w : ℕ}

section
variable [FiniteTypeZ X] [FiniteTypeZ B]

lemma Good.shrink (h : Good Λ w) (j : B ⟶ X) [IsOpenImmersion j] :
    Good (Λ ∘ CP.map j) w := by
  obtain ⟨t, E, f, p⟩ := h
  exact ⟨t.shrink j, E, f, fun y => by rw [← y.q_open j]; exact p _⟩

lemma Verdict.of_shrink [IrreducibleSpace X] [Nonempty B]
    (j : B ⟶ X) [IsOpenImmersion j] (hg : Good Λ w)
    (hv : Verdict (Λ ∘ CP.map j) w V ℓ) :
    Verdict Λ w V ℓ := by
  obtain ⟨m, hm, hm'⟩ := hv
  refine ⟨m, (shrink_orders j hg.1 m).mp hm, ?_⟩
  rwa [show edge X w = edge B w by unfold edge; rw [dim_open j]]

variable {d : ℕ} {g : X ⟶ B} {M : ℕ → Factors B}

lemma Pushes.verdict (h : Pushes d g Λ M)
    (hd : dim X = d + dim B)
    (hchar : CharZero k → CharZero K)
    (hg : Good Λ w)
    (hlo : Lower w d M)
    (htop : Good (M (2*d)) (w+2*d))
    (hV : Verdict (M (2*d)) (w+2*d) W ℓ)
    (hT : ∀ j : ℕ, w = 2*j → tateDim V ℓ j = tateDim W ℓ (d+j)) :
    Verdict Λ w V ℓ := by
  obtain ⟨m, hm, p, t⟩ := hV
  refine ⟨m, h.orders hd hg.1 hlo htop.1 hm, ?_⟩
  rw [edge_shift w hd]
  refine ⟨fun c s hs => ?_, fun j e => ?_⟩
  · obtain ⟨e, u⟩ := p (hchar c) s hs
    exact ⟨e, by simpa [Nat.even_add] using u⟩
  · rw [hT j e]; exact t _ (by omega)

lemma Pushes.top_good (h : Pushes d g Λ M)
    (hg : Good Λ w)
    (hlo : Lower w d M)
    (hbd : ∃ N, ∀ y, (M (2*d) y).card ≤ N)
    (hroot : ∀ y, ∀ z ∈ M (2*d) y,
      ∃ x : CP X, x.map g = y ∧ (z / (y.q : ℂ) ^ d) ^ g.residueDegree x ∈ Λ x) :
    Good (M (2*d)) (w+2*d) := by
  obtain ⟨-, E, f, p⟩ := hg
  have t (y : CP B) (z : ℂ) (hz : z ∈ M (2*d) y) :
      _root_.IsIntegral ℤ z ∧ ∀ σ : ℂ →+* ℂ,
        ‖σ z‖ = (y.q : ℝ) ^ ((↑(w+2*d : ℕ) : ℝ) / 2) := by
    obtain ⟨x, hx, hmem⟩ := hroot y z hz
    let u := z / (y.q : ℂ) ^ d
    have := y.pos
    have ne : (y.q : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast this.ne')
    rw [show z = u * (y.q : ℂ) ^ d from (div_mul_cancel₀ z ne).symm]
    refine ⟨.mul (.of_pow (x.degree_pos g) ((p x).integral _ hmem))
      ((isIntegral_natCast (R := ℤ) _).pow _), ?_⟩
    intro σ
    have hu : ‖σ u‖ = (y.q : ℝ) ^ ((w : ℝ) / 2) := by
      apply (pow_left_inj₀ (by positivity) (by positivity) (x.degree_pos g).ne').mp
      rw [← norm_pow, ← map_pow, (p x).norm _ hmem, ← x.pow_q g, hx, Nat.cast_pow,
        ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity), mul_comm]
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hu,
      ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  exact ⟨⟨hbd, fun y z hz => ((t y z hz).2 (RingHom.id ℂ)).le⟩, E, f, fun y =>
    ⟨h.top_moment hlo (fun x => (p x).moment) y (fun z hz => (t y z hz).2),
     fun z hz => (t y z hz).1, fun z hz => (t y z hz).2⟩⟩

end

lemma Base.verdict (liftGoal : LiftGoal) {η : Spec (.of k) ⟶ X}
    (h : Base η)
    (hg : Good Λ w) (hne : ringChar k ≠ ℓ)
    (hw : Weak ℓ V.char)
    (hu : ∀ y : CP X, Unram η V y)
    (hΛ : fiber η V = Λ) :
    Verdict Λ w V ℓ := by
  rcases h with ⟨_, _⟩ | ⟨_, j, _, hj⟩
  · exact Constant.solved liftGoal hne hg hw hu hΛ
  · exact Arithmetic.solved liftGoal hj hg hw hu hΛ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
