module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Arithmetic.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Log.Log
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Centered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Top factor: number field case

Use the number-field pole theorem on the dual, with exactly the Euler
factors on our base (open in Spec of the integers).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Arithmetic
open AlgebraicGeometry CategoryTheory NumberField BSD Filter
open Abelian Trace Trace.Transfer Trace.Pole Trace.Log

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {Λ : Factors X} {η : Spec (.of K) ⟶ X}
  {w : ℕ} {V : Rho (Galois K)} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]

private lemma pole (goal : LiftGoal)
    {j : X ⟶ Spec (.of (𝓞 K))} [IsOpenImmersion j] (hj : η ≫ j = integersPt K)
    (hg : Good Λ w)
    (hw : Weak ℓ V.char)
    (hu : ∀ x : CP X, Unram η V x)
    (hΛ : fiber η V = Λ) :
    dim X = 1 ∧ HasPole CP.q Λ ((w : ℝ)/2) (Transfer.tate ℓ ((w : ℝ)/2) V.dual.ss) := by
  let := Places.canonical K
  obtain ⟨hd, ⟨E, h⟩, u, hi, hr, he⟩ := compare goal hj hg hw hu hΛ
  let M := Function.extend u Λ (fun _ => 0)
  have me (x) : M (u x) = Λ x := hi.extend_apply ..
  have mz (v) (hv : v ∉ Set.range u) : M v = 0 := Function.extend_apply' _ _ _ hv
  have val : Valid FPlace.q M ((w : ℝ)/2) := by
    obtain ⟨N, hN⟩ := hg.1.bound
    refine ⟨⟨N, ?_⟩, ?_⟩ <;> intro v <;> by_cases hv : v ∈ Set.range u
    · obtain ⟨x, rfl⟩ := hv; rw [me]; exact hN x
    · simp [mz v hv]
    · obtain ⟨x, rfl⟩ := hv; rw [me, (he x).1]; exact hg.1.norm_le x
    · simp [mz v hv]
  obtain ⟨ha, f, hf, hp⟩ := h.isMixed.hasPole val (hr.mono (by
    rintro _ ⟨x, rfl⟩
    rw [me, ← (he x).2, Rho.sum_roots]))
  refine ⟨hd, ha, f, hf, fun s hs => ?_⟩
  convert (hi.hasProd_iff ?_).mpr (hp s hs) using 1
  · funext x
    rw [Function.comp_apply, me, (he x).1]
  · intro v hv
    simp [factor, mz v hv]

private lemma analytic {s a : ℂ} {u : ℂ → ℂ} (n : ℕ)
    (h : AnalyticAt ℂ u s ∧ u s ≠ 0) :
    let F := fun z => (z-a)^n * (u z)⁻¹
    AnalyticAt ℂ F s ∧ analyticOrderAt F s = if s = a then n else 0 := by
  have hd := hasDerivAt_id' s |>.sub_const a
  have hx : AnalyticAt ℂ (fun z => z-a) s := analyticAt_id.sub analyticAt_const
  have hu := h.1.inv h.2
  refine ⟨(hx.pow _).mul hu, (analyticOrderAt_mul (hx.pow n) hu).trans ?_⟩
  rw [hu.analyticOrderAt_eq_zero.mpr (inv_ne_zero h.2), add_zero, analyticOrderAt_pow hx]
  split_ifs with e
  · rw [hx.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr e)
      (hd.deriv.trans_ne one_ne_zero), nsmul_eq_mul, mul_one]
  · rw [hx.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr e), smul_zero, Nat.cast_zero]

public lemma solved (goal : LiftGoal)
    {j : X ⟶ Spec (.of (𝓞 K))} [IsOpenImmersion j] (hj : η ≫ j = integersPt K)
    (hg : Good Λ w)
    (hw : Weak ℓ V.char)
    (hu : ∀ x : CP X, Unram η V x)
    (hΛ : fiber η V = Λ) :
    Verdict Λ w V ℓ := by
  have := ((Base.integers K).of_open j hj).model.ft
  let α := (w : ℝ)/2
  let n := Transfer.tate ℓ α V.dual.ss
  obtain ⟨hd, ha, u, hu', hp⟩ := pole goal hj hg hw hu hΛ
  let a : ℂ := edge X w
  have he : edge X w = α + 1 := by rw [add_comm, edge, hd, Nat.cast_one]
  have hm (hn : 0 < n) := active_half (ha hn)
  refine ⟨fun s => if s = a then n else 0,
    ⟨?_, fun s => (s-a)^n * (u s)⁻¹, ?_, ?_⟩, ?_, ?_⟩
  · exact fun s hs => _root_.ite_eq_right (fun e => hs (congrArg Complex.re e))
  · intro s hs
    rw [he] at hs
    exact analytic n (hu' s (show α + 1/2 < s.re by linarith))
  · intro s hs
    refine ⟨Log.absolute hg.1 hs, ?_⟩
    have e : (s - m α - 1)^n = (s - a)^n := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · simp [hn]
      · have : ((m α : ℕ) : ℂ) = α := by exact_mod_cast (hm hn).2
        rw [this, sub_sub]
        simp [a, he]
    dsimp only
    rw [← e, ← div_eq_mul_inv, inv_div]
    rw [he] at hs
    exact hp s hs
  · intro _ s hs
    beta_reduce at hs
    split_ifs at hs with h
    · exact ⟨h, (hm (Nat.pos_of_ne_zero hs)).1⟩
    · contradiction
  · intro i hi
    have : α = i := by dsimp [α]; rw [hi]; push_cast; ring
    beta_reduce
    rw [_root_.ite_eq_left (show (edge X w : ℂ) = a from rfl)]
    unfold n
    rw [this, tateDual]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Arithmetic
