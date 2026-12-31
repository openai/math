module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Latch
import Mathlib.Algebra.CharP.Lemmas

/-! # The graph contact polynomial -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Unary error of the prime-power difference law. -/
private theorem unary_error (x : ℕ) (a : Intpt) {p n : ℕ} (hp : p.Prime)
    (hn : ∃ k : ℕ, n = p^k) :
    ∃ E : Film, Integral E ∧
      X x ^ n = (X x - C (a:K)) ^ n + C (a:K) ^ n + (p:Film) * E := by
  obtain ⟨k,rfl⟩ := hn
  let f : integral ℕ := ⟨X x,integral_X x⟩
  let c : integral ℕ := ⟨C (a:K), integral_C a.prop⟩
  obtain ⟨r,hr⟩ := (Commute.all (f-c) c).exists_add_pow_prime_pow_eq hp k
  let E := (f-c)*c*r
  rw [sub_add_cancel, mul_assoc, mul_assoc, ← mul_assoc (f-c)] at hr
  refine ⟨E,E.prop,?_⟩
  change f^(p^k) = (f-c)^(p^k) + c^(p^k) + (p:integral ℕ) * E at hr
  have h := congrArg (integral ℕ).subtype hr
  rw [map_pow,map_add,map_add,map_pow,map_pow,map_mul,map_natCast] at h
  exact h

variable (D : Desk)

theorem dress_sub (i f g) : D.dress i (f-g) ≤ D.dress i f ⊔ D.dress i g := by
  simpa only [dress_neg,sub_eq_add_neg] using D.dress_add i f (-g)

theorem dress_shift (i x a) : D.dress i (X x - C a) ≤ D.top (i,x) := by
  refine (D.dress_sub ..).trans ?_
  rw [D.dress_X,D.dress_C]
  exact sup_le le_rfl (D.top_nonneg _)

private theorem unary_error_dress {i x : ℕ} {a : Intpt} {p n : ℕ} (hp : 0 < p)
    {E : Film} (he : X x ^ n = (X x - C (a:K)) ^ n + C (a:K) ^ n + (p:Film) * E) :
    D.dress i E ≤ (n:ℝ) • D.top (i,x) := by
  let c := C ((p:K)⁻¹) (σ := ℕ)
  have hc : c * (p:Film) = 1 := by
    rw [← map_natCast (C (R := K) (σ := ℕ))]
    unfold c
    rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'), map_one]
  have e : E = c * (X x ^ n - ((X x - C (a:K)) ^ n + C (a:K) ^ n)) := by
    rw [he, add_sub_cancel_left, ← mul_assoc, hc, one_mul]
  rw [e]
  apply (D.dress_mul ..).trans
  rw [D.dress_C,zero_add]
  refine (D.dress_sub ..).trans (sup_le ?_ ((D.dress_add ..).trans (sup_le ?_ ?_)))
  · apply (D.dress_pow ..).trans
    rw [D.dress_X]
  · exact (D.dress_pow ..).trans
      (smul_le_smul_of_nonneg_left (D.dress_shift ..) (by positivity))
  · rw [← map_pow,D.dress_C]
    exact smul_nonneg (by positivity) (D.top_nonneg _)

def Latch.error (g : Latch) (a b : Intpt) : Intpt :=
  g.b * b + g.c - a^g.n

variable {D} {F : Shape D.B ℝ}

/-- If the graph polynomial and the y-center earn one unit, as do
p and the scalar error, then so does the indicated x power.
`Can` throughout allows finite arch fees. -/
theorem Can.graph (hf : F.Regular)
    {p : ℕ} (hp : p.Prime) {g : Latch} (hn : ∃ k : ℕ, g.n = p^k) {a b : Intpt}
    (hg : Can F g.i g.needle.f (D.full g) 1)
    (hy : Can F g.i (stamp g.y b).f (D.full g) 1)
    (hq : Can F g.i (p : Film) 0 1)
    (hδ : Can F g.i (C (g.error a b : K)) 0 1) :
    Can F g.i ((stamp g.x a).f ^ g.n) (D.full g) 1 := by
  obtain ⟨E,hE,e⟩ := unary_error g.xId a hp hn
  have hex : (stamp g.x a).f ^ g.n =
      g.needle.f + C (g.b : K) * (stamp g.y b).f + C (g.error a b : K) - (p:Film) * E := by
    have he : g.needle.f = X g.xId ^ g.n - g.tail := eq_sub_of_add_eq g.eqn
    rw [stamp_f,stamp_f,he,e,Latch.tail,Latch.error]
    push_cast
    simp only [map_add,map_mul,map_sub,map_pow]
    ring
  rw [hex]
  apply ((hg.add hf (hy.mul_scalar hf g.b.prop)).add hf
    (hδ.mono hf (D.full_nonneg g))).sub hf
  have he : D.dress g.i E ≤ D.full g :=
    (unary_error_dress D hp.pos e).trans (D.full_x _)
  simpa using hq.mul hf ((Can.base hf g.i hE).mono hf he)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
