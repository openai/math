module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Defs
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Uniqueness
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Rational descent by uniqueness

If a polynomial over ℚ_ℓ passes the point count criterion after every embedding to ℂ,
it equals the image of our canonical rational polynomial. Use uniqueness and ordinary
fixed-field descent.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Polynomial

variable {k : Type} [Field k]

structure Candidate (G : AGp (Sp k)) (p : ℂ[X]) : Prop where
  monic : p.Monic
  const : p.eval 0 ≠ 0
  bound : ∀ α ∈ p.roots, ‖α‖^2 ≤ (Nat.card k : ℝ)⁻¹
  count {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d)
    {k' : Type} [Field k'] [Finite k'] (i : k →+* k')
    (n : ℕ) (hc : Nat.card k' = Nat.card k ^ n) :
    (p.roots.map (fun α => 1 - α^n)).prod =
      Nat.card (G.pt (Sp.pt i)) / (Nat.card k' : ℂ)^d

variable {G : AGp (Sp k)}

lemma byCounts_iff {p : ℚ[X]} :
    ByCounts G p ↔ Candidate G (p.map (algebraMap ℚ ℂ)) := by
  constructor
  · rintro ⟨hm, hn, hb, hc⟩
    exact ⟨hm.map _, by rwa [eval_zero_map, map_ne_zero_iff _ (algebraMap ℚ ℂ).injective], hb, hc⟩
  · rintro ⟨hm, hn, hb, hc⟩
    rw [eval_zero_map, map_ne_zero_iff _ (algebraMap ℚ ℂ).injective] at hn
    exact ⟨monic_map_iff.mp hm, hn, hb, hc⟩

variable [Finite k]

lemma Candidate.small {p} (h : Candidate G p) (x : ℂ) (hx : x ∈ p.roots) :
    x ≠ 0 ∧ ‖x‖ < 1 := by
  have q : 1 < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card
  refine ⟨fun he => h.const ?_, lt_of_not_ge fun hge => ?_⟩
  · subst x; exact isRoot_of_mem_roots hx
  · exact ((h.bound x hx).trans_lt (inv_lt_one_of_one_lt₀ q)).not_ge (one_le_pow₀ hge)

variable {d : ℕ} (hd : ∀ x, G.alg.π.rdim x = d)
include hd

lemma Candidate.unique {p q} (hp : Candidate G p) (hq : Candidate G q) : p = q := by
  let := Fintype.ofFinite k
  obtain ⟨l,c,n₀,pr,e⟩ := FiniteField.card' k
  have : Fact l.Prime := ⟨pr⟩
  have hr : p.roots = q.roots := uniqueness hp.small hq.small fun n hn => by
    have : NeZero n := ⟨hn.ne'⟩
    rw [hp.count hd (algebraMap k _) n (FiniteField.natCard_extension k l n),
      hq.count hd (algebraMap k _) n (FiniteField.natCard_extension k l n)]
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp.monic,
      (IsAlgClosed.splits q).eq_prod_roots_of_monic hq.monic, hr]

lemma ByCounts.eq_poly {p} (hp : ByCounts G p) : p = poly G := by
  apply map_injective _ (algebraMap ℚ ℂ).injective
  apply Candidate.unique hd (byCounts_iff.mp hp)
  exact byCounts_iff.mp (Classical.epsilon_spec ⟨p,hp⟩)

/-- Recognize a polynomial as the base change of the unique rational solution. -/
lemma descend {K : Type*} [Field K] [CharZero K] (i : K →+* ℂ)
    (p : K[X]) (h : ∀ i : K →+* ℂ, Candidate G (p.map i)) :
    ByCounts G (poly G) ∧ (poly G).map (algebraMap ℚ K) = p := by
  obtain ⟨q, hq⟩ : p.map i ∈ lifts (algebraMap ℚ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply (Fields.fixed_iff ℚ _).mp
    intro σ
    let σ' : ℂ →+* ℂ := σ
    change σ' _ = _
    rw [← coeff_map, map_map, Candidate.unique hd (h (σ'.comp i)) (h i)]
  change q.map (algebraMap ℚ ℂ) = _ at hq
  have b : ByCounts G q := by rw [byCounts_iff, hq]; exact h i
  rw [← b.eq_poly hd]
  refine ⟨b, map_injective _ i.injective ?_⟩
  rw [map_map, ← hq, show i.comp (algebraMap ℚ K) = algebraMap ℚ ℂ from Subsingleton.elim _ _]

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
