module

public import OAI.NumberTheory.ABC.Witt.Defs
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction

/-!
# Homogenizing some rows of a scalar polynomial on Witt vectors

To evaluate at rational chart points we homogenize the output coordinates.
Consider a polynomial `f(x,y)` in Witt coordinates, with a degree bound
for each row. We assign weight `p^j` to slot `j` and use `L` to bound
the total degree (likewise weighted). Introduce another Witt row w.
We construct g(x,y,w) with the same row-degree bounds in x and y, such that

  g(x,w*y,w) = w₀^(s*L) f(x,y)

(s the length of the Witt vectors). This is possible thanks to
`exists_multiplier`: in the Witt ring, w divides Teich(w₀^s), with
quotient polynomial v of controlled degree in w. So we can evaluate
each monomial of f at (Teich(w₀^s)*x,v*y), and multiply by the appropriate
power of w₀.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {σ τ : Type}
local notation "k" => ZMod p

omit [NeZero s] in
/-- Evaluate at y/Teich(d), multiplying by d^L to clear denominators. -/
private lemma clearEval {f : WP σ s k} {L : ℕ} (hf : Deg (wt p) L f)
    (d : WP τ s k) (y : σ → W p s (WP τ s k)) :
    ∃ g : WP τ s k,
      (∀ (v : σ → ℝ) (wt' : τ × Fin s → ℝ) (B u : ℝ),
        Deg (scaledWt p v) B f → Deg wt' u d →
        (∀ i, WDeg wt' (v i + u) (y i)) →
        Deg wt' (B + L * u) g) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (e : WP τ s k →ₐ[k] R) (x : σ → W p s R),
        (∀ i, W.map e (y i) = W.teich (e d) * x i) →
        e g = e d ^ L * waeval x f := by
  have bound m (hm : m ∈ f.support) : wtNat p m ≤ L := by
    rw [← Nat.cast_le (α := ℝ), cast_wtNat]
    exact hf m hm
  refine ⟨∑ m ∈ f.support, d ^ (L - wtNat p m) * waeval y (monomial m (f.coeff m)), ?_, ?_⟩
  · intro v wt' B u hf' hd hy
    refine Deg.sum fun m hm => ?_
    have hm' : Deg (scaledWt p (fun i => v i + u)) (B + u * wtNat p m)
        (monomial m (f.coeff m)) := by
      apply Deg.monomial
      rw [show scaledWt (s := s) p (fun i => v i + u) = scaledWt p v + u • wt p from
        _root_.funext fun _ => add_mul .., weight_add, weight_smul, cast_wtNat]
      exact add_le_add (hf' m hm) le_rfl
    refine ((hd.pow _).mul (hm'.waeval_scaled hy)).mono ?_
    rw [Nat.cast_sub (bound m hm)]
    exact le_of_eq (by ring)
  · intro R _ _ e x hx
    conv_rhs => rw [f.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, map_pow, algHom_waeval, _root_.funext hx,
      show monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 by rw [C_mul_monomial, mul_one],
      map_mul, map_mul, waeval_C, waeval_C, scale, mul_left_comm (algebraMap _ _ _),
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (bound m hm)]

private lemma multiplier (w : σ) :
    ∃ v : W p s (WP σ s k),
      (∀ h : σ → ℝ, 0 ≤ h w → WDeg (scaledWt p h) (s * h w) v) ∧
      v * wx w = W.teich (X (w, 0) ^ s) := by
  obtain ⟨v, hv, he⟩ := exists_multiplier (p := p) (s := s)
    (Z := X ()) (C := 1) (Deg.X le_rfl)
  let j := Prod.map (fun _ : Unit => w) (@id (Fin s))
  refine ⟨W.map (rename j) v, fun h hh => ?_, ?_⟩
  · have hv' : WDeg (wt p) s v := hv.mono (by rw [mul_one]; exact sub_le_self _ zero_le_one)
    rw [mul_comm]
    intro i
    exact (hv'.scaled hh i).rename fun _ => le_rfl
  · rw [aeval_X, basePoly, aeval_X] at he
    have hr : W.map (rename (R := k) j) (wx (p := p) ()) = wx w := by
      ext i : 1
      simp [j]
    rw [mul_comm, ← hr, ← map_mul, he, W.map_teich, map_pow, rename_X]
    rfl

/-- Homogenize the right set of rows, using a new Witt row w (or any row).
Degree bound: add the cost of w₀^(s*L). -/
public theorem homogenize {I J : Type} {f : WP (I ⊕ J) s k} {L : ℕ} (hf : Deg (wt p) L f)
    (x : I → σ) (y : J → σ) (w : σ) :
    ∃ g : WP σ s k,
      (∀ (h : σ → ℝ) (B : ℝ), 0 ≤ h w →
        Deg (scaledWt p (h ∘ Sum.elim x y)) B f →
        Deg (scaledWt p h) (B + L * (s * h w)) g) ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (a : σ → W p s R) (b : J → W p s R),
        (∀ i, a (y i) = a w * b i) →
        waeval a g = W.base (a w) ^ (s * L) * waeval (Sum.elim (a ∘ x) b) f := by
  obtain ⟨v, hv, he⟩ := multiplier (p := p) (s := s) w
  let d : WP σ s k := X (w, 0) ^ s
  obtain ⟨g, hg, heq⟩ := clearEval hf d
    (Sum.elim (fun i => W.teich d * wx (x i)) (fun i => v * wx (y i)))
  refine ⟨g, ?_, ?_⟩
  · intro h B hh hf'
    have hd : Deg (scaledWt p h) (s * h w) d := (Deg.X (by simp [scaledWt, wt])).pow _
    refine hg _ _ _ _ hf' hd ?_
    intro i
    rw [add_comm]
    cases i
    · exact (WDeg.teich hd).mul WDeg.wx_scaled
    · exact (hv h hh).mul WDeg.wx_scaled
  · intro R _ _ a b hb
    have hvw : W.map (waeval a) v * a w = W.teich (waeval a d) := by
      rw [← map_waeval_wx (R := k) a w, ← map_mul, he, W.map_teich]
    rw [heq R _ (Sum.elim (a ∘ x) b)]
    · unfold d
      rw [map_pow, waeval_X, pow_mul]
      rfl
    · rintro (i | i)
      · rw [Sum.elim_inl, map_mul, W.map_teich, map_waeval_wx]; rfl
      · rw [Sum.elim_inr, map_mul, map_waeval_wx, hb, ← mul_assoc, hvw]; rfl

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
