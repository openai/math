module

public import OAI.NumberTheory.Langlands.BZ.CenterDomain
import OAI.NumberTheory.Langlands.BZ.SquareUnitary
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.BZ.ProductTwist
import OAI.NumberTheory.Langlands.SmRep.Positive
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.SmRep.Twist

/-!
# Supercuspidality

Assuming compact coefficients for cuspidals, no cuspidal occurs
in a proper induction. We use a frame sum over an orbit of the subgroup
of det-order zero to prove a weak relative projectivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}
variable {π σ : SmRep (MGL n K)}

lemma CompactCoefficients.frame (hc : CompactCoefficients π) (hu : π.Unitarizable)
    (q : σ.Hom π) (v : σ) (hv : q v ≠ 0) :
    ∃ T : π →ₗ[ℂ] σ, q (T (q v)) ≠ 0 ∧
      ∀ g, detOrder g = 0 → ∀ x, T (π.ρ g x) = σ.ρ g (T x) := by
  obtain ⟨c, hinv⟩ := hu
  let u := q v
  let L (x : π) := π.innerHom c hinv (π.bar x)
  let B (x : π) := π.eval (L x)
  have hB (x y : π) : B x y = c.inner x y := by
    change c.inner (π.unbar (π.bar x)) y = _
    rw [π.unbar_bar]
  have hs (x y) : conj (B x y) = B y x := by
    rw [hB, hB]; exact c.conj_inner_symm ..
  let S := {w : σ | ∃ g, detOrder g = 0 ∧ σ.ρ g v = w}
  let F (x : π) (w : S) : σ := B (q w) x • w.val
  have hfin (x) : Function.HasFiniteSupport (F x) := by
    let U := {g | B x (π.ρ g u) ≠ 0}
    obtain ⟨C, hC, hC'⟩ := exists_compact_of_mod_center U (Set.finite_singleton 0)
      (hc (L x) u)
    refine ((σ.finite_image_ρ v hC).preimage (Subtype.val_injective (p := S)).injOn).subset ?_
    rintro ⟨w, g, hg, rfl⟩ hne
    refine ⟨g, hC' ⟨?_, hg⟩, rfl⟩
    intro hz
    apply hne
    change B (q (σ.ρ g v)) x • _ = 0
    rw [q.comm, ← hs, hz, map_zero, zero_smul]
  let T : π →ₗ[ℂ] σ :=
    { toFun := fun x => ∑ᶠ w, F x w
      map_add' := fun x y => by
        rw [← finsum_add_distrib (hfin x) (hfin y)]
        simp only [F, map_add, add_smul]
      map_smul' := fun r x => by simp [F, smul_finsum, mul_smul] }
  refine ⟨T, ?_, ?_⟩
  · let D : σ →+ ℝ := Complex.reAddGroupHom.comp
      ((B u).comp q.toLinearMap).toAddMonoidHom
    have he (w : S) : D (F u w) = Complex.normSq (B (q w) u) := by
      change (B u (q (B (q w) u • w.val))).re = _
      rw [map_smul, map_smul, smul_eq_mul, ← hs (q w), Complex.mul_conj, Complex.ofReal_re]
    have hp : 0 < D (T u) := by
      rw [show T u = ∑ᶠ w, F u w from rfl, map_finsum D (hfin u)]
      apply finsum_pos
      · exact fun w => by rw [he]; exact Complex.normSq_nonneg _
      · refine ⟨⟨v, 1, detOrder_one, σ.ρ_one _⟩, ?_⟩
        rw [he, Complex.normSq_pos, hB]
        exact fun h => hv (c.definite _ h)
      · exact (show (Function.support (F u)).Finite from hfin u).subset
          (fun w h hz => h (by simp only [hz, map_zero]))
    intro hz
    change 0 < (B u (q (T (q v)))).re at hp
    rw [hz, map_zero, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · intro g hg x
    have hmem (h) (hh : detOrder h = 0) (w : S) : σ.ρ h w ∈ S := by
      rcases w with ⟨w, t, ht, rfl⟩
      exact ⟨h*t, by rw [detOrder_mul, hh, ht, add_zero], σ.ρ_mul ..⟩
    let e : S ≃ S :=
      { toFun := fun w => ⟨_, hmem g hg w⟩
        invFun := fun w => ⟨_, hmem g⁻¹ (by rw [detOrder_inv, hg, neg_zero]) w⟩
        left_inv := fun _ => Subtype.ext (σ.ρ_inv_ρ ..)
        right_inv := fun _ => Subtype.ext (σ.ρ_ρ_inv ..) }
    change (∑ᶠ w, F (π.ρ g x) w) = σ.ρ g (∑ᶠ w, F x w)
    rw [map_finsum _ (hfin x), ← finsum_comp_equiv e]
    apply finsum_congr
    intro w
    change B (q (σ.ρ g w)) (π.ρ g x) • σ.ρ g w = σ.ρ g (B (q w) x • w.val)
    rw [map_smul, q.comm, hB, hB, hinv]

variable {a b : ℕ}

private lemma not_subquotient_unitary (hn : Nontrivial π)
    (hπ : Cuspidal π) (hc : CompactCoefficients π) (hu : π.Unitarizable)
    (h : a + b = n) (ha : 0 < a) (hb : 0 < b)
    (τ : SmRep (MGL a K × MGL b K)) :
    ¬ π.IsSubquotient (ind _ _ h τ) := by
  rintro ⟨σ, i, q, hi, hq⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : π)
  obtain ⟨v, rfl⟩ := hq x
  obtain ⟨T, hne, hT⟩ := hc.frame hu q v hx
  apply hne
  suffices i (T (q v)) = 0 by rw [hi (this.trans (map_zero i).symm), map_zero]
  apply ind_ext
  intro g
  rw [map_zero]
  by_contra he
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ he
  let L := ℓ ∘ₗ indEval h τ g ∘ₗ i.toLinearMap ∘ₗ T ∘ₗ π.ρ g⁻¹
  have hz : L = 0 := by
    apply hπ a b h ha hb
    intro u hu x
    have ho : detOrder (g⁻¹ * u * g) = 0 := by
      have eu : detOrder u = 0 := by
        simp [detOrder, Blocks.det_of_mem_unipotent _ hu]
      rw [detOrder_mul, detOrder_mul, eu, add_zero, detOrder_inv, neg_add_cancel]
    have em :
        π.ρ g⁻¹ (π.ρ u x) = π.ρ (g⁻¹ * u * g) (π.ρ g⁻¹ x) := by
      rw [π.ρ_mul, π.ρ_ρ_inv, π.ρ_mul]
    simp only [L, LinearMap.comp_apply, SmRep.Hom.coe_toLinearMap]
    rw [em, hT _ ho, i.comm, indEval_ρ, ← mul_assoc, mul_inv_cancel_left,
      indEval_unipotent h τ hu]
  have e := DFunLike.congr_fun hz (π.ρ g (q v))
  simp [L, π.ρ_inv_ρ, hℓ] at e

/-- Cuspidal irreducibles never occur in a proper induction, assuming
compactness of cuspidal coefficients modulo center. -/
lemma Cuspidal.not_subquotient_of_compact
    (hall : ∀ σ : SmRep (MGL n K), Cuspidal σ → CompactCoefficients σ)
    (hπ : Cuspidal π) (hi : π.Irred) (h : a + b = n) (ha : 0 < a) (hb : 0 < b)
    (τ : SmRep (MGL a K × MGL b K)) :
    ¬ π.IsSubquotient (ind _ _ h τ) := by
  let s := (Irr.ofRep π).slope
  let χ := LocalChar.normPow K (- (s : ℂ))
  have hi' := hi.detTwist χ
  have hw : (central (π.detTwist χ)).IsUnitary := by
    rw [← Irr.central_ofRep hi', ← Irr.twist_ofRep hi, Irr.central_unitary_iff,
      Irr.slope_twist _ (show 0 < (Irr.ofRep π).rank from show 0 < n by omega)]
    simp [χ, s, LocalChar.exponent_normPow]
  have hc := hall _ (hπ.detTwist χ)
  intro hs
  have hs' := (SmRep.exactOp_twist (detChar χ)).subquotient hs
  exact not_subquotient_unitary hi'.nontrivial (hπ.detTwist χ)
    hc (hc.unitarizable hi' hw) h ha hb _
    (hs'.trans (twist_ind h τ χ).isSubquotient)

end OAI.NumberTheory.Langlands.BZ
