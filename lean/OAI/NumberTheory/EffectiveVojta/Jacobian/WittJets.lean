module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.ABC.Witt.Translate
import OAI.NumberTheory.ABC.Witt.JetInverse

/-!
# Additional Witt jet calculus

Reindex Witt rows and pull jets back; and record a convenient Frobenius
jet identity at a label.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ τ R : Type*} [CommRing R] {p s : ℕ}

-- Reindexing also commutes with evaluation over arbitrary coefficient rings.
public lemma waeval_reindex {S : Type*} [CommRing S] [Algebra R S]
    (j : σ → τ) (z : τ → W p s S) (f : WP σ s R) :
    waeval z (rename (Prod.map j id) f) = waeval (z ∘ j) f :=
  aeval_rename ..

variable [Fact p.Prime]

private lemma shift_rename (j : σ → τ) (z : τ → W p s R) (f : WP σ s R) :
    shift z (rename (Prod.map j id) f) = rename (Prod.map j id) (shift (z ∘ j) f) := by
  rw [shift, waeval_reindex, shift, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Function.comp_apply]
  congr 1 <;> ext <;> simp

public lemma jet_rename (j : σ → τ) {z : τ → W p s R} {d : ℝ} {f g : WP σ s R}
    (h : Jet (z ∘ j) d f g) :
    Jet z d (rename (Prod.map j id) f) (rename (Prod.map j id) g) := by
  rw [Jet, ← map_sub, shift_rename]
  exact h.high.rename (fun _ => le_rfl)

variable (p) in
public lemma invDeriv_rename {j : σ → τ} (hj : Function.Injective j)
    (α : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p (α.mapDomain (Prod.map j id)) (rename (Prod.map j id) f) =
    rename (Prod.map j id) (invDeriv p α f) := by
  let S := WP τ s R
  let z : τ → W p s S := wx
  have test {f g : WP τ s R}
      (h : waeval z (map (algebraMap R S) f) = waeval z (map (algebraMap R S) g)) : f = g := by
    rw [waeval, aeval_map_algebraMap, aeval_map_algebraMap] at h
    rw [← waeval_wx (p := p) f, ← waeval_wx (p := p) g]
    exact h
  apply test
  rw [map_invDeriv, map_rename, map_rename, map_invDeriv, waeval_reindex,
    waeval_invDeriv_self, shift_rename, waeval_invDeriv_self]
  exact coeff_rename_mapDomain _ (hj.prodMap Function.injective_id) _ α

public lemma jet_value {z : σ → W p s (ZMod p)} {f : WP σ s (ZMod p)} {n : ℤ}
    (hn : waeval z f = n) {b : ℝ} {m : ℕ} (hb : b < (p ^ m : ℕ)) :
    Jet z b (f ^ (p ^ m)) n := by
  have eq : (n : WP σ s (ZMod p)) ^ (p ^ m) = n := by
    rw [← iterateFrobenius_def, map_intCast]
  rw [← eq, ← Jet.sub_zero_iff, ← sub_pow_char_pow]
  exact jet_pow_zero (by rw [map_sub, hn, map_intCast, sub_self]) hb

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
