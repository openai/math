module

public import OAI.NumberTheory.Langlands.AG.Eye
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! # Rank function on orbit closures -/

namespace OAI.NumberTheory.Langlands.AG.GD.Bed
open Space Cup

lemma bounded {v : ℕ∞} {c : ℤ} (h : (v : WithBot ℕ∞) ≤ dimBound c) :
    ∃ i : ℕ, v = i ∧ (i : ℤ) ≤ c := by
  cases c with
  | negSucc => simp [dimBound] at h
  | ofNat j =>
    have q : v ≤ j := WithBot.coe_le_coe.mp h
    cases v with
    | top => simp at q
    | coe i => exact ⟨i,rfl,Int.ofNat_le.mpr (by exact_mod_cast q)⟩

variable {k : Type} [Field k] [ChartDimAPI k]
  {X : Space k} {G : GD X} {d : ℤ} (h : G.Bed d)
include h

lemma hullHeight {n : ℕ} (m : DimLE X (d+n)) (x : X.Pt) :
    ∃ (z : X.Pt) (i : ℕ),
      closure {z} = G.hull {x} ∧
      dimCl z = i ∧ d ≤ i ∧ (i : ℤ) ≤ d + n ∧ Slim (G.hull {x}) i := by
  have := h.charted.quasiSober
  have hc := G.isClosed_hull {x}
  have hi := h.fresh.hull_irred h.charted (isIrreducible_singleton (x:=x))
  let z := hi.genericPoint
  have e : closure {z} = _ := (hi.isGenericPoint_genericPoint hc).def
  obtain ⟨i,a,b⟩ := bounded ((dimCl_le_dim z).trans m)
  have s : Slim (G.hull {x}) i := by
    apply dimSet_le_iff.mpr
    intro y hy
    exact WithBot.coe_le_coe.mpr
      ((dimCl_le (pt_le_iff.mpr (e.symm ▸ hy))).trans a.le)
  refine ⟨z,i,e,a,?_,b,s⟩
  by_contra! lt
  exact h.floor hc (G.stable_hull _) hi.nonempty (s.trans (dimBound_mono (by omega)))

public lemma rank {n : ℕ} (m : DimLE X (d+n)) :
    ∃ r : X.Pt → ℕ, (∀ x, r x ≤ n) ∧
      (∀ ⦃x y⦄, G.hull {x} < G.hull {y} → r x < r y) ∧
      ∀ x, r x = 0 → G.Eye d (G.hull {x}) := by
  choose z i e a l b s using h.hullHeight m
  refine ⟨fun x => ((i x : ℤ)-d).toNat,fun x => by have := b x; dsimp; omega,?_,?_⟩
  · intro x y lt
    rw [← e, ← e] at lt
    have p : z y < z x := by
      refine lt_of_le_not_ge (pt_le_iff.mpr (lt.le (subset_closure rfl))) ?_
      intro h
      exact lt.not_ge (closure_minimal (Set.singleton_subset_iff.mpr (pt_le_iff.mp h))
        isClosed_closure)
    have q := dimCl_add_one_le p
    rw [a,a] at q
    have j : i x + 1 ≤ i y := by exact_mod_cast q
    have := l x
    dsimp
    omega
  · intro x e
    dsimp at e
    exact ⟨G.isClosed_hull _,G.stable_hull _,
      ((s x).dim_red h.charted (G.isClosed_hull _)).mono (by omega),
      h.fresh.hull_irred h.charted isIrreducible_singleton⟩

end OAI.NumberTheory.Langlands.AG.GD.Bed
