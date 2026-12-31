module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Pigeon
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Washer

/-!
# Greedy partial involutions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open scoped symmDiff
open Mosaic NumberTheory.Langlands.Grid MeasureTheory Function

namespace Spin

variable {r : Word → ℝ} {μ : Measure Pattern}

open Set

variable {K : Type} {F : Finset ℕ} {code : Pattern → K}

/-- Disjoint events. Each event gives a row turn preserving the code.
A parity check colors all used turns nontrivially. -/
structure Script (μ : Measure Pattern) (F : Finset ℕ) (code : Pattern → K) where
  A : Finset ℕ
  I : Type
  [fin : Fintype I]
  g : I → Finset ℕ
  odd (i) : parity A (g i) = 1
  E : I → Set Pattern
  disj : Pairwise fun i j => Disjoint (E i) (E j)
  clean (i) : Washable μ (E i)
  inv (i) : turn F (g i) ⁻¹' E i = E i
  keep (i) : ∀ z ∈ E i, code (turn F (g i) z) = code z

attribute [instance] Script.fin

namespace Script

variable (s : Script μ F code)

instance : Nonempty (Script μ F code) :=
  ⟨⟨∅, Empty, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun {i} => i.elim,
    fun i => i.elim, fun i => i.elim, fun i => i.elim⟩⟩

def rest : Set Pattern := (⋃ i, s.E i)ᶜ

lemma rest_clean [IsProbabilityMeasure μ] : Washable μ s.rest := by
  rw [rest, compl_iUnion]
  exact Washable.iInter fun i => (s.clean i).compl

lemma extend [IsProbabilityMeasure μ]
    (A g : Finset ℕ) (od : parity A g = 1) (old : ∀ i, parity A (s.g i) = 1)
    (D : Set Pattern) (sub : D ⊆ s.rest)
    (ok : Washable μ D) (inv : turn F g ⁻¹' D = D)
    (keep : ∀ z ∈ D, code (turn F g z) = code z) :
    ∃ t : Script μ F code, μ.real t.rest = μ.real s.rest - μ.real D := by
  have d (i) : Disjoint D (s.E i) := disjoint_left.mpr fun _ hd he =>
    sub hd (mem_iUnion.mpr ⟨i, he⟩)
  let t : Script μ F code := {
    A
    I := Option s.I
    g := fun i => Option.elim i g s.g
    odd := Option.rec od old
    E := fun i => Option.elim i D s.E
    disj := by
      intro i j h
      cases i <;> cases j
      · contradiction
      · exact d _
      · exact (d _).symm
      · exact s.disj (mt (congrArg some) h)
    clean := Option.rec ok s.clean
    inv := Option.rec inv s.inv
    keep := Option.rec keep s.keep
  }
  have h : t.rest = s.rest \ D := by
    ext
    simp [rest, t, Option.forall, and_comm]
  exact ⟨t, by rw [h, measureReal_sdiff sub ok.meas]⟩

end Script

/-- A near-maximal script must cover almost all the space:
otherwise we could bucket the rest by code and use pigeonhole with
fresh turns to find a substantial invariant event in one bucket. -/
theorem greedy (M : ArrayLaw r μ) (F : Finset ℕ) [Fintype K] [Nonempty K]
    (clean : ∀ k, Washable μ (code ⁻¹' {k}))
    (ε : ℝ) (he : 0 < ε) :
    ∃ s : Script μ F code, μ.real s.rest < ε := by
  have := M.prob
  have card : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨c, hc, get⟩ := collide M F _ (div_pos he card)
  let S := range fun s : Script μ F code => μ.real s.rest
  have bd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact measureReal_nonneg
  obtain ⟨_, ⟨s, rfl⟩, opt⟩ := exists_lt_of_csInf_lt (show S.Nonempty from range_nonempty _)
    (lt_add_of_pos_right _ hc)
  refine ⟨s, ?_⟩
  by_contra! fail
  obtain ⟨k, big⟩ := bucket (μ := μ) s.rest code
  let E := s.rest ∩ (code ⁻¹' {k})
  have ok : Washable μ E := s.rest_clean.inter (clean k)
  obtain ⟨m, hm, n, hn, mn, h⟩ := get E ok.meas
    ((div_le_div_of_nonneg_right fail card.le).trans big)
    (s.A ∪ Finset.univ.biUnion s.g)
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
    not_exists] at hm hn
  let g := ({m} ∆ {n} : Finset ℕ)

  have odd : parity (insert m s.A) g = 1 := by
    simp [g, parity_symmDiff, parity_single, mn.symm, hn.1]
  have inv : turn F g ⁻¹' (E ∩ (turn F g ⁻¹' E)) = E ∩ (turn F g ⁻¹' E) := by
    ext z
    simp [turn_square F g z, and_comm]
  obtain ⟨t, ht⟩ := s.extend _ _ odd
    (fun i => (parity_insert _ _ (hm.2 i)).trans (s.odd i))
    _ (fun _ hz => hz.1.1) (ok.inter (ok.pre M F g)) inv
    (fun _ hz => (show code _ = k from hz.2.2).trans (Eq.symm hz.1.2))
  have le : sInf S ≤ μ.real t.rest := csInf_le bd ⟨t, rfl⟩
  dsimp only [g] at ht
  linarith

end Spin

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
