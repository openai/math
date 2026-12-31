module

public import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceLoss
import OAI.NumberTheory.Langlands.CubeChart.Splice.SpliceBalance

/-!
# Merge the clouds into one mixed-frame net
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.CubeChart.Splice

open Set _root_.MeasureTheory Topology Filter
open scoped Finset Classical Pointwise

variable {H : Type} {d : ℕ} [Group H] {T : Type} [Fintype T] {f : T}
  {u : T → ℝ} {C : T → CubeChart H d} {s K : Set H}
  (p : ∀ t, Patch H d (u f) (u t))
  (F : ∀ t, Link (t = f) (C f) (C t) (p f) (p t))

public theorem merge (s K : Set H) :
    ∃ N : Net H d (u f) u, N.n = (p f).n + ∑ t, (F t).n ∧
      ((∀ t, Ready s K (t = f) (C f) (C t) (p t)) → Wrapped s K C N) ∧
      ∀ t v, |(N.count t v : ℝ) - (p t).count v| ≤
        ((N.n : ℝ) - (p t).n) / branches d (u f) (u t) +
        (if branches d (u f) (u t) = 1 then 0 else 1) := by
  let J := Fin (p f).n ⊕ Σ t, Fin (F t).n
  let z : J → H := Sum.elim (p f).center
    (fun w => (p w.1).center ((F w.1).extra w.2))
  let e := Fintype.equivFin J
  let i (t : T) : Fin (p t).n ↪ J :=
    (F t).put.trans
      ⟨Sum.map id (fun j => ⟨t,j⟩), by
        rintro (_|_) (_|_) <;> simp [J]⟩

  choose g hg amount using fun t =>
    balance (branches_pos ..) (p t).branch ((i t).trans e.toEmbedding)
  refine ⟨⟨⟨_,z ∘ e.symm⟩,g⟩, ?_, ?_, ?_⟩
  · change Fintype.card J = _
    simp [J,Fintype.card_sigma]
  · intro h
    refine ⟨?_,?_⟩
    · have loc : ∀ j, z j ∈ s * K := by
        rintro (j|⟨t,w⟩)
        · exact (h f).mem j
        · exact (h t).mem ((F t).extra w)
      exact fun _ => loc _
    intro t v x hx
    obtain ⟨k,hk,cover⟩ := (h t).cover v x hx
    refine ⟨e (i t k),(hg t k).trans hk, ?_⟩
    change (z (e.symm _))⁻¹ * x ∈ _
    rw [Equiv.symm_apply_apply]
    apply cover
    change Blurs _ _ _ _ _ (z (Sum.map id (fun j => ⟨t,j⟩) ((F t).put k)))
    cases eq : (F t).put k with
    | inl j => exact (F t).left k j eq
    | inr j => exact Or.inl (congrArg (p t).center ((F t).right k j eq).symm)
  intro t v
  specialize amount t v
  rw [Fintype.card_fin,Fintype.card_fin] at amount
  exact amount

end OAI.NumberTheory.Langlands.CubeChart.Splice
