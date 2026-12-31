module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Pay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Cheap cuts specialize to clear cuts. Additional finite and box operations. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I}

section

variable {R S : Arith} {A : R.Bundle} {B : S.Bundle}
variable {p : Passage U (fun _ => R) S}

theorem Bundle.Pays.exists_cut {X : ℝ → A.Cut} {q : ℝ → ℝ} (h : A.Pays X q)
    {t : I → ℝ} (ht : Tendsto t U.f atTop)
    {d : ℝ} (hd : Tendsto (q ∘ t) U.f (𝓝 d))
    (b : Bridge p (fun _ => A) B) :
    ∃ Y, b.Cut (fun i => X (t i)) Y ∧ d ≤ B.d Y := by
  obtain ⟨z,e,hz,he,hp⟩ := h.exists_approx
  have bound : Tendsto (fun i => q (t i) - e (t i)) U.f (𝓝 d) := by
    simpa only [sub_zero, Function.comp_apply] using hd.sub (he.comp ht)
  have low (c : ℝ) (hc : c < d) : ∀ᶠ i in U.f, c ≤ A.d (z (t i)) :=
    (bound.eventually (le_mem_nhds hc)).mono fun _ hi => (EReal.coe_le_coe hi).trans (hp _)
  obtain ⟨c,hc⟩ := exists_lt d
  obtain ⟨Y,hY⟩ := b.exists_Cut_of_tight (tight_of_bdd (fun i => z (t i)) c (low c hc))
  refine ⟨Y, hY.congr_dist ?_, ?_⟩
  · exact (hz.comp ht).congr fun _ => dist_comm _ _
  · by_contra! hgt
    obtain ⟨c',h₁,h₂⟩ := EReal.exists_between_coe_real hgt
    exact h₁.not_ge (hY.le_d (low c' (EReal.coe_lt_coe_iff.mp h₂)))

theorem Bundle.Cheap.exists_clear {X : ℝ → A.Cut} (h : A.Cheap X)
    {t : I → ℝ} (ht : Tendsto t U.f atTop)
    (b : Bridge p (fun _ => A) B) (hB : B.Neutral) :
    ∃ Y, b.Cut (fun i => X (t i)) Y ∧ B.Clear Y := by
  obtain ⟨Y,hY,hd⟩ := Bundle.Pays.exists_cut h ht tendsto_const_nhds b
  exact ⟨Y,hY,(hB.nonpos _).antisymm hd⟩

end

namespace Bridge

variable {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A A' : ∀ i, (R i).Bundle} {B B' : S.Bundle}
variable {b : Bridge p A B} {b' : Bridge p A' B'}
variable {X : ∀ i, (A i).Cut} {Y : B.Cut}
variable {X' : ∀ i, (A' i).Cut} {Y' : B'.Cut}

theorem Cut.boxPlus (h : b.Cut X Y) (h' : b'.Cut X' Y') :
    (b.tensor b').Cut (fun i => (X i).boxPlus (X' i)) (Y.boxPlus Y') := by
  simpa only [Sb.tensor_top, Sb.top_tensor, Sb.boxPlus] using
    (h.tensor b'.Cut_top).sup (b.Cut_top.tensor h')

theorem Cut.iInf [∀ i, Coherent (R i)] [Coherent S]
    {ι : Type*} [Finite ι]
    {x : ι → ∀ i, (A i).Cut} {y : ι → B.Cut} (h : ∀ j, b.Cut (x j) (y j)) :
    b.Cut (fun i => ⨅ j, x j i) (⨅ j, y j) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, b.Cut (fun i => ⨅ j ∈ s, x j i) (⨅ j ∈ s, y j) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using b.Cut_top
  | @insert j s _ ih =>
    simpa only [Finset.iInf_insert] using (h j).inf ih

end Bridge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
