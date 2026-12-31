module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Sketch
public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile
import OAI.NumberTheory.Langlands.BlochKato.Price.BaseOps
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Bounded denominator witnesses lift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra.Limit

open Filter Topology

variable {k I J : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  {U : Ultrafilter J} {C : J → Room k s} {D : Room k s}
  (L : Limit U C D)

lemma eval (P : Pencil k I) {z : ∀ j, ℕ → (C j).V} {v : ℕ → D.V}
    (h : ∀ i, L.rep (fun j => z j i) (v i)) :
    L.rep (fun j => (C j).eval P (z j)) (D.eval P v) := by
  unfold Pre.eval Finsupp.sum
  apply L.toSketch.sum
  intro m _
  apply L.toOutline.label
  apply L.toSketch.sum
  intro i _
  exact L.smul (h i) _

lemma witness {z : ∀ j, ℕ → (C j).V} {p : Finset I}
    (active : ∀ᶠ j in U, ∀ i, (C j).Lives p (z j i))
    {Q : Pencil k I}
    (bound : ∀ m, ∀ᶠ j in U, (C j).h (Finsupp.linearCombination k (z j) (Q m)) ≤ 1) :
    ∃ v : ℕ → D.V, (∀ i, D.Lives p (v i)) ∧
      ∀ P : Pencil k I, P.space ≤ Q.space →
        L.rep (fun j => (C j).eval P (z j)) (D.eval P v) := by
  let y j := Finsupp.linearCombination k (z j)
  have lives a : ∀ᶠ j in U, (C j).Lives p (y j a) := by
    filter_upwards [active] with j hj
    change y j a ∈ (C j).toBase.fixed _
    rw [show y j a = _ from Finsupp.linearCombination_apply k a]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hj i)
  have lift (a) (ha : a ∈ Q.space) : ∃ x, L.rep (fun j => y j a) x := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨m,rfl⟩ := ha
      exact L.lift p (lives _) ⟨1,bound m⟩
    | zero => simp only [map_zero]; exact ⟨_,L.zero⟩
    | add _ _ _ _ h g =>
      simp only [map_add]
      exact ⟨_,L.add h.choose_spec g.choose_spec⟩
    | smul _ _ _ h =>
      simp only [map_smul]
      exact ⟨_,L.smul h.choose_spec _⟩
  obtain ⟨_,c⟩ := Q.space.exists_isCompl
  let pr := Q.space.projectionOnto _ c
  let e i := pr (Finsupp.single i 1)
  let z' j i := y j (e i)
  choose v hv using fun i => lift _ (e i).property
  refine ⟨v,fun i => (L.lives (hv i) _).2 (lives _),?_⟩
  intro P hP
  apply L.congr (L.eval (z := z') P hv)
  refine Eventually.of_forall fun j => ?_
  have eq : Finsupp.linearCombination k (z' j) = (y j).comp (Q.space.subtype.comp pr) := by
    ext i; simp [z',e]
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  change Finsupp.linearCombination k (z' j) (P m) = y j (P m)
  let a : Q.space := ⟨P m,hP (Submodule.subset_span (Set.mem_range_self m))⟩
  rw [eq]
  change y j (pr a) = y j a
  simp [pr]

end Ultra.Limit

end OAI.NumberTheory.Langlands.BlochKato.Price
