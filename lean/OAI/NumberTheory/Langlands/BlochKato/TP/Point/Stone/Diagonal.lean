module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonal compactness with costs

Part of the Paper 9 TP archimedean enhancement attempt. Generic lemma for Point.

Textbook: if extending a partial solution has cheap
cost, construct an exact solution by projective limits.
Here is a useful variation, taking a 'limit' of
not-necessarily-compatible solutions, satisfying
eventual bounds on *costs* as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point
open Set Filter
open scoped ENNReal

variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]

/-- Given possible extensions `R n` and target `x`, construct a true
extension whose cost of imposing any compact test `S` reflects
any eventual bound for the approximations.
It suffices that every tail has extensions at arbitrarily small cost.
No convergence/monotonicity of `R n` required.
-/
theorem Stone.fill {x : X} {R : ℕ → Set (X × Y)}
    (xs : E.Stone X) (ys : E.Stone Y)
    (hc : ∀ n, E.Compact (R n))
    (cheap : ∀ N (δ : ℝ≥0∞), 0 < δ →
      ∃ n ≥ N, E.cost {m | m • x ∈ Prod.fst '' R n} ≤ δ) :
    ∃ y, ∀ S : Set (X × Y), E.Compact S → ∀ c,
      (∀ᶠ n in atTop, E.h (R n) S ≤ c) → E.cost {m | m • (x, y) ∈ S} ≤ c := by
  let F (i : ℕ) := E.hull (⋃ n : Ici i, R n)
  have Fs (i) : E.Compact (F i) := (xs.prod ys).compact_hull _
  have sub (i n) (h : i ≤ n) : R n ⊆ F i :=
    (subset_iUnion (fun n : Ici i => R n) ⟨n,h⟩).trans (subset_hull _ _)
  have anti : Antitone F := fun i j h =>
    (Fs i).hull_min <| iUnion_subset fun n => sub i n (h.trans n.property)
  have : x ∈ Prod.fst '' (⋂ i, F i) := by
    rw [(xs.prod ys).image_iInter xs equivar_fst anti.directed_ge Fs]
    refine mem_iInter.mpr fun i => E.valid.reflect xs ((Fs i).image equivar_fst) ?_
    apply nonpos_iff_eq_zero.mp
    refine le_of_forall_pos_le_add ?_
    intro δ hd
    rw [zero_add]
    obtain ⟨n,h,t⟩ := cheap i δ hd
    refine le_trans (E.valid.anti ?_) t
    exact fun _ v => image_mono (sub i n h) v
  obtain ⟨⟨z,y⟩,w,rfl⟩ := this
  refine ⟨y, fun S cs c h => ?_⟩
  obtain ⟨i,u⟩ := eventually_atTop.1 h
  refine (E.le_h (mem_iInter.mp w i) _).trans ?_
  rw [(xs.prod ys).h_hull_iUnion (fun _ => hc _) cs]
  exact iSup_le fun n => u n n.property

/-- Diagonal point over x along sequence y'_n. -/
theorem Stone.diagonalCost (xs : E.Stone X) (ys : E.Stone Y)
    (x : X) (seq : ℕ → Y) :
    ∃ y, ∀ S : Set (X × Y), E.Compact S → ∀ c,
      (∀ᶠ n in atTop, E.cost {m | m • (x, seq n) ∈ S} ≤ c) →
        E.cost {m | m • (x, y) ∈ S} ≤ c := by
  obtain ⟨y,h⟩ := xs.fill (x := x) ys
    (fun n => E.compact_orbit (x, seq n))
    (by
      intro n δ _
      refine ⟨n,le_rfl, le_trans ?_ zero_le⟩
      rw [← E.valid.univ]
      apply E.valid.anti
      exact fun m _ => ⟨_,⟨m,rfl⟩,rfl⟩)
  refine ⟨y, fun S c r b => h _ c r ?_⟩
  simpa only [h_orbit] using b

end Point

end OAI.NumberTheory.Langlands.BlochKato.TP
