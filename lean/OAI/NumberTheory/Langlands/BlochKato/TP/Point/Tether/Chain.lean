module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
Chain inequality testing an exact fiber.

In `Stable.h_chain`, to restrict the second cost to a fiber over
the first coordinate (e.g., zero), finite cost of that condition
is required. But sometimes that condition is a decreasing intersection
of compact ones of finite (but unbounded) cost.
For compact relations, pass the inequality to the limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Point
open Set

variable {E : Point} {X Y : Type} [MulAction E.M X] [MulAction E.M Y]

/-- A condition is constrainable on A if it's cut out (as a subset-test)
by directed compact tests of finite cost on A. -/
def Tether (E : Point) {X : Type} [MulAction E.M X] (A U : Set X) : Prop :=
  ∃ (ι : Type) (_ : Nonempty ι) (V : ι → Set X),
    Directed (· ⊇ ·) V ∧ (⋂ i, V i) ⊆ U ∧
    ∀ i, E.Compact (V i) ∧ E.h A (V i) ≠ ⊤

theorem Tether.chain {A U : Set X} {B : Set Y} {T : Set (X × Y)}
    (hu : E.Tether A U) (x : E.Stone X) (y : E.Stone Y)
    (a : E.Stable A) (b : E.Stable B) (na : A.Nonempty) (nb : B.Nonempty)
    (c : E.Compact T) :
    E.h A (Prod.fst '' T) + E.h B (Prod.snd '' (T ∩ Prod.fst ⁻¹' U)) ≤
      E.h (A ×ˢ B) T := by
  obtain ⟨ι, _, V, d, sub, h⟩ := hu
  let R i := T ∩ Prod.fst ⁻¹' V i
  have dr : Directed (· ⊇ ·) R := by
    intro i j
    obtain ⟨k,u,v⟩ := d i j
    exact ⟨k, inter_subset_inter_right _ (preimage_mono u),
      inter_subset_inter_right _ (preimage_mono v)⟩
  have cr i : E.Compact (R i) := (x.prod y).inter c
    ((x.prod y).preimage x equivar_fst (h i).1)
  have ss : (⋂ i, Prod.snd '' R i) ⊆ Prod.snd '' (T ∩ Prod.fst ⁻¹' U) := by
    rw [← (x.prod y).image_iInter y equivar_snd dr cr]
    apply image_mono
    simp only [R, ← inter_iInter, ← preimage_iInter]
    exact inter_subset_inter_right _ (preimage_mono sub)
  refine (add_le_add_right (E.h_mono .rfl ss) _).trans ?_
  have dr' : Directed (· ⊇ ·) (fun i => Prod.snd '' R i) := by
    intro i j
    obtain ⟨k,u,v⟩ := dr i j
    exact ⟨k,image_mono u,image_mono v⟩
  rw [y.h_iInter dr' (fun i => (cr i).image equivar_snd), ENNReal.add_iSup]
  exact iSup_le fun i => a.h_chain b na nb T (h i).2

end Point

end OAI.NumberTheory.Langlands.BlochKato.TP
