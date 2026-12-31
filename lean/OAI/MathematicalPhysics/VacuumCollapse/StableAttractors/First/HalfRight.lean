module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRaySolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfEndgame -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRaySolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.StatVert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds

/-!
# High-frequency right solution: estimates ([V] D1.4)
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

theorem raySolve_symm [Trial] (g : Met) {f : Met} (hf : ∀ x, (f x).Symm) :
    ∀ x, (raySolve g f x).Symm := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_symm _ hf

variable [Run]
attribute [local instance] Run.curr

open Stat

variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

variable {a : ℝ} {m : Mode} {e : ℝ} {f : ℋ (P → A → B → Met)} {b : ℋ Cell}

/-- The right solution gains one derivative on a singleton band. -/
theorem Price.raySolve (hf : Price a a m e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup)
    (ha : 0 < a) (ha' : a ≤ 2) :
    Price a a m (e - a) (fun p i j => StableAttractors.First.raySolve b.g (f p i j)) := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_cost (s := .mk P A B hA hB) hb ⟨ha, ha'⟩ hf
    (.inl ⟨hm, rfl⟩) Parametrix.rounds

/-- Also goes slab to slice. -/
theorem Price.raySolve_trace (hf : Price a a .slab e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B)
    (ha : 0 < a) (ha' : a ≤ 2) :
    Price a a .slice (e - a) (fun p i j => StableAttractors.First.raySolve b.g (f p i j)) := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_cost (s := .mk P A B hA hB) hb ⟨ha, ha'⟩ hf
    (.inr ⟨rfl, rfl⟩) Parametrix.rounds

/-- Left cost: `raySolve ∘ L` has no loss. (Band assumptions not needed here.) -/
theorem Price.raySolve_L (hf : Price a a m e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup)
    (_ha : 0 < a) (_ha' : a ≤ 2) :
    Price a a m e (fun p i j => StableAttractors.First.raySolve b.g (Tay.Lop b.g b.g (f p i j))) := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_L (s := .mk P A B hA hB) hb hf hm Parametrix.rounds

/-- `L ∘ raySolve` reproduces input to high accuracy. -/
theorem Price.raySolve_error (hf : Price a a m e f) (hb : Roll.Background b)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup)
    (ha : 0 < a) (ha' : a ≤ 2) :
    Price a a m (e - 10000*a)
      (fun p i j => Tay.Lop b.g b.g (StableAttractors.First.raySolve b.g (f p i j)) - (f p i j)) := /-impl-/ by
  rw [raySolve_eq]
  rw [show (10000:ℝ) = ↑Parametrix.rounds by rw [Parametrix.rounds_eq]; norm_num]
  exact Parametrix.paired_error (s := .mk P A B hA hB) hb ⟨ha, ha'⟩ hf hm Parametrix.rounds

/-- Preserves packets even on wider band. -/
theorem Packet.raySolve {f : ℋ Met} (hf : Packet 0 2 f) (hb : Roll.Background b) :
    Packet 0 2 (raySolve b.g f) := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_packet hb hf Parametrix.rounds

open TopologicalSpace

/-- Parameter continuity. (Hypothesis `_hp` kept to match other APIs.) -/
theorem continuous_raySolve [∀ [Cur], TopologicalSpace P] (_hp : Ev (FirstCountableTopology P))
    {b : ℋ (P → Cell)} {f : ℋ (P → Met)}
    (hb : ∀ p : ℋ P, Roll.Background (b p))
    (hbc : Ev (Continuous (fun p => (b p).g)))
    (hf : ∀ p : ℋ P, Packet 0 2 (f p))
    (hfc : Ev (Continuous f)) :
    Ev (Continuous (fun p => raySolve (b p).g (f p))) := /-impl-/ by
  rw [raySolve_eq]
  exact Parametrix.paired_cv hb hbc hf hfc Parametrix.rounds

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
