module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ParadeRhythm.Rhythm

/-!
# Drum: matched appointment along a sampling rhythm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

namespace Gov

structure Drum (H : Gov g W L) (d : District g W I) (e : ∀ k, District g W (J k))
    (n : ℕ) (r : ParadeRhythm X V U) (x : Palette g.clock U) (i : H.Pad U) : Prop
    extends H.Here d n r.t x i where
  rows : ∀ᶠ k in X.f, H.Here (e k) n (r.beat k) (r.pal x k) (r.pad H i k)
  steady : r.Steady

lemma Drum.sync_rows {n} {r : ParadeRhythm X V U} {x} {i} (h : H.Drum d e n r x i) :
    ∀ᶠ k in X.f, i.tempo.Sync (r.f.piece k) (r.beat k) := by
  rw [h.time]
  exact h.steady.sync

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
