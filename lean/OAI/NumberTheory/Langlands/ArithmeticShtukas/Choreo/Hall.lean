module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise

/-!
# Deployment domain

We often have a single potentially large palette `F` with subpalette
`G` visible. This file's predicate `Here` just records where we're in
scope for deployment.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Supply Travel
open scoped Classical

variable {I : Type} {U : UFrame I} {S : Theme I}
variable {β : TempoBand U} {F G : Face} {A : S.Patch}

structure Hall (β : TempoBand U) (F G : Face) (d : Deck U) : Prop
    extends β.Over d F where
  covers : d.Covers G

structure Here (β : TempoBand U) (F G : Face) (A : S.Patch)
    (d : Deck U) (m : S.Records) : Prop extends Hall β F G d where
  ok : A.OK d m

variable {d : Deck U} {m : S.Records}

/-- The finale tempo caps our deployment domain in a stage. -/
def ceiling (β : TempoBand U) (t : Tempo U) : TempoBand U where
  time r := β.time r ∧ r ≤ t
  valid h := β.valid h.1
  mix p q le := ⟨β.mix p.1 q.1 le,p.2.1,q.2.2⟩

lemma Here.uncap {t} (h : Here (ceiling β t) F G A d m) :
    Here β F G A d m where
  toOver := h.toOver.widen (fun _ s => s.1)
  covers := h.covers
  ok := h.ok

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
