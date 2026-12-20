module

public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C07.Payload.BoardMask
public import OAI.NumberTheory.BSD.C07.Payload.Idem
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Cuts

/-!
# Mosaic projection

In studio settings, we form the coupling of a Kit. The mask idempotents
give endomorphisms of that module at generic fiber. This lets us slice
diagonal and other cuts by phase.
-/

public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
  {κ : Type} [Finite κ]

namespace Studio

variable {η : Type} [Finite η] {Y Z J : Scope}
variable (W : Studio κ η Y Z J) (D : Kit S E G κ) (s : Set (BSD.Z G))

@[expose] section

/-- Mask projector in split coordinates. -/
abbrev boardProj (a : κ → ℚ) (c : η → ℚ) :=
  ((W.pair D).board a c).maskProj (D.mask (.diag a)) s

def Reads (f : (W.pair D).F.gen.Hom (W.pair D).F.gen) : Prop :=
  ∀ {a c}, (W.pair D).Fit a c →
    ((W.pair D).splitMap a c).fiber ∘ₒ f.eval ((W.pair D).wt a c) =
      W.boardProj D s a c ∘ₒ ((W.pair D).splitMap a c).fiber

end

/-- Mask projector on the generic module. Characterized by `Reads` when
the inputs are valid. -/
def proj : (W.pair D).F.gen.Hom (W.pair D).F.gen :=
  letI : Nonempty ((W.pair D).F.gen.Hom (W.pair D).F.gen) := ⟨0⟩
  Classical.epsilon (W.Reads D s)

theorem reads_proj (hex : ∃ f, W.Reads D s f) : W.Reads D s (W.proj D s) :=
  Classical.epsilon_spec hex

@[expose] section

/-- Restriction of the ambient module to a phase event. -/
@[implicit_reducible] def cell : (W.pair D).F.gen.Cut := (W.proj D s).fixed

variable (X : (W.pair D).F.gen.Cut)

/-- Restriction of `X` to the phase event. -/
@[implicit_reducible] def clip := X ⊓ W.cell D s

/-- Require `X` only on the phase event. -/
@[implicit_reducible] def through := (W.proj D s).comap X

theorem through_eval (Θ : Width) :
    (W.through D s X).eval Θ = ((W.proj D s).eval Θ).comap (X.eval Θ) := rfl

theorem clip_eval (Θ : Width) :
    (W.clip D s X).eval Θ = X.eval Θ ⊓ (W.cell D s).eval Θ := rfl

end
end Studio

namespace Portrait

@[expose] section

variable (T : Portrait κ) (D : Kit S E G κ)

/-- Our single cone. -/
abbrev diag := (T.pair D).diag T.i () T.τ T.l T.e

variable (s : Set (Z G))

abbrev proj := T.studio.proj D s

abbrev cell := T.studio.cell D s

/-- Restriction of the single cone cut. -/
abbrev clip := T.studio.clip D s (T.diag D)

/-- Require single cone vanishing only on the phase event. -/
abbrev through := T.studio.through D s (T.diag D)

variable (d c : ℚ)

/-- Portrait board. -/
abbrev board := (T.pair D).board (T.fill d) (fun _ => c)

/-- Board projection in this case. -/
abbrev boardProj := T.studio.boardProj D s (T.fill d) (fun _ => c)

/-- Diagonal dual cut on board. -/
abbrev boardDiag := (T.board D d c).diag (.axis T.i) () T.τ T.l T.e

/-- Bridge at width `wt d c`. -/
abbrev split : (T.pair D).F.eval (wt d c) ⟶ᵦ (T.board D d c).obj :=
  (T.pair D).splitMap' (T.fill d) (fun _ => c) (wt d c)

end
end Portrait
end OAI.NumberTheory.BSD.C07
