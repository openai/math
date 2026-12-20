module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Full
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Hall
public import OAI.NumberTheory.BSD.RADCOM.C02.MarkWindow

/-! Hypotheses for enlargement, to go with `Full F` and nonempty sample set. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G C02 Mark

variable {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)]
  {F : Frame} [Copies F] {S : Signals F} {σ : Type 1}

open scoped Classical

structure Ready (D₀ : ℕ → ℕ) (req : τ → Sep.Request)
    (r : σ → Meter S τ) (pt : ∀ a, Paint (r a).W α) : Prop where
  center (a) : TrivialCenter (r a).W
  tight (a) : AllTight (r a).W
  win (a) : LooseWindow (r a).W
  fuse (a) : FuseMix (r a).W
  clear : Clear (fun a => (r a).room)
  box (a) : BoxLaws (pt a)
  common : Common (fun a => (r a).W) pt
  rigid : Rigid (fun a => (r a).W)
  covers (q : Sep.Request) (h : D₀ q.p ≤ q.D) : ∃ t, req t = q
  wins (t : τ) (h : D₀ (req t).p ≤ (req t).D) :
    ∃ a, Sep.Wins (req t) (fun I x y =>
      dist (pt a (.one t) I x) (pt a (.one t) I y))

end OAI.NumberTheory.BSD.RADCOM.Enlarge
