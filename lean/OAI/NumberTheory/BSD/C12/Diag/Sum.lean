module

public import OAI.NumberTheory.BSD.C12.Diag.Screen
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Defs

/-!
# Screen flattening

The screens `s i` are arithmetic limits indexed by `J i`.
An outer limit indexed by `i : I` is also an arithmetic limit on
`Σ i, J i`. Here we package both limits and their compatibility,
to use the flattened screen as an ordinary screen.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck
open ShaFiniteness Stage

namespace Screen

variable {G : PhaseGroup} {D : Deck G}
variable {I : Type} {J : I → Type}

/--
Single screen on the sum ultrafilter, also serving as an arithmetic
limit of the screens via the outer ultrafilter.

No compatibility of places via the outer limit is required.
-/
structure Sum (u : Ultrafilter I) (s : ∀ i, D.Screen (J i))
    extends D.ScreenAt (uSum u (fun i => (s i).u)) where
  outer : AC.Transport u (fun i => (s i).B) B
  [outer_limit : outer.IsLimit]
  outer_linear : outer.Linear (fun i => (s i).k) k
  flatten : outer.Flatten (fun i => (s i).tr) tr

attribute [instance] Sum.outer_limit

variable {u : Ultrafilter I} {s : ∀ i, D.Screen (J i)}
variable (S : Sum u s)

include S in
theorem Sum.ufree : UFree u := AC.Transport.IsLimit.ufree S.outer

abbrev Sum.screen : D.Screen (Sigma J) :=
  letI := S.ufree
  S.toScreenAt.screen (BareRate.sum u fun i => (s i).rate)

end Screen

/-- Existence of screens and flattenings. -/
class ScreenAPI : Prop where
  at_u {G : PhaseGroup} (D : Deck G) {I : Type}
    (u : Ultrafilter I) [UFree u] :
    Nonempty (D.ScreenAt u)
  sum {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}
    (u : Ultrafilter I) (s : ∀ i, D.Screen (J i)) [UFree u] :
    Nonempty (Screen.Sum u s)

end OAI.NumberTheory.BSD.Deck
