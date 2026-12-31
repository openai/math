module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Crosswind
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Growth
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Tailor.Tailored
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.FerryExpand
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.PaperStep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.FerryLaw.FerrySquare

/-! # EP step via invoice duplication -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

section
open Yard
variable [Wires.ExtensionKit.{0,0}] {q : Yard.Fleet}

-- Pointwise predicate from Adapts in the special case of an outfit change.
-- Avoid repeating the expanded matrix types at concrete fleets, even
-- implicitly through Filter.Eventually.mono: expensive to typecheck.
private def OutfitSquare (v : Height) (s : q.Outfit) (T : Tokens) : Prop :=
    let q' := s.fleet
    ∀ {x y z w : q.PP}, x.Housed T → y.Housed T → z.Housed T → w.Housed T →
    ∀ {f : q.DMat x y} {f' : q'.DMat x y}
      {g : q.AMat y w} {g' : q'.AMat y w}
      {h : q.AMat x z} {h' : q'.AMat x z}
      {j : q.DMat z w} {j' : q'.DMat z w},
      f.Twin f' →
      (∀ᶠ r in q.U.f, (g r).Twin (g' r)) →
      (∀ᶠ r in q.U.f, (h r).Twin (h' r)) →
      j.Twin j' →
      q.Square v f g h j → q'.Square v f' g' h' j'

private lemma outfitSquare (v : Height) {s : q.Outfit} {T}
    (u : Yard.Fleet.Tailor s T) : OutfitSquare v s T := by
  intro _ _ _ _ h₀ h₁ h₂ h₃ _ _ _ _ _ _ _ _ f g h j b
  exact u.square _ h₀ h₁ h₂ h₃ b f g h j

end

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {x : Rise l y I}
  {f : Face} {r : x.Forms t} {d : Deck U}

variable [JacketKit] [Dust.ChartKit]
variable {c : t.DayRights s l y Flt}

private theorem twinGrowth {d' : Deck U} {r' : x.Forms t} {e} (σ : x.Orbit)
    {n n' : x.Pages m}
    (h : x.Stay t f d r) (h' : x.Stay t f d' r')
    (hn : x.PageOK m e d n) (hn' : x.PageOK m e d' n')
    (i : d ⊆ d') (j : Theme.Agree d r r') (o : Theme.Agree (x.deck d) n n') :
    (h.trail c e σ n hn).Adapts (h'.trail c e σ n' hn') := by
  let k := h.trail c e σ n hn
  let k' := h'.trail c e σ n' hn'
  have ie : x.deck d ⊆ x.deck d' := Deck.play_mono _ i
  have ae : ∀ᶠ a in U.f, ∀ᶠ b in x.cabin.V.f, (n' ⟨a,b⟩).Enlarges (n ⟨a,b⟩) :=
    hn.ok.enlarges hn'.ok ie o
  change ∀ᶠ a in U.f, OutfitSquare ((h.thin c).j.level a)
    ((k.twins a).outfit (k'.twins a)) (k.twins a).T.kit.tokens
  filter_upwards [h.ok.enlarges h'.ok i j,ae] with a p q
  have growth : (k.twins a).Growing (k'.twins a) :=
    ⟨h.sound a,h'.sound a,p,rfl,rfl,
      q.mono fun _ z => ⟨hn.sound _,hn'.sound _,z,h.tray_ep hn _,h'.tray_ep hn' _⟩⟩
  let a₀ := c.mood.charter
  have u := growth.tailor a₀.ready.on (((t.charter _ a₀).key _).shiny.toReady)
    ((a₀.key _).shiny.toReady)
  exact @outfitSquare _ _ ((h.thin c).j.level a) _ _ u

public theorem FerryLaw.crosswind [DayLaw] [Lab.BookLaw] [SealLaw] (w : FerryLaw c) :
    Crosswind c := by
  intro I U x f d d' r r' e σ n n' h h' i j hn hn' o k k' u a p
  have z := Rise.pageSale c h.span h.toArea h'.toArea i hn hn' o
  have q := z.admit.points
  rw [Face.route_self,Theme.Show.cast_eq _ _ z.includes] at q
  refine w.square h h' k k' u z.includes p q fun _ =>
    (twinGrowth σ h h' hn hn' i j o).duplicates _ _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
