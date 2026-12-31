module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Crew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Crew.Wardrobe
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.PrintRun
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Window
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Fly
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Steps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall.Landing

/-!
# Horizontal Ivory law from Crew
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup
open _root_.Filter Supply Stereo Cuisine Tide Emission Anchor
open Regional Gig

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}
  {W : Hanger g} {L : Daylight g.setup}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {j : ℚ} {ρ : ℝ}

namespace Crew

variable (w : Crew W L)
include w

private lemma catalogs : Catalog W L where
  catalog q hq d ρ fc z hr shine :=
    letI := w.big
    circular_good _ _ _ _ ρ fc z (w.vera q hq) w.house (.mk q hq)
      (w.bureau.pavilion (g.strong _ hq) _ d) hr shine

section

variable {S : Finset Nat.Primes} {r : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {a : Glade g W.T.K} {hq : a.d.p ∉ g.S₀}
  {b : U.Branch V} {k : J → r.Packet → ℤ}
  {t : AlleyTerrain (W.scope a.d hq)}
  {s : Sign} {fc : Col → g.clock.Color}

private lemma parade {d : Deck U} {m}
    (room : GRoom W S r x d m s j)
    (book : a.Books W.toPallas S r hq x b k t L s fc)
    (hr : 0 < ρ)
    (anchor : ∀ᶠ i in U.f, x.colors i s.left = fc s.left)
    (tag : TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x)) :
    Exhibition W L (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j ρ :=
  let invite := w.g room book
  w.bureau.display invite.backs invite.patron (w.paired room book anchor tag book tag) hr tag

end

private lemma prepared {c x} {d : Deck U} {m s} {D : Face}
    (room : RRoom W c x d m s j)
    (ne : D.Nonempty) (le : D ⊆ s.pair.face) :
    Primed U (W.rSeat c x d m).buttons (Seat.dim g.setup) D m ∧
      ((W.rSeat c x d m).career D).Runs :=
  have cover : d.Covers D := fun a ha => le.trans (room.covers a ha)
  letI := w.bureau.gala.stage
  have r := w.bureau.gala.ready
  have h := w.seat room
  ⟨h.primed r ne cover, h.runs r ne cover⟩

public theorem ivory : Ivory W L where
  toCatalog := w.catalogs
  coast := w.bureau.gala.coast
  primed room ne le := (w.prepared room ne le).1
  rise {_ _ c x d _ m _ s _ _} room room' ne le up := by
    intro _ _ _ _ _ _ _ _ _ _ h h' _ _ _ _ _ high
    obtain ⟨p,r⟩ := w.prepared room ne le
    obtain ⟨p',r'⟩ := w.prepared room' ne le
    let := w.bureau.gala.solver
    exact h.rise (K := (W.rSeat c x d m).career s.pair.face)
      w.bureau.gala.movie.elevator r r' p p' up h' high
  r room book zero hr anchor tag :=
    let invite := w.r room book
    w.bureau.display invite.backs invite.patron (w.regular room book zero anchor tag) hr tag
  g room book hr anchor tag := w.parade room book hr anchor tag
  switch room p q hr anchor tag tag' := by
    intro _ a
    have vows := w.paired room p anchor tag q tag'
    obtain ⟨_,b⟩ := (w.parade room q hr anchor tag').exists_bundle
    exact ⟨fun _ v => (a.left _ v).exchange (vows.left _ v) (b.left _ v),
      fun _ v => (a.right _ v).exchange (vows.right _ v) (b.right _ v)⟩
  fly room room' p q land done ne le air := by
    intro _ _ _ _ _ _ h h' plug _ _ _ _ _ _ _ strip
    have a := w.g room p
    have b := (w.r room' q).backs
    exact UV.fly w.bureau.gala a.backs a.patron ne le b.seated
      (fun x hx => le.trans (room'.covers x hx))
      done air (land.pact _ _ _ _ _ _ _) b.opens.works h h' plug strip

end Crew

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
