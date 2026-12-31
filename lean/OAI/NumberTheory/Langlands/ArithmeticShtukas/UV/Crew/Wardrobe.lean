module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Crew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Parasol
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Ballroom
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.RoundYear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass.Hot.Swing

/-!
# Checking the attire for Era ceremonies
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
  {I J J' : Type} {U : UFrame I} {V : UFrame J} {V' : UFrame J'}
  {j : ℚ} {ρ : ℝ}

/-! ### Wardrobe -/

namespace Crew

variable (w : Crew W L)
include w

private lemma promenade
    {X : WireSys W.bg.N} {P : Seat W.toPalace X U}
    {z : Booking W.toPallas (fun _ => X) U V} {s : Sign} {fc : Col → g.clock.Color}
    (invite : Invites L P z s fc j)
    (zero : z.δ = 0)
    (anchor : ∀ᶠ j in (z.run.during U).f, (z.run.site j).colors s.left = fc s.left)
    (tag : TagSynch ρ (Cradle.residual _ _) (z.t.venue.tag s.pair.x)) :
    Promenade L (z.dial s fc j) ρ P.deck z.run (P.career s.pair.face) := by
  have par : Parasol L (z.dial s fc j) (W.act z.q z.hq).ask :=
    ⟨(w.bureau.gala.agency.policy invite.patron.strong _ _ _).login,
      (w.bureau.pavilion invite.patron.strong _ _).flash⟩
  have seat := invite.backs.seated
  let := w.bureau.gala.agency.grow
  exact par.promenade (invite.patron.cred.checkout invite.patron.pos) seat.under
    invite.patron.cred.covers seat.ok (by
      change _ = g.clock.speed (g.clock.shift z.δ (fc s.left))
      rw [zero, g.clock.shift_zero]) anchor tag

/-! ### Regular room: the one contemporary -/

section
variable {p : Pass g W.T.K I} {hq : p.v.d.p ∉ g.S₀}
  {c : County g W.T.K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {t : AlleyTerrain (W.scope p.v.d hq)}
  {s : Sign} {fc : Col → g.clock.Color}

public lemma regular {d : Deck U} {m}
    (room : RRoom W c x d m s j) (book : p.Books W.toPallas hq U x t L c s fc)
    (zero : p.d = 0)
    (anchor : ∀ᶠ i in U.f, g.clock.shift (-p.v.lag i) (x.colors i s.left) = fc s.left)
    (tag : TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x)) :
    Gowns ((p.book W.toPallas hq U x t).dial s fc j) ρ
      (p.book W.toPallas hq U x t).run (p.book W.toPallas hq U x t).run
      ((W.rSeat c x d m).career s.pair.face) := by
  let z := (p.book W.toPallas hq U x t)
  have walk := w.promenade (w.r room book) zero
    ((z.run.down U).tendsto.eventually anchor) tag
  have ball : Ballroom (z.dial s fc j) ρ d z.run z.run :=
    roundYear w.year book.hot.swing d rfl book.hot.subset ρ
  have : W.rsys.Attained := by
    apply (W.T.axis ()).attained
    intro X p _
    exact W.T.axis_surjective () p
  have : W.rsys.Independent := (W.T.axis ()).independent
  exact ball.gowns walk walk w.house w.treaty (.mk ..)

end


/-! ### Generic room: overlap of two campaigns -/

variable {S : Finset Nat.Primes} {r : Stage g.d.N} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
  {a : Glade g W.T.K} {hq : a.d.p ∉ g.S₀}
  {b : U.Branch V} {k : J → r.Packet → ℤ}
  {b' : U.Branch V'} {k' : J' → r.Packet → ℤ}
  {t t' : AlleyTerrain (W.scope a.d hq)}
  {s : Sign} {fc : Col → g.clock.Color}

variable {d : Deck U} {m : ((W.G S r).script.theme I).Records}
variable (room : GRoom W S r x d m s j)
  (p : a.Books W.toPallas S r hq x b k t L s fc)
  (anchor : ∀ᶠ i in U.f, x.colors i s.left = fc s.left)
  (tag : TagSynch ρ (Cradle.residual _ _) (t.venue.tag s.pair.x))
include room p anchor tag

private lemma straight :
    Promenade L ((a.book W.toPallas S r (W.τ r) hq x b k t).dial s fc j) ρ d
      (a.book W.toPallas S r (W.τ r) hq x b k t).run ((W.gSeat S r x d m).career s.pair.face) := by
  refine w.promenade (w.g room p) rfl ?_ tag
  apply U.eventually_bind.mpr
  exact b.eventually_iff.mp (b.tendsto.eventually anchor)

public lemma paired
    (q : a.Books W.toPallas S r hq x b' k' t' L s fc)
    (tag' : TagSynch ρ (Cradle.residual _ _) (t'.venue.tag s.pair.x)) :
    Gowns ((a.book W.toPallas S r (W.τ r) hq x b k t).dial s fc j) ρ
      (a.book W.toPallas S r (W.τ r) hq x b k t).run
      (a.book W.toPallas S r (W.τ r) hq x b' k' t').run
      ((W.gSeat S r x d m).career s.pair.face) := by
  let := w.secant
  let := w.bureau.gala.rank
  have ball := openYear w.songs w.year.guide room.subset p q j ρ d
  exact ball.gowns (w.straight room p anchor tag)
    (w.straight room q anchor tag') w.house w.treaty (.mk ..)

end Crew
end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
