module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Waters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Mate

/-!
# Vertical payout comparison via paired sleeves

At a voyage, take as hypothesis the cruise dock and the reader Mate.
Exhibit a response hit by that trip using the same month's entry on the
legacy-angle side. Here the 'month' for the ferry is trivial (the center
does not need to pass to a month-frame cover). Check RX trials for this
signal and for the regular lag response, and the Era quota hypothesis
gives paired payout.

We do this first in the ordinary (outbound) case.
A similar statement applies in the thin case (inbound),
except that here the center has access only to the family of cuts at
the month-angle frame.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (W : Hanger g) (S : Finset Nat.Primes) (s : Stage g.d.N)

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S)
variable [W.Installed] {B : Buoy (hull W S s)}
variable {A : Type} (v : Voyage U V) (Z : UFrame A) (x y : s.Packet)

/-- Regular vertical comparison passage. Years: old; voyage;
additional angle Z; lags; width draw; approach point. -/
abbrev outbound := v.outbound c.d.p x y Z

/-- Same years for a horizontal experiment. -/
abbrev morning := v.longLine c.d.p x Z

abbrev Call := c.Signal (c.outbound v Z x y) (cargo W S s).sys

variable {c v Z x y}
variable (m : Mate c.haven B x y Z)
variable (a : Dock ((hull W S s).deck U) B v)
variable (f : c.Call (S := S) v Z x y)

variable [RankQuotients.{0}] {h m a f}

/-- Apply the license to this long comparison pair.
Here we don't explicitly require longness of the voyage; that can
be required for producing trial etc. -/
theorem Quota.bump
    (quota : c.Quota h (coach W S s))
    (left : c.Bright h (c.outbound v Z x y) false
      (c.whisk S _ (c.morning v Z x).k))
    (right : c.Bright h (c.outbound v Z x y) true f)
    (hit : c.Hits (coach W S s) (c.outbound v Z x y) (volley W S s)
      (fun _ => ()) (m.handle v a) f) :
    m.Bump (c.ride S s) a := by
  intro p i hp hi
  have w : c.Sidles h (c.outbound v Z x y) false (c.morning v Z x).k :=
    ⟨fun q => v.out_horizontal c.d.p c.Q.scope q x y Z, left⟩
  exact quota.cross hp hi (v.out_valid c.d.p x y Z) w ⟨f, right, hit⟩

end Chandler

/-! ## Inbound -/

namespace Chandler

open ArcRY Rush

variable {W S s} [W.Reception] [(W.T.levelLock S).CanFold]
variable (c : Chandler W) (h : c.d.p ∉ S)
variable [W.Installed]
variable (n : s.size < g.d.N)
variable {A M : Type} {R : UFrame M} (w : Winter U V R) (Z : UFrame A)

/-- Short vertical comparison passage. Big-stage packet pair ((Voyage.x s n), (Voyage.y s n)):
(Voyage.y s n) varies, coupling to (Voyage.x s n). -/
abbrev inbound := w.voyage.back c.d.p (Voyage.x s n) (Voyage.y s n) Z

/-- Same width horizontal line at small stage. Here (Voyage.y s n) is omitted.
The line begins after the voyage and additional angle Z. -/
abbrev sunset := w.voyage.line c.d.p (Voyage.x s n) Z (s := s) Fin.castSucc

/-- Pick index: month and angle. -/
abbrev dusk (w' : Winter U V R) : Vice.Ix (s.next n) A c.d.p J → (VTraj.AddAngle.Index M A) :=
  w'.move ∘ VTraj.root

/-- Response through a picked cut from the smaller-stage system. -/
abbrev Reply := c.Signal (c.inbound n w Z) (cargo W S s).sys

/-- Horizontal signal determined by the smaller-stage lag. -/
def near : c.Reply (S := S) n w Z :=
  c.whisk S (c.inbound n w Z) (c.sunset n w Z).k

/-- Ferry shape for the short comparison. -/
abbrev Skiff (z : Skipper W S (s.next n)) :=
  Ferry z.O (cargo W S s).sys (cargo W S (s.next n)) (VTraj.AddAngle.Index M A)

variable {c n w Z}
variable {z : Skipper W S (s.next n)} {B : Buoy (hull W S (s.next n))}
variable {m : Mate c.haven B (Voyage.x s n) (Voyage.y s n) Z}
variable {a : Dock (z.deck U) B w.voyage}
variable {k : WestPath (hull W S s) (z.deck U) (w.voyage.morning Z)}

variable {P : Skiff (A := A) (M := M) n z}

omit [Reamp] [W.Reception] [W.Installed] in
/-- Dusk runs through the month-angle frame after each old year. -/
lemma till (hw : w.Thin) (i : I) :
    Tendsto (c.dusk n w) ((c.inbound n w Z).leg.over i).f (VTraj.AddAngle.frame R Z).f :=
  (hw.move i Z).comp
    (((c.sunset n w Z).leg.intoAfter ((w.voyage.morning Z).over i)).tendsto)

section
variable (c w Z)
abbrev Answers (P : Skiff (A := A) (M := M) n z) :=
  c.Clear h (c.inbound n w Z) (c.dusk n w) P.inc P.res

end

variable {h}

/-- Return by the horizontal leg after west entry. Here
the staged inbound passage has exactly this year branch,
by definitional associativity. Giving this a name saves repeated
branch conversions. -/
def returnTrip (c : Chandler W)
    (k : WestPath (hull W S s) (z.deck U) (w.voyage.morning Z)) :
    c.Route z (c.inbound n w Z) :=
  k.trans (c.schuss S s (c.sunset n w Z))

/-- Arrive via the vertical reader after east entry. -/
def arrival (m : Mate c.haven B (Voyage.x s n) (Voyage.y s n) Z)
    (a : Dock (z.deck U) B w.voyage) : c.Route z (c.inbound n w Z) :=
  m.handle w.voyage a

/-- Compare the two paths of this short vertical journey via the same
passage: parent lag via west, and bigger-stage vertical reader via east. -/
theorem Quota.brush [RankQuotients.{0}]
    (quota : c.Quota h z)
    (hw : w.Thin)
    (hs : P.sea = VTraj.AddAngle.frame R Z)
    (fuel : P.Fueled (radio W S (s.next n)) z.tin W.seed)
    {f : c.Reply (S := S) n w Z}
    (left : c.Answers h w Z P false (c.near n w Z))
    (right : c.Answers h w Z P true f)
    (west : c.Hits z (c.inbound n w Z) P (c.dusk n w)
      (c.returnTrip k) (c.near n w Z))
    (east : c.Hits z (c.inbound n w Z) P (c.dusk n w) (arrival m a) f) :
    m.Brush (c.ride S s) Fin.castSucc a k := by
  intro p i hp hi
  have hr : (c.inbound n w Z).Valid := hw.valid w c.d.p _ _ Z
  have age (i) : Tendsto (c.dusk n w) ((c.inbound n w Z).leg.over i).f P.sea.f :=
    hs ▸ till hw i
  have b := quota.pay hp hi hr fuel age ⟨_, left, west⟩ ⟨_, right, east⟩
  have e : c.fee (c.inbound n w Z) p false = (c.sunset n w Z).T c.Q.scope p :=
    w.voyage.back_horizontal c.d.p c.Q.scope p s n Z
  rw [e] at b
  exact b

/-! ## Verifying the ferry hits -/
open VTraj

omit [W.Reception] [(W.T.levelLock S).CanFold] [W.Installed]
private lemma near_slides {X} (j) (x : (cargo W S s).sys.pred X) :
    ((c.schuss S s (c.sunset n w Z)).twist j).rel x
      (fun l => c.near (S := S) n w Z l.1 x) :=
  c.slides S s (c.sunset n w Z) j x

/-- Hitting the parent signal.
Suffices to track the picked cut after the west ingress;
the parent lag already tracks the signal on such cuts. -/
lemma in_west (ready : (c.ride S s).Ready)
    (west : ∀ᶠ i in U.f, ∀ {X} (p : z.O.pred X), ∃ y, P.pick.rel p y ∧
      (k.twist i).rel p (fun j => y (w.move j))) :
    c.Hits z (c.inbound n w Z) P (c.dusk n w)
      (c.returnTrip k) (c.near n w Z) := by
  let r := c.sunset n w Z
  have ho := (ready.rides (r := r)
    (w.voyage.line_realizes c.d.p (Voyage.x s n) Z _ (Fin.castSucc_injective _))).1
  have start : k.Delivers (L := (cargo W S s).sys) (fun _ => P.pick) w.move
      (fun _ _ x => x) := west
  exact start.trans (c.schuss S s r) (fun j => c.near (S := S) n w Z j.1)
    (ho.mono fun j hv => ⟨hv.valid.junction, near_slides j⟩)

end Chandler

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
