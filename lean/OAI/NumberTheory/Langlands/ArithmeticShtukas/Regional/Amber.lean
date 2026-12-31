module

public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.EmissionGather
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.Joint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Outlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sign.Aligned.Anchors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Books
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Landfall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Parallels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Voucher

/-!
# Regional horizontal appointments: amber law

Regional ABI for booking and motion.

Horizontal buyers can acquire an era voucher at any
hot booking height. This same draw can then be deployed via other bookings
and transports along moves (campaign grows, generic flies to regular,
regular resamples). Transport does not require the acquisition itself to
be along that booking; the moves work for any voucher at a common height,
preserving low claimed thresholds and their draw resonances.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open Latitude Clearance
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

/-! ### Local business levels -/

section

variable {W : Agora g}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (L : Daylight g.setup)
variable {X : WireSys W.bg.N}
variable (P : Seat W.toPalace X U)
variable (z : Booking W.toPallas (fun _ => X) U V)
variable (s : Sign) (fc : Col → g.clock.Color) (j : ℚ)

structure Window : Prop where
  calm : z.Calm L P.deck P.f P.sched s fc
  backs : P.Backs z.office
  patron : P.Patron z.office L (z.tune s fc) j (rate g.clock s fc j)

structure Kiosk : Prop extends Window L P z s fc j where
  tatted : Cabaret.Cutwork (P.career s.pair.face)
    (z.meeting s fc j) (s.band j z.hi).Wide
  offers : P.offers z.office (z.tune s fc) j

structure Exhibitor : Prop extends Kiosk L P z s fc j where
  buy : ∃ r : P.Dancer, P.Voucher z.toMood s fc j z.hi z.hi r

/-- Purchases can meet at a common height. This allows transfer to
a clearance appointment even if it was not the appointment of acquisition. -/
def Transfer
    (P : Seat W.toPalace X U)
    (z z' : Mood W.toPallas (fun _ : I => X))
    (s : Sign) (fc : Col → g.clock.Color) (j : ℚ) : Prop :=
  ∀ {l h h' : ℝ} {r}, P.Voucher z s fc j l h r →
    z.hi ≤ h → h ≤ h' → z'.hi ≤ h' → P.Voucher z' s fc j l h' r

end

variable (W : Hanger g) (L : Daylight g.setup)

/-! ### Every booking sells; every pair interoperates -/

def ShowR : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {c : County g W.T.K I} {x} {d : Deck U} {m s j fc}
    {p : Pass g W.T.K I} {hq t},
    RRoom W c x d m s j →
    p.Books W.toPallas hq U x t L c s fc →
    Exhibitor L (W.rSeat c x d m)
      (p.book W.toPallas hq U x t) s fc j

def PairR : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {c : County g W.T.K I} {x} {d : Deck U} {m s j fc}
    {p : Pass g W.T.K I} {hq t}
    {p' : Pass g W.T.K I} {hq' t'},
    RRoom W c x d m s j →
    p.Books W.toPallas hq U x t L c s fc →
    p'.Books W.toPallas hq' U x t' L c s fc →
    Transfer (W.rSeat c x d m)
      (p.book W.toPallas hq U x t).toMood
      (p'.book W.toPallas hq' U x t').toMood s fc j

def ShowG : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m s j fc}
    {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t},
    GRoom W S r x d m s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    Exhibitor L (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t) s fc j

def PairG : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m s j fc}
    {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t}
    {J' : Type} {V' : UFrame J'} {a' : Glade g W.T.K}
    {hq'} {b' : U.Branch V'} {k' t'},
    GRoom W S r x d m s j →
    a.Books W.toPallas S r hq x b k t L s fc →
    a'.Books W.toPallas S r hq' x b' k' t' L s fc →
    Transfer (W.gSeat S r x d m)
      (a.book W.toPallas S r (W.τ r) hq x b k t).toMood
      (a'.book W.toPallas S r (W.τ r) hq' x b' k' t').toMood s fc j

/-! ### Motion -/

open Cuisine Tide

/-- Activation at any matching height through a growth step does not care
about the chosen climate; here it suffices to already have the vouchers.
Bookings need to line up at each side to get compatible posters during growth;
they need not be primary or selling at this very threshold. -/
def ArcR : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {c : County g W.T.K I} {x} {d : Deck U} {m s j fc}
    {p : Pass g W.T.K I} {hq t}
    {c' : County g W.T.K I} {x'} {d' : Deck U} {m' s' fc' t'}
    {l h : ℝ}
    {α : (W.rSeat c x d m).Dancer} {α' : (W.rSeat c' x' d' m').Dancer},
    p.Books W.toPallas hq U x t L c s fc →
    p.Books W.toPallas hq U x' t' L c' s' fc' →
    Ramp.LE U.f x x' → s.Aligned s' →
    Rise U s.pair.face m s'.pair.face m' →
    (W.rSeat c x d m).Voucher
      (p.book W.toPallas hq U x t).toMood s fc j l h α →
    (W.rSeat c' x' d' m').Voucher
      (p.book W.toPallas hq U x' t').toMood s' fc' j l h α' →
    RiseCross (W.rSeat c x d m).years s.pair.face m m' (s.band j l).Wide α α'

/-- Activation at any matching height through a growth step does not care
about the chosen climate; here it suffices to already have the vouchers.
Bookings need to line up at each side to get compatible posters during growth;
they need not be primary or selling at this very threshold. -/
def ArcG : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m s j fc}
    {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t}
    {x'} {d' : Deck U} {m' s' fc' t'}
    {l h : ℝ}
    {α : (W.gSeat S r x d m).Dancer} {α' : (W.gSeat S r x' d' m').Dancer},
    a.Books W.toPallas S r hq x b k t L s fc →
    a.Books W.toPallas S r hq x' b k t' L s' fc' →
    Ramp.LE U.f x x' → s.Aligned s' →
    Rise U s.pair.face m s'.pair.face m' →
    (W.gSeat S r x d m).Voucher
      (a.book W.toPallas S r (W.τ r) hq x b k t).toMood s fc j l h α →
    (W.gSeat S r x' d' m').Voucher
      (a.book W.toPallas S r (W.τ r) hq x' b k t').toMood s' fc' j l h α' →
    RiseCross (W.gSeat S r x d m).years s.pair.face m m' (s.band j l).Wide α α'

/-- Through a landfall with motion licensed; unit ratio.
Vouchers placed at the probe and the near appointment respectively.
Only the region of issuance needs heat; the motion itself doesn't check
campaign eligibility. -/
def Fly : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {S r x} {d : Deck U} {m} {s : Sign} {j fc}
    {a : Glade g W.T.K} {hq} {b : U.Branch V} {k t}
    {wind} {y} {d' : Deck V} {m'} {c : County g W.T.K J} {t'}
    {l h : ℝ} {α : (W.gSeat S r x d m).Dancer} {β : (W.rSeat c y d' m').Dancer},
    Landfall a x b k wind c y →
    W.Licensed S r b wind →
    ((W.traffic S r).fly b wind).Air
      (W.gSeat S r x d m).buttons (W.rSeat c y d' m').buttons
      g.dimensions s.pair.face m m' 1 →
    (W.gSeat S r x d m).Voucher
      (a.book W.toPallas S r (W.τ r) hq x b k t).toMood s fc j l h α →
    (W.rSeat c y d' m').Voucher
      ((a.shadow k).book W.toPallas hq V y t').toMood s fc j l h β →
    ∀ plug : (((W.traffic S r).fly b wind).projector s.pair.face m m').Plugged,
      Cross plug (s.band j l).Wide α β

/-- Literal repeat of a campaign over sampled rows.
The **rows** are the pieces of a sampling `π`. Only almost every row has
to book successfully. Deck can change, with the sync condition; the
station records must repeat on the nose. County does not appear across
the interface and can change arbitrarily (typically, dropping visits);
the careers, issues, inlay recipes themselves have no dependence on county.

Same angle conditions for both acquisitions, including palette limits at the
sampled campaigns (but climates `t` can vary) and same high threshold for all
sufficiently good rows.
-/
def RepeatR : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {c : County g W.T.K I} {x} {d : Deck U} {m : (W.Rgov.script.theme I).Records} {s j fc}
    {p : Pass g W.T.K I} {hq t}
    {K : Type} {Z : UFrame K} {I' : K → Type} {U' : ∀ k, UFrame (I' k)}
    (π : (Z.bind U').Reindex U)
    {l h : ℝ} {α : (W.rSeat c x d m).Dancer},
    p.hi ≤ h →
    RRoom W c x d m s j →
    p.Books W.toPallas hq U x t L c s fc →
    (W.rSeat c x d m).Voucher
      (p.book W.toPallas hq U x t).toMood s fc j l h α →
    ∀ {c' : ∀ k, County g W.T.K (I' k)} {d' : ∀ k, Deck (U' k)}
      {β : ∀ k, (W.rSeat (c' k) (x.reindex (π.piece k)) (d' k) (m.pull (π.piece k))).Dancer},
      (∀ᶠ k in Z.f,
        d.Sync (π.piece k) (d' k) ∧
        RRoom W (c' k) (x.reindex (π.piece k)) (d' k) (m.pull (π.piece k)) s j ∧
        ∃ t',
          (p.reindex (π.piece k)).Books W.toPallas hq (U' k) (x.reindex (π.piece k))
            t' L (c' k) s fc ∧
          (W.rSeat (c' k) (x.reindex (π.piece k)) (d' k) (m.pull (π.piece k))).Voucher
            ((p.reindex (π.piece k)).book W.toPallas hq (U' k) (x.reindex (π.piece k)) t').toMood
              s fc j l h (β k)) →
      SampleCross π (W.rSeat c x d m).years s.pair.face m
        (fun q qs => (s.band j l).Wide q ∧ ∀ᶠ k in Z.f, (s.band j l).Wide (qs k)) α β

/-! ### Law -/

structure AmberLaw : Prop where
  rvenue : ShowR W L
  gvenue : ShowG W L
  rtransfer : PairR W L
  gtransfer : PairG W L
  rrise : ArcR W L
  grise : ArcG W L
  fly : Fly W
  sample : RepeatR W L
  rseated {I : Type} {U : UFrame I}
    {c : County g W.T.K I} {x} {d : Deck U} {m s j} :
    RRoom W c x d m s j → (W.rSeat c x d m).Seated
  gseated {I : Type} {U : UFrame I}
    {S r x} {d : Deck U} {m s j} :
    GRoom W S r x d m s j → (W.gSeat S r x d m).Seated

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
