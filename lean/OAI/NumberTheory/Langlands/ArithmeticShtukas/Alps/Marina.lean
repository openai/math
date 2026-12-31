module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Seaport
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Freight.PaidPass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StrictPay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Express
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Holiday
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Barque
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CrosswindLift
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.SendStrict
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Loft
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Angles
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.ImportInlay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.ThroughWheel.FloorWheel

/-!
# Assembly of upper motions

The common model (`Tyrol.polar`), rail (`express`), and bay
(`marina`) all take **trimmed** entries as input to the
motion-level constructions.  Of course they are functions
on arbitrary `Forms`, performing the trimming themselves.
It commutes definitionally with reindexing rows, and
`Rise.trim_raw` provides the `RawD` qualification we need.
On `TallPort`, trimming preserves the input
(`Rise.Status.trim_eq`). Thus e.g. in proving bay
validity for recoring, we needn't establish any commutation
of the pigment change (`paint`) with trimming:
both endpoints are fixed.

We supply all the `Bay.Valid` fields in `marina_valid`
and the additional endpoint comparison in
`marina_speaks`.  At last both the motion package
and the Icarus obligation are met at `seaport_of_barque`
(modulo the kit/lemma parameters, activated in `Tyrol.SeaportClose`).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open scoped Ac
open LatticeModifications Place Supply PIT Lander
open Cart

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {s : g.Shop}
variable {Flt : Fleet B.rates p}
variable {I : Type} {U : UFrame I} {f : Face}
variable {μ : Mist l y t} {c : t.DayRights s l y Flt}
variable [JacketKit]
variable (snow : Snowman c μ) (sep : ∀ a, Display.Separable a t.pod)
open Mitten Cabinet Teller Wall
variable {z : Island l y}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {M : Maze t c.mood z L Q}

open Tyrol Rise

section

variable {w : Cabin} {d : Deck U} {H : I → ℝ} {r : (steady z w I).Forms t}

omit [JacketKit] [QLinear B.N] in
lemma Rise.TallPort.trimTower (h : (steady z w I).TallPort μ f d r H) :
    (steady z w I).Tower μ f d ((steady z w I).trim r) H := by
  rw [h.trim_eq]; exact h.tower

variable (c) in
abbrev Rise.TallPort.ship (h : (steady z w I).TallPort μ f d r H)
    (pay : M.Finance c.amber.valid) : Freight c μ M U :=
  ⟨pay,⟨d,w,H⟩,_,h.trimTower⟩

end

def marina (c : t.DayRights s l y Flt) (M : Maze t c.mood z L Q) :
    Bay (polar c) Q z where
  stay _ w r H d := M.casement ⟨d,w,H⟩ _ (trim_raw c r) c.amber.valid
  replay π w r :=
    (trim_raw c r).retrace c.amber.valid f (steady z w _).W₀ π

variable [CanvasLaw] [CastLaw] [Chord.PlayLaw]

section

variable (he : Hearth c μ) (co : Cornice μ c) (pay : M.Finance c.amber.valid)
include he co pay

lemma replays {J : Type} {V : UFrame J} (π : V.Reindex U)
    {w d d' r H} (a : (steady z w I).TallPort μ f d r H)
    (b : (steady z w J).TallPort μ f d' ((steady z w I).form r π) (H ∘ π)) :
    (marina c M).Replays π w r H d d' := by
  let u := a.ship c pay
  let v := b.ship c pay
  let i := (u.thin.rd.reprise c.amber.valid f (steady z w I).W₀ π).seeds f.plainHead.eff
  have ray := fun α β pol =>
    co.retrace π _ _ u.taleThin v.taleThin (show Policy.Replay π α β from pol)
  constructor
  · exact fun α β pol => (ray α β pol).fare
  · intro x
    refine ⟨Wedge.sendTicket i x, fun α β pol => Wedge.sends_strict i ?_ x⟩
    exact (ray α β pol).direct.gen
  · exact fun _ _ pol => u.back he co π b.trimTower pol

lemma marina_valid [SealLaw] (ca : Cairn μ c) (hw : Holiday μ c)
    (hz : z.Span) :
    (marina c M).Valid μ (express c f) (f.light (dims S)) where
  honest {I U w d r H} a := he.casement co pay ⟨d,w,H⟩ a.trimTower
  angles {I U w d r H} a :=
    Season.angles U H (trim_raw c r) c.amber.valid hz (fun i => by
      have hi : (Cloud.normalize z.W).val ≤ H i := a.high.tall i
      rw [Cloud.normalize_pos (zero_lt_one.trans_le hz.wide)] at hi
      exact hi)
  wheel := by
    refine ⟨ThroughWheel.minimal _ _, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ a b le u v
      exact ThroughWheel.height u v ((b.ship c pay).shorten _ he co a.trimTower le)
    · intro I U w d d' r r' H α inc a b u v
      have ag : Theme.Agree d ((steady z w I).trim r) ((steady z w I).trim r') := by
        rw [a.trim_eq,b.trim_eq]; exact inc.agree
      exact ThroughWheel.step u v ((a.ship c pay).up he co b.trimTower inc.sub ag α)
  recore {I U w w' ρ d r r' H α β} a b eq pol := by
    have eq' : (steady z w I).paint c.amber.valid ρ ((steady z w I).trim r)
        = (steady z w' I).trim r' := by
      rw [a.trim_eq,b.trim_eq]; exact eq
    exact (a.ship c pay).curve_swirl he co ca ρ b.trimTower eq' pol
  replay a b _ := replays he co pay _ a b
  spray {I J U V w d di r H α} ch a rows :=
    hw.spray pay ⟨d,w,H⟩ (trim_raw c r) α a.trimTower ch.ci
      (rows.mono fun _ hi => hi.trimTower)

end

variable [Forge.DialLaw] [SailLaw] [SundayKit] [FlorinLaw] [PorcelainSummons] [MallKit]
variable [Custodian.Period.TillKit] [DayLaw] [DepositLaw]

include snow sep

lemma marina_speaks (he : Hearth c μ) (co : Cornice μ c) (pay : M.Finance c.amber.valid) :
    (marina c M).Speaks μ M := by
  intro I U k r e n a clear u τ
  have clear' : k.x.Clear μ f k.deck (k.x.trim r) k.H e n := by
    rw [a.trim_eq]; exact clear
  exact (a.ship c pay).to_endcap snow sep he co clear' τ

variable [SealLaw] [Dust.ChartKit] [Lab.BookLaw]
variable [ExpressKit] [HolidayKit] [HutchKit] [CorniceKit] [CairnKit]

lemma channel :
    Transit c.mood c.amber.valid (polar c) μ f := by
  have w : FerryLaw c := boating snow sep
  refine ⟨express c f, _, ExpressKit.valid snow sep w w.crosswind c.oxygen, ?_⟩
  intro z hz R K Q Z σ L M pay
  have he := HutchKit.hearth sep snow
  have co := CorniceKit.cornice snow sep
  exact ⟨marina c M,
    marina_valid he co pay (CairnKit.cairn snow sep) (HolidayKit.holiday snow sep) hz.span,
    marina_speaks snow sep he co pay⟩

open Icarus

public theorem seaport_of_barque (iw : Barque c) :
    Seaport c := by
  refine ⟨polar c, ?_, ?_⟩
  · intro f _
    refine ⟨?_, μ, ?_, channel snow sep⟩
    · intro _ _ _ _ _; rfl
    · intro z _ _ I U d w r e n k hn
      exact snow.warm ((k.stay c.oxygen).span) k.toStatus hn
  · intro I J U V x f b eq k n load
    apply import_inlay load
    let n' : b.atlas.Fleet := fun w => (x.hall w).trim (n w)
    have en : n' = n := funext fun w => (load.status w).trim_eq
    have load' : b.Loaded (polar c) k n' := by rw [en]; exact load
    exact iw eq load' load'.pairs (fun w => trim_raw c (n w))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
