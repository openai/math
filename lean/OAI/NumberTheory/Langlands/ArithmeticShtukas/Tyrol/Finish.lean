module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Roost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Encore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.LodgeLaw.Lodge
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Tour.Swing

/-! # Crossing the outer channel -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

namespace Tour

variable {q : Series hp s x Q} {a : Q.dir.desk.Script}
variable (o : Tour T n μ w d q a) {c k : Cabin}

open Ruler Wedge Peak

variable [Theme.GrowLaw] [Price.InitialAPI] [BookLaw] [OfficeLaw] [SealLaw]

lemma hinge (c : Cabin) (r : Ruler) : o.score c (r.wide _) = o.score c (r.ice _) := by
  let mid : qualified (x.hall (Splice.cabin c)) :=
    ⟨Splice.mid c (chart p) r.e (r.span ∘ (x.hall c).isle),
      fun _ _ => rfl, fun _ h => r.span_bound h⟩
  exact (o.score_recore _ mid (Splice.thick_mid ..)).trans
    (o.score_recore _ mid (Splice.thin_mid ..)).symm

variable [BUP.Law] [BareLaw] [StripeLaw] [RoofLaw] [MarkerLaw]
variable [DayLaw] [CastLaw] [CanvasLaw] [LodgeLaw]

include o

lemma finish (c : Cabin) {z} {κ} (bg : (Budget.mk n a z κ).Good)
    (dec : Glazing.Decisive ((home f b i).P.price z) (homePic f b i).gen) :
    q.endpoint (w false) a false = q.endpoint (w true) a true := by
  have reg : ((home f b i).P.price z).Regular := by
    obtain ⟨_,_,_,g⟩ := o.ready.age
    exact g.prod.valid.ready.regular .direct bg.spot
  obtain ⟨H,u,pad,scan⟩ := o.flight_scan c
  obtain ⟨A,v,showing⟩ := o.gallery bg c
  have := o.post.ci

  let ski : Slalom x c := {
    X := (homePic f b i).trim u
    P := (home f b i).P.price z
    Y := o.card z c
    r := d.rate
    portal := ticketWindow T d c
    v := v }
  let ends := fun e => d.rate⁻¹ • q.endpoint (w e) a e
  have claim α : ski.claim α = d.rate⁻¹ • o.score c α := o.flight_collect α
  have ok : ski.Good ends κ := {
    good := {
      pos := o.rate c
      cap := fun _ => (o.card_capped bg c).mono fun _ h => h _
      exhibit := showing.mono fun _ h => h.2
      fits := o.flight_fits bg.spot
      scan := scan }
    decisive := LodgeLaw.trim reg pad dec
    angles := showing.mono fun _ h => h.1
    slower := o.card_below bg c
    hinge := fun r => by rw [claim,claim,o.hinge]
    pay := fun e σ => by rw [claim,o.score_ep] }
  exact smul_right_injective _ (inv_ne_zero (o.rate c).ne') (ok.finish o.post.alpine)

end Tour
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
open DG LatticeModifications Supply Rush Place Emission
open Wedge Peak Teller Wall Lab Venue PIT Collapse Chord

variable [Theme.GrowLaw] [Price.InitialAPI] [BookLaw] [OfficeLaw] [SealLaw]
variable [BUP.Law] [BareLaw] [StripeLaw] [RoofLaw] [MarkerLaw]
variable [DayLaw] [CastLaw] [CanvasLaw] [LodgeLaw]
variable [Glazing.Law] [LedgerLaw] [AuditLaw] [CoinLaw] [MintLaw]

set_option backward.isDefEq.lazyProjDelta false

theorem crossingLaw : CrossingLaw where
  cross μ post := by
    intro R D Q q song S K _ b i w d ready a elig
    obtain ⟨_,_,_,g⟩ := ready.age
    obtain ⟨z,hz,dec⟩ := Glazing.Law.decisive g
    obtain ⟨κ,bg⟩ := Budget.good _ elig hz
    exact Tour.finish ⟨post,ready,song,elig⟩ UFrame.omega.cabin bg dec

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
