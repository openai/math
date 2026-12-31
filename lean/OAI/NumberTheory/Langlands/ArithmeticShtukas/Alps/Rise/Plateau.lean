module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Projector

/-!
# EP burst side, grounds for any page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false



open Tyrol
namespace Alps.Rise

variable {x : Rise l y I} {e : Bool} {d d' : Deck U} {n n' : x.Pages m}

omit [Serre.Available] [Brew] [Blend] [QLinear B.N] in
lemma Snow.in_theater (p : x.Snow f d) (q : x.PageOK m e d n) :
    (x.pre (Sigma.fst : x.Rows → I)).Backstage m f e (x.deck d) n where
  toArea := p.burst
  spans := (x.cabin.fstBurst U).tendsto.eventually p.spans
  tight := ⟨q.ok,q.tray,q.sound⟩

abbrev burstButtons (x : Rise l y I) (hp : m.Polished) (s : g.Shop) :=
  (x.pre (Sigma.fst : x.Rows → I)).buttons hp s

variable (ox : Oxygen t hp s l y f)
include ox

lemma Snow.burst_age (p : x.Snow f d) (q : x.PageOK m e d n) :
    (x.burstYears hp s).Age (x.burst U) (x.burstButtons hp s)
      (fun _ => S.clock.totalDim) (x.deck d) f n :=
  (p.in_theater q).age ox

lemma Snow.burst_incl (p : x.Snow f d) (p' : x.Snow f d')
    (q : x.PageOK m e d n) (q' : x.PageOK m e d' n')
    (le : d ⊆ d') (a : Theme.Agree (x.deck d) n n') :
    (x.burstYears hp s).Incl (x.burst U) (x.burstButtons hp s)
      (fun _ => S.clock.totalDim) f n n' 1 :=
  Backstage.incl ox (p.in_theater q) (p'.in_theater q') (x.deck_mono le) a


lemma Choir.burst_choir {x : Rise l y (Σ _ : I,J)} {d : Deck (U.bindConst V)} {di r n}
    (p : x.Choir t f d di r) (q : x.PageOK m e d n)
    (a : ∀ᶠ i in U.f, (x.row i).PageOK m e (di i) (x.leaf n i)) :
    (x.burstYears hp s).Choir (x.foyer U V) (x.burstButtons hp s)
      (fun _ => S.clock.totalDim) f n :=
  ⟨p.ci,x.foyer_bij U V,(p.port.snow.burst_age ox q).grown,
    (p.rows.and a).mono fun _ h => (h.1.snow.burst_age ox h.2).grown⟩

end Alps.Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas
