module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage.Berth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Underlay

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Building active records across the passage
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open Filter Supply Tender

section

variable {I : Type} {U : UFrame I} {S : Theme I}

open Classical in
private def amend (d : Deck U) (x : ∀ i, (S i).Plan) : ∀ i, (S i).Plan :=
  fun i => if (x i).On (d.sigils i) then x i else (x i).repair

private lemma amended (d : Deck U) (x : ∀ i, (S i).Plan) (i) :
    (amend d x i).On (d.sigils i) := by
  unfold amend
  split
  · assumption
  · exact Script.Plan.on_repair _ _

variable {d : Deck U} {x : ∀ i, (S i).Plan} {A : ∀ i, Agenda (S i)}

private lemma amend_eq (h : Agenda.OK A d x) :
    ∀ᶠ i in U.f, amend d x i = x i :=
  h.on.mono fun _ hi => ite_eq_left hi

private lemma amend_ok (h : Agenda.OK A d x) : Agenda.OK A d (amend d x) where
  on := .of_forall (amended d x)
  checks E sub ne :=
    ((h.checks E sub ne).and (E.epoch.eventually_iff.mp (amend_eq h))).mono fun _ hi =>
      hi.1.congr (hi.2.mono fun _ e w _ => congrFun e.symm w)
end

namespace Passage

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} (l : g.setup.Scope p)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (X : Spark g) (r : Passage p y U V)
    {B : Backdrop} {m : Place.Actual B p} (t : Timbral m)

section area

variable {r} {c : Card U}
    (hx : ∀ a ∈ X.face, g.d.Range g.clock (Real.log p) (X.colors a))
    (hr : r.Weaves)
    (hc : c.tempo.Valid) (shape : c.shape = X.face)

include hx hr hc shape

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] [VelocityKit] in
private lemma area (C) :
    (r.rise l X C).Area X.face (deckOver r.leg c) where
  unary := ⟨_,X.slots⟩
  permit := {
    outer := hr.corner g l _ hx
    atCard a ha := by
      have : a = cardOver r.leg c := Finset.mem_singleton.mp ha
      subst a
      exact (r.leg.tendsto.eventually (hr.inward c.tempo.regime.lo)).mono fun _ hi =>
        hi.corner g l _ hx
  }
  valid := Deck.valid_singleton _ (cardOver_valid _ hc)
  nonempty := Finset.singleton_nonempty _
  shape a ha := by rw [Finset.mem_singleton.mp ha]; exact shape

end area

variable {t} {G : WireSys B.N}
    (a : ((B.script g.setup G).theme I).Pad U)
    (σ : r.Launchers l X t G)

/-- Repainting of the launcher across cabins. -/
def Recolors : Prop :=
  ∀ (h : t.Valid) {C D : Cabin} (e : D.Reindex C) j {Z} (x : G.pred Z),
    t.rehouse h ((r.rise l X C).host j) e ((σ C j).sp x) =
      (σ D j).sp x

/-- Inward tests transport. -/
def Sends (P : fixedPurse g.setup G I) : Prop :=
  ∀ (U' : UFrame I), (r.inward U').Weaves → ∀ C,
    Embark (σ C) r.leg.base X.face P (t.purse (r.rise l X C).host)
      U' (r.leg.after U')

private def leave : r.Flagship l X t :=
  fun C j =>
    ⟨(deckOver r.leg a.card).tray j,
     proposals (σ C) r.leg.base (amend {a.card} a.data.plan) j,
     a.data.scale (r.leg.base j)⟩

variable {l X r a σ}

/-- Construction from era and year criteria. -/
lemma active_of
    {P : fixedPurse g.setup G I} {A : ((B.script g.setup G).theme I).Patch}
    (hb : ∀ w, (B.lib g.setup).Strong w)
    (hr : r.Weaves)
    (hx : ∀ a ∈ X.face, g.d.Range g.clock (Real.log p) (X.colors a))
    (hc : a.tempo.Valid) (shape : a.card.shape = X.face)
    (fast : ∀ᶠ i in U.f,
      Fast ((singletonDeck a.card).epoch.inn i) X.face (singletonDeck a.card).sigils)
    (hp : A.agenda = agendas P)
    (hs : ∀ C j, ((r.rise l X C).patch t).scale j = A.scale (r.leg.base j))
    (ha : A.OK {a.card} a.data)
    (sent : r.Sends l X σ P)
    (recall : r.Recolors l X σ) :
    ∃ n, r.Active l X a σ n := by
  have hok := ha.toOK
  rw [hp] at hok
  have hu : a.card.shape.slots.card = 1 := by rw [shape,X.slots,Finset.card_singleton]
  refine ⟨r.leave l X a σ, {
    status C := {
      toArea := area l X hx hr hc shape C
      ok := {
        toOK := proposals_ok hb r.leg hu hc fast
          ((hr.inward _).mono fun _ hi => sent _ hi C) (amend_ok hok)
        tray := .of_forall fun _ => rfl
        scale := ?_
      }
      tray _ := rfl
      sound := ?_
    }
    scale _ _ := rfl
    declared := ?_
    recopy := ?_
  }⟩
  · refine (r.leg.tendsto.eventually ha.scale).mono fun j hj => ?_
    change ∀ t ∈ ((deckOver r.leg a.card).tray j).kit.tokens, _ = _
    rw [hs,deckOver_tray]
    exact hj
  · intro j
    constructor
    · change ((deckOver r.leg a.card).tray j).Names
      simp only [Deck.tray,deckOver,singletonDeck,Finset.image_singleton]
      rw [Tray.Names,Finset.coe_singleton]
      exact Set.injOn_singleton ..
    · exact proposals_on (σ C) hb r.leg hu j (amended _ _ _)
  · refine (amend_eq hok).mono fun i hi => (r.leg.back i).mono fun j hj C w => ?_
    rw [← hj] at hi ⊢
    exact congrArg (σ C j).sp (congrFun hi w)
  · intro h C D e
    funext j
    exact Script.Record.ext rfl (funext fun _ => recall h e j _) rfl

end Passage
end ArcRY
end OAI.NumberTheory.Langlands.ArithmeticShtukas
