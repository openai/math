module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Unary
public import OAI.NumberTheory.Langlands.BranchPlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Direct unary specialization on rolled arithmetic cards
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open Filter Supply Tender

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I J : Type} {U : UFrame I} {V : UFrame J}

abbrev cardOver (b : U.Branch V) (c : Card U) : Card V :=
  ⟨c.tempo.roll b,c.shape,c.name⟩

abbrev singletonDeck (c : Card U) : Deck U := {c}

abbrev deckOver (b : U.Branch V) (c : Card U) := singletonDeck (cardOver b c)

lemma cardOver_valid (b : U.Branch V) {c : Card U} (h : c.tempo.Valid) :
    (cardOver b c).tempo.Valid :=
  h.play _

lemma deckOver_tray (b : U.Branch V) (c : Card U) (j : J) :
    (deckOver b c).tray j = (singletonDeck c).tray (b.base j) := by
  simp only [Deck.tray,deckOver,singletonDeck,Finset.image_singleton]
  rfl

lemma deckOver_sigils (b : U.Branch V) (c : Card U) :
    (deckOver b c).sigils = (singletonDeck c).sigils ∘ b.base :=
  funext fun j => congrArg Tray.sigils (deckOver_tray b c j)

lemma epoch_singleton {c : Card U} (h : c.tempo.Valid) :
    (singletonDeck c).epoch = c.tempo.regime.lo := by
  have e : (singletonDeck c).first = c :=
    Finset.mem_singleton.mp ((Deck.valid_singleton c h).first_mem (Finset.singleton_nonempty _))
  rw [Deck.epoch,e]

lemma deckOver_inn (b : U.Branch V) {c : Card U} (h : c.tempo.Valid) (j : J) :
    (deckOver b c).epoch.inn j = b.after ((singletonDeck c).epoch.inn (b.base j)) := by
  rw [deckOver,epoch_singleton (cardOver_valid b h),epoch_singleton h]
  rfl

variable {B : Backdrop} {X : WireSys B.N} {Y : J → WireSys B.N}

abbrev fares (X : WireSys B.N) (Y : J → WireSys B.N) :=
  ∀ j, X.Spec (Y j)

abbrev oldPlans (S : FieldSetup F) (X : WireSys B.N) (I : Type) :=
  I → (B.script S X).Plan

variable (k : fares X Y)

abbrev proposals (r : J → I) (x : oldPlans S X I) (j : J) :=
  Ordinary.offer (B.lib S) (k j) (x (r j))

lemma proposals_on (hb : ∀ w, (B.lib S).Strong w)
    (b : U.Branch V) {c : Card U} (hu : c.shape.slots.card = 1)
    {x : oldPlans S X I} (j : J)
    (hx : (x (b.base j)).On ((singletonDeck c).sigils (b.base j))) :
    (proposals k b.base x j).On ((deckOver b c).sigils j) := by
  rw [deckOver_sigils]
  simp only [Function.comp_apply,Deck.sigils,Deck.tray,singletonDeck,Finset.image_singleton] at hx ⊢
  exact Ordinary.offer_ticket _ _ hb _ hu hx

abbrev fixedPurse (S : FieldSetup F) (X : WireSys B.N) (I : Type) :=
  Purse S (fun _ : I => X)

def Embark (r : J → I) (f : Face)
    (p : fixedPurse S X I) (q : Purse S Y) (U : UFrame I) (V : UFrame J) : Prop :=
  ∀ A z, Tender.Rate U f A z →
    ∀ x, Pass p U A z x → Pass q V A (z ∘ r) (fun j => (k j).sp (x (r j)))

variable {k} {p : fixedPurse S X I} {q : Purse S Y} {x : oldPlans S X I}
    {f : Face}

lemma Embark.checks {r : J → I} (hr : Tendsto r V.f U.f) (t : Embark k r f p q U V)
    {s} (fast : Fast U f s)
    (hx : Agenda.Checks (agendas p) U s x) :
    Agenda.Checks (agendas q) V (s ∘ r) (proposals k r x) := by
  obtain ⟨A,z,a,e⟩ := fast
  refine Agenda.checks_of_pass (P:=A) (z:=z ∘ r) (hr.eventually e) fun C hC =>
    pass_iff.mpr fun hc => t C z ⟨a.sub hC,hc⟩ _ (pass_iff.mp (hx.pass ?_) hc)
  exact e.mono fun _ ee => (Badges.withZoom_mono hC).trans (ee ▸ le_refl _)

lemma proposals_ok (hb : ∀ w, (B.lib S).Strong w)
    (b : U.Branch V) {c : Card U} (hu : c.shape.slots.card = 1) (hc : c.tempo.Valid)
    (fast : ∀ᶠ i in U.f, Fast ((singletonDeck c).epoch.inn i) f (singletonDeck c).sigils)
    (t : ∀ᶠ i in U.f, let W := (singletonDeck c).epoch.inn i
      Embark k b.base f p q W (b.after W))
    (hx : Agenda.OK (agendas p) (singletonDeck c) x) :
    Agenda.OK (agendas q) (deckOver b c) (proposals k b.base x) where
  on := (b.tendsto.eventually hx.on).mono fun j => proposals_on k hb b hu j
  checks E sub ne := by
    have : E = deckOver b c :=
      (Finset.subset_singleton_iff.mp sub).resolve_left ne.ne_empty
    subst E
    refine (b.tendsto.eventually (fast.and (t.and (hx.checks _ (le_refl _)
      (Finset.singleton_nonempty _))))).mono fun j hj => ?_
    change Agenda.Checks _ _ (deckOver b c).sigils _
    rw [deckOver_inn b hc, deckOver_sigils]
    exact Embark.checks (b.tendsto_after _) hj.2.1 hj.1 hj.2.2

end ArcRY
end OAI.NumberTheory.Langlands.ArithmeticShtukas
