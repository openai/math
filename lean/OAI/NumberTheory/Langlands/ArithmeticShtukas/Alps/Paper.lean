module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Mint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Status.Marks
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Regulator

/-!
# The printed marker

Keep the left receipt. Typically it's also the canonical one (up to
eventual equality) on the right, but not on inclusions: there it remains
admissible because the station allows the smaller tray's words as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

open LatticeModifications PIT Supply Filter Cart
open scoped Ac

variable {I : Type} {U : UFrame I} {f : Face} {u : I → Print}

abbrev mark (f : Face) (u : I → Print) := fun i => (u i).tray.mark f
abbrev lane (u : I → Print) := fun i => (u i).tray.last.lane

/-- Layout and admissibility info. -/
structure Paper (s : PIT.Station I) (u : I → Print) : Prop where
  grows : Growing s.U (lane u)
  has : ∀ᶠ i in s.U.f, (s.K i).Has s.F (lane u i)
  many : ManyRoles s.U (fun _ => Design.roles)
  pass : Pass s (mark s.F u)
  value : ∀ᶠ i in s.U.f, (u i).value = (s.s i).unit (mark s.F u i)

/-- With a full pass. -/
structure Paper.Full (s : PIT.Station I) (u : I → Print) : Prop extends Paper s u where
  full : Pass.Full s (mark s.F u)

theorem Paper.slip {σ D ι : Type} [AddCommGroup D] (p : Pattern σ D)
    {M : Machine I} (e : Edict M D ι) (h : Paper e.st u)
    (face : e.st.F = p.face)
    (roles : e.roles = fun _ => Design.roles) : p.Slip e u := by
  have marker : p.marker u = mark e.st.F u := by rw [face]
  apply Pattern.Slip.exact
  · refine ⟨face, ?_⟩
    rw [roles]
    exact LoomPlan.hireFrom_sound h.grows h.has h.many .zero
  · rw [marker]; exact h.pass
  · rw [marker]; exact h.value

private theorem Paper.Full.congr {s : PIT.Station I} {v}
    (h : Paper.Full s u) (eq : v =ᶠ[s.U.f] u) : Paper.Full s v where
  grows := Tendsto.congr' (eq.symm.mono fun i hi => by dsimp [lane]; rw [hi]) h.grows
  has := (eq.and h.has).mono fun _ ⟨e,p⟩ => by unfold lane; rw [e]; exact p
  many := h.many
  pass := {
    allowed := {
      valid := (eq.and h.pass.allowed.valid).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p
      fits := (eq.and h.pass.allowed.fits).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p }
    mark := (eq.and h.pass.mark).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p
    spare := by
      obtain ⟨_, q, p⟩ := h.pass.spare
      exact ⟨_, q, (eq.and p).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p⟩ }
  value := (eq.and h.value).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p
  full A a b := (eq.and (h.full A a b)).mono fun _ ⟨e,p⟩ => by dsimp only [mark]; rw [e]; exact p

open Emission

private lemma minted {T : Theme I} {K : Ac.{0}} [Tensor K]
    {Y : Years K T} {btn : Y.Buttons} {s} {d : Deck U} {r}
    (age : Y.Age U btn s d f r)
    (many : ManyRoles U (fun _ => Design.roles))
    (ag : u =ᶠ[U.f] note r f) :
    Paper.Full (r.station U f) u := by
  obtain ⟨pass, full⟩ := pass_final (age.scenery.final age.decks)
  exact Paper.Full.congr (u := note r f) {
    grows := age.decks.growing
    has := age.decks.heading.2.mono fun _ h => h.has
    many := many
    pass := pass
    value := Eventually.of_forall fun _ => rfl
    full := full
  } ag

/-- Reach across a record inclusion. -/
structure Reach {T : Theme I} (U : UFrame I) (r r' : T.Records) : Prop where
  larger : ∀ᶠ i in U.f, (r' i).Enlarges (r i)
  le : ∀ᶠ i in U.f, r.kit i ≤ r'.kit i
  scale : ∀ᶠ i in U.f, ∀ a ∈ (r.kit i).tokens, (r.scale i).factor a = (r'.scale i).factor a

lemma Reach.paper {T : Theme I} {r r' : T.Records} (k : Reach U r r')
    (p : Paper (r.station U f) u) :
    Paper (r'.station U f) u where
  grows := p.grows
  has := (k.le.and p.has).mono fun _ ⟨le, h⟩ => ⟨h.1.trans le.1, h.2⟩
  many := p.many
  pass := {
    allowed := {
      valid := (k.le.and p.pass.allowed.valid).mono fun _ ⟨le,h⟩ => h.trans le.1
      fits := p.pass.allowed.fits }
    mark := p.pass.mark
    spare := p.pass.spare }
  value := (k.scale.and (p.value.and p.pass.allowed.valid)).mono fun _ ⟨eq,h,ok⟩ =>
    h.trans <| Finset.prod_congr rfl fun _ hm => eq _ (ok hm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Florin

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open LatticeModifications Place Supply PIT
open scoped Ac
open Filter Cart Wall

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable {r : x.Forms t} {hp : m.Polished} {n : x.Pages m}
  {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
  {Flt : Fleet B.rates p} {d : Deck U}

open Florin

namespace Rise

omit [QLinear B.N] in
theorem Status.reach {d' : Deck U} {r' : x.Forms t}
    (h : x.Status t f d r) (h' : x.Status t f d' r')
    (sub : d ⊆ d') (ag : Theme.Agree d r r') :
    Reach U r r' := by
  have big := h.ok.enlarges h'.ok sub ag
  have le := big.mono fun i e => Tray.kit_mono (h'.sound i).names e.sub
  refine ⟨big, le, ?_⟩
  filter_upwards [big, le, h.ok.scale, h'.ok.scale] with i e k a b
  rw [← h.tray] at a
  rw [← h'.tray] at b
  exact fun v hv =>
    (a v hv).trans (((B.fuel S).regulator_sub _ (h'.sound i).names e.sub hv).trans
      (b v (k.1 hv)).symm)

end Rise

namespace Arena

abbrev table (a : Arena x t s U f D ι) := a.r.station U f
abbrev Trail.table {a : Arena x t s U f D ι} (k : a.Trail) :=
  k.n.station (x.burst U) f

variable {a : Arena x t s U f D ι} {u : I → Print}

omit [VelocityKit] in
lemma Ages.paper (h : a.Ages) (ag : u =ᶠ[U.f] a.note) :
    Paper.Full a.table u :=
  minted h.year h.year.basic.roles ag

theorem Ages.paper_ep (h : a.Ages) (g : a.Ground) (k : a.Trail)
    (ag : u =ᶠ[U.f] a.note) :
    Paper.Full k.table (u ∘ Sigma.fst) := by
  apply minted (h.trail k) (h.trail k).basic.roles
  have kD := g.ok k.seen
  have ok := (h.paper (EventuallyEq.refl U.f a.note)).pass.allowed.valid
  filter_upwards [(x.cabin.fstBurst U).tendsto.eventually (ag.and ok), g.status.charge kD]
    with i hh eq
  refine Eq.trans (b := a.note i.1) hh.1 ?_
  unfold Arena.note Florin.note Theme.Records.mark Supply.Roster.mark Theme.Records.roster
  rw [g.status.tray_ep kD, eq ((a.r.tray i.1).mark f) hh.2]

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
