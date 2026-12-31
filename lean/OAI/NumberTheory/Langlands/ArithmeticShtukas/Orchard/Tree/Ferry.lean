module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
public import OAI.NumberTheory.Langlands.PassDown
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season

/-!
# Ferry from a regular tree

Agenda transfer to any actual campaign along a branch, provided (a.e.)
a visit is included and its bank matches the claimed terrain. No need for
a condition on the other visits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree

open LatticeModifications FieldSetup Supply Filter Tender WireSys

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable [GenericKit.{0}] {B : Backdrop} {W : WireSys B.N}

abbrev ferry (t : Tree g K B W) (d : Index g K) :
    Fuze (fun _ : I => W) (fun _ : J => (t.o d).sys) := fun _ _ => (t.turn d).spec

theorem ferry_real (t : Tree g K B W) (d : Index g K) (b : U.Branch V) :
    (ferry t d).Real b :=
  Fuze.real_emb _ _

variable {t : Tree g K B W} {d : Index g K} {y : ℕ → g.setup.QuakeShape}

def Stop (a : Acre g K) (X : Col → g.clock.Color) (T : Terrain (t.scope d) y) : Prop :=
  ∃ v ∈ a.visits, v.d = d.1 ∧ g.BankMatches _ v X T

variable [VelocityKit.{0}]

theorem Stop.check {a X} {T : Terrain (t.scope d) y} (h : Stop a X T) {w n x}
    (hx : t.harvest a X w n x) : t.check d T w n x := by
  obtain ⟨v, hv, e, eq⟩ := h
  obtain ⟨_, hd⟩ := d
  cases e
  cases eq
  exact hx _ hv hd

variable [RankQuotients.{0}]
  {a : I → Acre g K} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {T : J → Terrain (t.scope d) y}
  {b : U.Branch V}

theorem ferry_feeds
    (h : ∀ᶠ j in V.f, Stop (a (b.base j)) (x.colors (b.base j)) (T j))
    (s : Terrain.Season V x.shape T) :
    Feeds ((t.ferry d).drop b) b x.shape
      (fun i => t.harvest (a i) (x.colors i)) (actual (t.o d) T) := by
  intro A z r m p pays hx
  obtain ⟨t', -, lim⟩ := s.limit
  refine (pays.passage ((t.ferry d).pays b m)
    (t.ferry_real d b).falls lim r.toOn).mpr ?_
  intro n
  filter_upwards [h, b.tendsto.eventually (hx n)] with j hj hz
  exact hj.check hz

theorem ferry_after
    (h : ∀ᶠ j in V.f, Stop (a (b.base j)) (x.colors (b.base j)) (T j))
    (s : Terrain.Fitting V x.shape T) (E : U.Epoch) :
    ∀ᶠ i in U.f, Feeds ((t.ferry d).drop b) (b.intoAfter (E.inn i)) x.shape
      (fun i => t.harvest (a i) (x.colors i)) (actual (t.o d) T) := by
  filter_upwards [E.eventually_iff.mp (b.eventually_iff.mp h), s.seasonAfter b E]
    with i hi hs
  exact ferry_feeds (b.eventually_after_iff.mpr hi) hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
