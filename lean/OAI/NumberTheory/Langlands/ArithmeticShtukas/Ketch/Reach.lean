module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Buoy

/-!
# Donor-independent prefix on the horizontal side

Used for the thin case: to carry tips from the predecessor setting to
old coordinates. Keeping it as data makes the two-donor argument
simple: **any** such prefix is chosen, independently of the donor (the
prolongations to the full timelines need not be donor independent).

-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {E : Costumer L} {σ : Seal.Mode}
variable {G H : Hull g E}
variable {x : G.Front U} {b : U.Branch V}

abbrev WestPath (H : Hull g E) (x : G.Front U) (b : U.Branch V) :=
  Helix x b (H.deck V)

structure Reach (k : WestPath H x b) (σ : Seal.Mode) (p : Spark g) (i : G.gov.Pad U) where
  m : (H.script.theme J).Records
  west : (G.venue x σ p i).C ⟶ (H.gov.hub (bareDepot L σ) p.face (i.roll b m)).C
  active : H.Active p (i.roll b m)
  hoist : (k.reload i.data m).Hoist σ p.face west

abbrev Hull.Lucre (H : Hull g E) (σ : Seal.Mode) :=
  Tips (bareDepot L σ) H.gov

variable {k : WestPath H x b} {p : Spark g} {i : G.gov.Pad U}

abbrev Reach.charge (r : Reach k σ p i) (t : H.Lucre σ) (c : J → Multiplier) :=
  r.west.pull (t.read c p (i.roll b r.m))

lemma Reach.eq (r : Reach k σ p i) {t t' : H.Lucre σ} (h : t.Same t') (hp : p.Short)
    (c : J → Multiplier) : r.charge t c = r.charge t' c :=
  congrArg r.west.pull (h c hp r.active)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
