module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Contest
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.Pull

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
# Clearing through static charts

Every year, there's a static **specialization** on core wires from
source to target, also for active predicates. Core wires form a tensor
category K mapped through the passive category on each side.

Specialization needn't send an arrow to an arrow. Instead we use
rank-distance convergence on graphs (`Clears`). A gate `Reads` these
static charts when on representatives in the stepped stocks it acts
by this graph prescription, up to conjugation by passive isomorphisms
on core wires.
-/

open Filter Topology
open scoped Ac

variable {I J : Type} {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B] {Ω : Store.{0}}

/-- Yearly stock, with core wire access. -/
structure Case (K A : Ac.{0}) [Tensor K] [Tensor A] (Ω : Store.{0}) where
  wire : TFun K A
  w : Stock A Ω

namespace Case

variable (x : Case K A Ω)

abbrev stock := x.w.pull x.wire

abbrev sys := x.w.sys.pull x.wire

/-- Transfer an entry to core wires. -/
def atUnit (f : Shelf x.w) : Shelf x.stock :=
  x.w.F.map x.wire.unit.inv ≫ₐ f ≫ₐ x.w.F.map x.wire.unit.hom

def graph {X Y : K} (f : x.stock.arr X Y) : x.sys.pred (bip X Y) :=
  x.stock.F.graphSb f

end Case

variable {x : Case K A Ω} {y : Case K B Ω}

/-- Static specializations, indexed by the target years. -/
abbrev Chart (J : Type) (x : Case K A Ω) (y : Case K B Ω) := J → x.sys.Spec y.sys

/-- Active arrows across a chart: closeness on graphs. -/
def Clears (V : UFrame J) (c : Chart J x y) {X Y : J → K}
    (f : ∀ j, x.stock.arr (X j) (Y j)) (f' : ∀ j, y.stock.arr (X j) (Y j)) : Prop :=
  Tendsto (fun j => dist ((c j).sp (x.graph (f j))) (y.graph (f' j))) V.f (𝓝 0)

/-- Clearing for a single shelf entry and a family on the other side. -/
def ClearsOne (V : UFrame J) (c : Chart J x y)
    (f : Shelf x.w) (f' : J → Shelf y.w) : Prop :=
  Clears V c (fun _ => x.atUnit f) (fun j => y.atUnit (f' j))


/-- The clearances we need for packed-year arguments. -/
def Chart.Moves (V : UFrame J) (c : Chart J x y) : Prop :=
  ∀ (m : Ω.Move) (f f'), ClearsOne V c f f' →
    ClearsOne V c (x.w.stored.move m f) (fun j => y.w.stored.move m (f' j))

variable [Serre.Available.{0}]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]

namespace Case

variable (x)

abbrev Obj (U : UFrame I) := { X : I → K // (U.ranked _).ok (fun i => x.wire (X i)) }

variable {U : UFrame I} {x}

@[instance_reducible] def Obj.get (X : x.Obj U) : (U.ranked fun _ => A).cat :=
  (U.ranked _).obj _ X.property


@[instance_reducible] def unit (x : Case K A Ω) (U : UFrame I) : x.Obj U :=
  ⟨fun _ => tUnit K, (U.ranked_ok _ _).mpr ⟨_, Eventually.of_forall fun _ => le_rfl⟩⟩

def unity (x : Case K A Ω) (U : UFrame I) : IsoA (tUnit _) (x.unit U).get :=
  (U.ranked _).iso _ _ (fun _ => x.wire.unit)

@[instance_reducible] def tensor (X Y : x.Obj U) : x.Obj U :=
  ⟨fun i => X.val i ⊗ₒ Y.val i, by
    rw [U.ranked_ok]
    obtain ⟨b,h⟩ := (U.ranked_ok _ _).mp ((U.ranked _).ok_rep (X.get ⊗ₒ Y.get))
    exact ⟨b, h.mono fun i e => ((len A).iso (x.wire.mul _ _)).symm.le.trans e⟩⟩

def mul (X Y : x.Obj U) : IsoA (X.get ⊗ₒ Y.get) (tensor X Y).get :=
  (U.ranked _).iso _ _ (fun _ => x.wire.mul _ _)

def lift {h : x.w.F.Scales 1} (s : Session U x.w h)
    (X Y : x.Obj U) (f : ∀ i, x.stock.arr (X.val i) (Y.val i)) :
    s.stock.arr X.get Y.get :=
  (U.ranked _).map (s.stock.F X.get) (s.stock.F Y.get) f

end Case

variable {U : UFrame I} {V : UFrame J} {h : x.w.F.Scales 1} {k : y.w.F.Scales 1}
  {s : Session U x.w h} {t : Session V y.w k}

/-- The gate reads the chart along the given change of years. -/
structure Gate.Reads (g : Gate s.stock t.stock) (base : J → I) (c : Chart J x y) where
  ok (X : x.Obj U) : (V.ranked _).ok (fun j => y.wire (X.val (base j)))
  iso (X : x.Obj U) : IsoA (g.j X.get)
    (Case.Obj.get (x := y) ⟨_, ok X⟩)
  unit :
    g.j.unit.hom ≫ₐ g.j.map (x.unity U).hom ≫ₐ (iso (x.unit U)).hom =
      (y.unity V).hom
  tensor (X Y : x.Obj U) :
    (g.j.mul _ _).hom ≫ₐ g.j.map (Case.mul X Y).hom ≫ₐ
      (iso (Case.tensor X Y)).hom =
      (iso X).hom ⊗ₐ (iso Y).hom ≫ₐ (Case.mul ⟨_,ok X⟩ ⟨_,ok Y⟩).hom
  natural (X Y : x.Obj U) (f : ∀ i, x.stock.arr (X.val i) (Y.val i))
      (f' : ∀ j, y.stock.arr (X.val (base j)) (Y.val (base j))) :
    Clears V c (fun j => f (base j)) f' →
    g.map (Case.lift s X Y f) ≫ₐ t.stock.F.map (iso Y).hom =
      t.stock.F.map (iso X).hom ≫ₐ Case.lift t ⟨_, ok X⟩ ⟨_, ok Y⟩ f'


/-! ### Consumer shape -/

abbrev RaceFrames.erase {E : RaceFrames} {Δ} (i : E.Table Δ) : E.Field :=
  ⟨i.1.2.2, i.2⟩

namespace Race

variable {Λ : Type} {E : RaceFrames} (q : Race Λ E y.w)

-- y not determined by q! implicit inferred from chart.
/-- On the recovering chart (at some permitted finite level),
the samples are silent for almost all primes. -/
def Recovery (c : Chart E.Field x y) : Prop :=
  ∀ᶠ p in E.pF.f,
    ∀ (f : Λ → Shelf x.w) (a : Λ → E.Cup → Shelf y.w),
      (∀ l, ClearsOne E.cupF (fun i => c ⟨p,i⟩) (f l) (a l)) →
      q.Silent p a

variable [Finite Λ]

/-- SSP outcome on the main campaign chart, source x initial generic. -/
def Offers (c : Chart E.Field x y) (core : Ω.Region) : Prop :=
  ∃ (Δ : Type) (D : UFrame Δ) (_ : D.CI),
    ∀ {i : x.w.F.Scales 1} {j : y.w.F.Scales 1} (s : Session E.sF x.w i)
      (t : Session (E.tableF D) y.w j),
      ∃ g : Gate s.stock t.stock, g.Carries (fun a => a.1.1) ∧
        Nonempty (g.Reads (fun a => a.1.1) (c ∘ RaceFrames.erase)) ∧
        ∃ p : Prize Λ g (fun a => a.1.1) core, q.Wins p

end Race
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
