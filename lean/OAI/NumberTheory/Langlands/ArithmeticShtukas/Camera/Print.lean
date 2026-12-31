module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Resolve
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Snapshot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel

/-!
# Camera printing contract

The era input for payment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications Emission PIT Supply Probe Galley
open Laureate Cuisine
open _root_.CategoryTheory DG Cache
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U} [Db.Law]
    {T : Theme I} {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

/-- Label and load at one live pair. -/
def Woven (p : Port x T) (m : T.Records) (F : Face)
    (w : Qty) (A : Batch (p.bow m).M.N) : Prop :=
  ∃ (L : Layout S) (v : (p.bill m F L).seeds.Obj) (q : (p.bill m F L).test.Packet),
    L.Valid ∧ w = v.1.1.width + q.val.tag.width ∧
    A = ((p.bill m F L).plate v q.val).box

/-- Batch wire. -/
abbrev reelbox (A : Batch (p.bow m).M.N) (short : x.Short ((p.bow m).M.value A)) :
    x.Spool := ⟨_,short⟩

section

local notation "dates" => p.years L
local notation "b" => p.dock m F L Seal.Mode.direct
local notation "z" => p.bow m

variable {G : Sweep.Grid}
    {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}
    (g : a.Good L) (snp : Snapshot G (p.dock m F L .direct) a.aperture)
    (A : Batch (p.bow m).M.N) (short : x.Short ((p.bow m).M.value A))
    {dst : (p.dock m F L .direct).D.Obj} (cash : M → (snp.source (tUnit _ ⊗ₒ reelbox A short) ⟶ dst))

/-- The receipt in payload coordinates (without the unit). -/
abbrev edition :=
  snp.receipt (reelbox A short) dst
    (fun i => (b).parcel snp.y (x.Ws.F.map (tLUnit _).inv) ≫ cash i)

variable (u : Pixel G)

abbrev meterWidth : Qty :=
  snp.y.width + (g.tick (snp.pixel u)).val.tag.width

abbrev meterBox : Batch (z).M.N :=
  a.aperture.box snp.y (tUnit _) (snp.pixel u)

abbrev addressee :=
  (z).name F L ⟨snp.y,tUnit _ ⊗ₒ reelbox A short⟩

abbrev meterCube :=
  Freight.cube false A a.aperture.stamp ((z).grain snp.y (tUnit _))
    (g.tick (snp.pixel u)).val.box

/-- Earnings at one packet of the year. -/
def MarkedAt (q : (p.bill m F L).test.Packet) (v)
    (cash : M → ((b).gen.obj v ⟶ dst))
    {Q : x.Ws.C}
    (c : M → Mor ((p.bill m F L).roll.obj v q) Q) : Prop :=
  ∀ D, D.Good 1 → ∀ l : (p.bill m F L).studio.Sightline F.cone .direct D,
    let see := (p.bill m F L).studio.seen F.cone .direct D q
    ∃ h, ∃ (j : see.obj dst ≅ D.up.obj Q),
      ∀ i, see.map (cash i) ≫ j.hom = (l.iso v q h).hom ≫ D.up.map (c i)

abbrev Royalty (t : Recipe U (z).v.lamp M) (Ω : M) (w : Qty) : Prop :=
  MarkedAt (g.tick (snp.pixel u)) (addressee snp A short) cash fun i =>
    mealMap U (z).v.lamp (meterCube g snp A u) ≫ₐ
      (collect Ω (t.k (w + meterWidth g snp u) (A.mul (meterBox snp u)))).β i

end

/-- A camera office for two faces and masks. -/
structure Press (p : Port x T) (m : T.Records) (E F : Face) (L : Layout S)
    (lx ly : Qty → Prop)
    (t : Recipe U (p.bow m).v.lamp M)
    (q : ℕ → Finpartition Ω) : Prop where
  paid : ∀ {n}, Filter.Tendsto n Filter.atTop Filter.atTop →
    ∀ {G : Sweep.Grid} {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ}
      {a : Cup p m F s d}
      (g : a.Good L) (snp : Snapshot G (p.dock m F L .direct) a.aperture)
      (w A short) {dst} (cash : M → (snp.source (tUnit _ ⊗ₒ reelbox A short) ⟶ dst)),
    Galley.Wash s →
    Woven p m E w A → lx w →
    (∀ u, ly (meterWidth g snp u)) →
    (∀ u, Royalty g snp A short cash u t Ω w) →
    (edition snp A short cash).Paid q n

lemma Press.restrict {E : Face} {lx ly lx' ly'} {t} {q : ℕ → Finpartition Ω}
    (h : Press p m E F L lx ly t q)
    (left : lx' ≤ lx) (right : ly' ≤ ly) : Press p m E F L lx' ly' t q := by
  constructor
  intro _ large _ _ _ _ _ _ g snp w A short _ cash wash woven x y
  exact h.paid large g snp w A short cash wash woven (left w x) (fun i => right _ (y i))
