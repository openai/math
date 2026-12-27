module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TimeClip

/-! # The sector package at ribbon cutoffs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



open Ribbon Wide Depth Shore

/-- Use only arithmetic time-projection properties and normalization on junk. -/
structure Helm (C : Context) where
  clock {X : Ribbon} (hx : X.Valid C) (A : Primary) (q : ℝ) :
    SectorProj X.star.face ((hx.shore A).sea q)
  junk {X : Ribbon} (hx : X.Valid C) (A : Primary) (q : ℝ)
      {s} (hs : ¬ IsSector X.star.face s) :
    (clock hx A q).cut s = 0
  support {X : Ribbon} (hx : X.Valid C) (A : Primary) (q : ℝ) :
    (clock hx A q).SupportedOn X.times
  strict {X : Ribbon} (hx : X.Valid C) (A : Primary) (q : ℝ)
      {p : Nat.Primes} (hp : X.ShortAt p) {s} (hs : IsSector X.star.face s) :
    (floorMap ((clock hx A q).cut s) p).Fits 1

  beta {X : Ribbon} (hx : X.Valid C) (A : Primary) (q : ℝ)
      {s} (hs : IsSector X.star.face s) :
    Links (((clock hx (.template A.obj) 0).cut s).localMap Shore.arch)
      ((clock hx A q).cut s)


  ferry {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) (h : X.Via Y)
      (A : Primary) {q r : ℝ} (k : X.star.CanSwitch Y.star q r)
      {s} (hs : IsSector X.star.face s) :
    hx.cross hy h (.inl k) ≫ (clock hy A r).cut s =
      (clock hx A q).cut s ≫ hx.cross hy h (.inl k)
  coeff {X : Ribbon} (hx : X.Valid C) {A B : Primary} (f : A ⟶ B)
      (q : ℝ) {s} (hs : IsSector X.star.face s) :
    (hx.coeff f).sea q ≫ (clock hx B q).cut s =
      (clock hx A q).cut s ≫ (hx.coeff f).sea q
  prune {X Y : Ribbon} {b : Branch} (g : b.Run C X Y) (A : Primary)
      (q : ℝ) {s} (hs : IsSector Y.star.face s) :
    (g.prune A).sea q ≫ (clock g.tgt A q).cut s =
      (clock g.src A q).cut s ≫ (g.prune A).sea q

  undo {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s} (h : X.Clip Y s)
      (A : Primary) (q : ℝ) : (hy.shore A).sea q ⟶ (hx.shore A).sea q
  undo_src {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s} (h : X.Clip Y s)
      (A : Primary) (q : ℝ) :
    (hx.steer hy h.steer A).sea q ≫ undo hx hy h A q =
      (clock hx A q).cut s

  undo_tgt {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s} (h : X.Clip Y s)
      (A : Primary) (q : ℝ) :
    undo hx hy h A q ≫ (hx.steer hy h.steer A).sea q =
      (clock hy A q).cut s
  undo_strict {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C) {s} (h : X.Clip Y s)
      (A : Primary) (q : ℝ) {p : Nat.Primes} (hp : X.ShortAt p) :
    (floorMap (undo hx hy h A q) p).Fits 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
