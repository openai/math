module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HCohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom

/-!
# Permanence properties
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.Moon.Box

variable {X : Land} {A B C : Box X} {p : Nat.Primes}

section

variable {u : A.H.raw B.H} {v : B.H.raw C.H}

theorem Lisse.image (hu : u.Epic) (hv : v.Monic) (a : A.Lisse) (c : C.Lisse) : B.Lisse :=
  lisse_iff.mpr (.image hu hv a.lives_H c.lives_H)

theorem StratLisse.image (hu : u.Epic) (hv : v.Monic)
    (a : A.StratLisse) (c : C.StratLisse) : B.StratLisse :=
  a.imp₂ c fun _ f => Lisse.image (hu.rp f) (hv.rp f)

theorem Adic.image (hu : u.Epic) (hv : v.Monic)
    (a : Adic p A) (c : Adic p C) : Adic p B :=
  ⟨fun x => (c.cofin x).of_injective (hv x), .image hu hv a.strat c.strat⟩

theorem RawMap.Bij.lisse_iff (h : u.Bij) : A.Lisse ↔ B.Lisse := by
  rw [Box.lisse_iff, Box.lisse_iff, h.lives_iff]

theorem RawMap.Bij.strat_iff (h : u.Bij) : A.StratLisse ↔ B.StratLisse :=
  ⟨fun a => a.imp fun _ f => (h.rp f).lisse_iff.mp,
    fun b => b.imp fun _ f => (h.rp f).lisse_iff.mpr⟩

theorem RawMap.Bij.adic_iff (h : u.Bij) : Adic p A ↔ Adic p B :=
  ⟨fun a => ⟨fun x => (a.cofin x).of_surjective (h x).2, h.strat_iff.mp a.strat⟩,
    fun b => ⟨fun x => (b.cofin x).of_injective (h x).1, h.strat_iff.mpr b.strat⟩⟩

variable {w : C.H.raw A.H}

theorem Lisse.of_les (l : w.Exact u) (m : u.Exact v) (r : v.Exact w)
    (a : A.Lisse) (c : C.Lisse) : B.Lisse :=
  lisse_iff.mpr (.five l m r c.lives_H a.lives_H c.lives_H a.lives_H)

theorem StratLisse.of_les (l : w.Exact u) (m : u.Exact v) (r : v.Exact w)
    (a : A.StratLisse) (c : C.StratLisse) : B.StratLisse :=
  a.imp₂ c fun _ f => Lisse.of_les (l.rp f) (m.rp f) (r.rp f)

theorem Adic.of_les (l : w.Exact u) (m : u.Exact v) (r : v.Exact w)
    (a : Adic p A) (c : Adic p C) : Adic p B :=
  ⟨fun x => .of_exact (m x) (a.cofin x) (c.cofin x),
    .of_les l m r a.strat c.strat⟩

end

theorem strat_H_iff : A.H.StratLisse ↔ A.StratLisse :=
  A.zeroD_H.bij_classIso.strat_iff.symm

theorem adic_H_iff : Adic p A.H ↔ Adic p A :=
  A.zeroD_H.bij_classIso.adic_iff.symm

theorem StratLisse.H (a : A.StratLisse) : A.H.StratLisse :=
  strat_H_iff.mpr a

theorem Adic.H (a : Adic p A) : Adic p A.H :=
  adic_H_iff.mpr a

theorem Adic.bddAbove (a : Adic p A) : ∃ i, A.LE i := a.bddAbove'

theorem lisse_zero (z : IsZero A) : A.Lisse := by
  have sub (x) : Subsingleton (A.stalk x).H := (isZero_iff.mp z x).subsingleton
  exact fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

theorem adic_zero (p : Nat.Primes) (z : IsZero A) : Adic p A := by
  have sub (x) : Subsingleton (A.stalk x).H := (isZero_iff.mp z x).subsingleton
  exact ⟨fun _ => .of_subsingleton, (lisse_zero z).strat⟩

variable {i j k : ℤ} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

theorem lisse_iso (f : A ⟶ B) [IsIso f] : Lisse A ↔ Lisse B :=
  (bij_Hmap f).lisse_iff

theorem LES.lisse (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h)
    (a : Lisse A) (c : Lisse C) : Lisse B :=
  .of_les (s.left.hmap dh) (s.middle.hmap df) (s.right.hmap dg) a c

theorem Triangle.lisse (s : Triangle f g h)
    (a : Lisse A) (c : Lisse C) : Lisse B :=
  s.les.lisse s.df s.dg s.dh a c

theorem Triangle.lisse_left (s : Triangle f g h)
    (b : Lisse B) (c : Lisse C) : Lisse A :=
  s.les.rotate.rotate.lisse s.dh s.df s.dg c b

theorem Triangle.lisse_right (s : Triangle f g h)
    (a : Lisse A) (b : Lisse B) : Lisse C :=
  s.les.rotate.lisse s.dg s.dh s.df b a

theorem strat_iso (f : A ⟶ B) [IsIso f] : StratLisse A ↔ StratLisse B :=
  (bij_Hmap f).strat_iff

theorem LES.strat (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h)
    (a : StratLisse A) (c : StratLisse C) : StratLisse B :=
  .of_les (s.left.hmap dh) (s.middle.hmap df) (s.right.hmap dg) a c

theorem Triangle.strat (s : Triangle f g h)
    (a : StratLisse A) (c : StratLisse C) : StratLisse B :=
  s.les.strat s.df s.dg s.dh a c

theorem Triangle.strat_left (s : Triangle f g h)
    (b : StratLisse B) (c : StratLisse C) : StratLisse A :=
  s.les.rotate.rotate.strat s.dh s.df s.dg c b

theorem Triangle.strat_right (s : Triangle f g h)
    (a : StratLisse A) (b : StratLisse B) : StratLisse C :=
  s.les.rotate.strat s.dg s.dh s.df b a

theorem adic_iso (f : A ⟶ B) [IsIso f] : Adic p A ↔ Adic p B :=
  (bij_Hmap f).adic_iff

theorem LES.adic (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h)
    (a : Adic p A) (c : Adic p C) : Adic p B :=
  .of_les (s.left.hmap dh) (s.middle.hmap df) (s.right.hmap dg) a c

theorem Triangle.adic (s : Triangle f g h)
    (a : Adic p A) (c : Adic p C) : Adic p B :=
  s.les.adic s.df s.dg s.dh a c

theorem Triangle.adic_left (s : Triangle f g h)
    (b : Adic p B) (c : Adic p C) : Adic p A :=
  s.les.rotate.rotate.adic s.dh s.df s.dg c b

theorem Triangle.adic_right (s : Triangle f g h)
    (a : Adic p A) (b : Adic p B) : Adic p C :=
  s.les.rotate.adic s.dg s.dh s.df b a

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
