module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Growth
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Gap
public import OAI.NumberTheory.BSD.RADCOM.ST.QGroup

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory

abbrev Mask := Set ℍ
abbrev Masks := Mask × Mask

def Borel (m : Masks) := MeasurableSet m.1 ∧ MeasurableSet m.2
def Apart (m n : Masks) := Disjoint m.1 n.1 ∨ Disjoint m.2 n.2

structure Rail (T : Tower) (C : Sheet) (J : Type) where
  src : Cable T C
  pkt : J → Cable T C
  read : J → Widths → C.Arr

structure Shuttle (T : Tower) (C : Sheet) (J : Type) where
  src : Cable T C
  out : Cable T C
  aux : Cable T C
  pkt : J → Cable T C
  act : Masks → Widths → C.Arr
  sep : Masks → Widths → C.Arr
  r : Widths → C.Arr
  read : J → Widths → C.Arr
  sector : J → Widths → C.Arr

variable {T : Tower} {C : Sheet} {J : Type}

/-- Packet splitting criterion at fixed width. -/
structure PacketSplit {n : ℕ} (a : C.Arr) (p : Fin n → C.Arr) : Prop where
  src (i) : (p i).src = a.tgt
  iso : ((stack fun i => (p i).tgt).lift a.tgt p).Iso
  /-- On the source one can select any individual packet. -/
  select (i) : ∃ f : C.Arr, (f :ₒ a.src ⟶ a.src) ∧
    (p i ⊚ a) ⊚ f = p i ⊚ a ∧
    ∀ j ≠ i, (p j ⊚ a) ⊚ f = a.src.zero (p j).tgt

structure Splits {M : Type*} (f : Masks → M) [Add M] : Prop where
  left {a b c} : MeasurableSet a → MeasurableSet b → MeasurableSet c → Disjoint a b →
    f (a ∪ b,c) = f (a,c) + f (b,c)
  right {a b c} : MeasurableSet a → MeasurableSet b → MeasurableSet c → Disjoint b c →
    f (a,b ∪ c) = f (a,b) + f (a,c)

def Shuttle.signal (L : Shuttle T C J) (j : J) (m : Masks) (c : Widths) : C.Arr :=
  L.sector j c ⊚ L.read j c ⊚ L.act m c

variable [EvalTheory] {W : Coh} [W.Strict] [W.C.Linear KB] {v : W.Place}
  {ω : v.Ev} {d : ℝ}

structure Rail.Valid (H : Rail T W.C J) (d : ℝ) (ω : v.Ev) (z : ℕ) : Prop where
  src : H.src.Sound (v.Flat d) {z} 1
  pkt (j) : (H.pkt j).Sound (v.Flat d) {z} 1
  read (j) : H.src.Epic (H.pkt j) 1 (H.read j)
  size {c} : Above 1 c → ∀ j, ω.len.obj ((H.pkt j).obj c) = d

structure Shuttle.Valid (L : Shuttle T W.C J) (d : ℝ) (ω : v.Ev) (y : ℕ) : Prop where
  src : L.src.Sound (v.Flat d) {y} 0
  out : L.out.Sound (v.Flat d) {y} 0
  aux : L.aux.Sound (v.Flat d) {y} 0
  src_grows : L.src.Grows ω.len y
  out_grows : L.out.Grows ω.len y
  act {m} : Borel m → L.src.Hom L.out 0 (L.act m)
  add {c} : Above 1 c → Splits (fun m => L.act m c)
  sep {m} : Borel m → L.aux.Hom L.src 0 (L.sep m)
  r : L.aux.Epic L.src 0 L.r
  same {c m} : Above 1 c → Borel m →
    L.act m c ⊚ L.sep m c = L.act m c ⊚ L.r c
  diff {c m n} : Above 1 c → Borel m → Borel n → Apart m n →
    L.act m c ⊚ L.sep n c = (L.aux.obj c).zero (L.out.obj c)
  pkt (j) : (L.pkt j).Sound (v.Flat d) {y} 1
  read (j) : L.out.Hom (L.pkt j) 1 (L.read j)
  packet {m c} : Borel m → Above 1 c → ∀ {n : ℕ}, c y = n → ∀ i : Fin n ↪ J,
    PacketSplit (L.act m c) (fun k => L.read (i k) c)
  sector (j) : (L.pkt j).Hom (L.pkt j) 1 (L.sector j)
  sector_rank {c} : Above 1 c →
    ∀ j, ω.len.arr (L.sector j c) = ω.len.obj ((L.pkt j).obj c)

/-- Robust non-vanishing: epic postcomposition with positive local target. -/
def Bright (ω : v.Ev) (a : W.C.Arr) : Prop :=
  ∃ g : W.C.Arr, g.src = a.tgt ∧ (g ⊚ a).Epi ∧ v.Local g.tgt ∧ 0 < ω.len.obj g.tgt

/-- Witness condition on open masks. -/
def Shuttle.Visible (L : Shuttle T W.C J) (ω : v.Ev) (y : ℕ) (s S : ℍ) : Prop :=
  ∃ w : ℚ, 0 < w ∧ ∀ {c}, Above 0 c → c y = w →
    ∀ {m n}, IsOpen m → IsOpen n → s ∈ m → S ∈ n → Bright ω (L.act (m,n) c)

structure Port (T : Tower) (C : Sheet) where
  tgt : Cable T C
  q : Widths → C.Arr

structure Port.Valid (P : Port T W.C) (v : W.Place) (d : ℝ) (b : ℚ)
    (S : Finset ℕ) (X : Cable T W.C) : Prop where
  tgt : P.tgt.Sound (v.Flat d) S b
  q : X.Epic P.tgt b P.q

def pairRow (y z : ℕ) (s : ℍ) : QRow ℕ :=
  QMat.unitRow y - QMat.scalar s * QMat.unitRow z

def tripleRow (a p : ℤ) (z₀ z₁ z₂ : ℕ) : QRow ℕ :=
  QMat.unitRow z₀ - a • QMat.unitRow z₁ + p • QMat.unitRow z₂

structure SmallCost (P : Mask → Port T W.C)
    (ω : v.Ev) (Y : Tests T W.C) (b : ℚ) (S : Finset ℕ) (y z : ℕ) : Prop where
  bound {c} : Above b c →
    ∃ μ : Measure ℍ, IsFiniteMeasure μ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {m}, MeasurableSet m → ∀ s ∈ qRatH, ∀ ε : ℝ, 0 < ε →
        (∀ t ∈ m, dist s t ≤ ε) →
        (P m).tgt.charge ω.len Y S b c (pairRow y z s) ≤ K * μ.real m * ε^2

/-- The desired pair quotient exists on any sufficiently large tail. -/
def Linked (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (y z : ℕ) (L : Shuttle T W.C J) (H : Rail T W.C J) (π : Masks → Mask) : Prop :=
  ∀ᶠ b : ℚ in Filter.atTop, ∃ P : Mask → Port T W.C,
    (∀ m, MeasurableSet m → (P m).Valid v d b {y,z} (L.src * H.src)) ∧
    SmallCost P ω Y b {y,z} y z ∧
    ∀ {c}, Above b c → ∀ {m}, Borel m → ∀ j,
      ((P (π m)).q c).ker ≤ (L.signal j m c * H.read j c).ker

def Triple (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (a p : ℤ) (z₀ z₁ z₂ : ℕ) (A B C : Rail T W.C J) : Prop :=
  ∀ᶠ b : ℚ in Filter.atTop, ∃ P : Port T W.C,
    P.Valid v d b {z₀,z₁,z₂} (A.src * B.src * C.src) ∧
    ∀ {c}, Above b c →
      P.tgt.charge ω.len Y {z₀,z₁,z₂} b c (tripleRow a p z₀ z₁ z₂) = 0 ∧
      ∀ j, (P.q c).ker ≤ (A.read j c * B.read j c * C.read j c).ker

structure Axes where
  y : ℕ
  w : ℕ
  z0 : ℕ
  z1 : ℕ
  z2 : ℕ

def Axes.supp (x : Axes) : Finset ℕ := {x.y,x.w,x.z0,x.z1,x.z2}

structure Axes.Valid (x : Axes) : Prop where
  nodup : [x.y,x.w,x.z0,x.z1,x.z2].Nodup
  color : ∀ i ∈ x.supp, color i = .E

/-- Five input pieces. -/
structure Bench (T : Tower) (C : Sheet) (J : Type) where
  L : Shuttle T C J
  R : Shuttle T C J
  A : Rail T C J
  B : Rail T C J
  C' : Rail T C J
  x : Axes

structure Bench.Valid (F : Bench T W.C J) (d : ℝ) (ω : v.Ev) : Prop where
  axes : F.x.Valid
  left : F.L.Valid d ω F.x.y
  right : F.R.Valid d ω F.x.w
  a : F.A.Valid d ω F.x.z0
  b : F.B.Valid d ω F.x.z1
  c : F.C'.Valid d ω F.x.z2

structure Bench.Links (F : Bench T W.C J) (d : ℝ) (ω : v.Ev) (Y : Tests T W.C)
    (a p : ℤ) : Prop where
  la : Linked d ω Y F.x.y F.x.z0 F.L F.A Prod.fst
  lb : Linked d ω Y F.x.y F.x.z1 F.L F.B Prod.snd
  rb : Linked d ω Y F.x.w F.x.z1 F.R F.B Prod.fst
  rc : Linked d ω Y F.x.w F.x.z2 F.R F.C' Prod.snd
  abc : Triple d ω Y a p F.x.z0 F.x.z1 F.x.z2 F.A F.B F.C'

end OAI.NumberTheory.BSD.RADCOM.Braid
