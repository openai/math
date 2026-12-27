module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

/-!
# Packet interface

Blackboard feeds this into GeoAS.

A packet assigns a sequence of matrices over a number field to each option.
`Endpt` compares an option with the baseline and specifies a dial shift.
`Walk` compares two options at a finite test place by intertwining their
rescaled path matrices. `Skips` allows a controlled loss of rows there.
-/

/-- Axis: index sequence of finite sets, eventually nonempty, polynomial size. -/
structure Axis where
  idx : ℕ → Type
  [ft (n : ℕ) : Fintype (idx n)]
  [de (n : ℕ) : DecidableEq (idx n)]
  live : ∀ᶠ n in atTop, Nonempty (idx n)
  poly : ∃ C d : ℕ, ∀ᶠ n in atTop, Fintype.card (idx n) ≤ C * (n+1)^d

attribute [instance] Axis.ft Axis.de

abbrev Axis.prod (A B : Axis) : Axis where
  idx n := A.idx n × B.idx n
  live := by
    filter_upwards [A.live, B.live] with n h k
    exact Nonempty.intro (Classical.choice h, Classical.choice k)
  poly := by
    obtain ⟨a,i,x⟩ := A.poly
    obtain ⟨b,j,y⟩ := B.poly
    refine ⟨a*b,i+j,?_⟩
    filter_upwards [x,y] with n h k
    rw [Fintype.card_prod, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul h k

/-- Matrix family on axis. -/
abbrev BoardMat (A : Axis) (K : Level) :=
  ∀ n : ℕ, Matrix (A.idx n) (A.idx n) K

abbrev Tariff (K : Level) := Place K →₀ ℝ

variable {K : Level} {A B : Axis}

def Tariff.total (b : Tariff K) : ℝ :=
  ∑ᶠ v : Place K, K.mass v * b v

namespace BoardMat

/-- Uniform eventual log size bound; `b` needn't be nonnegative. -/
def Bound (M : BoardMat A K) (b : Tariff K) : Prop :=
  ∀ᶠ n in atTop, ∀ (v : Place K) (i j), v.abs (M n i j) ≤ Real.exp (↑(n+1:ℕ) * b v)

def Moderate (M : BoardMat A K) : Prop :=
  ∃ b, Bound M b

def Low (M : BoardMat A K) (r : ℝ) : Prop :=
  ∀ᶠ n in atTop, ((M n).rank : ℝ) ≤ r * Fintype.card (A.idx n)

def Deep (M : BoardMat A K) (v : FPlace K) (t : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ i j, (Place.finite v).abs (M n i j) ≤ Real.exp (-(↑(n+1:ℕ) * t))

def LocalMat (M : BoardMat A K) (v : FPlace K) : Prop :=
  ∀ᶠ n in atTop, ∀ i j, (Place.finite v).abs (M n i j) ≤ 1

structure UnitAt (M : BoardMat A K) (v : FPlace K) : Prop where
  int : LocalMat M v
  isUnit : ∀ᶠ n in atTop, IsUnit (M n)
  intInv : LocalMat M⁻¹ v

def kron (M : BoardMat A K) (N : BoardMat B K) : BoardMat (A.prod B) K :=
  fun n => Matrix.kroneckerMap (· * ·) (M n) (N n)

def sideL (M : BoardMat A K) (B : Axis) : BoardMat (A.prod B) K :=
  kron M 1

def sideR (M : BoardMat A K) (B : Axis) : BoardMat (B.prod A) K :=
  kron 1 M

open Classical in
/-- Coordinate projector. -/
def project (K : Level) (p : ∀ n, A.idx n → Prop) : BoardMat A K :=
  fun n => Matrix.diagonal fun i => if p n i then 1 else 0

end BoardMat

open BoardMat

abbrev probe : Axis where
  idx n := Fin (8*(n+1))
  live := Eventually.of_forall fun n => ⟨(0 : Fin (8*(n+1)))⟩
  poly := ⟨8,1,Eventually.of_forall fun n => by simp⟩

/-- Axis with a probe factor. -/
abbrev Axis.lab (A : Axis) : Axis := probe.prod A

def lowHalf (K : Level) : BoardMat probe K :=
  project K (fun n i => i.val < 4*(n+1))

/-- Translation operator: change of coefficients under x↦x+π. -/
def drift (π : K) : BoardMat probe K :=
  fun _ => Matrix.of fun i j => j.val.choose i.val * π^(j.val-i.val)

/-- Change of coefficients under x↦x/π. -/
def zoom (π : K) : BoardMat probe K :=
  fun _ => Matrix.diagonal fun i => π⁻¹ ^ i.val

def BoardMat.onProbe (M : BoardMat A K) : BoardMat A.lab K :=
  sideR M probe

namespace BoardMat

/-- Probe-lower-triangular. -/
def Lower (M : BoardMat A.lab K) : Prop :=
  ∀ᶠ n in atTop, ∀ (i j : A.lab.idx n), i.1.val < j.1.val → M n i j = 0

/-- Letter rescaling for a walk: F(X)↦F(X/π). Written via zooms (entry
scaling) before forming ratios. -/
def rescale (M : BoardMat A.lab K) (π : K) : BoardMat A.lab K :=
  (zoom π).sideL A * M * (zoom π⁻¹).sideL A

def slant (n i j : ℕ) (b h : ℝ) : ℝ :=
  Real.exp (↑(n+1:ℕ) * b + ((i:ℝ) - j) * h)

/-- Admissible upper bound, with a constant part and probe slope part. -/
def Slanted (M : BoardMat A.lab K) (b h : Tariff K) : Prop :=
  ∀ᶠ n in atTop, ∀ (v : Place K) (i j : A.lab.idx n),
    v.abs (M n i j) ≤ slant n i.1.val j.1.val (b v) (h v)

end BoardMat

variable {k : Knob} {s : Stage k}

inductive Grain where
  | fine
  | coarse

def Grain.x (d : Grain) (k : Knob) : ℝ :=
  match d with
  | .fine => 100 * k.u
  | .coarse => k.a ^ 2

def Grain.c (d : Grain) (k : Knob) : ℝ := d.x k * k.u

def Grain.fee (d : Grain) (s : Stage k) : ℝ :=
  s.P ^ (match d with
    | .fine => -10 * d.x k
    | .coarse => 0.6 - 20 * k.a)

def strength (s : Stage k) : ℝ := s.P ^ (5*k.a)

/-- Public arch bin and finite test places. -/
structure BinGame (s : Stage k) (K : Level) (Y : Type) where
  bin : IPlace K → Y → ZMod s.r
  test : Set (FPlace K)
  test_ne : test.Nonempty

variable {Y : Type} {b : BinGame s K Y}

def BinGame.Quiet [AddCommGroup Y] (b : BinGame s K Y) (d : Grain)
    (v : IPlace K) (e : Y) : Prop :=
  (Nat.card {y : Y // b.bin v y ≠ b.bin v (y + e)} : ℝ) ≤
    s.P ^ (-100 * d.x k) * Nat.card Y

/-- Arc request: a finite test place, nonzero parameter and positive log
precision there. -/
structure Request (b : BinGame s K Y) where
  v : FPlace K
  π : K
  κ : ℝ
  test : v ∈ b.test
  ne : π ≠ 0
  pos : 0 < κ
  deep : (Place.finite v).abs π ≤ Real.exp (-κ)

/-- Arch cell partitions for one comparison. Source and target cell indices
needn't all occur. -/
structure Cells [AddCommGroup Y] (b : BinGame s K Y) (d : Grain)
    {Site : Type} (label : Site → Y) (v : IPlace K) (e : Y) where
  I : Type
  J : Type
  [finiteI : Finite I]
  [finiteJ : Finite J]
  source : Site → I
  target : Site → J
  near : I → J → Prop
  smallI : (Nat.card I : ℝ) ≤ s.P ^ (d.c k)
  smallJ : (Nat.card J : ℝ) ≤ s.P ^ (d.c k)
  valenceI (i : I) : (Nat.card {j // near i j} : ℝ) ≤ s.P ^ (d.x k)
  valenceJ (j : J) : (Nat.card {i // near i j} : ℝ) ≤ s.P ^ (d.x k)
  agrees (u w : Site) (h : near (source u) (target w))
    (l : ℕ) (hl : l < s.r) : b.Quiet d v (l • (label u - label w - e))

attribute [instance] Cells.finiteI Cells.finiteJ

/-- Literal packet for an abstract set of options. -/
structure Packet (d : Grain) (b : BinGame s K Y) (menu : Type) where
  base : menu
  axis : Axis
  Site : Type
  [finiteSite : Fintype Site]
  label : Site → Y
  coord : ∀ n, axis.idx n → Site
  V : menu → BoardMat axis K
  fits (z : menu) :
    ∃ r : Tariff K, 0 ≤ r ∧ r.total ≤ d.fee s ∧ Bound (V z) r
  unit (z : menu) (v : FPlace K) (hv : v ∈ b.test) : UnitAt (V z) v

attribute [instance] Packet.finiteSite

namespace Packet

variable {menu : Type} {d : Grain} (p : Packet d b menu)

def select (q : p.Site → Prop) : BoardMat p.axis.lab K :=
  project K (fun n i => q (p.coord n i.2))

/-- Bounds on a far-cell multiplier. Matrix can be extended by zero outside
the relevant rows. -/
def GoodMul (M : BoardMat p.axis.lab K) (v : IPlace K) (r h : Tariff K) : Prop :=
  Moderate M ∧ Lower M ∧
  ∀ᶠ n in atTop, ∀ (i j : p.axis.lab.idx n),
    (Place.infinite v).abs (M n i j) ≤
      slant n i.1.val j.1.val (r (.infinite v) - 3*s.L*strength s) (h (.infinite v))

/-- Localization comparison of two static or path matrices `B` and `C`,
for shift `e`. The matrices are treated on the common laboratory axis (probe
times static axis). -/
def Compare [AddCommGroup Y] (B C : BoardMat p.axis.lab K) (e : Y) : Prop :=
  Lower B ∧ Lower C ∧
  ∃ r h : Tariff K, 0 ≤ r ∧ 0 ≤ h ∧
  r.total ≤ strength s * s.P ^ (-3 * d.c k) ∧ h.total ≤ s.P ^ k.a ∧
  Slanted B r h ∧ Slanted C r h ∧
  ∀ v : IPlace K, ∃ c : Cells b d p.label v e,
  ∀ (i : c.I) (j : c.J), ¬c.near i j →
    let R := p.select (fun t => c.target t = j) * (C * B⁻¹) *
      p.select (fun s => c.source s = i)
    ∃ M L, p.GoodMul M v r h ∧ p.GoodMul L v r h ∧
      Low (R - M * R * L) (s.P ^ (-10 * d.c k))

def Endpt [AddCommGroup Y] (z : menu) (e : Y) : Prop :=
  p.Compare (p.V p.base).onProbe (p.V z).onProbe e

def Path [AddCommGroup Y] (req : Request b) (z : menu)
    (F : BoardMat p.axis.lab K) : Prop :=
  UnitAt F req.v ∧ UnitAt (F.rescale req.π) req.v ∧
  p.Compare (p.V z).onProbe F 0

/-- Arc relation between options z,z', normally obtained from their proximity
at v. We only request it for fine packets. -/
def Walk [AddCommGroup Y] (req : Request b) (z z' : menu) : Prop :=
  ∃ F F', p.Path req z F ∧ p.Path req z' F' ∧
    let H := (drift req.π).sideL p.axis
    Deep ((lowHalf K).sideL p.axis *
      (H * F.rescale req.π - F'.rescale req.π * H)) req.v (2*req.κ)

/-- Coarse match (used with z' endpoint). Off-site entries in all but a few
rows of `V z * (V z')⁻¹` are deep. -/
def Skips (v : FPlace K) (z z' : menu) : Prop :=
  ∀ᶠ n in atTop,
    ∃ S : Finset (p.axis.idx n),
    (S.card : ℝ) ≤ s.P ^ (-100 * d.x k) * Fintype.card (p.axis.idx n) ∧
    ∀ i j, i ∉ S → p.coord n i ≠ p.coord n j →
      (Place.finite v).abs ((p.V z n * (p.V z' n)⁻¹) i j) ≤ Real.exp (-(↑(n+1:ℕ) * s.P))

end Packet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
