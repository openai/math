module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
public import OAI.NumberTheory.Langlands.MPZoom

/-!
# Chart comparison target (P1 stabilization:compare)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

open Set TimeGroup Station
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}

/-- Data for one sleeve from X into the hub H, amplifying with
passive quotient from Y (by aux). -/
structure Arm (K : WordKit) (M : Mill) (X Y H : Word) where
  f : X.Ar H
  g : Y.Ar H
  sep : ∀ i j, f i ≠ g j
  base : (K.sys X).pred Mat.one
  aux : M.α → (K.sys Y).pred Mat.one
  rate : ℝ

namespace Arm
variable {M : Mill} {X Y H : Word} (u : Arm K M X Y H)

def raw : Sleeve (K.sys X) (K.sys H) M where
  base := u.base
  enter := K.cyl u.f
  aux i := K.cyl u.g (u.aux i)
  rate := u.rate

def win {g : K.Height} (W : Pane g) : Sleeve (W.w X).dst (W.w H).dst M where
  base := (W.w X).sp u.base
  enter := W.extCyl u.f
  aux i := (W.w H).sp (K.cyl u.g (u.aux i))
  rate := u.rate

end Arm

/-- Add external wires. Left and right word, and their common hub.
Usual instance X=p+ext, Y=q+ext, H=p+q+ext. -/
structure SceneBox (p q : Word) where
  X : Word
  Y : Word
  H : Word
  lx : p.Ar X
  ry : q.Ar Y
  l : X.Ar H
  r : Y.Ar H
  pair : (p.pair q).Ar H
  left : lx.seq l = (p.inl q).seq pair
  right : ry.seq r = (p.inr q).seq pair
  lsep : ∀ i k, l i ≠ pair ((p.inr q) k)
  rsep : ∀ i k, r i ≠ pair ((p.inl q) k)

/-- Raw seam witness. P and Q are slices (parent level, base cut).
In the auxiliary amplifications use passive quotients of their respective
parents, by slots (the profiles `a`, `b`). -/
structure Pact (A : Station G ι K) (P Q : Slice G ι) (z : TimeGroup G) where
  M : Mill
  D : M.α → (K.sys (P.w.pair Q.w)).pred Mat.one
  a : M.α → MP G ι
  b : M.α → MP G ι

variable {A : Station G ι K} {P Q : Slice G ι} {z : TimeGroup G}
  (T : Pact A P Q z) (B : SceneBox P.w Q.w)

namespace Pact

open Langlands

def left : Arm K T.M B.X Q.w B.H where
  f := B.l
  g := (P.w.inr Q.w).seq B.pair
  sep := B.lsep
  base := K.cyl B.lx (A.slot P.level P.base)
  aux i := A.slot Q.level (T.b i)
  rate := 1 / stationSize Q.level

def right : Arm K T.M B.Y P.w B.H where
  f := B.r
  g := (P.w.inl Q.w).seq B.pair
  sep := B.rsep
  base := K.cyl B.ry (A.slot Q.level Q.base)
  aux i := A.slot P.level (T.a i)
  rate := scale z / stationSize P.level

def cloth (i) := K.cyl B.pair (T.D i)

def clothSp {g : K.Height} (W : Pane g) (i) := (W.w B.H).sp (T.cloth B i)

/-- The generic correspondence. -/
abbrev Pairing {n} := Tracks (a := n) (T.left B).raw (T.right B).raw (T.cloth B)

/-- Compatibility of the generic correspondence. -/
structure Generic : Prop where
  related : Related (T.left B).raw (T.right B).raw (T.cloth B)
  slot (x : MP G ι) : T.Pairing B
    (K.cyl B.lx (A.slot P.level (P.base + x)))
    (K.cyl B.ry (A.slot Q.level (Q.base + x.zoom z)))
  external {Z : Word} (f : Z.Ar B.X) (h : Z.Ar B.Y) (e : f.seq B.l = h.seq B.r)
      {n} (x : (K.sys Z).pred n) :
    T.Pairing B (K.cyl f x ⊔ rep n (T.left B).base) (K.cyl h x ⊔ rep n (T.right B).base)

variable {g : K.Height} (W : Pane g)

/-- The window correspondence. -/
abbrev PairingSp {n} :=
  Tracks (a := n) ((T.left B).win W) ((T.right B).win W) (T.clothSp B W)

/-- Compatibility of the window correspondence. -/
structure Measured : Prop where
  related : Related ((T.left B).win W) ((T.right B).win W) (T.clothSp B W)
  specialize {n} {x : (K.sys B.X).pred n} {y} : T.Pairing B x y →
    T.PairingSp B W ((W.w B.X).sp x) ((W.w B.Y).sp y)
  mark (i) : T.PairingSp B W
    (W.mark B.X i ⊔ ((T.left B).win W).base) (W.mark B.Y i ⊔ ((T.right B).win W).base)

def Early (j : ι) (x : MP G ι) : Prop := ∀ i ∈ x.support, i < j

/-- Auxiliary quotient sizes; auxiliary cuts and D constant
(in gauge j, for fresh charts). -/
structure Proper (j : ι) : Prop where
  size : ∀ᶠ i in T.M.l,
    stationSize P.level - (T.a i).mass = scale z * T.M.m i ∧
    stationSize Q.level - (T.b i).mass = T.M.m i
  flat : Early j P.base → Early j Q.base →
    ∀ᶠ i in T.M.l, Early j (T.a i) ∧ Early j (T.b i) ∧ A.gauge j _ (T.D i) = 0

/-- Chart comparison, including in gauge j for fresh charts. -/
structure Treaty (j : ι) : Prop extends T.Proper j where
  generic (b) : T.Generic b
  measured : Early j P.base → Early j Q.base →
    ∀ b (v : Pane (A.gauge j)), T.Measured b v

end Pact

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
