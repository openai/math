module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Compiler
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Weather
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.StorageOp

/-!
# Atmosphere protocol

Internal to vertical diagonal specialization. Jointly calibrated weathers
give voices on integral arrows with common costs; a reference weather
also supplies strength.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S}

def Tie.Integral (t : Tie G H) {X Y} (f : G.arr X Y) : Prop :=
  ∃ g : H.arr X Y, t.res.sb (G.F.graphSb f) = H.F.graphSb g

/-- Handles liberating the active arrows can be chosen horizontally. -/
def Tie.Handles (t : Tie G H) : Prop :=
  ∀ r, S.Tiny r → ∃ E, H.rank E = 1 ∧
    ∃ f : H.arr E E, G.stored.IsHandle r (t.inc.map f)

/-- Integral library, labelled in the stock. -/
structure Orchestra (σ : SpoolData K) (G H : Stock K S) extends Library σ S where
  ink {X Y} (f : Mor (ob X) (ob Y)) : G.arr X Y
  ho {X Y} (f : H.arr X Y) : Mor (ob X) (ob Y)
  /-- Column that will realize the specialization in every voice. -/
  col {X} (p : Sb (G.F X)) : Mor (ob X) (ob X)

variable {σ : SpoolData K}

abbrev Orchestra.Arrow (O : Orchestra σ G H) (X Y : K) :=
  Mor (O.ob X) (O.ob Y)

structure Orchestra.Laws (O : Orchestra σ G H) (t : Tie G H) : Prop where
  proper : O.Proper
  inj {X Y} {f g : O.Arrow X Y} : O.ink f = O.ink g → f = g
  map {X Y} (f : Mor X Y) : O.ink (O.ob.map f) = G.F.map f
  seq {X Y Z} (f : O.Arrow X Y) (g : O.Arrow Y Z) : O.ink (f ≫ₐ g) = O.ink f ≫ₐ O.ink g
  add {X Y} (f g : O.Arrow X Y) : O.ink (f + g) = O.ink f + O.ink g
  wr {X Y} (f : O.Arrow X Y) (Z) : O.ink (O.active.wr f Z) = G.A.wr (O.ink f) Z
  move {X Y} (f : O.Arrow X Y) (m) : O.ink (O.stored.move m f) = G.stored.move m (O.ink f)
  integral {X Y} (f : O.Arrow X Y) : t.Integral (O.ink f)
  horizontal {X Y} (f : H.arr X Y) : O.ink (O.ho f) = t.inc.map f
  wide {X Y} (f : G.arr X Y) : t.Integral f → ∃ z, O.ink z = f
  period {a b ε : ℝ} (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∃ f : O.Arrow (tUnit K) (tUnit K), O.cost f a = 0 ∧ b-a-ε ≤ O.cost f b

variable [Wires.ExtensionKit.{0,0}]
variable {B : Cloud} {F : TFun K B.N}

structure Orchestra.Sings (O : Orchestra σ G H)
    (w : Weather G H B F) (v : O.motif.Voice B F) : Prop where
  graph {X Y} (f : O.Arrow X Y) (d : ℝ) :
    (F.toAF.seq (B.W.eval d)).graphSb (B.W.coeff (v.play f) d) = w.cut d (G.F.graphSb (O.ink f))
  col {X} (p : Sb (G.F X)) (d : ℝ) :
    (B.W.coeff (v.play (O.col p)) d).range = w.cut d p

namespace Weather

variable (w : Weather G H B F)

def Caliber {X} (p q : Sb (G.F X)) (a b ε : ℝ) : Prop :=
  w.cut a p ≤ w.cut a q ∧
    (b-a-ε) * (len G.C).sb p ≤
      (len B.C).sb (w.cut b p) - (len B.C).sb (w.cut b p ⊓ w.cut b q)

def Vouched {C : Cloud} {F' : TFun K C.N} (w' : Weather G H C F') : Prop :=
  ∀ ⦃a b ε : ℝ⦄, 0 < a → a < b → 0 < ε →
    ∃ (X : K) (p q : Sb (G.F X)), 0 < (len G.C).sb p ∧
      w.Caliber p q a b ε ∧ w'.Caliber p q a b ε

/-- Conditions for a strong reference voice. -/
structure Clear (t : Tie G H) : Prop where
  laws : w.Laws t
  move (m) : ∃ n, w.Move m n
  support : w.Supports ⊥ ⊥
  calibrated : w.Vouched w

end Weather

structure Orchestra.Arranged (O : Orchestra σ G H) (t : Tie G H)
    (w : Weather G H B F) : Prop where
  laws : O.Laws t
  strong : ∃ v : O.motif.Voice B F, O.Sings w v ∧ v.Strong
  any {C : Cloud} {F' : TFun K C.N} (w' : Weather G H C F')
      (h : w'.Laws t) (cal : w.Vouched w') :
    ∃ v : O.motif.Voice C F', O.Sings w' v

class AtmosphereKit : Prop where
  arrange [Wires.ExtensionKit.{0,0}]
      {K : Ac.{0}} [Tensor K] {S : Store.{0}}
      {G H : Stock K S} [G.Sound] [H.Sound]
      {σ : SpoolData K} (size : ∀ X, σ.mass X = G.rank X)
      (fwd : Transverse.Strong σ.mass)
      (bwd : Transverse.Strong (fun X : K.op => σ.mass X.unop))
      {t : Tie G H} (ht : t.Laws) (hand : t.Handles)
      {B : Cloud} [B.Central] [Abel B.C.op] {F : TFun K B.N}
      {w : Weather G H B F} (hw : w.Clear t) :
    ∃ O : Orchestra σ G H, O.Arranged t w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
