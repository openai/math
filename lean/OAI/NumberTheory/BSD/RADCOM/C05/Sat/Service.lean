module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Tail
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Sat

open OAI.NumberTheory.HeckeWeil.AR Sheet Filter Topology
open scoped Classical

variable {T : Tower} {C : Sheet}

/-- Raw data for a triple of objects with arrows between. -/
structure Line (C : Sheet) where
  f : C.Arr
  g : C.Arr

namespace Line

/-- Line from a square in Koszul order (`IsPullback` order). -/
def fork (f g h k : C.Arr) : Line C := ⟨f.pair g, (-h).copair k⟩

/-- Left exact. -/
def Lex (l : Line C) : Prop := l.f.Mono ∧ Sheet.Exact l.f l.g

/-- Length diagnosing left exactness on complexes. -/
def defect [C.Length] (l : Line C) : ℝ :=
  len l.f.ker + (len l.g.ker - len l.f.im)

end Line

/-- The three kinds of left exactness tests. Used at a node F.
The width for the cutting test labels the middle slot.
-/
inductive Trial (T : Tower)
  | wall (A : HMat ℕ) (p q : Wall ℤ)
  | mark (A H : HMat ℕ) (s t : T.A)
  | cut (A : HMat ℕ) (p : Wall ℤ)

namespace Trial

def Valid (D : GridDom) (F : Face) (r : Trial T) : Prop :=
  D.Node F ∧
    match r with
    | .wall A p q => D.Valid A ∧ D.Step p ∧ D.Step q ∧ p.Alt q
    | .mark A H s t => D.Valid A ∧ D.Allows H ∧ H.Step ∧ T.Pencil H s t
    | .cut A p => D.Valid A ∧ D.Step p ∧ p ∉ F ∧ D.Node (insert p F)

def line (W : Grid T C) (F : Face) : Trial T → Line C
  | .wall A p q =>
    .fork (W.d F p A) (W.d F q A) (W.d F q (A+p.wt)) (W.d F p (A+q.wt))
  | .mark A H s t =>
    .fork (W.mark F H A s) (W.mark F H A t)
      (W.mark F H (A+H) t) (W.mark F H (A+H) s)
  | .cut A p => ⟨W.d F p (A-p.wt), W.res F (insert p F) A⟩

end Trial

/-- Compatible choice of ray for raising, on a coordinate shape at a curve face. -/
structure Dial (k : Kinds) where
  v : Finset ℕ → Face → QRow ℕ
  ray {s F} : (k.coord s).Curve F → (k.coord s).Ray (v s F)
  refines {s F G} : (k.coord s).Curve F → (k.coord s).Curve G → G.Refines F →
    v s G = v s F
  union {s t F G} : Disjoint s t → (k.coord s).Curve F → (k.coord t).Point G →
    v (s ∪ t) (F ∪ G) = v s F

variable {k : Kinds}

def p (v : QRow ℕ) (n : ℕ) : Wall ℤ := ⟨v,0,n⟩
def q (v : QRow ℕ) (n : ℕ) : Wall ℤ := ⟨v,1,n⟩

/-- Arrow whose kernel gives the saturated object. The source
is two copies at `(p v n).wt + A`. -/
def spin (W : Grid T C) (F : Face) (A : HMat ℕ) (v : QRow ℕ) (n : ℕ) : C.Arr :=
  (-W.d F (q v n) ((p v n).wt + A)).copair
    (W.d F (p v n) ((p v n).wt + A))

/-- Grid laws including behavior at members and alternates. -/
structure Smooth [C.Linear KB] (D : GridDom) (W : Grid T C) : Prop
    extends W.Laws D where
  mem {F A} {p : Wall ℤ} :
    D.Node F → D.Valid A → D.Step p → p ∈ F →
      W.d F p A = (W.X F A).zero (W.X F (A + p.wt))
  alt {F A} {p q : Wall ℤ} :
    D.Node F → D.Valid A → D.Step p → p ∈ F → D.Step q → p.Alt q → (W.d F q A).Iso

/-- Properties of a grid to feed into saturation. -/
structure Ready [C.Linear KB] [C.Length]
    (d : Dial k) (s : Finset ℕ) (W : Grid T C) : Prop
    extends Smooth ((k.coord s).dom true) W where
  point {F} {r : Trial T} :
    (k.coord s).Point F → r.Valid ((k.coord s).dom true) F → (r.line W F).Lex
  defect {F} {r : Trial T} :
    (k.coord s).Curve F → r.Valid ((k.coord s).dom true) F →
      Tendsto (fun n => (r.line (W.shift (p (d.v s F) n).wt) F).defect) atTop (𝓝 0)
  spin {F A} :
    (k.coord s).Curve F → (k.coord s).Valid true A →
      ∃ b, Tendsto (fun n => len (spin W F A (d.v s F) n).ker) atTop (𝓝 b)

/-- A left exact sequence of grids exists. -/
def Left (D : GridDom) (W Z V : Grid T C) : Prop :=
  ∃ f g, W.Hom D Z f ∧ Z.Hom D V g ∧
    ∀ ⦃F A⦄, D.Node F → D.Valid A → (Line.mk (f F A) (g F A)).Lex

section
variable [UPTheory] [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
    [C.Linear KB] [C.Compatible KB]

/-- Contract for the output grid, at one level. -/
structure Result (U : Ultrafilter ℕ) (d : Dial k) (s : Finset ℕ)
    (W : Grid T C) (V : Grid T (UP U (fun _ => C))) : Prop where
  regular : V.Regular ((k.coord s).dom true)
  cuts : V.Cuts ((k.coord s).dom true)
  point {F A} : (k.coord s).Point F → (k.coord s).Valid true A →
    (V.X F A).rk = (W.X F A).rk
  curve {F A} : (k.coord s).Curve F → (k.coord s).Valid true A →
    Tendsto (fun n => len (spin W F A (d.v s F) n).ker) U (𝓝 (V.X F A).rk)
  fixed : W.Regular ((k.coord s).dom true) →
    ∃ f, (W.map (UP.diag U C)).Iso ((k.coord s).dom true) V f

/-- Saturation contract, including padding. -/
structure Contract (U : Ultrafilter ℕ) (d : Dial k)
    (S : Finset ℕ → Grid T C → Grid T (UP U (fun _ => C))) : Prop where
  result {s W} : Ready d s W → Result U d s W (S s W)
  left {s W Z V} : Ready d s W → Ready d s Z → Ready d s V →
    Left ((k.coord s).dom true) W Z V →
      Left ((k.coord s).dom true) (S s W) (S s Z) (S s V)
  pad {s p} {W Y : PadGrid T C} :
    Disjoint s p →
    (∀ a ⊆ p, Ready d (s ∪ a) (W.grid a)) →
    Y.Tail k true p →
    W.Split (k.coord s) true p Y →
      ∃ V, PadGrid.Split V (k.coord s) true p (Y.map (UP.diag U C)) ∧
        ∀ a ⊆ p, V.grid a = S (s ∪ a) (W.grid a)

end

/-- The saturation construction. -/
class Saturation [UPTheory] : Prop where
  produce {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
      [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
      [C.Linear KB] [C.Compatible KB]
      (U : Ultrafilter ℕ) [FreeUl U]
      {k : Kinds} (d : Dial k) :
    ∃ S, Contract (T := T) (C := C) U d S

end OAI.NumberTheory.BSD.RADCOM.C05.Sat
