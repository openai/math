module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Recovery


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {p : Nat.Primes}

variable {J I D : Type*} [Category* J] [Category* I]
  [Category* D]
  (A : J ⥤ ComplexZ p) (P : Systems J I)
  (U : I ⥤ ComplexZ p) (H : ℤ → I ⥤ D)
  (W : Modules ℤ ⥤ D)
  (seen : J → ℤ → Prop)

/-- Input for integral comparison. A: arithmetic complex; P:
precision labels; U: arithmetic complex at finite precision; H:
observations at finite precision (section cohomology). Seen:
object-degree pairs within the comparison window. -/
structure Forecast where
  red (x : J) (n : ℕ) : A.obj x ⟶ ((P ⋙ post ℕᵒᵖ U).obj x).obj (op n)
  nat {x y : J} (f : x ⟶ y) (n : ℕ) :
    A.map f ≫ red y n = red x n ≫ ((P ⋙ post ℕᵒᵖ U).map f).app (op n)
  stable (x) : Stable _ _ (red x)
  point (i : ℤ) : U ⋙ homologyFunctor _ _ i ⋙ through ℤ_[p] W ⟶ H i
  iso (x i) (hi : seen x i) (n : ℕᵒᵖ) :
    IsIso ((point i).app ((P.obj x).obj n))

namespace Forecast

variable (i : ℤ)

def left : Systems J D :=
  (A ⋙ homologyFunctor _ _ i ⋙ modPowTower p) ⋙ post ℕᵒᵖ (through ℤ_[p] W)

def middle : Systems J D :=
  P ⋙ post ℕᵒᵖ (H i)

def right : Systems J D :=
  (A ⋙ homologyFunctor _ _ (i+1) ⋙ torsTower p) ⋙ post ℕᵒᵖ (through ℤ_[p] W)

def field : Systems J D :=
  ((P ⋙ post ℕᵒᵖ U) ⋙ post ℕᵒᵖ (homologyFunctor _ _ i)) ⋙ post ℕᵒᵖ (through ℤ_[p] W)

variable {A P U H W seen i} (F : Forecast A P U H W seen) (i : ℤ)

def reduced : Reduced A (P ⋙ post ℕᵒᵖ U) where
  r x := (F.stable x).reductions
  nat f n := (F.nat f n).symm

def wire : field P U W i ⟶ middle P H i :=
  (Precision.attach P).map (F.point i)

def inc : left A W i ⟶ field P U W i :=
  (post J (post ℕᵒᵖ (through ℤ_[p] W))).map (F.reduced.incl i)

def out : field P U W i ⟶ right A W i :=
  (post J (post ℕᵒᵖ (through ℤ_[p] W))).map (F.reduced.proj i)

/-- Comparison (in range, the UCT inclusion). -/
def arrow : left A W i ⟶ middle P H i :=
  F.inc i ≫ F.wire i

/-- The comparison commutes with connecting morphisms, given
this for the finite-precision comparisons. -/
lemma δ {x y z : J} {f : x ⟶ y} {g : y ⟶ z}
    (h : IsSES (A.map f) (A.map g))
    (n : ℕᵒᵖ)
    (k : IsSES (U.map ((P.map f).app n)) (U.map ((P.map g).app n)))
    (d : (H i).obj ((P.obj z).obj n) ⟶ (H (i+1)).obj ((P.obj x).obj n))
    (sq : (through ℤ_[p] W).map (k.δ i) ≫ (F.point (i+1)).app _ =
      (F.point i).app _ ≫ d) :
    (through ℤ_[p] W).map (((modPowTower p).map (h.δ i)).app n) ≫
      ((F.arrow (i+1)).app x).app n =
      ((F.arrow i).app z).app n ≫ d := by
  have t := (F.reduced.r z).comm_compare_app i (F.reduced.r x) (i+1) n.unop (h.δ i) (k.δ i)
    (h.δ_natural k _ _ _ (F.nat f _).symm (F.nat g _).symm i)
  exact ((CommSq.map (through ℤ_[p] W) ⟨t.symm⟩).vert_comp ⟨sq⟩).w

section

variable [Abelian D] [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]

lemma good :
    GoodSequence (F.inc i) (F.out i) := by
  have : PreservesFiniteLimits (through ℤ_[p] W) := through_lim
  have : PreservesFiniteColimits (through ℤ_[p] W) := through_colim
  exact (F.reduced.good i (fun x ↦ (F.stable x).fg _)).send _

open CategoryTheory.Functor

/-- Pro-isomorphism and level UCT, on restriction to the range
of visibility. The quotient map is the usual UCT projection via
the finite comparison. -/
lemma comparison {L : Type*} [Category* L] (G : L ⥤ J)
    (h : ∀ t, seen (G.obj t) i) :
    ∃ g : G ⋙ middle P H i ⟶ G ⋙ right A W i,
      GoodSequence (whiskerLeft G (F.arrow i)) g ∧
      whiskerLeft G (F.wire i) ≫ g = whiskerLeft G (F.out i) := by
  have : IsIso (whiskerLeft G (F.wire i)) :=
    Precision.attach_iso (G ⋙ P) (F.point i) (fun t ↦ F.iso _ _ (h t))
  let e := asIso (whiskerLeft G (F.wire i))
  have a := F.good i
  have b : GoodSequence (whiskerLeft G (F.inc i)) (whiskerLeft G (F.out i)) :=
    ⟨fun _ ↦ a.ses _, fun _ ↦ a.pro _⟩
  exact ⟨_, b.switch e, e.hom_inv_id_assoc _⟩

end

variable {len : D → ℝ} {fin : D → Prop} (m : Measures W len fin)

include F m

lemma finite_left : Tail.In fin (left A W i) := by
  intro x n
  have := (F.stable x).fg i
  apply m.small
  change Finite (ModPow p n.unop ((A.obj x).homology i))
  infer_instance

lemma finite_right : Tail.In fin (right A W i) := by
  intro x n
  have := (F.stable x).fg (i+1)
  apply m.small
  change Finite (FGP.tors p n.unop ((A.obj x).homology (i+1)))
  infer_instance

lemma reading (x : J) (hi : seen x i) (n : ℕᵒᵖ) :
    fin (((middle P H i).obj x).obj n) ∧
    len (((middle P H i).obj x).obj n) =
      volume ((U.obj ((P.obj x).obj n)).homology i) :=
  m.reads ((forgetAb ℤ_[p]).obj _) ((F.stable x).finite n.unop i)
    _ (@asIso _ _ _ _ _ (F.iso _ _ hi n))

lemma reports (x : J) :
    Reports (fun j n ↦ len (((middle P H j).obj x).obj (op n)) / Real.log p.val)
      (seen x) (A.obj x) :=
  (F.stable x).reports (fun j hj n ↦
    congrArg (· / Real.log p.val) (F.reading j m x hj (op n)).2)

variable {L : Type*} [Category* L] (G : L ⥤ J) (h : ∀ t, seen (G.obj t) i)

include h

lemma finite_middle : Tail.In fin (G ⋙ middle P H i) :=
  fun t n ↦ (F.reading i m _ (h t) n).1

variable [Abelian D] [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- Thus a natural isomorphism in Pro of the finite category,
starting anywhere (e.g. precision 1). -/
lemma tail (k : ℕ) :
    IsIso (Functor.whiskerRight
      (Tail.map fin (fun t ↦ F.finite_left i m (G.obj t)) (F.finite_middle i m G h)
        (Functor.whiskerLeft G (F.arrow i)))
      (Tail.pro _ k)) :=
  Tail.iso _ _ _ _ (F.comparison i G h).choose_spec.1.pro _

end Forecast

namespace Surface

variable [Abelian D] {W} [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  {r : Ref K} {d : ℤ} (T : Surface S r W d)
  (hp : p ∈ S)

attribute [local instance] Abelian.hasFiniteBiproducts

def visible (d : ℤ) (x : LatticeBd K S p) (i : ℤ) : Prop :=
  ∃ a b, Scope x a b ∧ i < a+d

variable (p) in
def observe (i : ℤ) : FiniteBd K S ℤ_[p] ⥤ D :=
  base S ℤ_[p] ⋙ T.pages.run ⋙ homologyFunctor _ _ i

/-- Integral comparison input from homogeneous evaluation. -/
def forecast :
    Forecast (runLat (compact S ℤ_[p] r)) (paper K hp) (runFin (compact S ℤ_[p] r))
      (T.observe p) W (visible d) where
  red := runQ hp _
  nat := runQ_natural hp _
  stable := compact_settled hp r
  point i := {
    app x := T.alphaR x i
    naturality _ _ f := T.naturalR f i
  }
  iso x i hi n := by
    obtain ⟨_,_,s,h⟩ := hi
    exact T.isoR (x := ((paper K hp).obj x).obj n) (s.map (red K hp n.unop)) i h

/-- Connecting compatibility in the integral comparison. -/
lemma comparison_δ {x y z : LatticeBd K S p} {f : x ⟶ y} {g : y ⟶ z}
    (h : LatSES f g) (i : ℤ) (n : ℕᵒᵖ) :
    (through ℤ_[p] W).map (((modPowTower p).map (((compact_firm _ _ r).runLat h).δ i)).app n) ≫
      (((T.forecast hp).arrow (i+1)).app x).app n =
      (((T.forecast hp).arrow i).app z).app n ≫ (T.sesRun (h.red hp n).ab).δ i :=
  (T.forecast hp).δ i ((compact_firm _ _ r).runLat h) n
    ((compact_firm _ _ r).runFin (h.red hp n))
    _ (T.δR (h.red hp n) i)

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
