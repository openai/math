module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionLoopGeneration
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BlockShift

/-!
# Induced complex representations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

abbrev GroupAt {X : Type} [TopologicalSpace X] (x : X) := FundamentalGroup X x

variable {n : Type} [DecidableEq n] [Fintype n] {H : Hall}
  {X : Type} [TopologicalSpace X] {x : X}

def sails (V : ArithmeticSystem 2 H n) (u : H.Mark) : GroupAt (H.loc u) →* GL n ℂ :=
  (GeneralLinearGroup.map (algebraMap ℚ ℂ)).comp
    ⟨⟨V.betti u u, V.betti_refl u⟩,fun a b => V.betti_trans _ _ _ b a⟩

def rep (V : ArithmeticSystem 2 H n) (f : C(X,H.Pt)) (u : H.Mark) (h : H.loc u = f x) :
    GroupAt x →* GL n ℂ :=
  (sails V u).comp (FundamentalGroup.mapOfEq f h.symm)

def sailPath (f : C(X,H.Pt)) (u : H.Mark) (h : H.loc u = f x) (p : Path x x) :=
  (p.map f.continuous).cast h h

lemma rep_loop (V : ArithmeticSystem 2 H n) (f : C(X,H.Pt)) (u : H.Mark)
    (h : H.loc u = f x) (p : Path x x) :
    rep V f u h (loop p) = sails V u (loop (sailPath f u h p)) := by
  unfold rep sailPath
  rw [MonoidHom.comp_apply,FundamentalGroup.mapOfEq_apply]
  rfl

lemma rep_val (V : ArithmeticSystem 2 H n) (f : C(X,H.Pt)) (u : H.Mark)
    (h : H.loc u = f x) (p : Path x x) :
    (rep V f u h (loop p)).val = loopMatrix V u (sailPath f u h p) := by
  rw [rep_loop]; rfl

lemma slide (V : ArithmeticSystem 2 H n) (f : C(X,H.Pt)) (u : H.Mark)
    (h : H.loc u = f x) {y} (p : Path x y) :
    ∃ (v : H.Mark) (k : H.loc v = f y), ∀ q : Path y y,
      rep V f u h (loop ((p.trans q).trans p.symm)) = rep V f v k (loop q) := by
  let r := p.map f.continuous
  let l := H.covering.liftPath r u (r.source.trans h.symm)
  have eq i : H.loc (l i) = r i := congrFun (H.covering.liftPath_lifts ..) i
  let v := l 1
  have k := (eq 1).trans r.target
  let L : Path u v := ⟨l,H.covering.liftPath_zero ..,rfl⟩
  refine ⟨v,k,fun q => ?_⟩
  let A := L.map H.loc.continuous
  have m : A = r.cast h k := Path.ext (funext eq)
  have d : sailPath f u h ((p.trans q).trans p.symm) =
      (A.trans (sailPath f v k q)).trans A.symm := by
    rw [m,sailPath,Path.map_trans,Path.map_trans, ← Path.map_symm]
    rfl
  have b : V.betti u v (mk A) = 1 := V.betti_loc u v (mk L)
  rw [rep_loop,rep_loop,d]
  unfold sails loop
  change (GeneralLinearGroup.map _ (V.betti u u _)) =
    GeneralLinearGroup.map _ (V.betti v v _)
  rw [mk_trans,mk_trans,mk_symm,V.betti_trans u v u,V.betti_symm,
    V.betti_trans u v v,b,inv_one,mul_one,one_mul]

lemma all_loops (g : GroupAt x) : ∃ p : Path x x, loop p = g :=
  Quotient.exists_rep _

lemma loop_map {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (p : Path x x) :
    FundamentalGroup.map f x (loop p) = loop (p.map f.continuous) := rfl

lemma rep_pull {Y : Type} [TopologicalSpace Y] {J : Hall}
    (V : ArithmeticSystem 2 J n) (a : Pass H J)
    (f : C(X,H.Pt)) (g : C(Y,J.Pt)) (b : C(X,Y))
    (square : ∀ x, a.pt (f x) = g (b x))
    (u : H.Mark) (v : J.Mark) (e : a.lift u = v)
    (h : H.loc u = f x) (k : J.loc v = g (b x))
    (p : GroupAt x) :
    rep (V.pull a) f u h p = rep V g v k (FundamentalGroup.map b x p) := by
  subst v
  obtain ⟨p,rfl⟩ := all_loops p
  rw [loop_map,rep_loop,rep_loop]
  apply congrArg (GeneralLinearGroup.map _)
  apply V.pull_betti
  have hh := (a.loc_lift u)
  have sp : sailPath g _ k (p.map b.continuous) =
      ((sailPath f u h p).map a.pt.continuous).cast hh hh :=
    Path.ext (funext fun i => (square _).symm)
  change (mk (sailPath f u h p)).map a.pt ≍ mk (sailPath g _ k (p.map b.continuous))
  rw [sp,mk_cast,mk_map]
  exact (Path.Homotopic.Quotient.cast_heq ..).symm

variable {k : Type} [DecidableEq k] [Fintype k]

lemma tandem_sails {V : ArithmeticSystem 2 H n} {W : ArithmeticSystem 2 H k} {L : ArithmeticSystem 2 H (n ⊕ k)}
    (t : BlockExtension V W L) (u : H.Mark) (p : GroupAt (H.loc u)) :
    ∃ B, (sails L u p).val =
      fromBlocks (sails V u p).val B 0 (sails W u p).val := by
  let mv := H.covering.monodromy p ⟨u,rfl⟩
  obtain ⟨B,e⟩ := t.shift mv.val u mv.property
  refine ⟨B.map (algebraMap ℚ ℂ),?_⟩
  change (L.shift _ _ mv.property).val.map (algebraMap ℚ ℂ) = _
  rw [e,fromBlocks_map,Matrix.map_zero _ (map_zero _)]
  rfl

lemma tandem_rep {V : ArithmeticSystem 2 H n} {W : ArithmeticSystem 2 H k} {L : ArithmeticSystem 2 H (n ⊕ k)}
    (t : BlockExtension V W L) (f : C(X,H.Pt)) (u : H.Mark) (h : H.loc u = f x)
    (p : GroupAt x) :
    ∃ B, (rep L f u h p).val =
      fromBlocks (rep V f u h p).val B 0 (rep W f u h p).val :=
  tandem_sails t u _
