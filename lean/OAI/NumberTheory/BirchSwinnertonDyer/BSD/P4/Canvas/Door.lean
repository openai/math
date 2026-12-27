module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Signature
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.FloorChoice

/-!
# Matrix doors

Specialize to the free envelope of finite projective matrices over a
ring; assume axes infinite. An assigned signature by free matrices
(`Door.Key`) compares with the marked complex after any evaluation, by
a quasi-isomorphism in all degrees. We also describe transport to larger
doors (`Door.Hinge`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped BSD.P4.Rect.BottomWeight

namespace BSD.P4.Canvas

open SharedCat Rect Env

universe r
attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : Cfg} {M : Type} [Finite M] {s t : Set ℝ}
  {R S : Type r} [Ring R] [Ring S]
  {C : Type*} [Category.{max 1 r} C] [Abelian C]

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section
variable {D : Type*} [Category* D] [Abelian D]

/-- A defeq performance wrapper around the constant inclusion. -/
@[instance_reducible]
def Fixed (X : CochainComplex D ℤ) := (↑ₕPIP.const).obj X

def fixedMap {X Y : CochainComplex D ℤ} (f : X ⟶ Y) :
    Fixed X ⟶ Fixed Y := (↑ₕPIP.const).map f

@[instance_reducible]
def fixer : CochainComplex D ℤ ⥤ CochainComplex (PIP D) ℤ where
  obj := Fixed
  map := fixedMap
  map_id X := (↑ₕPIP.const).map_id X
  map_comp f g := (↑ₕPIP.const).map_comp f g
end

local notation "κ" => fixer

abbrev Panel (p : Cfg) (M : Type) (s : Set ℝ) (R : Type r) [Ring R] :=
  Canvas p M s (empty (MatP R))

structure Door (p : Cfg) (M : Type) (s : Set ℝ) (R : Type r) [Ring R] where
  panel : Panel p M s R
  infinite : s.Infinite

namespace Door

variable (X : Door p M s R)

/-- Comparison on free matrices, in the shape used here. -/
def freeK (N : RObj R C) :
    (↑ₕ(MatP.free R)) ⋙ (↑ₕ(Wash.free N.evalP).functor) ≅ ↑ₕN.eval :=
  NatIso.mapHomologicalComplex N.freeEval _

structure Key where
  K : CochainComplex (Mat R) ℤ
  below (n : ℤ) : n < 0 → IsZero (K.X n)
  sigla : X.panel.Signature ((↑ₕ(MatP.free R)).obj K)

lemma exists_key : Nonempty X.Key := by
  obtain ⟨K, hb, ⟨a⟩⟩ := X.panel.signature_exists X.infinite (MatP.free R)
    (fun e => ⟨e.X, e.decompId_i, by
      let F := Env.free (MatP R)
      exact mono_of_mono_fac (show F.map e.decompId_i ≫ F.map e.decompId_p = 𝟙 _ by
        erw [← F.map_comp, ← e.decompId, F.map_id])⟩)
  · exact ⟨⟨K, hb, a⟩⟩

def key : X.Key := X.exists_key.some

abbrev enter (N : RObj R C) : Paint p M s C :=
  X.panel.apply N.evalP

section
variable {X} (a : X.Key) (N : RObj R C)

def Key.unlock : (X.enter N).chain ⟶ (κ).obj ((↑ₕN.eval).obj a.K) :=
  a.sigla.dispatch (Wash.free N.evalP) ≫
    (κ).map ((freeK N).hom.app a.K)

instance : QuasiIso (a.unlock N) := by
  let e : (κ).obj ((↑ₕ(Wash.free N.evalP).functor).obj
      ((↑ₕ(MatP.free R)).obj a.K)) ≅ (κ).obj ((↑ₕN.eval).obj a.K) :=
    (κ).mapIso ((freeK N).app a.K)
  exact quasiIso_comp (a.sigla.dispatch (Wash.free N.evalP)) e.hom

private lemma paste_map {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {K K' L L' : A} {X X' : B}
    {a : X ⟶ F.obj K} {b : X' ⟶ F.obj K'} {x : X ⟶ X'}
    {y : K ⟶ K'} {z : L ⟶ L'}
    {c : K ⟶ L} {d : K' ⟶ L'}
    (h : x ≫ b = a ≫ F.map y) (g : y ≫ d = c ≫ z) :
    x ≫ b ≫ F.map d = (a ≫ F.map c) ≫ F.map z := by
  rw [← Category.assoc, h, Category.assoc a, ← F.map_comp, g, F.map_comp, Category.assoc]

lemma Key.unlock_nat {N N' : RObj R C} (f : N ⟶ N') :
    (X.enter N).map (X.enter N') (X.panel.ink.whisker (RObj.evalPMap f))
      (Set.Subset.refl s) ≫ a.unlock N' =
    a.unlock N ≫ (κ).map (((RObj.evalMap f).mapHomologicalComplex _).app a.K) := by
  unfold Key.unlock
  refine paste_map κ
    (a.sigla.dispatch_map (Wash.free N.evalP) (Wash.free N'.evalP) (RObj.evalPMap f)) ?_
  exact HomologicalComplex.hom_ext _ _ (fun i => RObj.evalPMap_incl f ((MatP.free R).obj (a.K.X i)))

end

structure Hinge (Y : Door p M t S) (φ : R →+* S) where
  le : s ⊆ t
  edge : Y.panel.ink ⟶ X.panel.ink.post (MatP.prolong φ)
  clear : Clear s edge

end Door

namespace Signature
universe u v
variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {σ : ExactData E} {X : Canvas p M s σ} {K L : CochainComplex E ℤ}
    {D : Type*} [Category.{max u v} D] [Abelian D]

def align (a : X.Signature K) (e : K ≅ L) : X.Signature L where
  sign := a.sign ≫ (κ).map ((↑ₕ(inc σ)).map e.hom)
  quasi := by
    have := a.quasi
    infer_instance

lemma align_dispatch (a : X.Signature K) (e : K ≅ L) (W : Wash σ D) :
    (a.align e).dispatch W =
      a.dispatch W ≫ (κ).map ((↑ₕW.functor).map e.hom) := by
  rw [← cancel_epi (X.leave W), leave_dispatch, leave_dispatch_assoc]
  change (↑ₕW.tunnel.pip).map (_ ≫ _) ≫ _ = _
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (W.tunnel.putChain_square _ _ _ _
    ((W.unit.mapHomologicalComplex _).naturality e.hom))

end Signature

namespace Door
variable {X : Door p M s R} {Y : Door p M t S} {φ : R →+* S}
    (h : X.Hinge Y φ)

namespace Hinge

abbrev pull (φ : R →+* S) (W : Wash (empty (MatP S)) C) :=
  Wash.free (MatP.prolong φ ⋙ W.functor)

def pullMap (W : Wash (empty (MatP S)) C) :
    (Y.panel.paint W).chain ⟶ (X.panel.paint (pull φ W)).chain :=
  Paint.map _ _ (h.edge.post W.functor) h.le

instance (W : Wash (empty (MatP S)) C) : QuasiIso (h.pullMap W) :=
  ⟨fun n => Paint.quasi_map _ _ _ (h.clear.post W.functor) _ n (large_all X.infinite n)⟩

local notation "base" => Wash.inc (empty (MatP S))

def inherit {K : CochainComplex (MatP R) ℤ} (a : X.panel.Signature K) :
    Y.panel.Signature ((↑ₕ(MatP.prolong φ)).obj K) where
  sign := h.pullMap base ≫ a.dispatch (pull φ base)
  quasi := quasiIso_comp (h.pullMap base) (a.dispatch (pull φ base))

variable (W : Wash (empty (MatP S)) C)

private abbrev τ (φ : R →+* S) (W : Wash (empty (MatP S)) C) :
    (pull φ base).functor ⋙ W.tunnel.base ⟶ (pull φ W).functor :=
  Functor.whiskerLeft (MatP.prolong φ) W.unit

private lemma pull_leave :
    Y.panel.leave W ≫ h.pullMap W =
      (↑ₕW.tunnel.pip).map (h.pullMap base) ≫
      (X.panel.paint (pull φ base)).over (X.panel.paint (pull φ W)) W.tunnel
        (X.panel.ink.whisker (τ φ W)) (Set.Subset.refl s) := by
  let g := Y.panel.ink.whisker W.unit ≫ h.edge.post W.functor
  refine (Y.panel.native.over_map (Y.panel.paint W) (X.panel.paint (pull φ W))
    W.tunnel (Y.panel.ink.whisker W.unit) (h.edge.post W.functor)
    g (Set.Subset.refl t) h.le (fun _ => rfl)).trans ?_
  exact (Y.panel.native.map_over (X.panel.paint (pull φ base))
    (X.panel.paint (pull φ W)) W.tunnel (h.edge.post (base).functor)
    (X.panel.ink.whisker (τ φ W)) g h.le (Set.Subset.refl s)
    (fun i => W.unit.naturality (h.edge.app i))).symm

private lemma compose {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {X Y Z : A} {X' Y' Z' : B}
    {f : X ⟶ Y} {g : Y ⟶ Z} {i : F.obj X ⟶ X'} {j : F.obj Y ⟶ Y'}
    {k : F.obj Z ⟶ Z'} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : i ≫ f' = F.map f ≫ j) (k' : j ≫ g' = F.map g ≫ k) :
    F.map (f ≫ g) ≫ k = i ≫ f' ≫ g' := by
  rw [F.map_comp, Category.assoc, ← k', ← Category.assoc, ← h, Category.assoc]

lemma inherit_dispatch {K : CochainComplex (MatP R) ℤ} (a : X.panel.Signature K) :
    (h.inherit a).dispatch W = h.pullMap W ≫ a.dispatch (pull φ W) := by
  rw [← cancel_epi (Y.panel.leave W), Signature.leave_dispatch]
  exact compose (↑ₕW.tunnel.pip) (h.pull_leave W)
    (a.dispatch_over (pull φ base) (pull φ W) W.tunnel (τ φ W))

/-! ## Door hinges and prolongation -/

variable (a : X.Key)

abbrev redo (φ : R →+* S) (K : CochainComplex (Mat R) ℤ) :
    (↑ₕ(MatP.prolong φ)).obj ((↑ₕ(MatP.free R)).obj K) ≅
      (↑ₕ(MatP.free S)).obj ((↑ₕ(Mat.prolong φ)).obj K) :=
  (NatIso.mapHomologicalComplex (MatP.freeProlong φ) _).app K

/-- The transported key prolongs the same matrix complex to the new ring. -/
@[instance_reducible]
def prolong : Y.Key where
  K := (↑ₕ(Mat.prolong φ)).obj a.K
  below n hn := (Mat.prolong φ).map_isZero (a.below n hn)
  sigla := (h.inherit a.sigla).align (redo φ a.K)

variable (N : RObj S C)

abbrev entryMap :
    (Y.enter N).chain ⟶ (X.enter (N.res φ)).chain :=
  h.pullMap (Wash.free N.evalP)

instance : QuasiIso (h.entryMap N) :=
  inferInstanceAs (QuasiIso (h.pullMap (Wash.free N.evalP)))

private lemma reto (φ : R →+* S) (K : CochainComplex (Mat R) ℤ) :
    (↑ₕN.evalP).map (redo φ K).hom ≫
        (freeK N).hom.app ((↑ₕ(Mat.prolong φ)).obj K) =
      (freeK (N.res φ)).hom.app K := by
  refine HomologicalComplex.hom_ext _ _ (fun i => ?_)
  let T := (MatP.prolong φ).obj ((MatP.free R).obj (K.X i))
  change N.evalP.map ((MatP.freeProlong φ).hom.app (K.X i)) ≫ N.incl _ = N.incl T
  erw [N.evalP_incl, MatP.freeProlong_hom, N.eval.map_id, Category.comp_id]
  rfl

private lemma finish {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) {X Y Z : A} {U V : B}
    {f : X ⟶ Y} {g : Y ⟶ Z} {x : X ⟶ Z}
    {a : U ⟶ F.obj Y} {b : U ⟶ F.obj X} {c : U ⟶ V} {d : V ⟶ F.obj X}
    (ha : a = b ≫ F.map f) (hb : b = c ≫ d) (hx : f ≫ g = x) :
    a ≫ F.map g = c ≫ d ≫ F.map x := by
  rw [ha, hb, Category.assoc c, Category.assoc c, Category.assoc d,
    ← F.map_comp, hx]

lemma unlock_prolong :
    (h.prolong a).unlock N = h.entryMap N ≫ a.unlock (N.res φ) := by
  have hw := finish κ
    ((h.inherit a.sigla).align_dispatch (redo φ a.K) (Wash.free N.evalP))
    (h.inherit_dispatch (Wash.free N.evalP) a.sigla)
    (reto N φ a.K)
  exact hw

end Hinge
end Door
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
