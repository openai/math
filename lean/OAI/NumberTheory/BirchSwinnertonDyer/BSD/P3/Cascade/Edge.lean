module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Wrap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.MapExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]

variable {D : Type*} [Category* D] [Abelian D]

attribute [local instance] Abelian.hasFiniteBiproducts

/-! ## Functorial transport of column comparisons

We measure an engine along an exact functor `F`, then map to
another engine, inducing a transfer on cohomology `pushH`.
We allow a quasi-isomorphic source in `roof`.

Parameters `e`, `t`: for performance when using precomposition
(`run_pre`), one can present either run functor differently. -/

section Push

open Engine

variable {E : Type*} [Category* E] [Preadditive E]
  {C : Type*} [Category* C] [Abelian C]
  {A : Engine E C} {B : Engine E D}
  {F : C ⥤ D} [F.Additive]
  (u : (Engine.post F).obj A ⟶ B)
  {X : Bd E ⥤ CochainComplex C ℤ}
  {Y : Bd E ⥤ CochainComplex D ℤ}
  (e : A.run = X) (t : B.run = Y)

/-- Chain level comparison. -/
def pushRun (x : Bd E) :
    (F.mapHomologicalComplex _).obj (X.obj x) ⟶ Y.obj x :=
  e ▸ t ▸ ((runPost F A x).inv ≫ (runStep u).app x)

lemma pushRun_natural {x y : Bd E} (f : x ⟶ y) :
    (F.mapHomologicalComplex _).map (X.map f) ≫ pushRun u e t y =
      pushRun u e t x ≫ Y.map f := by
  subst X Y
  dsimp only [pushRun]
  rw [← cancel_epi (runPost F A x).hom, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← runPost_natural, Category.assoc, Iso.hom_inv_id_assoc,
    NatTrans.naturality]

lemma depth_push {x : Bd E} {d a b : ℤ} (s : Scope x a b)
    (h : ∀ M, Depth d (u.app M)) :
    Depth (a+d) (pushRun u e t x) := by
  subst X Y
  exact (Depth.quasi ..).comp
    (Depth.total (s.hull _) (s.hull _) ((biMap u.nt).app x.obj) (fun _ ↦ h _))

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def pushH (x : Bd E) (i : ℤ) :
    F.obj ((X.obj x).homology i) ⟶ (Y.obj x).homology i :=
  ((X.obj x).mapHomologyIso F i).inv ≫ homologyMap (pushRun u e t x) i

lemma pushH_natural {x y : Bd E} (f : x ⟶ y) (i : ℤ) :
    F.map (homologyMap (X.map f) i) ≫ pushH u e t y i =
      pushH u e t x i ≫ homologyMap (Y.map f) i := by
  unfold pushH
  rw [mapHomologyIso_inv_naturality_assoc, Category.assoc, ← homologyMap_comp,
    ← homologyMap_comp, ← pushRun_natural u e t]

lemma pushH_δ {x y z : Bd E} {f : x ⟶ y} {g : y ⟶ z}
    (h : IsSES (X.map f) (X.map g))
    (h' : IsSES (Y.map f) (Y.map g)) (i : ℤ) :
    F.map (h.δ i) ≫ pushH u e t x (i+1) = pushH u e t z i ≫ h'.δ i := by
  have w := (h.mapComplex F).δ_natural h' _ _ _
    (pushRun_natural u e t f).symm (pushRun_natural u e t g).symm i
  unfold pushH
  rw [h.map_δ'_assoc F i _ rfl, Category.assoc, w]

lemma pushH_iso (h : ∀ M, QuasiIso (u.app M)) (x : Bd E) (i : ℤ) :
    IsIso (pushH u e t x i) := by
  subst X Y
  have : QuasiIso (pushRun u rfl rfl x) := by
    have := runStep_quasi u x (fun _ ↦ h _)
    dsimp only [pushRun]
    infer_instance
  unfold pushH
  infer_instance

variable {Z : Bd E ⥤ CochainComplex C ℤ} (ρ : X ⟶ Z) [∀ x, QuasiIso (ρ.app x)]

def roof (x : Bd E) (i : ℤ) :
    F.obj ((Z.obj x).homology i) ⟶ (Y.obj x).homology i :=
  inv (F.map (homologyMap (ρ.app x) i)) ≫ pushH u e t x i

lemma roof_natural {x y : Bd E} (f : x ⟶ y) (i : ℤ) :
    F.map (homologyMap (Z.map f) i) ≫ roof u e t ρ y i =
      roof u e t ρ x i ≫ homologyMap (Y.map f) i := by
  unfold roof
  rw [← cancel_epi (F.map (homologyMap (ρ.app x) i)), ← Category.assoc, ← F.map_comp,
    ← homologyMap_comp, ← ρ.naturality, homologyMap_comp, F.map_comp, Category.assoc,
    IsIso.hom_inv_id_assoc, pushH_natural, Category.assoc, IsIso.hom_inv_id_assoc]

lemma roof_δ {x y z : Bd E} {f : x ⟶ y} {g : y ⟶ z}
    (h : IsSES (X.map f) (X.map g))
    (k : IsSES (Z.map f) (Z.map g))
    (h' : IsSES (Y.map f) (Y.map g)) (i : ℤ) :
    F.map (k.δ i) ≫ roof u e t ρ x (i+1) = roof u e t ρ z i ≫ h'.δ i := by
  unfold roof
  rw [← cancel_epi (F.map (homologyMap (ρ.app z) i)), ← Category.assoc, ← F.map_comp,
    h.δ_natural k _ _ _ (ρ.naturality f).symm (ρ.naturality g).symm, F.map_comp,
    Category.assoc, IsIso.hom_inv_id_assoc, pushH_δ u e t h h', Category.assoc,
    IsIso.hom_inv_id_assoc]

lemma roof_range {x : Bd E} {d a b : ℤ} (s : Scope x a b)
    (h : ∀ M, Depth d (u.app M)) (i : ℤ) :
    (i ≤ a+d → Mono (roof u e t ρ x i)) ∧ (i < a+d → IsIso (roof u e t ρ x i)) := by
  unfold roof pushH
  have g := depth_push u e t s h
  constructor
  · intro hi
    have := g.mono i hi
    infer_instance
  · intro hi
    have := g.iso i hi
    infer_instance

end Push

lemma run_pre
    {E E' : Type*} [Category* E] [Preadditive E] [Category* E'] [Preadditive E']
    (G : E' ⥤ E) [G.Additive] (A : Engine E D) :
    ((Engine.pre G).obj A).run = Bd.map G ⋙ A.run := rfl

/-! ## Bounded-complex evaluation -/

variable (S R) (r : Ref K)

def restrictColumn : ambient S R r ⟶ compact S R r :=
  ⟨res S R r⟩

def restrict : runFin (ambient S R r) ⟶ runFin (compact S R r) :=
  Functor.whiskerLeft _ (Engine.runStep (restrictColumn S R r))

private lemma quasi_restrict
    {E : Type*} [Category* E] [Preadditive E] {A B : Engine E D}
    {J : Type*} [Category* J] (G : J ⥤ Bd E) (u : A ⟶ B)
    (h : ∀ M, QuasiIso (u.app M)) (x : J) :
    QuasiIso ((Functor.whiskerLeft G (Engine.runStep u)).app x) :=
  Engine.runStep_quasi u (G.obj x) (fun _ ↦ h _)

instance (x : FiniteBd K S R) : QuasiIso ((restrict S R r).app x) :=
  quasi_restrict (Bd.map (EFin.incl K S R)) (restrictColumn S R r)
    (fun M ↦ quasi_res S R r M) x

variable (W : Modules ℤ ⥤ D) [W.Additive]

/-- Single-module input: homogeneous evaluation. -/
structure Surface (d : ℤ) where
  pages : Engine (EFin K S ℤ) D
  ses {M N P : EFin K S ℤ} {f : M ⟶ N} {g : N ⟶ P} :
    CRep.StrictSES f.hom g.hom → IsSES (pages.F.map f) (pages.F.map g)
  eval : (Engine.post W).obj ((Engine.pre (EFin.incl K S ℤ)).obj (ambient S ℤ r)) ⟶ pages
  low (M) : Depth d (eval.app M)

namespace Surface

variable {S r W} {d a b : ℤ} (T : Surface S r W d)

lemma sesRun {x y z : FiniteBd K S ℤ} {f : x ⟶ y} {g : y ⟶ z} (h : FinSES f g) :
    IsSES (T.pages.run.map f) (T.pages.run.map g) :=
  run_isSES _ _ _ (fun i ↦ T.ses (h.strict i))

variable [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- Evaluation on compact cohomology. -/
def alpha (x : FiniteBd K S ℤ) (i : ℤ) :
    W.obj (((runFin (compact S ℤ r)).obj x).homology i) ⟶
      (T.pages.run.obj x).homology i :=
  roof T.eval (run_pre ..) rfl (restrict S ℤ r) x i

lemma edge {x : FiniteBd K S ℤ} (s : Scope x a b) (i : ℤ) (hi : i ≤ a+d) :
    Mono (T.alpha x i) :=
  (roof_range T.eval (run_pre ..) rfl (restrict S ℤ r) s T.low i).1 hi

lemma iso {x : FiniteBd K S ℤ} (s : Scope x a b) (i : ℤ) (hi : i < a+d) :
    IsIso (T.alpha x i) :=
  (roof_range T.eval (run_pre ..) rfl (restrict S ℤ r) s T.low i).2 hi

lemma natural {x y : FiniteBd K S ℤ} (f : x ⟶ y) (i : ℤ) :
    W.map (homologyMap ((runFin (compact S ℤ r)).map f) i) ≫ T.alpha y i =
      T.alpha x i ≫ homologyMap (T.pages.run.map f) i :=
  roof_natural T.eval (run_pre ..) rfl (restrict S ℤ r) f i

lemma δ {x y z : FiniteBd K S ℤ} {f : x ⟶ y} {g : y ⟶ z} (h : FinSES f g) (i : ℤ) :
    W.map (((compact_firm _ _ r).runFin h).δ i) ≫ T.alpha x (i+1) =
      T.alpha z i ≫ (T.sesRun h).δ i :=
  roof_δ T.eval (run_pre ..) rfl (restrict S ℤ r) ((ambient_firm _ _ r).runFin h)
    ((compact_firm _ _ r).runFin h) (T.sesRun h) i

end Surface

/-! ## Ring change on compact cochains -/

section

variable {C : Type*} [Category* C] [Abelian C]

/-- Isomorphic change on cohomology. -/
structure Change {I J : Type*} [Category* I] [Category* J]
    (F : C ⥤ D) (G : I ⥤ J)
    (X : I ⥤ CochainComplex C ℤ) (Y : J ⥤ CochainComplex D ℤ) where
  w (x : I) (i : ℤ) :
    F.obj ((X.obj x).homology i) ⟶ (Y.obj (G.obj x)).homology i
  iso (x : I) (i : ℤ) : IsIso (w x i)
  nat {x y : I} (f : x ⟶ y) (i : ℤ) :
    F.map (homologyMap (X.map f) i) ≫ w y i =
      w x i ≫ homologyMap (Y.map (G.map f)) i
  δ {x y z : I} {f : x ⟶ y} {g : y ⟶ z}
      (h : IsSES (X.map f) (X.map g)) (k : IsSES (Y.map (G.map f)) (Y.map (G.map g))) (i : ℤ) :
    F.map (h.δ i) ≫ w x (i+1) = w z i ≫ k.δ i

attribute [instance] Change.iso

variable {E E' L L' : Type*} [Category* E] [Preadditive E] [Category* E'] [Preadditive E']
  [Category* L] [Preadditive L] [Category* L'] [Preadditive L']
  (A : Engine E C) (B : Engine E' D)
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def changeAlong
    (S : L ⥤ E) (T : L' ⥤ E') (G : L ⥤ L') [S.Additive] [T.Additive] [G.Additive]
    (P : E ⥤ E') (sq : S ⋙ P = G ⋙ T)
    (col : P ⋙ B.F ≅ A.F ⋙ F.mapHomologicalComplex _) :
    Change F (Bd.map G) (Bd.map S ⋙ A.run) (Bd.map T ⋙ B.run) :=
  let j : ((G ⋙ T) ⋙ B.F) ≅ S ⋙ (A.F ⋙ F.mapHomologicalComplex _) :=
    Functor.isoWhiskerRight (eqToIso sq.symm) B.F ≪≫
      Functor.associator S P B.F ≪≫ Functor.isoWhiskerLeft S col
  let u : (Engine.post F).obj ((Engine.pre S).obj A) ⟶
      (Engine.pre G).obj ((Engine.pre T).obj B) :=
    ⟨j.inv⟩
  have k : ((Engine.pre G).obj ((Engine.pre T).obj B)).run =
      Bd.map G ⋙ Bd.map T ⋙ B.run := by rw [run_pre, run_pre]
  {
    w := pushH u (run_pre ..) k
    iso := pushH_iso u (run_pre ..) k (fun M ↦ inferInstanceAs (QuasiIso (j.inv.app M)))
    nat := pushH_natural u (run_pre ..) k
    δ := pushH_δ u (run_pre ..) k
  }

end

abbrev base := Bd.map (EFin.ab K S R)

def asAb : Change (forgetAb R) (base S R)
    (runFin (compact S R r)) (runFin (compact S ℤ r)) :=
  changeAlong _ _ _ _ _ _ CRep.abFunctor rfl (compactAb S R r)

namespace Surface

variable {S r W R} {d a b : ℤ} [PreservesFiniteLimits W] [PreservesFiniteColimits W]
  (T : Surface S r W d)

/-- Evaluation on cohomology, after forgetting scalars. -/
def alphaR (x : FiniteBd K S R) (i : ℤ) :
    W.obj ((forgetAb R).obj (((runFin (compact S R r)).obj x).homology i)) ⟶
      (T.pages.run.obj ((base S R).obj x)).homology i :=
  W.map ((asAb S R r).w x i) ≫ T.alpha _ i

lemma isoR {x : FiniteBd K S R} (s : Scope x a b) (i : ℤ) (hi : i < a+d) :
    IsIso (T.alphaR x i) := by
  have t : Scope ((base S R).obj x) a b := s.map (EFin.ab K S R)
  have := T.iso t i hi
  unfold alphaR
  infer_instance

lemma naturalR {x y : FiniteBd K S R} (f : x ⟶ y) (i : ℤ) :
    W.map ((forgetAb R).map (homologyMap ((runFin (compact S R r)).map f) i)) ≫ T.alphaR y i =
      T.alphaR x i ≫ homologyMap (T.pages.run.map ((base S R).map f)) i := by
  unfold alphaR
  rw [← Category.assoc, ← W.map_comp, (asAb S R r).nat, W.map_comp, Category.assoc, T.natural,
    Category.assoc]

lemma δR {x y z : FiniteBd K S R} {f : x ⟶ y} {g : y ⟶ z} (h : FinSES f g) (i : ℤ) :
    W.map ((forgetAb R).map (((compact_firm _ _ r).runFin h).δ i)) ≫ T.alphaR x (i+1) =
      T.alphaR z i ≫ (T.sesRun h.ab).δ i := by
  unfold alphaR
  rw [← Category.assoc, ← W.map_comp, (asAb S R r).δ _ ((compact_firm _ _ r).runFin h.ab),
    W.map_comp, Category.assoc, T.δ h.ab, Category.assoc]

end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
