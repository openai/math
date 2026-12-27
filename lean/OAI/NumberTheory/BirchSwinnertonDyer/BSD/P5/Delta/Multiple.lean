module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Pipe
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Center.Basic

/-!
# Equivariance for central multiples

The final realization of complex analytic objects need not preserve
scalar multiplication, nor even be into a linear category. To retain
compatibility with scalar multiples of operators in comparison, we run
the argument in objects with scalar action. Then forget, using exactness. In fact this
works with all central multiples; we also want the action of the variable.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory Limits P3.Paired _root_.HomologicalComplex HomologicalComplex
variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

section Push

variable (F : D ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {X : D} {d : X ⟶ X} {O : ℤ → D} (j : Answer d O)

abbrev across (O : ℤ → D) : ℤ → E := fun i => F.obj (O i)

abbrev over (a : Acts O) : Acts (across F O) := fun i => F.map (a i)

def Answer.push : Answer (F.map d) (across F O) :=
  ⟨fun i e => F.map_isZero (j.vanish i e), F.map _, j.ses.map F⟩

lemma Answer.Compatible.push {j : Answer d O} {f a} (h : j.Compatible f a) :
    (j.push F).Compatible (F.map f) (over F a) := by
  simpa only [F.map_comp] using! congrArg F.map h

variable {K : CochainComplex D ℤ}

def acrossH (K : CochainComplex D ℤ) :
    Transport (across F (Coh K)) (Coh ((F.mapHomologicalComplex _).obj K)) :=
  fun i => ((K.sc i).mapHomologyIso F).symm

lemma acrossH_comm (f : K ⟶ K) : (acrossH F K).Comm (over F (onH f))
    (onH ((F.mapHomologicalComplex _).map f)) :=
  fun i => ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ i).map f) F

def acrossCurve (A : Pair D ℤ) :
    Transport (across F (Curve A)) (Curve (A.map F)) :=
  (acrossH F A.complex).trans
    (fun i => homologyMapIso ((Pair.complexCompare ℤ F).app A) i)

lemma acrossCurve_comm {A : Pair D ℤ} (a : A ⟶ A) :
    (acrossCurve F A).Comm (over F (onCurve a)) (onCurve (Pair.mapHom F a)) :=
  (acrossH_comm F (Assemble a)).trans
    (fun i => homologyMap_square ((Pair.complexCompare ℤ F).hom.naturality a) i)

variable {A : Pair D ℤ}

def Answer.forget (j : Answer d (Curve A)) :
    Answer (F.map d) (Curve (A.map F)) :=
  (j.push F).transport (acrossCurve F _)

lemma Answer.Compatible.forget {j : Answer d (Curve A)} {f a}
    (h : j.Compatible f (onCurve a)) :
    (j.forget F).Compatible (F.map f)
      (onCurve (Pair.mapHom F a)) :=
  (h.push F).transport (acrossCurve_comm F a)

end Push

section central

variable (z : 𝟭 D ⟶ 𝟭 D)

abbrev cost (X : D) : X ⟶ X := z.app X

omit [Abelian D] in
@[reassoc]
lemma cost_natural {X Y : D} (f : X ⟶ Y) :
    f ≫ cost z Y = cost z X ≫ f := z.naturality f

lemma cost_coh {K : CochainComplex D ℤ} (f g : K ⟶ K)
    (e : ∀ i, g.f i = f.f i ≫ cost z _) (i) :
    homologyMap g i = homologyMap f i ≫ cost z _ := by
  have ec : cyclesMap g i = cyclesMap f i ≫ cost z _ := by
    rw [← cancel_mono (K.iCycles i),cyclesMap_i,e,Category.assoc,
      ← cost_natural,cyclesMap_i_assoc]
  rw [← cancel_epi (K.homologyπ i), homologyπ_naturality,
    homologyπ_naturality_assoc,ec,Category.assoc,cost_natural z (K.homologyπ i)]

lemma cost_curve {A : Pair D ℤ} (a b : A ⟶ A)
    (e : ∀ i, b.f i = a.f i ≫ cost z _) (i) :
    onCurve b i = onCurve a i ≫ cost z _ := by
  refine cost_coh z (Assemble a) (Assemble b) (fun n => ?_) i
  rw [Assemble,Assemble,Pair.complexFunctor_map_f,Pair.complexFunctor_map_f,e,e]
  change _ = _ ≫ cost z (_ ⊞ _)
  apply biprod.hom_ext
  · rw [Category.assoc,← cost_natural,biprod.map_fst,biprod.map_fst_assoc]
  · rw [Category.assoc,← cost_natural,biprod.map_snd,biprod.map_snd_assoc]

omit [Abelian D] in
private lemma factor {X Y : D} {a b} {f : X ⟶ Y} (h : a ≫ f = f ≫ b) :
    (a ≫ cost z _) ≫ f = f ≫ b ≫ cost z _ := by
  rw [Category.assoc, ← cost_natural, ← Category.assoc,h,Category.assoc]

lemma Answer.Compatible.central {A : Pair D ℤ} {X : D} {d : X ⟶ X}
    {j : Answer d (Curve A)} {a f}
    (h : j.Compatible f (onCurve a)) {a' : A ⟶ A} {f'}
    (ef : f' = f ≫ cost z _) (ea : ∀ i, a'.f i = a.f i ≫ cost z _) :
    j.Compatible f' (onCurve a') := by
  rw [Answer.Compatible, cost_curve z a a' ea, ef]
  exact factor z h

end central

section Lift
variable {B : Type*} [Category* B] (F : B ⥤ D)

abbrev Weight (B : Type*) [Category* B] := SingleObj (CatCenter B)
abbrev forgetWeight (B : Type*) [Category* B] (D : Type*) [Category* D] :=
  (evaluation (Weight B) D).obj (SingleObj.star _)

/-- A realization recording the action of the center. -/
def weighted : B ⥤ Weight B ⥤ D where
  obj X := {
    obj := fun _ => F.obj X
    map := fun r => F.map (CatCenter.app r X)
    map_id := fun _ => F.map_id X
    map_comp := fun _ _ => F.map_comp _ _
  }
  map f := {
    app := fun _ => F.map f
    naturality := fun _ _ r => by
      dsimp only
      rw [← F.map_comp, ← F.map_comp, CatCenter.naturality] }
  map_id _ := NatTrans.ext (funext (fun _ => F.map_id _))
  map_comp _ _ := NatTrans.ext (funext (fun _ => F.map_comp _ _))

instance [Preadditive B] [F.Additive] : (weighted F).Additive where
  map_add := by
    intro _ _ f g
    ext
    exact F.map_add

open scoped IsMulCommutative in
def weigh (r : CatCenter B) : 𝟭 (Weight B ⥤ D) ⟶ 𝟭 _ where
  app X := {
    app := fun _ => X.map r
    naturality := fun _ _ f => by
      change X.map f ≫ X.map r = X.map r ≫ X.map f
      rw [← X.map_comp, ← X.map_comp]
      exact congrArg X.map (mul_comm r f)
  }
  naturality _ _ f := NatTrans.ext (funext (fun _ => (f.naturality r).symm))

omit [Abelian D] in
lemma weighted_center (r : CatCenter B) {X Y : B} (f : X ⟶ Y) :
    (weighted F).map (f ≫ r.app Y) = (weighted F).map f ≫ cost (weigh r) _ :=
  NatTrans.ext (funext (fun _ => F.map_comp _ _))

variable [Preadditive B] [F.Additive]

def centerPair (r : CatCenter B) (A : Pair B ℤ) : A ⟶ A :=
  (Pair.mapNatTrans ℤ r).app A

lemma weighted_map (r : CatCenter B) {A : Pair B ℤ} (a : A ⟶ A) (i) :
    (Pair.mapHom (weighted F) (a ≫ centerPair r A)).f i =
      (Pair.mapHom (weighted F) a).f i ≫ cost (weigh r) _ :=
  weighted_center F _ _

lemma weighted_compat {A : Pair B ℤ} {X : B} {d : X ⟶ X}
    {j : Answer ((weighted F).map d) (Curve (A.map (weighted F)))}
    {a : A ⟶ A} {f}
    (h : j.Compatible ((weighted F).map f)
      (onCurve (Pair.mapHom (weighted F) a))) (r : CatCenter B) :
    (j.forget (forgetWeight B D)).Compatible (F.map (f ≫ r.app X))
      (onCurve (Pair.mapHom F (a ≫ centerPair r A))) :=
  (h.central (weigh r) (weighted_center F r f) (weighted_map F r a)).forget
    (forgetWeight B D)

lemma weighted_center_compat {A : Pair B ℤ} {X : B} {d : X ⟶ X}
    (j : Answer ((weighted F).map d) (Curve (A.map (weighted F))))
    (r : CatCenter B) :
    (j.forget (forgetWeight B D)).Compatible (F.map (r.app X))
      (onCurve (Pair.mapHom F (centerPair r A))) := by
  rw [← Category.id_comp (centerPair r A), ← Category.id_comp (r.app X)]
  refine weighted_compat F ?_ r
  rw [Answer.Compatible, (weighted F).map_id]
  change _ = _ ≫ homologyMap ((Pair.complexFunctor ..).map
    ((Pair.mapFunctor ..).map (𝟙 A))) 2
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,homologyMap_id,Category.id_comp,Category.comp_id]

omit [Abelian D] [F.Additive] [Preadditive B] in
private lemma mono_weight {X Y : B} (f : X ⟶ Y) (m : Mono (F.map f)) :
    Mono ((weighted F).map f) := by
  constructor
  intro T a b h
  ext i
  erw [← cancel_mono (F.map f)]
  exact congrArg (fun p => p.app i) h

end Lift

open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4.Rope

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}
variable {A T : Type*} [Category* A] [Category* T] [Preadditive A] [Preadditive T]
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {B : Type*} [Category* B] [Preadditive B]
variable [HasLimitsOfSize.{0,0} D]
variable {L : Ledger k A} {H : A ⥤ T} {dty : Duty A} (g : Glass L H dty)
variable {P : Config} {K : Sys P (PMCat C)} {t : Track k}
variable {G : A ⥤ PropCat C} [G.Additive] [H.Additive] [H.Faithful]
  {σ : (L.map (castStatic G)).Steps}

def CentralAnswer (F : B ⥤ D) [F.Additive] {P : Pair B ℤ} {X : B} (d : X ⟶ X)
    {J : Type*} (u : J → (P ⟶ P)) (v : J → (X ⟶ X)) : Prop :=
  Mono (F.map d) →
    ∃ j : Answer (F.map d) (Curve (P.map F)),
      (∀ z : CatCenter B, j.Compatible (F.map (z.app X))
        (onCurve (Pair.mapHom F (centerPair z P)))) ∧
      ∀ a, ∀ z : CatCenter B,
        j.Compatible (F.map (v a ≫ z.app X))
          (onCurve (Pair.mapHom F (u a ≫ centerPair z P)))

/-- The answer with compatibility also for central multiples of a
family of compatible operators. -/
theorem answer_multiple (h : Tempo G L σ dty) (s : Source K (twirl G L σ) t)
    (W : EntCat C ⥤ B) [W.Additive] (x : (program P).Raw (K.map (fly W)))
    (F : B ⥤ D) [F.Additive]
    {J : Type*} {α : J → L.Operator} {f : J → (K ⟶ K)}
    (u : ∀ a, g.Compatible (α a)) (v : ∀ a, s.Compatible ((α a).map (castStatic G)) (f a)) :
    CentralAnswer F (localFactor G W g.frob k.l)
      (fun a => x.arrow x ((f a).map (fly W)))
      (fun a => (transit G W).map (α a).pin) := by
  intro m
  obtain ⟨j,e⟩ := answer g h s W x (weighted F) (mono_weight F _ m)
  exact ⟨j.forget (forgetWeight B D),weighted_center_compat F j,fun a =>
    weighted_compat F (e _ _ (u a) (v a))⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
