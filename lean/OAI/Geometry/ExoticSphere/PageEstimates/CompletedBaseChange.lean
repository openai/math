import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Comparison
import OAI.CategoryTheory.DG.BarBaseChange
import OAI.CategoryTheory.DG.BeckChevalley.Cancellation
import OAI.Geometry.ExoticSphere.PageEstimates.PairingBound

/-!
Beck–Chevalley for a pairing supplies the required spans of bubble maps and passes to the
completions.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

section

variable {A W E Z : Morita.BundledCategory}

/-- Four actions performed by a strict square, `BeckChevalley`. -/
def AdmitsBC (s : BundledHom A → BundledHom W) (t : BundledHom A → BundledHom E)
    (h : BundledHom W → BundledHom Z) (k : BundledHom E → BundledHom Z) : Prop :=
  ∃ (u : A.dgCategory ⟶ W.dgCategory) (v : A.dgCategory ⟶ E.dgCategory)
    (i : W.dgCategory ⟶ Z.dgCategory) (j : E.dgCategory ⟶ Z.dgCategory),
    BeckChevalley u v i j ∧ mapClass u = s ∧ mapClass v = t ∧ mapClass i = h ∧ mapClass j = k

end

variable {P : Type} {T : Composition P} (V : RightAction T) (j : V.J) {p : P}

local notation "𝒜" => T.hom p p
local notation "ℋ" => V.module p
local notation "ℰ" => LeftAction.module (V.leftAction j) p
local notation "𝒵" => V.target j
local notation "π₂" => RightAction.pairModules V j
local notation "▽" => LeftAction.actLeft (V.leftAction j)

def CompletedBC (x' : ℋ) (y : ℰ) : Prop :=
  AdmitsBC (A := 𝒜) (W := ℋ) (E := ℰ) (Z := 𝒵)
    (V.actRight.mapBundledHom (.id x')) (fun f => (▽).mapBundledHom f (.id y))
    (fun f => (π₂).mapBundledHom f (.id y)) ((π₂).mapBundledHom (.id x'))

section
variable {S U : Morita.BundledCategory}

set_option genInjectivity false in

structure DGFunctorData (S U : Morita.BundledCategory) (f : S → U) where
  map : ∀ a b, Hom (S.dgCategory.homComplex a b) (U.dgCategory.homComplex (f a) (f b))
  comp : ∀ {a b c} x y, map a c ((S.dgCategory.comp a b c).e x y) =
    (U.dgCategory.comp (f a) (f b) (f c)).e (map b c x) (map a b y)
  unit : ∀ a, map a a (S.dgCategory.unit a) = U.dgCategory.unit (f a)

def DGFunctorData.toFunctor {f} (p : DGFunctorData S U f) : S.dgCategory ⟶ U.dgCategory :=
  ⟨_, p.map, p.comp, p.unit⟩

lemma dgFunctorData_of_runs {f : S → U} (u : S.dgCategory ⟶ U.dgCategory)
    (m : BundledHom S → BundledHom U)
    (hm : mapClass u = m) (hf : ∀ l, (m l).src = f l.src) :
    ∃ p : DGFunctorData S U f, u = p.toFunctor := by
  have e : u.obj = f := by
    funext a
    have := hf (.id a)
    rw [← hm] at this; exact this
  subst f
  exact ⟨⟨u.map, u.map_comp, u.map_unit⟩, rfl⟩

def DGFunctorData.generatorH {f} (p : DGFunctorData S U f) {a b : S} :
    Morita.CohomologyMap (S.homComplex a b) (U.homComplex (f a) (f b)) :=
  .ofMap (p.map a b)

end

set_option genInjectivity false in
structure BeckChevalleyData (x' : ℋ) (y : ℰ) where
  west : DGFunctorData (𝒜) (ℋ) (V.actRight x')
  east : DGFunctorData (𝒜) (ℰ) (fun a => (▽) a y)
  last : DGFunctorData (ℋ) (𝒵) (fun x => (π₂) x y)
  first : DGFunctorData (ℰ) (𝒵) ((π₂) x')
  bc : BeckChevalley west.toFunctor east.toFunctor last.toFunctor first.toFunctor
  comparePairing {a b} (f : (𝒜).cohomology a b) : east.generatorH f = (▽).R y f
  lastH {x z} (f : (ℋ).cohomology x z) : last.generatorH f = (π₂).R y f
  firstH {v z} (f : (ℰ).cohomology v z) : first.generatorH f = (π₂).L x' f

variable {V j}
variable {x x' : V.module p} {y y' : (V.leftAction j).module p}

lemma CompletedBC.beckChevalleyData (l : CompletedBC V j x' y) :
    Nonempty (BeckChevalleyData V j x' y) := by
  obtain ⟨u, v, i, k, bc, b, c, d, e⟩ := l
  obtain ⟨w, rfl⟩ :=
    dgFunctorData_of_runs (S := 𝒜) (U := ℋ) (f := V.actRight x') u _ b (fun _ => rfl)
  obtain ⟨g, rfl⟩ :=
    dgFunctorData_of_runs (S := 𝒜) (U := ℰ) (f := fun a => (▽) a y) v _ c (fun _ => rfl)
  obtain ⟨s, rfl⟩ :=
    dgFunctorData_of_runs (S := ℋ) (U := 𝒵) (f := fun a => (π₂) a y) i _ d (fun _ => rfl)
  obtain ⟨t, rfl⟩ := dgFunctorData_of_runs (S := ℰ) (U := 𝒵) (f := (π₂) x') k _ e (fun _ => rfl)
  refine ⟨⟨w, g, s, t, bc, ?_, ?_, ?_⟩⟩
  · intro a b f
    exact BundledHom.ofHom_inj (S := ℰ) (congrFun c (.ofHom f))
  · intro a b f
    exact BundledHom.ofHom_inj (S := 𝒵) (congrFun d (.ofHom f))
  · intro a b f
    exact BundledHom.ofHom_inj (S := 𝒵) (congrFun e (.ofHom f))

section
variable {A B : Morita.BundledCategory}
variable {K : Type} (r : K → A)

abbrev fullSubcategory := (A.underlying.restrict r).bundled

def inclusionFunctor : (fullSubcategory r).dgCategory ⟶ A.dgCategory :=
  A.underlying.inclusionFunctor r

lemma down_morita (g : A.Generates r) : DGCat.MoritaEquivalence (inclusionFunctor r) :=
  ⟨fun _ _ => CochainMap.quasiIso_id _, g⟩

lemma down_generator {f} (p : DGFunctorData A B f) {a b : K}
    (g : (fullSubcategory r).cohomology a b) :
    mapH ((inclusionFunctor r ≫ p.toFunctor).map a b) g = p.generatorH (a := r a) (b := r b) g := by
  obtain ⟨_, _, rfl⟩ := ((fullSubcategory r).homComplex ..).surj g
  rfl

end

lemma bc_rows {A B C D K : DGCat} {s : A ⟶ B} {t : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (bc : BeckChevalley s t i j) {r : K ⟶ A}
      (m : DGCat.MoritaEquivalence r) :
    BeckChevalley (r ≫ s) (r ≫ t) i j :=
  (BeckChevalley.morita_iff ⟨by rw [Category.assoc, Category.assoc, bc.sq.w]⟩ bc.sq
    m (DGCat.dk_iso (𝟙 _)).morita (DGCat.dk_iso (𝟙 _)).morita (DGCat.dk_iso (𝟙 _)).morita
    (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).mpr bc

variable (V j)

def bubbleMap (x x' : ℋ)
    {y y' : ℰ} (n : 𝒜) (σ : ZeroHom (ℰ).underlying ((▽) n y) y') :
    Morita.CohomologyMap ((ℋ).homComplex x (V.actRight x' n)) ((𝒵).homComplex ((π₂) x y)
        ((π₂) x' y')) :=
  (Morita.CohomologyMap.atLeft ((𝒵).underlying.compPair ((π₂) x y) _ _)
      (mapRight (π₂) x' σ).gr).comp ((π₂).R y)

variable {V j}
namespace BeckChevalleyData
variable (c : BeckChevalleyData V j x' y)
variable {K : Type} (r : K → T.hom p p) (n : K)
variable (σ : ZeroHom ((V.leftAction j).module p).underlying ((V.leftAction j).actLeft (r n) y) y')

lemma row_eval (a : K) :
    postcomposeMap (A := fullSubcategory r) (Y := ℰ) (a := n) (y := y') (inclusionFunctor r ≫
        c.east.toFunctor) σ a =
      representerMap (V.leftAction j) σ (r a) := by
  apply DFunLike.ext
  intro f
  change σ.1 ⋄ mapH ((inclusionFunctor r ≫ c.east.toFunctor).map a n) f =
    σ.1 ⋄ ((▽).R y (x := r a) (x' := r n)) f
  exact congrArg (fun t => σ.1 ⋄ t) ((down_generator r c.east f).trans
      (c.comparePairing (a := r a) (b := r n) f))

lemma postcompose_eq (f : (ℋ).cohomology x (V.actRight x' (r n))) :
    c.first.generatorH σ.1 ⋄
      ((𝒵).underlying.one ((π₂) x' ((▽) (r n) y)) ⋄ c.last.generatorH (a := x)
          (b := V.actRight x' (r n)) f) =
    bubbleMap V j x x' (r n) σ f := by
  rw [c.firstH, c.lastH]
  let g : (𝒵).cohomology ((π₂) x y) ((π₂) x' ((▽) (r n) y)) := (π₂).R y f
  exact congrArg ((𝒵).underlying.mul ((π₂).L x' σ.1)) (Morita.id_cohomComp g)

variable [BarBaseChange]

include c in
lemma bubbleMap_gap
    (gen : (𝒜).Generates r)
    (corr : HasSemisimpleEdges (fullSubcategory r).underlying)
    (west : ∀ a, Morita.VanishesBelow ((ℋ).homComplex x (V.actRight x' (r a))) 0)
    (east : ∀ a, Morita.ConeBound 1 (representerMap (V.leftAction j) σ (r a))) :
    Morita.ConeBound 1 (bubbleMap V j x x' (r n) σ) := by
  have bc := bc_rows c.bc (down_morita r gen)
  exact cofiberBound_of_BC (A := fullSubcategory r) (X := ℋ) (Y := ℰ) (Z := 𝒵) (a := n) (x := x)
    (y := y')
    bc.sq.w bc.barMap_quasi corr σ
    (fun a => (congrArg (Morita.ConeBound 1) (c.row_eval r n σ a)).mpr (east a)) west
    (bubbleMap V j x x' (r n) σ) (fun f => c.postcompose_eq r n σ f)

end BeckChevalleyData

lemma bubbleMap_surj {n : 𝒜} {σ : ZeroHom (ℰ).underlying ((▽) n y) y'}
    (g : Morita.ConeBound 1 (bubbleMap V j x x' n σ)) :
    Function.Surjective (bubble V j (x := x) (x' := x') n σ) := by
  intro h
  obtain ⟨u, gu, e⟩ := g.surj (by decide) h.gr
  exact ⟨⟨u, gu⟩, Subtype.ext e⟩

theorem CompletedBC.hasBubbleSpans [BarBaseChange] (l : CompletedBC V j x' y) :
    HasBubbleSpans V j x' y := by
  intro G gen choir x y' west east
  obtain ⟨c⟩ := l.beckChevalleyData
  obtain ⟨n, hn, σ, g⟩ := east
  let r := Subtype.val (p := AdditiveClosure (𝒜).underlying G)
  have gen' : (𝒜).Generates r :=
    fun M h => gen M (fun a => h ⟨a.1, AdditiveClosure.single a.2⟩)
  have corr : HasSemisimpleEdges (fullSubcategory r).underlying := by
    intro a b
    have t : SemisimpleEdge (𝒜).underlying (r a) (r b) :=
      SemisimpleEdge.additiveClosure a.2 b.2 choir
    exact ⟨t.pre, t.regularHom⟩
  have gap : Morita.ConeBound 1 (bubbleMap V j x x' n σ) :=
    c.bubbleMap_gap r ⟨n, hn⟩ σ gen' corr
      (fun a => (west _ a.2).depth)
      (fun a => representerMap_gap (V.leftAction j) σ g a.2)
  exact BubbleSpan.of_additiveClosure ((west n hn).of_gap gap) hn σ (bubbleMap_surj gap)

section
variable {A B C D : Morita.BundledCategory}
variable {s : BundledHom A → BundledHom B} {t : BundledHom A → BundledHom C}
  {i : BundledHom B → BundledHom D} {k : BundledHom C → BundledHom D}
variable (a : Relabeling A) (b : Relabeling B) (c : Relabeling C) (d : Relabeling D)

lemma admitsBC_dgFunctorData {s' : BundledHom a.category → BundledHom b.category}
    (u : A.dgCategory ⟶ B.dgCategory)
    (e : ∀ f, b.forgetClass (s' f) = mapClass u (a.forgetClass f)) :
    ∃ u' : a.category.dgCategory ⟶ b.category.dgCategory,
      u' ≫ b.forget = a.forget ≫ u ∧ mapClass u' = s' := by
  let u' := a.forget ≫ u ≫ CategoryTheory.inv b.forget
  have h : u' ≫ b.forget = a.forget ≫ u := by simp [u']
  refine ⟨u', h, ?_⟩
  funext f
  apply mapClass_iso b.forget
  have p : mapClass a.forget f = a.forgetClass f :=
    (inducedFunctor_over ..).symm.trans (a.forgetOnHomology_over _)
  have q : mapClass b.forget (s' f) = b.forgetClass (s' f) :=
    (inducedFunctor_over ..).symm.trans (b.forgetOnHomology_over _)
  rw [← mapClass_comp, h, mapClass_comp, p, q, e]

lemma AdmitsBC.up (base : AdmitsBC s t i k)
    {s' : BundledHom a.category → BundledHom b.category} {t' : BundledHom a.category →
        BundledHom c.category}
    {i' : BundledHom b.category → BundledHom d.category} {k' : BundledHom c.category →
        BundledHom d.category}
    (hs : ∀ f, b.forgetClass (s' f) = s (a.forgetClass f))
    (ht : ∀ f, c.forgetClass (t' f) = t (a.forgetClass f))
    (hi : ∀ f, d.forgetClass (i' f) = i (b.forgetClass f))
    (hk : ∀ f, d.forgetClass (k' f) = k (c.forgetClass f)) :
    AdmitsBC s' t' i' k' := by
  obtain ⟨u, v, w, z, bc, rfl, rfl, rfl, rfl⟩ := base
  obtain ⟨u', eu, rfl⟩ := admitsBC_dgFunctorData a b u hs
  obtain ⟨v', ev, rfl⟩ := admitsBC_dgFunctorData a c v ht
  obtain ⟨w', ew, rfl⟩ := admitsBC_dgFunctorData b d w hi
  obtain ⟨z', ez, rfl⟩ := admitsBC_dgFunctorData c d z hk
  have sq : CommSq u' v' w' z' := by
    refine ⟨(cancel_mono d.forget).mp ?_⟩
    rw [Category.assoc, Category.assoc, ew, ez,
      ← Category.assoc, eu, ← Category.assoc v', ev, Category.assoc, Category.assoc, bc.sq.w]
  exact ⟨_, _, _, _, (BeckChevalley.morita_iff sq bc.sq (DGCat.dk_iso _).morita
    (DGCat.dk_iso _).morita (DGCat.dk_iso _).morita (DGCat.dk_iso _).morita eu ev ew ez).mpr bc,
    rfl, rfl, rfl, rfl⟩

end

variable (V j)

def UncompletedBC (d : V.rawModule p) (e : (V.leftAction j).rawModule p) : Prop :=
  AdmitsBC (A := T.rawHom p p) (W := V.rawModule p) (E := (V.leftAction j).rawModule p) (Z := 𝒵)
    (V.rawRightAction.mapBundledHom (.id d)) (fun f => (V.leftAction j).rawLeftAction.mapBundledHom
        f (.id e))
    (fun f => (V.rawPairing j).mapBundledHom f (.id e)) ((V.rawPairing j).mapBundledHom (.id d))

variable {V j}

lemma UncompletedBC.completedBC
    (h : UncompletedBC V j (V.relabeling.key x') ((V.leftAction j).relabeling.key y)) :
    CompletedBC V j x' y :=
  AdmitsBC.up T.relabeling V.relabeling (V.leftAction j).relabeling (.identity _) h
    (fun f => V.low_actRight (.id x') f)
    (fun f => (V.leftAction j).low_actLeft f (.id y))
    (fun f => V.low_pairModules j f (.id y))
    (fun f => V.low_pairModules j (.id x') f)

end PageEstimates

end

end OAI.Geometry.ExoticSphere
