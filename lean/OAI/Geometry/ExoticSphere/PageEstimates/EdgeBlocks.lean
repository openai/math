import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Relabeling
import OAI.Geometry.ExoticSphere.PageEstimates.SemisimpleEdges

/-!
Simple summands on the two sides of a pairing. Factorization and additive generation give a
splitting over the eastern edge.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

section

variable {X Y Z : Morita.BundledCategory} (b : Binary X Y Z)
variable {x x' x'' : X} {y y' y'' : Y}

@[elab_without_expected_type]
def mapRight (x : X) : ZeroHom Y.underlying y y' →ₗ[ℂ] ZeroHom Z.underlying (b x y) (b x y') :=
  onEdge (b.L x)

@[elab_without_expected_type]
def mapLeft (y : Y) : ZeroHom X.underlying x x' →ₗ[ℂ] ZeroHom Z.underlying (b x y) (b x' y) :=
  onEdge (b.R y)

lemma mapRight_mul (x : X) (f : ZeroHom Y.underlying y' y'') (g : ZeroHom Y.underlying y y') :
    mapRight b x (f ⬗ g) = mapRight b x f ⬗ mapRight b x g :=
  Subtype.ext (b.L_mul x f.1 g.1)

lemma mapLeft_mul (y : Y) (f : ZeroHom X.underlying x' x'') (g : ZeroHom X.underlying x x') :
    mapLeft b y (f ⬗ g) = mapLeft b y f ⬗ mapLeft b y g :=
  Subtype.ext (b.R_mul y f.1 g.1)

lemma mapRight_unit (x : X) (y : Y) : mapRight b x (zeroId y) = zeroId (b x y) :=
  Subtype.ext (b.L_one x y)

lemma mapLeft_unit (y : Y) (x : X) : mapLeft b y (zeroId x) = zeroId (b x y) :=
  Subtype.ext (b.R_one y x)

lemma ob_cross (f : ZeroHom X.underlying x x') (g : ZeroHom Y.underlying y y') :
    mapRight b x' g ⬗ mapLeft b y f = mapLeft b y' f ⬗ mapRight b x g :=
  Subtype.ext (b.cross f.1 g.1 (.inl f.gr))

lemma val_mapRight (x : X) (f : ZeroHom Y.underlying y y') : (mapRight b x f).1 = b.L x f.1 := rfl

lemma val_mapLeft (y : Y) (f : ZeroHom X.underlying x x') : (mapLeft b y f).1 = b.R y f.1 := rfl

end

variable {P : Type} {T : Composition P} (W : LeftAction T) {p : P}

local notation "𝒜" => T.hom p p
local notation "ℰ" => W.module p

def SeparableAction (n : 𝒜) (e : ℰ) (σ : ZeroHom (ℰ).underlying (W.actLeft n e) e) : Prop :=
  ∃ (μ : ZeroHom (𝒜).underlying (T.compose n n) n) (τ : ZeroHom (ℰ).underlying e (W.actLeft n e)),
    σ ⬗ τ = zeroId e ∧
    σ ⬗ mapLeft W.actLeft e μ = σ ⬗ mapRight W.actLeft n σ ∧
    τ ⬗ σ = mapLeft W.actLeft e μ ⬗ mapRight W.actLeft n τ

/-- Map used for gap on block coefficients. -/
def representerMap {n : 𝒜} {x y : ℰ} (σ : ZeroHom (ℰ).underlying (W.actLeft n x) y) (a : 𝒜) :
    Morita.CohomologyMap ((𝒜).homComplex a n) ((ℰ).homComplex (W.actLeft a x) y) :=
  (Morita.CohomologyMap.atLeft ((ℰ).underlying.compPair ..) σ.gr).comp (W.actLeft.R x)

lemma representerMap_apply {n : 𝒜} {x y : ℰ} (σ : ZeroHom (ℰ).underlying (W.actLeft n x) y)
    (a : 𝒜) (f : (𝒜).cohomology a n) :
    representerMap W σ a f = σ.1 ⋄ W.actLeft.R x f := rfl

/-- Variant on edge only. -/
def FactorsThrough (n : 𝒜) {x y : ℰ} (σ : ZeroHom (ℰ).underlying (W.actLeft n x) y) (a : 𝒜) :
    Prop :=
  ∀ z : ZeroHom (ℰ).underlying (W.actLeft a x) y, ∃ f : ZeroHom (𝒜).underlying a n,
    σ ⬗ mapLeft W.actLeft x f = z

lemma factorsThrough_of_gap {n : 𝒜} {x y : ℰ} {σ : ZeroHom (ℰ).underlying (W.actLeft n x) y} {a : 𝒜}
    (g : Morita.ConeBound 1 (representerMap W σ a)) : FactorsThrough W n σ a := by
  intro z
  obtain ⟨u, h, e⟩ := g.surj (by decide) z.gr
  exact ⟨⟨u, h⟩, Subtype.ext e⟩

variable (G : T.hom p p → Prop)

def RepresentsEdge (x y : ℰ) : Prop :=
  ∃ n, AdditiveClosure (𝒜).underlying G n ∧
    ∃ σ : ZeroHom (ℰ).underlying (W.actLeft n x) y, ∀ a, G a → Morita.ConeBound 1
      (representerMap W σ a)

def VanishingEdge (x y : ℰ) : Prop :=
  ∀ a, G a → Morita.VanishesBelow ((ℰ).homComplex (W.actLeft a x) y) 1

set_option genInjectivity false in

structure SimpleBlocks (S : ℰ → Prop) where
  BlockIndex : Type
  generator : BlockIndex → ℰ
  simple (i) : S (generator i)

  generate (x) : S x →
    AdditiveClosure (ℰ).underlying (fun y => ∃ (a : 𝒜) (i : BlockIndex),
      AdditiveClosure (𝒜).underlying G a ∧ W.actLeft a (generator i) = y) x

  coeff (x) (i) : S x → VanishingEdge W G x (generator i) ∨ RepresentsEdge W G x (generator i)
  orthogonalBlocks (i j) : i ≠ j → VanishingEdge W G (generator i) (generator j)
  separable (i) :
    ∃ n, AdditiveClosure (𝒜).underlying G n ∧
      ∃ σ : ZeroHom (ℰ).underlying (W.actLeft n (generator i)) (generator i),
        SeparableAction W n (generator i) σ ∧ ∀ a, G a → FactorsThrough W n σ a
  /-- Regular block (vacuum). -/
  vacuumBlock : BlockIndex
  vacuumFactors (a) : G a → FactorsThrough W (T.unit p)
    (x := generator vacuumBlock) (y := generator vacuumBlock) (zeroId (generator vacuumBlock)) a

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
variable {P : Type} {T : Composition P} (V : RightAction T) (j : V.J) {p : P}

local notation "𝒜" => T.hom p p
local notation "ℋ" => V.module p
local notation "ℰ" => LeftAction.module (V.leftAction j) p
local notation "𝒵" => V.target j
local notation "π₂" => V.pairModules j
local notation "▽" => LeftAction.actLeft (V.leftAction j)

lemma seam_left (x : ℋ) (a : 𝒜) {y y' : ℰ} (f : ZeroHom (ℰ).underlying y y') :
    mapRight (π₂) (V.actRight x a) f = mapRight (π₂) x (mapRight (▽) a f) := by
  refine Subtype.ext ?_
  rw [val_mapRight, val_mapRight, val_mapRight, Binary.L_apply, ← V.actRight.map_one]
  exact V.join_assoc j _ _ _

lemma seam_mid (x : ℋ) {a a' : 𝒜} (f : ZeroHom (𝒜).underlying a a') (y : ℰ) :
    mapLeft (π₂) y (mapRight V.actRight x f) = mapRight (π₂) x (mapLeft (▽) y f) :=
  Subtype.ext (V.join_assoc j ((ℋ).one x) f.1 ((ℰ).one y))

lemma seam_right {x x' : ℋ} (f : ZeroHom (ℋ).underlying x x') (a : 𝒜) (y : ℰ) :
    mapLeft (π₂) y (mapLeft V.actRight a f) = mapLeft (π₂) ((▽) a y) f := by
  refine Subtype.ext ?_
  rw [val_mapLeft, val_mapLeft, val_mapLeft, Binary.R_apply, Binary.R_apply, Binary.R_apply,
    V.join_assoc, (▽).map_one]

@[elab_without_expected_type]
def bubble {x x' : ℋ} (a : 𝒜) {y y' : ℰ}
    (v : ZeroHom (ℰ).underlying ((▽) a y) y') :
    ZeroHom (ℋ).underlying x (V.actRight x' a) →ₗ[ℂ] ZeroHom (𝒵).underlying ((π₂) x y)
      ((π₂) x' y') :=
  (zeroComp (mapRight (π₂) x' v)).comp (mapLeft (π₂) y)

lemma bubble_app {x x' : ℋ} (a : 𝒜) {y y' : ℰ}
    (v : ZeroHom (ℰ).underlying ((▽) a y) y') (u : ZeroHom (ℋ).underlying x (V.actRight x' a)) :
    bubble V j a v u = mapRight (π₂) x' v ⬗ mapLeft (π₂) y u := rfl

lemma bubble_slide {x x' : ℋ} {a b : 𝒜} {y y' : ℰ} (v : ZeroHom (ℰ).underlying ((▽) b y) y')
    (f : ZeroHom (𝒜).underlying a b) (u : ZeroHom (ℋ).underlying x (V.actRight x' a)) :
    bubble V j a (v ⬗ mapLeft (▽) y f) u =
      bubble V j b v (mapRight V.actRight x' f ⬗ u) := by
  rw [bubble_app, bubble_app, mapRight_mul, mapLeft_mul, seam_mid, zeroHom_assoc]

lemma bubble_pre {x x' : ℋ} (a : 𝒜) {y y' y₀ : ℰ}
    (v : ZeroHom (ℰ).underlying ((▽) a y) y') (u : ZeroHom (ℋ).underlying x (V.actRight x' a))
    (f : ZeroHom (ℰ).underlying y₀ y) :
    bubble V j a v u ⬗ mapRight (π₂) x f =
      bubble V j a (v ⬗ mapRight (▽) a f) u := by
  rw [bubble_app, bubble_app, zeroHom_assoc, ← ob_cross (π₂) u f,
    seam_left, mapRight_mul, zeroHom_assoc]

lemma bubble_post {x x' x'' : ℋ} (a : 𝒜) {y y' : ℰ}
    (v : ZeroHom (ℰ).underlying ((▽) a y) y') (u : ZeroHom (ℋ).underlying x (V.actRight x' a))
    (f : ZeroHom (ℋ).underlying x' x'') :
    mapLeft (π₂) y' f ⬗ bubble V j a v u =
      bubble V j a v (mapLeft V.actRight a f ⬗ u) := by
  rw [bubble_app, bubble_app, mapLeft_mul, seam_right, zeroHom_assoc_of (ob_cross (π₂) f v)]
  rw [zeroHom_assoc]

private lemma regular_retract {I : Type} {A : Morita.IndexedCategory I} {x y s t : I}
    (f : ZeroHom A x y) (F : ZeroHom A s t)
    (i : ZeroHom A x s) (r : ZeroHom A s x)
    (j : ZeroHom A y t) (q : ZeroHom A t y)
    (h : q ⬗ j = zeroId y)
    (inc : j ⬗ f = F ⬗ i)
    (proj : f ⬗ r = q ⬗ F)
    (reg : ∃ G, F ⬗ G ⬗ F = F) :
    ∃ g, f ⬗ g ⬗ f = f := by
  obtain ⟨G, e⟩ := reg
  refine ⟨r ⬗ G ⬗ j, ?_⟩
  rw [zeroHom_assoc, zeroHom_assoc, inc, zeroHom_assoc_of proj, zeroHom_assoc q,
      ← zeroHom_assoc G F,
    zeroHom_assoc_of e, ← inc, zeroHom_assoc_of h, unit_zeroHom]

lemma bubble_regular {x x' : ℋ} (n : 𝒜) (e : ℰ)
    (σ : ZeroHom (ℰ).underlying ((▽) n e) e)
    (sep : SeparableAction (V.leftAction j) n e σ)
    (reg : RegularHom (ℋ).underlying (V.actRight x n) (V.actRight x' n))
    (u : ZeroHom (ℋ).underlying x (V.actRight x' n)) :
    ∃ g, bubble V j n σ u ⬗ g ⬗ bubble V j n σ u = bubble V j n σ u := by
  obtain ⟨μ, τ, s, h, k⟩ := sep
  let w := mapRight V.actRight x' μ ⬗ mapLeft V.actRight n u

  refine regular_retract (A := (𝒵).underlying) _ (mapLeft (π₂) e w)
    (mapRight (π₂) x τ) (mapRight (π₂) x σ)
    (mapRight (π₂) x' τ) (mapRight (π₂) x' σ) ?_ ?_ ?_ ?_
  · rw [← mapRight_mul, s, mapRight_unit]
  ·
    unfold w
    rw [bubble_app, ← zeroHom_assoc, ← mapRight_mul, k,
      mapLeft_mul, seam_mid, seam_right V j u n e, mapRight_mul, zeroHom_assoc, zeroHom_assoc,
      ← ob_cross (π₂) u τ, seam_left]
  ·
    unfold w
    rw [bubble_pre V j n σ u σ, ← h, bubble_app, mapLeft_mul, seam_mid, seam_right V j u n e,
      mapRight_mul, zeroHom_assoc]
  · obtain ⟨v, hv⟩ := reg w
    exact ⟨mapLeft (π₂) e v, by rw [← mapLeft_mul, ← mapLeft_mul, hv]⟩

structure BubbleSpan (G : 𝒜 → Prop) (x x' : ℋ) (y y' : ℰ) : Prop where
  pre : FinitePositiveEdge ((𝒵).homComplex ((π₂) x y) ((π₂) x' y'))
  span (k : ZeroHom (𝒵).underlying ((π₂) x y) ((π₂) x' y') → Prop)
    (zero : k 0) (add : ∀ f g, k f → k g → k (f+g))
    (bub : ∀ (a : 𝒜), G a → ∀ v u, k (bubble V j (x := x) (x' := x') (y := y) (y' := y') a v u)) :
    ∀ f, k f

variable {V j} {G : T.hom p p → Prop}
variable {x x' : V.module p} {y y' : (V.leftAction j).module p}

namespace BubbleSpan

lemma of_additiveClosure (pre : FinitePositiveEdge ((𝒵).homComplex ((π₂) x y) ((π₂) x' y')))
    {b : 𝒜} (hb : AdditiveClosure (𝒜).underlying G b)
    (v : ZeroHom (ℰ).underlying ((▽) b y) y')
    (surj : Function.Surjective (bubble V j (x := x) (x' := x') b v)) :
    BubbleSpan V j G x x' y y' := by
  refine ⟨pre, ?_⟩
  intro k z add bub f
  obtain ⟨u, rfl⟩ := surj f
  let p (w : ZeroHom (𝒜).underlying b b) := k (bubble V j b v (mapRight V.actRight x' w ⬗ u))
  suffices p (zeroId b) by
    unfold p at this
    rwa [mapRight_unit, unit_zeroHom] at this
  refine hb.on_identity p ?_ ?_ ?_
  · unfold p; rwa [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  · intro w t hw ht
    unfold p; rw [map_add, map_add, LinearMap.add_apply, map_add]
    exact add _ _ hw ht
  · intro a ga s t
    unfold p; rw [mapRight_mul, zeroHom_assoc, ← bubble_slide V j v t]
    exact bub a ga _ _

lemma of_pre_addClosure {S : ℰ → Prop} (hy : AdditiveClosure (ℰ).underlying S y)
    (h : ∀ z, S z → BubbleSpan V j G x x' z y') :
    BubbleSpan V j G x x' y y' := by
  constructor
  · apply FinitePositiveEdge.inAddClosure (hy.push ((π₂).left x).underlying)
    rintro _ ⟨z, hz, rfl⟩
    exact (h z hz).pre
  intro k zero add bub f
  let p (w : ZeroHom (ℰ).underlying y y) := k (f ⬗ mapRight (π₂) x w)
  suffices p (zeroId y) by
    unfold p at this; rwa [mapRight_unit, zeroHom_unit] at this
  refine hy.on_identity p ?_ ?_ ?_
  · unfold p; rwa [map_zero, map_zero]
  · intro w t hw ht
    unfold p; rw [map_add, map_add]
    exact add _ _ hw ht
  · intro z hz s t
    unfold p; rw [mapRight_mul, ← zeroHom_assoc]
    refine (h z hz).span (fun g => k (g ⬗ mapRight (π₂) x s))
      (by rwa [map_zero, LinearMap.zero_apply]) ?_ ?_ _
    · intro _ _ h₁ h₂
      rw [map_add, LinearMap.add_apply]
      exact add _ _ h₁ h₂
    · intro a ga v u
      rw [bubble_pre V j a v u s]
      exact bub a ga _ _

lemma of_post_addClosure {S : ℋ → Prop} (hx : AdditiveClosure (ℋ).underlying S x')
    (h : ∀ t, S t → BubbleSpan V j G x t y y') :
    BubbleSpan V j G x x' y y' := by
  constructor
  · apply FinitePositiveEdge.outAddClosure (hx.push ((π₂).right y').underlying)
    rintro _ ⟨z, hz, rfl⟩
    exact (h z hz).pre
  intro k zero add bub f
  let p (w : ZeroHom (ℋ).underlying x' x') := k (mapLeft (π₂) y' w ⬗ f)
  suffices p (zeroId x') by
    unfold p at this; rwa [mapLeft_unit, unit_zeroHom] at this
  refine hx.on_identity p ?_ ?_ ?_
  · unfold p; rwa [map_zero, map_zero, LinearMap.zero_apply]
  · intro w t hw ht
    unfold p; rw [map_add, map_add, LinearMap.add_apply]
    exact add _ _ hw ht
  · intro z hz s t
    unfold p; rw [mapLeft_mul, zeroHom_assoc]
    refine (h z hz).span (fun g => k (mapLeft (π₂) y' t ⬗ g))
      (by rwa [map_zero]) ?_ ?_ _
    · intro _ _ h₁ h₂
      rw [map_add]
      exact add _ _ h₁ h₂
    · intro a ga v u
      rw [bubble_post V j a v u t]
      exact bub a ga _ _

lemma via_generator (s : BubbleSpan V j G x x' y y')
    (b : 𝒜) (σ : ZeroHom (ℰ).underlying ((▽) b y) y')
    (r : ∀ a, G a → FactorsThrough (V.leftAction j) b σ a) :
    Function.Surjective (bubble V j (x := x) (x' := x') b σ) := by
  intro f

  refine s.span (fun f => ∃ u, bubble V j (x := x) (x' := x') b σ u = f)
    ⟨0, map_zero _⟩ ?_ ?_ f
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u+v, map_add ..⟩
  · intro a ga v u
    obtain ⟨t, rfl⟩ := r a ga v
    exact ⟨_, (bubble_slide V j σ t u).symm⟩

lemma vanishes (s : BubbleSpan V j G x x' y y') (m : VanishingEdge (V.leftAction j) G y y') :
    RegularHom (𝒵).underlying ((π₂) x y) ((π₂) x' y') := by
  apply RegularHom.of_zero
  refine s.span (fun f => f = 0) rfl (by rintro _ _ rfl rfl; exact add_zero _) ?_
  intro a ga v u
  have z : v = 0 := Subtype.ext (m a ga (by decide) v.gr)
  rw [bubble_app, z, map_zero, map_zero, LinearMap.zero_apply]

end BubbleSpan

variable {S : LeftAction.module (V.leftAction j) p → Prop}

structure EdgeWest (V : RightAction T) (G : 𝒜 → Prop) (West : V.module p → Prop) : Prop where
  semisimpleEdge : ∀ x x', West x → West x' → SemisimpleEdge (V.module p).underlying x x'
  act : ∀ x, West x → ∀ a, AdditiveClosure (𝒜).underlying G a → West (V.actRight x a)

namespace SimpleBlocks
variable {West : V.module p → Prop}
variable (F : SimpleBlocks (V.leftAction j) G S) (B : EdgeWest V G West)
variable (sw : ∀ x x', West x → West x' → ∀ i i',
  BubbleSpan V j G x x' (F.generator i) (F.generator i'))

include B sw in
lemma blockIndex_pair (hx : West x) (hx' : West x') (i i') :
    SemisimpleEdge (𝒵).underlying ((π₂) x (F.generator i)) ((π₂) x' (F.generator i')) := by
  have s := sw x x' hx hx' i i'
  refine ⟨s.pre, ?_⟩
  by_cases h : i = i'
  · subst i'
    obtain ⟨n, hn, σ, v, r⟩ := F.separable i
    intro f
    obtain ⟨u, rfl⟩ := (s.via_generator _ σ r) f
    exact bubble_regular V j n (F.generator i) σ v
      (B.semisimpleEdge _ _ (B.act x hx n hn) (B.act x' hx' n hn)).regularHom u
  · exact s.vanishes (F.orthogonalBlocks i i' h)

def GeneratedByAction {W : LeftAction T} {S : W.module p → Prop} (F : SimpleBlocks W G S)
    (y : W.module p) :
    Prop :=
  AdditiveClosure (W.module p).underlying (fun z => ∃ (a : 𝒜) (i : F.BlockIndex),
    AdditiveClosure (𝒜).underlying G a ∧ W.actLeft a (F.generator i) = z) y

include B in
lemma addClosure_joint (hx : West x) (hy : F.GeneratedByAction y) :
    AdditiveClosure (𝒵).underlying (fun z => ∃ x', ∃ i : F.BlockIndex,
      West x' ∧ (π₂) x' (F.generator i) = z) ((π₂) x y) := by
  unfold GeneratedByAction at hy
  apply hy.image ((π₂).left x).underlying
  rintro _ ⟨a, i, ha, rfl⟩
  exact AdditiveClosure.single ⟨V.actRight x a, i, B.act _ hx _ ha, rfl⟩

include B sw in
lemma semisimpleEdge_joint (hx : West x) (hx' : West x') (hy : F.GeneratedByAction y)
    (hy' : F.GeneratedByAction y') :
    SemisimpleEdge (𝒵).underlying ((π₂) x y) ((π₂) x' y') := by
  apply SemisimpleEdge.additiveClosure (F.addClosure_joint B hx hy) (F.addClosure_joint B hx' hy')
  rintro _ _ ⟨w, i, h, rfl⟩ ⟨w', i', h', rfl⟩
  exact F.blockIndex_pair B sw h h' i i'

include sw in
lemma mono_joint (hx : West x) (m : ScalarEnd (ℋ).underlying x) :
    ScalarEnd (𝒵).underlying ((π₂) x (F.generator F.vacuumBlock)) := by
  intro f
  obtain ⟨u, rfl⟩ := ((sw x x hx hx F.vacuumBlock F.vacuumBlock).via_generator (T.unit p)
    (zeroId (F.generator F.vacuumBlock)) F.vacuumFactors) f
  have e : ∃ c : ℂ, u = c • zeroId x := m u
  obtain ⟨c, rfl⟩ := e
  refine ⟨c, ?_⟩
  rw [map_smul, bubble_app, mapRight_unit, mapLeft_unit, unit_zeroHom]

end SimpleBlocks
end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageEstimates
open OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

/-- Object splitting as a sum of objects satisfying S. -/
def FiniteSum (X : CategoryTheory.BigradedDG.Morita.BundledCategory) (S : X → Prop) (x : X) :
    Prop :=
  ∃ (I : Type) (_ : Fintype I) (y : I → X), (∀ i, S (y i)) ∧ Nonempty (X.Biproduct y x)

variable {P : Type} {T : Composition P} (W : LeftAction T) {p : P} {I : Type}
variable (e : I → W.module p)

local notation "𝒜" => T.hom p p
local notation "ℰ" => W.module p

def HasDual (a : 𝒜) : Prop :=
  ∃ b : 𝒜, Nonempty (T.Duality a b) ∧
    ∀ i, AdditiveClosure (ℰ).underlying (fun y => ∃ j, e j = y) (W.actLeft b (e i))

structure EdgeEast (i₀ : I) (G : 𝒜 → Prop) (S : ℰ → Prop) (F : SimpleBlocks W G S) : Prop where
  generates : (𝒜).Generates (Subtype.val (p := G))
  actingEdge : ∀ a b, G a → G b → SemisimpleEdge (𝒜).underlying a b
  duals : ∀ a, G a → AdditiveClosure (𝒜).underlying (HasDual W e) a

  generators : ∀ i, AdditiveClosure (ℰ).underlying (fun y => FiniteSum (ℰ) S y ∧ ∃ j, e j = y) (F.generator i)
  generatedByAction : ∀ i, F.GeneratedByAction (e i)
  vac : (ℰ).Isomorphic (e i₀) (F.generator F.vacuumBlock)

def HasEastBlocks (i₀ : I) : Prop :=
  ∃ G S F, EdgeEast W e i₀ G S F

end PageEstimates

end

end OAI.Geometry.ExoticSphere

/-! ## Additive extensions, fully faithful pullbacks -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S T : Morita.BundledCategory} {P : S → Prop} {Q : T → Prop}
  {x y : S}

/-- `AdditiveClosure` via retract. -/
lemma AdditiveClosure.retract (p : AdditiveClosure S.underlying P y) (r : S.Retract x y) :
    AdditiveClosure S.underlying P x :=
  (of_split (P := AdditiveClosure S.underlying P) p ⟨_, r.deg_inl⟩ ⟨_, r.deg_out⟩
      (Subtype.ext r.id)).trans
    fun _ h => h

lemma AdditiveClosure.of_isomorphic (p : AdditiveClosure S.underlying P y) (l : S.Isomorphic x y) :
    AdditiveClosure S.underlying P x :=
  p.equiv l.some

variable (f : S ⥤ₕ T)

private abbrev Image := fun z => ∃ y, P y ∧ f.obj y = z

private lemma unmap_factorization (ff : f.underlying.FullyFaithful)
    (s : Factorization T.underlying (Image (P := P) f) (f.obj x) (f.obj x)) :
    ∃ r : Factorization S.underlying P x x, onZeroHom f.underlying r.composite = s.composite := by
  obtain ⟨_, ⟨y, p, rfl⟩, a, b⟩ := s
  obtain ⟨u, eu⟩ := (onEdge_bijective (ff x y)).surjective a
  obtain ⟨v, ev⟩ := (onEdge_bijective (ff y x)).surjective b
  refine ⟨⟨y, p, u, v⟩, ?_⟩
  change onZeroHom f.underlying (v ⬗ u) = b ⬗ a
  rw [map_zeroHom, ← eu, ← ev]
  rfl

lemma AdditiveClosure.of_fullyFaithful (ff : f.underlying.FullyFaithful)
    (h : AdditiveClosure T.underlying Q (f.obj x))
    (find : ∀ z, Q z → ∃ y, AdditiveClosure S.underlying P y ∧ T.Isomorphic (f.obj y) z) :
    AdditiveClosure S.underlying P x := by
  have h' : AdditiveClosure T.underlying (Image (P := P) f) (f.obj x) := h.trans fun z hz => by
    obtain ⟨y, hy, w⟩ := find z hz
    exact (hy.push f.underlying).of_isomorphic w.symm
  obtain ⟨K, _, v, h⟩ := h'
  choose r e using fun i => unmap_factorization f ff (v i)
  refine ⟨K, inferInstance, r, (onEdge_bijective (ff x x)).injective ?_⟩
  change onZeroHom f.underlying _ = onZeroHom f.underlying _
  simp only [map_sum, e, h, map_unit]

def pullBiproduct {I : Type} [Fintype I] {y : I → S}
    (ff : f.underlying.FullyFaithful) (b : T.Biproduct (fun i => f.obj (y i)) (f.obj x)) :
    S.Biproduct y x where
  pieces i := (b.pieces i).lift ff
  disj i j e := (ff _ _).injective (by
    rw [map_zero, f.underlying.mapCohomology_mul]
    change f.underlying.mapCohomology ((f.underlying.mapCohomology.inv (ff ..)) _) ⋄
      f.underlying.mapCohomology ((f.underlying.mapCohomology.inv (ff ..)) _) = 0
    rw [Morita.CohomologyMap.apply_inv, Morita.CohomologyMap.apply_inv, b.disj i j e])
  total := (ff _ _).injective (by
    rw [map_sum, f.underlying.mapCohomology_one]
    refine Eq.trans (Finset.sum_congr rfl ?_) b.total
    intro i _
    rw [f.underlying.mapCohomology_mul]
    change f.underlying.mapCohomology ((f.underlying.mapCohomology.inv (ff ..)) _) ⋄
      f.underlying.mapCohomology ((f.underlying.mapCohomology.inv (ff ..)) _) = _
    rw [Morita.CohomologyMap.apply_inv, Morita.CohomologyMap.apply_inv])

variable {n : ℤ}

private lemma factors (hx : AdditiveClosure S.underlying P x) (z : S.cohomology x y)
    (h : ∀ i, P i → ∀ (u : ZeroHom S.underlying i x), z ⋄ u.1 = 0) : z = 0 :=
  (Morita.cohomComp_id z).symm.trans (hx.on_identity (fun w => z ⋄ w.1 = 0) (map_zero _)
    (fun _ _ a b => by rw [Submodule.coe_add, map_add, a, b, add_zero])
    (fun i p u v => by rw [val_zeroComp, ← Morita.cohomComp_assoc,h i p v,map_zero,LinearMap.zero_apply]))

lemma depth_in (hx : AdditiveClosure S.underlying P x)
    (h : ∀ i, P i → Morita.VanishesBelow (S.homComplex i y) n) : Morita.VanishesBelow
      (S.homComplex x y) n := by
  intro g l z hz
  exact factors hx z fun i p u => h i p l (by simpa using hz.mul u.gr)

lemma gap_in (hx : AdditiveClosure S.underlying P x)
    (h : ∀ i, P i → Morita.ConeBound n (f.underlying.mapCohomology (i := i) (i' := y))) :
    Morita.ConeBound n (f.underlying.mapCohomology (i := x) (i' := y)) where
  inj g l z hz e := factors hx z fun i p u =>
    (h i p).inj l (by simpa using hz.mul u.gr)
      (by rw [f.underlying.mapCohomology_mul, e, map_zero, LinearMap.zero_apply])
  surj := by
    intro g l z hz
    suffices ∃ v, Morita.Homogeneous g v ∧ f.underlying.mapCohomology v = z ⋄ f.underlying.mapCohomology
        (S.underlying.one x) by
      rwa [f.underlying.mapCohomology_one, Morita.cohomComp_id] at this
    refine hx.on_identity (fun w => ∃ v, Morita.Homogeneous g v ∧ f.underlying.mapCohomology v =
        z ⋄ f.underlying.mapCohomology w.1) ?_ ?_ ?_
    · exact ⟨0, .zero, by rw [Submodule.coe_zero, map_zero, map_zero, map_zero]⟩

    · rintro a b ⟨v, hv, e⟩ ⟨w, hw, d⟩
      exact ⟨v+w, Submodule.add_mem _ hv hw, by
        rw [Submodule.coe_add, map_add, map_add, map_add, e, d]⟩
    · intro i p a b
      obtain ⟨v, hv, e⟩ := (h i p).surj (y := z ⋄ f.underlying.mapCohomology b.1) l
        (by simpa using hz.mul (f.underlying.mapCohomology.map_degree b.gr))
      exact ⟨v ⋄ a.1, by simpa using hv.mul a.gr,
        by rw [val_zeroComp,f.underlying.mapCohomology_mul,f.underlying.mapCohomology_mul,e,Morita.cohomComp_assoc]⟩

lemma gap_out (hy : AdditiveClosure S.underlying P y)
    (h : ∀ i, P i → Morita.ConeBound n (f.underlying.mapCohomology (i := x) (i' := i))) :
    Morita.ConeBound n (f.underlying.mapCohomology (i := x) (i' := y)) where
  inj g l z hz e := by
    rw [← Morita.id_cohomComp z]
    refine hy.on_identity (fun w => w.1 ⋄ z = 0) ?_ ?_ ?_
    · rw [Submodule.coe_zero, map_zero, LinearMap.zero_apply]
    · intro a b e d; rw [Submodule.coe_add, map_add, LinearMap.add_apply, e, d, add_zero]
    · intro i p a b
      have w : a.1 ⋄ z = 0 :=
        (h i p).inj l (by simpa using a.gr.mul hz) (by rw [f.underlying.mapCohomology_mul, e, map_zero])
      rw [val_zeroComp, Morita.cohomComp_assoc, w, map_zero]
  surj := by
    intro g l z hz
    suffices ∃ v, Morita.Homogeneous g v ∧ f.underlying.mapCohomology v = f.underlying.mapCohomology
        (S.underlying.one y) ⋄ z by
      rwa [f.underlying.mapCohomology_one, Morita.id_cohomComp] at this
    refine hy.on_identity (fun w => ∃ v, Morita.Homogeneous g v ∧ f.underlying.mapCohomology v =
        f.underlying.mapCohomology w.1 ⋄ z) ?_ ?_ ?_
    · exact ⟨0,
          .zero, by rw [Submodule.coe_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply]⟩
    · rintro a b ⟨v, hv, e⟩ ⟨w, hw, d⟩
      exact ⟨v+w, Submodule.add_mem _ hv hw, by
        rw [Submodule.coe_add, map_add, map_add, map_add, e, d, LinearMap.add_apply]⟩
    · intro i p a b

      obtain ⟨v, hv, e⟩ := (h i p).surj (y := f.underlying.mapCohomology a.1 ⋄ z) l
        (by simpa using (f.underlying.mapCohomology.map_degree a.gr).mul hz)
      exact ⟨b.1 ⋄ v, by simpa using b.gr.mul hv,
        by rw [val_zeroComp,f.underlying.mapCohomology_mul,f.underlying.mapCohomology_mul,e,Morita.cohomComp_assoc]⟩

lemma section_exists (m : ScalarEnd S.underlying y) (r : RegularHom S.underlying x y)
    (c : ZeroHom S.underlying x y) (nz : c ≠ 0) :
    ∃ g, c ⬗ g = zeroId y := by
  obtain ⟨g, e⟩ := r c
  obtain ⟨a, t⟩ := m (c ⬗ g)
  have : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at t
    rw [← zeroHom_assoc, t, map_zero, LinearMap.zero_apply] at e
    exact nz e.symm
  exact ⟨a⁻¹ • g, by rw [map_smul, t, inv_smul_smul₀ this]⟩

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

section

variable {I : Type} {A : Morita.IndexedCategory I} {i j k : I} {M : Morita.LeftModule A}

abbrev ZeroClass (M : Morita.LeftModule A) (i : I) := ↥((M.c i ()).coh.G 0)

lemma ZeroClass.gr (x : ZeroClass M i) : Morita.Homogeneous 0 x.1 := x.2

def applyClass (x : ZeroClass M i) : ZeroHom A i j →ₗ[ℂ] ZeroClass M j :=
  onEdge (.atRight (M.pairLeft ..) x.gr)

lemma applyClass_mul (f : ZeroHom A j k) (g : ZeroHom A i j) (x : ZeroClass M i) :
    applyClass x (f ⬗ g) = applyClass (applyClass x g) f :=
  Subtype.ext (Morita.leftAction_assoc f.1 g.1 x.1)

end

section
variable {W E Z : Morita.BundledCategory}

set_option genInjectivity false in
structure EdgeRep (J : Binary W E Z) (M : Morita.LeftModule Z.underlying) (x : W) (y : E) where
  representingClass : ZeroClass M (J x y)
  represents (x' : W) :
    Function.Bijective fun f : ZeroHom W.underlying x x' => applyClass representingClass (mapLeft J y f)

namespace EdgeRep

variable {J : Binary W E Z} {M : Morita.LeftModule Z.underlying}
variable {x x' x'' : W} {y y' y'' : E}
variable (s : EdgeRep J M x y) (s' : EdgeRep J M x' y') (s'' : EdgeRep J M x'' y'')

def equiv (x' : W) : ZeroHom W.underlying x x' ≃ₗ[ℂ] ZeroClass M (J x' y) :=
  LinearEquiv.ofBijective ((applyClass s.representingClass).comp (mapLeft J y)) (s.represents x')

def face : ZeroHom E.underlying y' y →ₗ[ℂ] ZeroHom W.underlying x x' :=
  (s.equiv x').symm.toLinearMap.comp ((applyClass s'.representingClass).comp (mapRight J x'))

lemma face_eq (f : ZeroHom E.underlying y' y) :
    applyClass s.representingClass (mapLeft J y (s.face s' f)) = applyClass s'.representingClass
      (mapRight J x' f) :=
  (s.equiv x').apply_symm_apply _

lemma face_mul (f : ZeroHom E.underlying y' y) (g : ZeroHom E.underlying y'' y') :
    s.face s'' (f ⬗ g) = s'.face s'' g ⬗ s.face s' f := by
  apply (s.represents x'').injective
  dsimp only
  rw [mapLeft_mul, applyClass_mul, s.face_eq, s.face_eq, ← applyClass_mul,
    ← ob_cross, applyClass_mul, s'.face_eq, mapRight_mul, applyClass_mul]

lemma face_unit : s.face s (zeroId y) = zeroId x := by
  apply (s.represents x).injective
  dsimp only
  rw [s.face_eq, mapRight_unit, mapLeft_unit]

include s in
lemma opposite_addGeneratedBy {P : W → Prop} {Q : E → Prop}
    (cost : ∀ y', Q y' → ∃ x', P x' ∧ Nonempty (EdgeRep J M x' y'))
    (hy : AdditiveClosure E.underlying Q y) :
    AdditiveClosure W.underlying P x := by
  obtain ⟨K, t, v, h⟩ := hy
  choose z hz d using (fun k => cost _ (v k).mem)
  let r k := (d k).some
  refine ⟨K,t,fun k => ⟨z k,hz k,s.face (r k) (v k).second,(r k).face s (v k).first⟩,?_⟩
  rw [← s.face_unit, ← h, map_sum]
  exact Finset.sum_congr rfl (fun k _ => (s.face_mul (r k) s _ _).symm)

end EdgeRep
end

variable {P : Type} {T : Composition P} (V : RightAction T) (j : V.J) {p : P}

local notation "𝒜" => T.hom p p
local notation "ℋ" => V.module p

local notation "𝒵" => V.target j
local notation "π₂" => V.pairModules j
local notation "▽" => LeftAction.actLeft (V.leftAction j)

lemma west_unit {x x' : ℋ} (f : ZeroHom (ℋ).underlying x x') :
    mapLeft V.actRight (T.unit p) f = f :=
  Subtype.ext (V.actRight_unit f.1)

lemma west_LL (x : ℋ) (a : 𝒜) {b b' : 𝒜} (f : ZeroHom (𝒜).underlying b b') :
    mapRight V.actRight (V.actRight x a) f = mapRight V.actRight x (mapRight T.compose a f) := by
  refine Subtype.ext ?_
  rw [val_mapRight, val_mapRight, val_mapRight, Binary.L_apply, ← V.actRight.map_one]
  exact V.assoc _ _ _

lemma west_RL (x : ℋ) {a a' : 𝒜} (f : ZeroHom (𝒜).underlying a a') (b : 𝒜) :
    mapLeft V.actRight b (mapRight V.actRight x f) = mapRight V.actRight x
      (mapLeft T.compose b f) :=
  Subtype.ext (V.assoc ((ℋ).one x) f.1 ((𝒜).one b))

lemma west_RR {x x' : ℋ} (f : ZeroHom (ℋ).underlying x x') (a b : 𝒜) :
    mapLeft V.actRight b (mapLeft V.actRight a f) = mapLeft V.actRight (T.compose a b) f := by
  refine Subtype.ext ?_
  rw [val_mapLeft, val_mapLeft, val_mapLeft, Binary.R_apply, Binary.R_apply, Binary.R_apply,
    V.assoc, T.compose.map_one]

variable {a b : T.hom p p} (n : T.Duality a b)

def cup : ZeroHom (𝒜).underlying (T.unit p) (T.compose a b) := ⟨n.cup, n.cup_gr⟩

def cap : ZeroHom (𝒜).underlying (T.compose b a) (T.unit p) := ⟨n.cap, n.cap_gr⟩

lemma cup_then_cap :
    mapRight T.compose a (cap n) ⬗ mapLeft T.compose a (cup n) = zeroId a :=
  Subtype.ext n.forward

lemma cup_then_cap' :
    mapLeft T.compose b (cap n) ⬗ mapRight T.compose b (cup n) = zeroId b :=
  Subtype.ext n.backward

lemma west_turn (x x' : ℋ) :
    Function.Bijective fun f : ZeroHom (ℋ).underlying (V.actRight x a) x' =>
      mapLeft V.actRight b f ⬗ mapRight V.actRight x (cup n) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun g => mapRight V.actRight x' (cap n) ⬗ mapLeft V.actRight a g, ?_, ?_⟩
  · intro f
    dsimp only
    rw [mapLeft_mul, west_RR, west_RL V x (cup n) a,
      zeroHom_assoc_of (ob_cross V.actRight f (cap n)), west_unit, zeroHom_assoc, west_LL,
      ← mapRight_mul V.actRight x (mapRight T.compose a (cap n)) (mapLeft T.compose a (cup n)),
      cup_then_cap, mapRight_unit, zeroHom_unit]

  · intro g
    dsimp only
    rw [mapLeft_mul, west_RL V x' (cap n) b, west_RR V g, zeroHom_assoc,
      ← ob_cross V.actRight g (cup n), west_unit, west_LL,
      zeroHom_assoc_of (mapRight_mul V.actRight x' (mapLeft T.compose b (cap n)) (mapRight T.compose b (cup n))).symm, cup_then_cap',
      mapRight_unit, unit_zeroHom]

namespace EdgeRep
variable {x : V.module p} {y : (V.leftAction j).module p}
  {M : Morita.LeftModule (V.target j).underlying}

def insert (s : EdgeRep (π₂) M x y) :
    EdgeRep (π₂) M (V.actRight x a) ((▽) b y) where
  representingClass := applyClass s.representingClass (mapLeft (π₂) y (mapRight V.actRight x (cup n)))
  represents x' := by
    have h := (s.represents (V.actRight x' b)).comp (west_turn V n x x')
    refine (congrArg Function.Bijective ?_).mp h
    funext f
    rw [Function.comp_apply, mapLeft_mul, seam_right V j f b y, applyClass_mul]

end EdgeRep

variable {I : Type} {e : I → (V.leftAction j).module p} {i₀ : I}
variable {G : T.hom p p → Prop} {S : (V.leftAction j).module p → Prop}
variable {F : SimpleBlocks (V.leftAction j) G S}

/-- `AdditiveClosure` a family of marks. -/
abbrev AddGeneratedBy {X : Morita.BundledCategory} (m : I → X) (x : X) :=
  AdditiveClosure X.underlying (fun y => ∃ i, m i = y) x

lemma addGeneratedBy_index {X : Morita.BundledCategory} (m : I → X) (i : I) :
    AddGeneratedBy m (m i) :=
  AdditiveClosure.single ⟨i, rfl⟩

lemma EdgeEast.west
    (low : EdgeEast (V.leftAction j) e i₀ G S F)
    (w : I → ℋ) (cantus : ∀ i k, SemisimpleEdge (ℋ).underlying (w i) (w k))
    (M : Morita.LeftModule (𝒵).underlying)
    (spots : ∀ i, EdgeRep (π₂) M (w i) (e i)) :
    EdgeWest V G (AddGeneratedBy w) where
  semisimpleEdge _ _ hx hx' := SemisimpleEdge.additiveClosure hx hx' (by
    rintro _ _ ⟨i, rfl⟩ ⟨k, rfl⟩; exact cantus i k)
  act x hx a ha := by
    refine hx.image (i := x) (Q := fun y => ∃ i, w i = y) (V.actRight.right a).underlying ?_
    rintro _ ⟨i, rfl⟩
    refine (ha.trans low.duals).image (i := a) (Q := fun y => ∃ k, w k = y)
      (V.actRight.left (w i)).underlying ?_
    rintro _ ⟨b, ⟨n⟩, cost⟩

    exact (EdgeRep.insert V j n (spots i)).opposite_addGeneratedBy (by
      rintro _ ⟨k, rfl⟩
      exact ⟨w k, ⟨k, rfl⟩, ⟨spots k⟩⟩) (cost i)

end PageEstimates

end

end OAI.Geometry.ExoticSphere
