import OAI.CategoryTheory.BigradedDG.Morita.BiproductTriangles
import OAI.CategoryTheory.BigradedDG.Morita.PointedKernels
import OAI.CategoryTheory.DG.GraphBaseChange.GraphSquares
import OAI.Geometry.ExoticSphere.PageEstimates.EdgeBlocks
import OAI.Geometry.ExoticSphere.PageEstimates.EdgeBound

/-!
Generation and vanishing at the two edges of a separable pairing bound the cofiber of its diagonal
comparison.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function

section
variable {I : Type} {A : Morita.IndexedCategory I} {i j : I}
variable {P Q : Morita.LeftModule A}

def ofLeft (g : (P.underlying.left ()).Morphism (Q.underlying.left ())) :
    Morita.BimoduleMap P Q where
  underlying := {
    f := fun _ i => g.hom i
    left_natural := fun _ i j => g.naturality i j
    right_natural := fun _ _ i x a => by
      change g.hom i ((P.pairRight ..).e x a) = (Q.pairRight ..).e (g.hom i x) a
      erw [P.rscalar, Q.rscalar]
      exact map_smul (g.hom i).map (Morita.toScalar a) x
  }

abbrev corepresentable (A : Morita.IndexedCategory I) (i : I) : Morita.LeftModule A :=
  A.diagonal.resR (A.scalar i)

def yonedaMap {x : P.cohomology i ()} (gx : Morita.Homogeneous 0 x) :
    Morita.BimoduleMap (corepresentable A i) P :=
  ofLeft (Morita.Bimodule.colNT gx)

lemma yonedaMap_h {x : P.cohomology i ()} (gx : Morita.Homogeneous 0 x) (f : A.cohomHom i j) :
    (yonedaMap gx).toZigzag.cohomMap (i := j) (j := ()) f = f ▷ x := by
  erw [Morita.BimoduleMap.toZigzag_h]
  exact Morita.Bimodule.colNT_h gx j f

end

section
variable {S : Morita.BundledCategory} {K : Type} {w : K → S} {i : S}

lemma coreps (gen : S.Generates w) {P : Morita.LeftModule S.underlying} {x : P.cohomology i ()}
    (gx : Morita.Homogeneous 0 x)
    (marks : ∀ k, Bijective (fun f : S.cohomology i (w k) => f ▷ x))
    (j : S) :
    Bijective (fun f : S.cohomology i j => f ▷ x) := by
  rw [← funext (yonedaMap_h gx (j := j))]
  refine (gen.builtFrom j).testLeft (yonedaMap gx).toZigzag () ?_
  rintro _ ⟨k, rfl⟩
  rw [funext (yonedaMap_h gx (j := w k))]
  exact marks k

lemma coreps_arrow (gen : S.Generates w)
    {I : Type} {A : Morita.IndexedCategory I} {u : S → I} (F : Morita.QuasiFunctor S.underlying A u)
    {P : Morita.LeftModule A} {x : P.cohomology (u i) ()} (gx : Morita.Homogeneous 0 x)
    (marks : ∀ k, Bijective (fun f : S.cohomology i (w k) => F.mapCohomology f ▷ x))
    (j : S) :
    Bijective (fun f : S.cohomology i j => F.mapCohomology f ▷ x) := by
  have e (j : S) :
      Bijective (fun f : S.cohomology i j => F.mapCohomology f ▷ x) ↔
      Bijective (fun f : S.cohomology i j => f ▷ (F.mark i ⋈ x)) := by
    rw [← Bijective.of_comp_iff' (F.barPairing_bij P j ())]
    congr! 1
    funext f; rw [Function.comp_apply, ← Morita.barPairing_balance, F.lift_mark, Morita.barPairing_leftAction]
  exact (e j).mpr (coreps gen ((F.degree_mark i).barPairing_zero gx)
    (fun k => (e _).mp (marks k)) j)

end

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

variable {W E Z : Morita.BundledCategory}

lemma edgeRep_mark {K : Type} {w : K → W} (gen : W.Generates w)
    (J : Binary W E Z) (M : Morita.LeftModule Z.underlying) (x : W) (y : E)
    (pt : M.cohomology (J x y) ()) (gp : Morita.Homogeneous 0 pt)
    (h : ∀ k, Bijective (fun f : W.cohomology x (w k) => J.R y f ▷ pt)) :
    Nonempty (EdgeRep J M x y) := by
  refine ⟨⟨⟨pt, gp⟩, fun x' => onEdge_bijective (m :=
    (Morita.CohomologyMap.atRight (M.pairLeft _ (J x' y) _) gp).comp (J.R y)) ?_⟩⟩
  change Bijective (fun f : W.cohomology x x' => J.R y f ▷ pt)
  simp only [Binary.R_apply, ← J.right_h] at h ⊢
  exact coreps_arrow gen (J.right y).underlying gp h x'

open Pages Skein.EnhancedSewing

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {a : Page H R}

abbrev spread (J : Binary W E Z) (w : a.Label → W) (e : a.Label → E)
    (q : a.LabelPair) : Z :=
  J (w q.1) (e q.2)

set_option genInjectivity false in
structure GeneratingPairing (b : a.CornerData) (J : Binary W E Z)
    (w : a.Label → W) (e : a.Label → E) where
  left : Morita.QuasiFunctor a.generatorCategory.op W.underlying w
  leftFullyFaithful : left.FullyFaithful
  generates : W.Generates w
  pairedFunctor : Morita.QuasiFunctor b.corner Z.underlying (spread J w e)
  pairedFunctorFullyFaithful : pairedFunctor.FullyFaithful
  pairing (i k j : a.Label) (f : a.generatorCategory.op.cohomHom i k) :
    pairedFunctor.mapCohomology (b.pair.mapCohomology₂ f (a.generatorCategory.one j)) = J.R (e j) (left.mapCohomology f)

namespace GeneratingPairing
variable {b : a.CornerData} {J : Binary W E Z} {w : a.Label → W} {e : a.Label → E}
variable (o : GeneratingPairing b J w e)
include o

private lemma exists_edgeRep' (r : Morita.RightAdjoint o.pairedFunctor) :
    ∃ M : Morita.LeftModule Z.underlying, ∀ i, Nonempty (EdgeRep J M (w i) (e i)) := by
  let M := r.bimodule ⊚ b.diagonal.bimodule
  refine ⟨M, fun i => ?_⟩
  obtain ⟨x, gx, hx⟩ := diagonal_class b i
  refine edgeRep_mark o.generates J M _ _ (r.generator (i, i) ⋈ x)
    ((r.generator_gr _).barPairing_zero gx) ?_
  intro k
  refine (Bijective.of_comp_iff _ (o.leftFullyFaithful i k)).mp ?_
  refine (congrArg Bijective ?_).mpr (((r.generator_rep o.pairedFunctorFullyFaithful
          (k, i)).barPairing_bij b.diagonal.bimodule ()).comp (hx k))
  funext f
  unfold M
  rw [Function.comp_apply, ← o.pairing, Morita.barPairing_leftAction]
  erw [r.generator_turn (i := (i, i)) (j := (k, i)), Morita.barPairing_balance]
  rfl

lemma exists_edgeRep :
    ∃ M : Morita.LeftModule Z.underlying, ∀ i, Nonempty (EdgeRep J M (w i) (e i)) :=
  o.exists_edgeRep' o.pairedFunctor.rightAdjointData

lemma west_semisimpleEdge (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple)
    (i k : a.Label) :
    SemisimpleEdge W.underlying (w i) (w k) :=
  SemisimpleEdge.push o.left (o.leftFullyFaithful i k) (generatorCategory_semisimple s lines k i).op

lemma west_mono (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple) :
    ScalarEnd W.underlying (w a.empty) :=
  ScalarEnd.push o.left (onEdge_bijective (o.leftFullyFaithful _ _)).2 (empty_scalarEnd s lines)

lemma cofiberBound (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple)
    (all : ∀ i k j l : a.Label, SemisimpleEdge Z.underlying (J (w i) (e k)) (J (w j) (e l)))
    (mono : ScalarEnd Z.underlying (J (w a.empty) (e a.empty))) :
    b.diagonal.CofiberBound 0 :=
  cofiberBound_of_hasSemisimpleEdges b s lines (fun q q' =>
    SemisimpleEdge.pullFullyFaithful o.pairedFunctor o.pairedFunctorFullyFaithful (all q.1 q.2 q'.1 q'.2))
    (ScalarEnd.pull o.pairedFunctor (o.pairedFunctorFullyFaithful _ _).1 mono)

end GeneratingPairing

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

/-! ## Splitting coefficients -/

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

section
variable {I : Type} [Fintype I] {X Y : Cochain} {U V : I → Cochain}
variable {f : Morita.CohomologyMap X Y} (h : ∀ i, Morita.CohomologyMap (U i) (V i))

lemma zip_gap
    (p : ∀ i, Morita.CohomologyMap X (U i)) (q : ∀ i, Morita.CohomologyMap Y (V i))
    (s : ∀ i, Morita.CohomologyMap (U i) X) (t : ∀ i, Morita.CohomologyMap (V i) Y)
    (out : ∀ i x, q i (f x) = h i (p i x))
    (enter : ∀ i z, f (s i z) = t i (h i z))
    (src : ∀ x, ∑ i, s i (p i x) = x)
    (tgt : ∀ y, ∑ i, t i (q i y) = y)
    {n : ℤ} (g : ∀ i, Morita.ConeBound n (h i)) :
    Morita.ConeBound n f where
  inj := by
    intro _ l x hx z
    have a (i) : p i x = 0 :=
      (g i).inj l ((p i).map_degree hx) (by rw [← out, z, map_zero])
    rw [← src x]
    simp only [a, map_zero, Finset.sum_const_zero]
  surj := by
    intro _ l y hy
    choose x hx e using (fun i => (g i).surj l ((q i).map_degree hy))

    refine ⟨∑ i, s i (x i), Submodule.sum_mem _ (fun i _ => (s i).map_degree (hx i)), ?_⟩
    rw [map_sum]
    simp only [enter, e, tgt]

end

section
variable {K : Type} {A : Morita.IndexedCategory K} {i j k : K} {I : Type} [Fintype I] {z : I → K}

@[elab_without_expected_type]
def precompose (u : ZeroHom A i j) : Morita.CohomologyMap (A.homComplex j k) (A.homComplex i k) :=
  .atRight (A.compPair ..) u.gr

@[elab_without_expected_type]
def postcompose (u : ZeroHom A j k) : Morita.CohomologyMap (A.homComplex i j) (A.homComplex i k) :=
  .atLeft (A.compPair ..) u.gr

lemma precompose_sum (u : ∀ l, ZeroHom A j (z l)) (v : ∀ l, ZeroHom A (z l) j)
    (h : ∑ l, v l ⬗ u l = zeroId j)
    (f : A.cohomHom j k) :
    ∑ l, precompose (u l) (precompose (v l) f) = f := by
  convert! congrArg (fun w : ZeroHom A j j => f ⋄ w.1) h using 1
  · change ∑ l, (f ⋄ (v l).1) ⋄ (u l).1 = _
    rw [Submodule.coe_sum, map_sum]
    simp only [val_zeroComp, Morita.cohomComp_assoc]
  · exact (Morita.cohomComp_id f).symm

lemma postcompose_sum (u : ∀ l, ZeroHom A j (z l)) (v : ∀ l, ZeroHom A (z l) j)
    (h : ∑ l, v l ⬗ u l = zeroId j)
    (f : A.cohomHom k j) :
    ∑ l, postcompose (v l) (postcompose (u l) f) = f := by
  convert! congrArg (fun w : ZeroHom A j j => w.1 ⋄ f) h using 1
  · change ∑ l, (v l).1 ⋄ (u l).1 ⋄ f = _
    rw [Submodule.coe_sum, map_sum, LinearMap.sum_apply]
    simp only [val_zeroComp, Morita.cohomComp_assoc]
  · exact (Morita.id_cohomComp f).symm

end

variable {P : Type} {T : Composition P} (W : LeftAction T) {p : P}
variable {G : T.hom p p → Prop}

local notation "𝒜" => T.hom p p
local notation "ℰ" => W.module p

lemma representerMap_pre {x y : ℰ} {n a b : 𝒜} (σ : ZeroHom (ℰ).underlying (W.actLeft n x) y)
    (g : ZeroHom (𝒜).underlying a b)
    (f : (𝒜).cohomology b n) :
    representerMap W σ a (precompose g f) = precompose (mapLeft W.actLeft x g)
      (representerMap W σ b f) := by
  change σ.1 ⋄ W.actLeft.R x (f ⋄ g.1) = (σ.1 ⋄ W.actLeft.R x f) ⋄ _
  rw [W.actLeft.R_mul, Morita.cohomComp_assoc, val_mapLeft]

lemma mapLeft_composite {A X Z : Morita.BundledCategory} (m : Binary A X Z) (x : X)
    {G : A → Prop} {b : A} {I : Type} [Fintype I] {v : I → Factorization A.underlying G b b}
    (h : ∑ i, (v i).composite = zeroId b) :
    ∑ i, mapLeft m x (v i).second ⬗ mapLeft m x (v i).first = zeroId (m b x) := by
  unfold Factorization.composite at h
  simp only [← mapLeft_mul, ← map_sum, h, mapLeft_unit]

lemma representerMap_gap {x y : ℰ} {n : 𝒜} (σ : ZeroHom (ℰ).underlying (W.actLeft n x) y)
    (g : ∀ a, G a → Morita.ConeBound 1 (representerMap W σ a))
    {b} (hb : AdditiveClosure (𝒜).underlying G b) :
    Morita.ConeBound 1 (representerMap W σ b) := by
  obtain ⟨I, t, v, h⟩ := hb
  refine zip_gap (fun i => representerMap W σ (v i).atObj)
    (fun i => precompose (v i).second) (fun i => precompose (mapLeft W.actLeft x (v i).second))
    (fun i => precompose (v i).first) (fun i => precompose (mapLeft W.actLeft x (v i).first))
    (fun _ _ => (representerMap_pre W σ _ _).symm) (fun _ => representerMap_pre W σ _)
    (precompose_sum _ _ h) (precompose_sum _ _ (mapLeft_composite W.actLeft x h))
    (fun i => g _ (v i).mem)

lemma vanishingEdge_representsEdge (done : (𝒜).IsComplete) {x y : ℰ} (m : VanishingEdge W G x y) :
    RepresentsEdge W G x y := by
  obtain ⟨n, h⟩ := done.zero
  change (𝒜).underlying.one n = 0 at h
  refine ⟨n, ?_, 0, fun a ha => ⟨?_, ?_⟩⟩
  · exact ⟨Empty, inferInstance, Empty.elim, (Fintype.sum_empty _).trans
      (Subtype.ext h.symm)⟩
  · intro _ _ f _ _
    rw [← Morita.id_cohomComp f, h, map_zero, LinearMap.zero_apply]
  · intro _ l z hz
    exact ⟨0, Submodule.zero_mem _, (map_zero _).trans (m a ha l hz).symm⟩

/-- Naturality of the represented approximation. -/
lemma representerMap_out {x y z : ℰ} {n m : 𝒜}
    (σ : ZeroHom (ℰ).underlying (W.actLeft n x) z) (τ : ZeroHom (ℰ).underlying (W.actLeft m y) z)
    (u : ZeroHom (ℰ).underlying y x) (v : ZeroHom (𝒜).underlying n m)
    (h : σ ⬗ mapRight W.actLeft n u = τ ⬗ mapLeft W.actLeft y v)
    {a : 𝒜} (f : (𝒜).cohomology a n) :
    precompose (mapRight W.actLeft a u) (representerMap W σ a f) = representerMap W τ a
      (postcompose v f) := by
  have e : σ.1 ⋄ W.actLeft.L n u.1 = τ.1 ⋄ W.actLeft.R y v.1 :=
    congrArg Subtype.val h
  change (σ.1 ⋄ W.actLeft.R x f) ⋄ W.actLeft.L a u.1 = τ.1 ⋄ W.actLeft.R y (v.1 ⋄ f)
  rw [Morita.cohomComp_assoc, ← W.actLeft.cross f u.1 (.inr u.gr), ← Morita.cohomComp_assoc, e,
      Morita.cohomComp_assoc, W.actLeft.R_mul]

variable {I : Type} [Fintype I]

section
variable {S : Morita.BundledCategory} {x : S} {xi : I → S} (b : S.Biproduct xi x)

def projection (i : I) : ZeroHom S.underlying x (xi i) := ⟨_, (b.pieces i).deg_out⟩

def inclusion (i : I) : ZeroHom S.underlying (xi i) x := ⟨_, (b.pieces i).deg_inl⟩

lemma projection_summand (i : I) : projection b i ⬗ inclusion b i = zeroId (xi i) :=
  Subtype.ext (b.pieces i).id

lemma projection_cross {i j : I} (h : i ≠ j) : projection b i ⬗ inclusion b j = 0 :=
  Subtype.ext (b.disj _ _ h)

lemma summand_sum : ∑ i, inclusion b i ⬗ projection b i = zeroId x := by
  apply Subtype.ext; rw [Submodule.coe_sum]; exact b.total

include b in
lemma addClosure_bip {G : S → Prop} (h : ∀ i, AdditiveClosure S.underlying G (xi i)) :
    AdditiveClosure S.underlying G x := by
  have e : AdditiveClosure S.underlying (AdditiveClosure S.underlying G) x :=
    ⟨I, inferInstance, fun i => ⟨_, h i, projection b i, inclusion b i⟩, summand_sum b⟩
  exact e.trans (fun _ r => r)

end

section

variable {A X Z : Morita.BundledCategory} (m : Binary A X Z) {x : X} {n : A} {y : Z}
variable {xs : I → X} {ns : I → A} (b : X.Biproduct xs x) (d : A.Biproduct ns n)
variable (σ : ∀ i, ZeroHom Z.underlying (m (ns i) (xs i)) y)

def sumOfActions : ZeroHom Z.underlying (m n x) y :=
  ∑ i, σ i ⬗ mapLeft m (xs i) (projection d i) ⬗ mapRight m n (projection b i)

lemma sumOfActions_out (i : I) :
    sumOfActions m b d σ ⬗ mapRight m n (inclusion b i) =
      σ i ⬗ mapLeft m (xs i) (projection d i) := by
  classical
  unfold sumOfActions
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [zeroHom_assoc, zeroHom_assoc, ← mapRight_mul, projection_summand, mapRight_unit,
        zeroHom_unit]
  · intro j _ ne
    rw [zeroHom_assoc, zeroHom_assoc, ← mapRight_mul, projection_cross _ ne, map_zero, map_zero,
        map_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma sumOfActions_in (i : I) :
    σ i ⬗ mapRight m (ns i) (projection b i) = sumOfActions m b d σ ⬗ mapLeft m x
      (inclusion d i) := by
  classical
  unfold sumOfActions
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i]
  · rw [← ob_cross, zeroHom_assoc, zeroHom_assoc, ← mapLeft_mul, projection_summand, mapLeft_unit,
        zeroHom_unit]
  · intro j _ ne
    rw [← ob_cross, zeroHom_assoc, zeroHom_assoc, ← mapLeft_mul, projection_cross _ ne, map_zero,
        map_zero, map_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma mapRight_summand (a : A) :
    ∑ i, mapRight m a (inclusion b i) ⬗ mapRight m a (projection b i) = zeroId (m a x) := by
  simp only [← mapRight_mul, ← map_sum, summand_sum, mapRight_unit]

end

lemma sumOfActions_gap
    {x y : ℰ} {xs : I → ℰ} {n : 𝒜} {ns : I → 𝒜}
    (b : (ℰ).Biproduct xs x) (d : (𝒜).Biproduct ns n)
    (σ : ∀ i, ZeroHom (ℰ).underlying (W.actLeft (ns i) (xs i)) y)
    (a : 𝒜)
    (h : ∀ i, Morita.ConeBound 1 (representerMap W (σ i) a)) :
    Morita.ConeBound 1 (representerMap W (sumOfActions W.actLeft b d σ) a) :=
  zip_gap (fun i => representerMap W (σ i) a)
    (fun i => postcompose (projection d i)) (fun i => precompose (mapRight W.actLeft a
          (inclusion b i)))
    (fun i => postcompose (inclusion d i)) (fun i => precompose (mapRight W.actLeft a
          (projection b i)))
    (fun i => representerMap_out W _ _ _ _ (sumOfActions_out W.actLeft b d σ i))
    (fun i _ => (representerMap_out W _ _ _ _ (sumOfActions_in W.actLeft b d σ i) _).symm)
    (postcompose_sum _ _ (summand_sum d))
    (precompose_sum _ _ (mapRight_summand W.actLeft b a)) h

lemma representsEdge_sum
    (done : (𝒜).IsComplete) {x y : ℰ} {xs : I → ℰ}
    (b : (ℰ).Biproduct xs x) (h : ∀ i, RepresentsEdge W G (xs i) y) :
    RepresentsEdge W G x y := by
  unfold RepresentsEdge at h
  choose ns hn sig hs using h
  obtain ⟨n, ⟨d⟩⟩ := done.biproduct ns
  exact ⟨n, addClosure_bip d hn, sumOfActions W.actLeft b d sig,
    fun a ha => sumOfActions_gap W b d sig a (fun i => hs i a ha)⟩

lemma representsEdge_finiteSum (done : (𝒜).IsComplete)
    {S : ℰ → Prop} (F : SimpleBlocks W G S)
    {x} (c : FiniteSum (ℰ) S x) (k : F.BlockIndex) :
    RepresentsEdge W G x (F.generator k) := by
  obtain ⟨_, _, _, s, ⟨b⟩⟩ := c
  exact representsEdge_sum W done b (fun i =>
    (F.coeff _ k (s i)).elim (vanishingEdge_representsEdge W done) id)

end PageEstimates

/-! ## `CofiberBound` using marked squares -/

namespace PageEstimates
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

variable {P : Type} {T : Composition P} (V : RightAction T) (j : V.J) {p : P}

local notation "𝒜" => T.hom p p
local notation "ℋ" => V.module p
local notation "ℰ" => LeftAction.module (V.leftAction j) p

local notation "π₂" => RightAction.pairModules V j

def HasBubbleSpans (x' : ℋ) (y : ℰ) : Prop :=
  ∀ G : 𝒜 → Prop,
    (𝒜).Generates (Subtype.val (p := G)) →
    (∀ a b, G a → G b → SemisimpleEdge (𝒜).underlying a b) →
    ∀ x y',
    (∀ a, AdditiveClosure (𝒜).underlying G a → FinitePositiveEdge
        ((ℋ).homComplex x (V.actRight x' a))) →
    RepresentsEdge (V.leftAction j) G y y' →
    BubbleSpan V j G x x' y y'

open Pages Skein.EnhancedSewing

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {a : Page H R}
variable {w : a.Label → V.module p} {e : a.Label → (V.leftAction j).module p}

theorem GeneratingPairing.diag_cofiberBound
    {b : a.CornerData} (s : a.GeneratorLaws) (lines : a.category.PositiveGenerators a.simple)
    (o : GeneratingPairing b (π₂) w e)
    (done : (𝒜).IsComplete)
    (east : HasEastBlocks (V.leftAction j) e a.empty)
    (vast : ∀ i k, HasBubbleSpans V j (w i) (e k)) :
    b.diagonal.CofiberBound 0 := by
  obtain ⟨G, S, F, l⟩ := east
  obtain ⟨M, m⟩ := o.exists_edgeRep
  have west : EdgeWest V G (AddGeneratedBy w) :=
    l.west V j w (o.west_semisimpleEdge s lines) M (fun i => (m i).some)
  have sw : ∀ x x', AddGeneratedBy w x → AddGeneratedBy w x' → ∀ k r,
      BubbleSpan V j G x x' (F.generator k) (F.generator r) := by
    intro x x' hx hx' k r
    refine BubbleSpan.of_post_addClosure hx' ?_
    rintro _ ⟨i, rfl⟩
    refine BubbleSpan.of_pre_addClosure (l.generators k) ?_
    rintro _ ⟨c, t, rfl⟩
    exact vast i t G l.generates l.actingEdge x _ (fun a ha =>
      (west.semisimpleEdge _ _ hx (west.act _ (addGeneratedBy_index w i) a ha)).pre)
      (representsEdge_finiteSum (V.leftAction j) done F c r)
  refine o.cofiberBound s lines (fun i k i' k' =>
    F.semisimpleEdge_joint west sw (addGeneratedBy_index w i) (addGeneratedBy_index w i') (l.generatedByAction k) (l.generatedByAction k')) ?_
  exact (F.mono_joint sw (addGeneratedBy_index w a.empty) (o.west_mono s lines)).of_iso
    (l.vac.some.map ((π₂).left (w a.empty)).underlying)

end PageEstimates

/-! ## A bar estimate for a corner -/

namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {A X Y : Morita.BundledCategory}
variable {d : ℤ}

lemma HasSemisimpleEdges.barPairingBound_mod (c : HasSemisimpleEdges A.underlying)
    (P : Morita.RightModule A.underlying) (Q : Morita.LeftModule A.underlying)
    (n : A) {v : P.cohomology () n} (gv : Morita.Homogeneous 0 v)
    (east : ∀ a : A, Morita.ConeBound d (Morita.CohomologyMap.atLeft (P.pairRight () n a) gv))
    (west : ∀ a : A, Morita.VanishesBelow (Q.c a ()) 0) :
    Morita.ConeBound d (Morita.CohomologyMap.atLeft (P.insertPair Q () n ()) gv) := by
  have west' : Q.VanishesBelow 0 := fun a _ => west a
  have : ∃ f : Morita.BimoduleMap (A.yoneda n) P, f.evalClass = v :=
    ⟨_, (Morita.BimoduleMap.evalClass_fromYoneda gv.representative.degree gv.representative.closed).trans gv.representative.class_eq⟩
  obtain ⟨f, h⟩ := this
  have low : f.cone.VanishesBelow d := by
    apply f.depth_cone
    intro z
    rw [show z = () by cases z; rfl]
    intro a
    refine (congrArg (Morita.ConeBound d) ?_).mpr (east a)
    apply DFunLike.ext
    intro w
    change f.mapCohomology (i := ()) (j := a) w = v ◁ w
    rw [← h]
    exact (f.evalClass_app _).symm
  refine (Morita.ConeBound.of_bij ((A.underlying.unit n).pull_bij Q () ())).post
    (f.append_gap Q ((c.rel west').apply_zero low) () ()) ?_
  intro w
  change (f.append Q).mapCohomology (show (A.yoneda n ⊚ Q).cohomology ()
      () from (A.underlying.unit n).mark () ⋈ w) = v ⋈ w
  rw [Morita.BimoduleMap.append_barPairing]
  -- Resulting head is image of identity (=value).
  have e : f.mapCohomology ((A.underlying.unit n).mark ()) = v := h
  rw [e]

lemma HasSemisimpleEdges.barPairingBound (c : HasSemisimpleEdges A.underlying)
    (P : Morita.Bimodule Y.underlying A.underlying) (Q : Morita.Bimodule A.underlying X.underlying)
    (n : A) (x : X) (y : Y)
    {v : P.cohomology y n} (gv : Morita.Homogeneous 0 v)
    (east : ∀ a, Morita.ConeBound d (Morita.CohomologyMap.atLeft (P.pairRight y n a) gv))
    (west : ∀ a, Morita.VanishesBelow (Q.c a x) 0) :
    Morita.ConeBound d (Morita.CohomologyMap.atLeft (P.insertPair Q y n x) gv) :=
  c.barPairingBound_mod (P.resL (Y.underlying.scalar y)) (Q.resR (X.underlying.scalar x))
    n (v := v) gv east west

lemma HasSemisimpleEdges.cofiberBound_of_quasiIso {K I J : Type} {D : Morita.IndexedCategory K}
    {W : Morita.IndexedCategory I} {E : Morita.IndexedCategory J}
    (c : HasSemisimpleEdges D) (P : Morita.Bimodule E D) (Q : Morita.Bimodule D W)
    (R : Morita.Bimodule E W) (m : Morita.BimoduleMap (P ⊚ Q) R) (q : m.QuasiIso)
    (n : K) (x : I) (y : J)
    {v : P.cohomology y n} (gv : Morita.Homogeneous 0 v)
    (east : ∀ a, Morita.ConeBound d (Morita.CohomologyMap.atLeft (P.pairRight y n a) gv))
    (west : ∀ a, Morita.VanishesBelow (Q.c a x) 0)
    (p : Morita.CohomologyMap (Q.c n x) (R.c y x))
    (hp : ∀ f, m.mapCohomology (v ⋈ f) = p f) :
    Morita.ConeBound d p :=
  (HasSemisimpleEdges.barPairingBound (A := D.bundled) (X := W.bundled)
      (Y := E.bundled) c P Q n x y gv east west).post (Morita.ConeBound.of_bij (m.bij q y x)) hp

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GraphBaseChange

variable {Z : Morita.BundledCategory} {s : A.dgCategory ⟶ X.dgCategory}
  {t : A.dgCategory ⟶ Y.dgCategory}
variable {i : X.dgCategory ⟶ Z.dgCategory} {j : Y.dgCategory ⟶ Z.dgCategory}
variable {a : A} {x : X} {y : Y}

/-- Action map on east coefficient. -/
def postcomposeMap (t : A.dgCategory ⟶ Y.dgCategory) (σ : ZeroHom Y.underlying (t.obj a) y)
    (b : A) :
    Morita.CohomologyMap (A.homComplex b a) (Y.homComplex (t.obj b) y) :=
  (Morita.CohomologyMap.atLeft (Y.underlying.compPair ..) σ.gr).comp (.ofMap (t.map b a))

private lemma graphBimodule_eval (t : A.dgCategory ⟶ Y.dgCategory)
    (σ : ZeroHom Y.underlying (t.obj a) y) (b : A) :
    Morita.CohomologyMap.atLeft ((cograph t).pairRight y a b) σ.gr = postcomposeMap t σ b := by
  apply DFunLike.ext
  intro f
  change (cograph t).rightAction σ.1 f = σ.1 ⋄ mapH (t.map b a) f
  obtain ⟨e, _⟩ := σ
  obtain ⟨_, _, rfl⟩ := (Y.homComplex (t.obj a) y).surj e
  obtain ⟨_, _, rfl⟩ := (A.homComplex b a).surj f
  rfl

private lemma snap_eval {k : A.dgCategory ⟶ Z.dgCategory} (e : s ≫ i = k)
    (f : X.cohomology x (s.obj a)) :
    (graphMap e).mapCohomology (i := a) (j := x) f =
      Z.underlying.mul (transportId Z.dgCategory (object_eq e a)) (mapH (i.map x (s.obj a)) f) := by
  cases e
  exact (Morita.id_cohomComp (A := Z.underlying) _).symm

variable (w : s ≫ i = t ≫ j)

lemma bar_eval (v : Y.cohomology (t.obj a) y) (f : X.cohomology x (s.obj a)) :
    (barMap w).mapCohomology (i := y) (j := x)
      (Morita.barPairing (P := cograph t) (Q := graphModule s) (j := a) v f) =
      Z.underlying.mul (mapH (j.map (t.obj a) y) v)
        (Z.underlying.mul (transportId Z.dgCategory (object_eq w a))
            (mapH (i.map x (s.obj a)) f)) := by
  rw [← snap_eval w f]
  obtain ⟨_, _, rfl⟩ := (Y.homComplex (t.obj a) y).surj v
  obtain ⟨_, _, rfl⟩ := (X.homComplex x (s.obj a)).surj f
  exact Cochain.cl_congr _ (barMap_app w y a x _ _)

lemma cofiberBound_of_BC (q : (barMap w).QuasiIso) (c : HasSemisimpleEdges A.underlying)
    (σ : ZeroHom Y.underlying (t.obj a) y)
    (east : ∀ b, Morita.ConeBound d (postcomposeMap t σ b))
    (west : ∀ b, Morita.VanishesBelow (X.homComplex x (s.obj b)) 0)
    (p : Morita.CohomologyMap (X.homComplex x (s.obj a)) (Z.homComplex (i.obj x) (j.obj y)))
    (hp : ∀ f, Z.underlying.mul (mapH (j.map (t.obj a) y) σ.1)
        (Z.underlying.mul (transportId Z.dgCategory (object_eq w a)) (mapH (i.map x (s.obj a)) f)) = p f) :
    Morita.ConeBound d p := by
  refine HasSemisimpleEdges.cofiberBound_of_quasiIso (D := Morita.IndexedCategory.ofCategory
      A.dgCategory) (W := Morita.IndexedCategory.ofCategory X.dgCategory)
    (E := Morita.IndexedCategory.ofCategory Y.dgCategory) c
    (cograph t) (graphModule s) (restrictedDiag j i) (barMap w) q a x y (v := σ.1) σ.gr
    (fun b => (congrArg (Morita.ConeBound d) (graphBimodule_eval t σ b)).mpr (east b)) west p ?_
  intro f
  exact (bar_eval (A := A) (X := X) (Y := Y) (Z := Z) (a := a) (x := x) (y := y) w σ.1 f).trans
    (hp f)

end PageEstimates

end

end OAI.Geometry.ExoticSphere
