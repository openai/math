import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Equiv
import OAI.AlgebraicTopology.AugmentedSemisimplicialSet
import OAI.Analysis.FunctionSimplex

/-!
A singular simplex with n vertices lies in degree n − 1 of the augmented complex. The prism operator
gives homotopy invariance, and iterated barycentric subdivision gives small chains.
-/

/-!
## Singular homology

All spaces, coefficients in any commutative ring, unnormalized singular chains (finite).
-/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Set Function _root_.Topology TopologicalSpace NatChainComplex NatChainComplex.Subcomplex
  AugmentedSemisimplicialSet
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {n m l : ℕ}

abbrev Δ (n) := ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin n))

abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Δ n, X)

abbrev vertex : Fin n → Δ n := Analysis.FunctionSimplex.stdSimplex.vertex

def lift (f : Fin n → Fin m) : Simplex (Δ m) n :=
  ⟨Analysis.FunctionSimplex.stdSimplex.map f, Analysis.FunctionSimplex.stdSimplex.continuous_map _⟩

lemma lift_vertex (f : Fin n→ Fin m) (i) : lift f (vertex i) = vertex (f i) :=
  Analysis.FunctionSimplex.stdSimplex.map_vertex _ _

lemma lift_comp (f : Fin n → Fin m) (g : Fin m→ Fin l) : (lift g).comp (lift f) = lift (g ∘ f) :=
  ContinuousMap.ext fun x => Analysis.FunctionSimplex.stdSimplex.map_comp_apply _ _ x

abbrev skip (i : Fin (n+1)) := lift i.succAbove

@[implicit_reducible] def singular (X : Type v) [TopologicalSpace X] :
    AugmentedSemisimplicialSet.{v} where
  C := Simplex X
  face i x := x.comp (skip i)
  face_face i j x := by
    change (x.comp (lift _)).comp (lift _) = (x.comp (lift _)).comp (lift _)
    rw [ContinuousMap.comp_assoc, lift_comp, ContinuousMap.comp_assoc, lift_comp]; congr 2; funext w; exact Fin.succAbove_succAbove_succAbove_predAbove ..

abbrev chain (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] := (singular X).chain k

abbrev Chains (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
  (SingularHomology.chain k X).M n

abbrev ReducedGroup (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
  (SingularHomology.chain k X).H n

abbrev basisChain (x : Simplex X n) : Chains k X n := generator x

abbrev d' (x : Chains k X (n+1)) : Chains k X n := (SingularHomology.chain k X).d x

lemma d_basisChain (x : Simplex X (n+1)) :
    (SingularHomology.chain k X).d (basisChain x) = ∑ i : Fin (n+1), (-1 : k) ^ (i : ℕ) • basisChain
      (x.comp (skip i)) :=
  d_generator _

variable {R : Type w} [AddCommGroup R] [Module k R]

abbrev linearExtension (f : Simplex X n → R) : Chains k X n →ₗ[k] R := free f

lemma linearExtension_basisChain (f : Simplex X n → R) (x : Simplex X n) :
    (linearExtension f : Chains k X n →ₗ[k] R) (basisChain x) = f x :=
  free_generator ..

lemma ext_basisChain {f g : Chains k X n →ₗ[k] R} (h : ∀ x : Simplex X n, f (basisChain x) =
      g (basisChain x)) :
    f = g :=
  ext_generator h

variable (f : C(X, Y))

def pushforward : (SingularHomology.chain k X).Hom (SingularHomology.chain k Y) :=
  map (fun _ _ (x : Simplex X _) => ContinuousMap.comp_assoc f x _) (f := fun _ x => f.comp x)

theorem pushforward_basisChain (x : Simplex X n) :
    (pushforward (k := k) f).f (basisChain x) = basisChain (f.comp x) := by
  change linearExtension (fun y => (basisChain (f.comp y) : Chains k Y n)) (basisChain x) = _; rw [linearExtension_basisChain]

lemma pushforward_id : pushforward (k := k) (ContinuousMap.id X) = Hom.id _ := by
  apply Hom.ext; intro n; apply LinearMap.congr_fun (ext_basisChain ?_); intro x; rw [pushforward_basisChain]; rfl

lemma pushforward_comp (g : C(Y, Z)) :
    (pushforward f (k := k)).trans (pushforward g) = pushforward (g.comp f) := by
  apply Hom.ext; intro n; apply LinearMap.congr_fun (ext_basisChain ?_); intro x; change (pushforward g).f ((pushforward f).f _) = _; rw [pushforward_basisChain, pushforward_basisChain, pushforward_basisChain, ContinuousMap.comp_assoc]

def ordinary (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] :
    NatChainComplex.{u, max u v} k :=
  { M := fun n => Chains k X (n+1), d := (SingularHomology.chain k X).d, d_d := (SingularHomology.chain k X).d_d }

abbrev homology (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] := (ordinary k X).H

instance : IsEmpty (Δ 0) := by rw [Δ,Analysis.FunctionSimplex.stdSimplex_of_isEmpty_index]; infer_instance
-- Vertices suffice at 0,1.
instance : Inhabited (Simplex X 0) := ⟨⟨isEmptyElim, (by fun_prop)⟩⟩

instance : Subsingleton (Simplex X 0) := ⟨fun _ _ => ContinuousMap.ext fun x => isEmptyElim x⟩

end

end OAI.AlgebraicTopology.SingularHomology

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Set Function _root_.Topology TopologicalSpace NatChainComplex NatChainComplex.Subcomplex
  AugmentedSemisimplicialSet
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {A B A' : Set X} {D : Set Y}
variable {n m : ℕ}

def HasImageIn (A : Set X) (x : Simplex X n) := ∀ v, x v ∈ A

lemma hasImageIn_comp {x : Simplex X n} (p : HasImageIn A x) (y : Simplex (Δ n) m) :
    HasImageIn A (x.comp y) :=
  fun v => p (y v)

def subspaceChains (k : Type u) [CommRing k] (A : Set X) :
    Subcomplex (SingularHomology.chain k X) :=
  supportedSubcomplex (fun _ => {x | HasImageIn A x}) (fun _ _ _ h => hasImageIn_comp h _)

abbrev SupportedOn (A : Set X) (x : Chains k X n) := x ∈ (subspaceChains k A).S

variable {x y : Chains k X n}

lemma supportedOn_iff (A : Set X) (x : Chains k X n) :
    SupportedOn A x ↔ ∀ σ ∈ (x : (singular X).Ch k n).support, HasImageIn A σ :=
  mem_supported_iff ..

lemma supportedOn_univ (x : Chains k X n) : SupportedOn Set.univ x :=
  (supportedOn_iff ..).mpr fun _ _ _ => mem_univ _

lemma subspaceChains_mono (w : A ⊆ B) : IsSubcomplexOf (subspaceChains k A) (subspaceChains k B) :=
  fun _ => supported_mono _ _ (fun _ h v => w (h v))

lemma subspaceChains_inter :
    subspaceChains k (A∩B) = (subspaceChains k A).inter (subspaceChains k B) := by
  apply Subcomplex.ext; intro n
  ext x : 1
  change SupportedOn _ x ↔ SupportedOn _ x ∧ SupportedOn _ x
  exact ⟨fun h => ⟨subspaceChains_mono inter_subset_left n h,
        subspaceChains_mono inter_subset_right n h⟩, fun ⟨h, w⟩ =>
    (supportedOn_iff ..).mpr fun y hy v => ⟨(supportedOn_iff ..).mp h y hy v, (supportedOn_iff ..).mp w y hy v⟩⟩

lemma supportedOn_inter : SupportedOn A x → SupportedOn B x → SupportedOn (A∩B) x := by
  intro h w; rw [SupportedOn, subspaceChains_inter]; exact ⟨h, w⟩

lemma SupportedOn.basis {u : Simplex X n} (p : HasImageIn A u) :
    SupportedOn (k := k) A (basisChain u) :=
  generator_mem_supported _ p

lemma SupportedOn.mono (p : SupportedOn A x) (w : A ⊆ B) : SupportedOn B x :=
  subspaceChains_mono w n p

lemma SupportedOn.add (p : SupportedOn A x) (w : SupportedOn A y) : SupportedOn A (x+y) :=
  (subspaceChains k A).S.add_mem p w

lemma SupportedOn.sub (p : SupportedOn A x) (w : SupportedOn A y) : SupportedOn A (x-y) :=
  (subspaceChains k A).S.sub_mem p w

lemma SupportedOn.zero : SupportedOn A (0 : Chains k X n) := (subspaceChains k A).S.zero_mem

lemma SupportedOn.δ {x : Chains k X (n+1)} (p : SupportedOn A x) :
    SupportedOn A ((SingularHomology.chain k X).d x) :=
  (subspaceChains k A).d_mem p

lemma supportedOn_degree_zero (x : Chains k X 0) : SupportedOn A x :=
  (supportedOn_iff ..).mpr fun _ _ v => isEmptyElim v

lemma supportedOn_empty_iff (x : Chains k X (n+1)) : SupportedOn ∅ x ↔ x = 0 := by
  refine ⟨fun p => ?_, fun h => h.symm ▸ SupportedOn.zero⟩
  apply Finsupp.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro z hz
  exact (supportedOn_iff ..).mp p z hz (vertex 0)

variable (A)

lemma subspaceChains_le {L : Submodule k (Chains k X n)} (h : ∀ x, HasImageIn A x → basisChain x ∈
      L) :
    (subspaceChains k A).S ≤ L :=
  supported_le (k := k) _ h

variable {A}

variable (f : C(X, Y))

lemma supportedOn_range (x : Chains k X n) : SupportedOn (Set.range f) ((pushforward f).f x) := by
  apply range_le_of_generators (f := (pushforward (k := k) f).f)
    (L := (subspaceChains k (Set.range f)).S) ?_ x
  intro x; change SupportedOn _ ((pushforward f).f (basisChain x) : Chains k Y n); rw [pushforward_basisChain]; exact SupportedOn.basis fun _ => mem_range_self _

lemma pushforward_mapsInto (w : MapsTo f A D) :
    MapsInto (subspaceChains k A) (subspaceChains k D) (pushforward f) := by
  intro n; apply subspaceChains_le A; intro x hx; rw [Submodule.mem_comap, pushforward_basisChain]; exact SupportedOn.basis fun v => w (hx v)

-- Inclusion from subspace.

def subtypeInclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma range_of_embedding (w : IsEmbedding f) :
    LinearMap.range ((pushforward f).f : Chains k X n →ₗ[k] Chains k Y n) =
      (subspaceChains k (Set.range f)).S := by
  refine le_antisymm ?_ (subspaceChains_le _ ?_)
  · rintro _ ⟨x, rfl⟩; exact supportedOn_range _ x
  intro y hy
  choose a ha using hy
  have hb : Continuous a := w.continuous_iff.mpr (by rw [show (f ∘ a) = (y:Δ n→Y) from funext ha]; exact y.continuous)
  refine ⟨basisChain (show Simplex X n from ⟨a, hb⟩), ?_⟩
  rw [pushforward_basisChain]; exact congrArg _ (ContinuousMap.ext ha)

lemma pushforward_injective (F : Function.Injective f) :
    Function.Injective ((pushforward f).f : Chains k X n →ₗ[k] Chains k Y n) := by
  let l : Chains k X n →ₗ[k] Chains k Y n :=
    Finsupp.lmapDomain k k (fun x : Simplex X n => f.comp x)
  have hl : l = (pushforward f).f := ext_basisChain fun x => by
    rw [pushforward_basisChain]; apply Finsupp.mapDomain_single (b := (1 : k))
  rw [←hl]
  exact Finsupp.mapDomain_injective (f := fun x : Simplex X n => f.comp x)
    (fun _ _ h => ContinuousMap.ext fun t => F (DFunLike.congr_fun h t))

lemma range_pushforward_subtype (A : Set X) :
    LinearMap.range ((pushforward (subtypeInclusion A)).f : Chains k A n →ₗ[k] Chains k X n) =
      (subspaceChains k A).S := by
  rw [range_of_embedding (k := k) _ IsEmbedding.subtypeVal, show Set.range (subtypeInclusion A) =
      A from Subtype.range_val]

variable (A)

def subspaceMap : Hom (SingularHomology.chain k A) (subspaceChains k A).obj :=
  ⟨((pushforward (subtypeInclusion A)).f).codRestrict _ fun x => by rw [← range_pushforward_subtype]; exact LinearMap.mem_range_self _ _,
    fun x => Subtype.ext ((pushforward _).comm x)⟩

lemma subspaceMap_bijective : ∀ n, Bijective (@(subspaceMap (k := k) A).f n) := by
  intro n; refine ⟨fun x y h => pushforward_injective _ (show Injective (subtypeInclusion A) from Subtype.val_injective) ?_, fun y => ?_⟩
  · exact congrArg Subtype.val h
  have h := show y.1 ∈ LinearMap.range ((pushforward (subtypeInclusion A)).f : Chains k A n →ₗ[k] Chains k X n) from (range_pushforward_subtype A).ge y.2; obtain ⟨x, hx⟩ := h; exact ⟨x, Subtype.ext hx⟩

lemma subspaceMap_quasiIso : (subspaceMap A (k := k)).QuasiIso :=
  Hom.quasiIso_of_bijective _ (subspaceMap_bijective _)

lemma shortExact_pair :
    ShortExact (pushforward (k := k) (subtypeInclusion A)) (subspaceChains k A).proj := by
  refine ⟨fun n => pushforward_injective _ (show Injective
        (subtypeInclusion A) from Subtype.val_injective), (subspaceChains k A).shortExact.surj,
      fun n x => ?_⟩
  rw [(subspaceChains k A).proj_eq_zero, ← range_pushforward_subtype]; exact Iff.rfl

end

end OAI.AlgebraicTopology.SingularHomology

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open Function Set _root_.Topology TopologicalSpace NatChainComplex AugmentedSemisimplicialSet
  AugmentedSemisimplicialSet.Tuple
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {n m : ℕ}

structure SimplexInterpolation (X : Type v) [TopologicalSpace X] where
  interpolate : ∀ {n}, (Fin n → X) → Simplex X n
  map_vertex : ∀ {n} (a) (i : Fin n), interpolate a (vertex i) = a i
  map_face : ∀ {n} a (i : Fin (n+1)), (interpolate a).comp (skip i) = interpolate (deleteVertex i a)
  const : ∀ {n} (x : X) (w : Δ n), interpolate (fun _ => x) w = x

namespace SimplexInterpolation
variable (A : SimplexInterpolation X) (B : SimplexInterpolation Y)

def Preserves (f : X → Y) := ∀ n (a : Fin n → X) w, f (A.interpolate a w) = B.interpolate (f ∘ a) w

def realize : (tupleChains k X).Hom (SingularHomology.chain k X) :=
  map (f := fun _ => A.interpolate) (fun _ i x => A.map_face x i)

lemma realize_generator (a : Fin n → X) :
    A.realize.f (Tuple.tupleChain a) = (basisChain (A.interpolate a) : Chains k X n) := by
  change free (A := Tuple X) (fun a => (basisChain (A.interpolate a) : Chains k X n))
    (Tuple.tupleChain a) = _
  exact free_generator ..

variable {A B}

lemma realize_natural {f : C(X, Y)} (p : Preserves A B f) (x : (tupleChains k X).M n) :
    (pushforward f).f (A.realize.f x) = B.realize.f ((push f).f x) := by
  refine DFunLike.congr_fun (show (pushforward f).f ∘ₗ A.realize.f = B.realize.f ∘ₗ (push f).f
      (n := n) (k := k) from ?_) x
  apply Tuple.ext_tupleChain; intro a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_generator, pushforward_basisChain,
      push_tupleChain, realize_generator]
  exact congrArg _ (ContinuousMap.ext (p n a))

-- Cases and morphisms.
variable (A B)

def prod : SimplexInterpolation (X × Y) where
  interpolate a := (A.interpolate (Prod.fst ∘ a)).prodMk (B.interpolate (Prod.snd ∘ a))
  map_vertex a i := Prod.ext (A.map_vertex _ i) (B.map_vertex _ i)
  map_face a i := by ext t : 1; apply Prod.ext; exacts [DFunLike.congr_fun (A.map_face _ i) t, DFunLike.congr_fun (B.map_face _ i) t]
  const x w := Prod.ext (A.const _ _) (B.const _ _)

lemma Preserves.prod {μ : SimplexInterpolation Z} {f : X→Y} (p : Preserves A B f) :
    Preserves (μ.prod A) (μ.prod B) (Prod.map _root_.id f) :=
  fun n a w => Prod.ext rfl (p n (Prod.snd ∘ a) w)

lemma preserves_prodMk (x : X) : Preserves B (A.prod B) (fun y => (x, y)) :=
  fun _ _ w => Prod.ext (A.const x w).symm rfl

section Convex
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
open LinearMap
nonrec def affineCombination (a : Fin n→ U) : (Fin n→ℝ) →ₗ[ℝ] E := ∑ i : Fin n, (LinearMap.proj i).smulRight (a i).val
lemma affineCombination_apply (a : Fin n→ U) (x : Fin n→ ℝ) :
    affineCombination a x=∑ i, x i• (a i).val := by
  simp [affineCombination, LinearMap.sum_apply]

lemma affineCombination_vertex (a : Fin n → U) (i) :
    affineCombination a (vertex i).1 = (a i).1 := by
  change affineCombination a (Pi.single i 1) = _; simp [affineCombination_apply, Pi.single_apply]

lemma affineCombination_ext {f g : (Fin n → ℝ) →ₗ[ℝ] E} (w : ∀ i : Fin n, f (vertex i).val =
      g (vertex i).val) :
    f = g := by
 apply LinearMap.pi_ext; intro i r
 rw [show Pi.single i r = r• (vertex i).val by change Pi.single i r = r • Pi.single i (1 : ℝ); ext j; by_cases h : i = j <;> simp_all, map_smul, map_smul, w]

private lemma affineCombination_reindex (a : Fin n → U) (f : Fin m → Fin n) :
    affineCombination (a ∘ f) = affineCombination a ∘ₗ FunOnFinite.linearMap ℝ ℝ f := by
  apply affineCombination_ext; intro i; rw [affineCombination_vertex]; change (a (f i)).val = affineCombination a (lift f (vertex i)).val; rw [lift_vertex, affineCombination_vertex]

def ofConvex (h : Convex ℝ U) : SimplexInterpolation (↥U) where
  interpolate a := {
    toFun := fun w => ⟨affineCombination a w.val, (affineCombination_apply a _).symm ▸ h.sum_mem (fun i _ => w.property.1 i) w.property.2 (fun i _ => (a i).property)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      simp_rw [affineCombination_apply]; exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) }
  map_vertex a i := Subtype.ext (affineCombination_vertex a i)
  map_face a i := ContinuousMap.ext (fun x => Subtype.ext (LinearMap.congr_fun (affineCombination_reindex a i.succAbove).symm x.val))
  const x w := Subtype.ext (show affineCombination (fun _ => x) w.val = x.1 by rw [affineCombination_apply, ← Finset.sum_smul, w.property.2, one_smul])

lemma ofConvex_apply (h : Convex ℝ U) (a : Fin n→U) (w : Δ n) :
    ((ofConvex h).interpolate a w).1 = affineCombination a w.val := rfl

end Convex

def standard (n) : SimplexInterpolation (Δ n) :=
  ofConvex (Analysis.FunctionSimplex.convex_stdSimplex ..)

lemma standard_vertex : (standard n).interpolate vertex = ContinuousMap.id _ := by
  have q :
      affineCombination (U := Analysis.FunctionSimplex.stdSimplex ℝ (Fin n)) vertex =
        LinearMap.id :=
    affineCombination_ext fun i => affineCombination_vertex _ i
  apply ContinuousMap.ext; intro t; apply Subtype.ext; change affineCombination vertex t.1 = t.val; rw [q]; rfl

lemma realize_standard :
    (realize (standard n) (k := k)).f (Tuple.tupleChain vertex) = basisChain
      (ContinuousMap.id _) := by
  rw [realize_generator, standard_vertex]

abbrev IsAffine (A : SimplexInterpolation X) :=
  ∀ n (a : Fin n→ X), Preserves (standard n) A (A.interpolate a)

lemma isAffine_ofConvex {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (h : Convex ℝ U) :
    IsAffine (ofConvex h) := by
 intro n a m b w
 let c := ((ofConvex h).interpolate a ∘ b)
 have q : affineCombination c = affineCombination a ∘ₗ affineCombination b := by
   apply affineCombination_ext; intro i; rw [affineCombination_vertex, LinearMap.comp_apply, affineCombination_vertex]; rfl
 apply Subtype.ext; change affineCombination a (affineCombination b w.1) = affineCombination c w.1; rw [q]; rfl

lemma isAffine_standard : IsAffine (standard n) := isAffine_ofConvex _

def interval : SimplexInterpolation unitInterval := ofConvex (convex_Icc (𝕜 := ℝ) 0 1)

end SimplexInterpolation

end

end OAI.AlgebraicTopology.SingularHomology

/-! ## Homotopy invariance with the explicit unnormalized convention (all simplices) -/

namespace OAI.AlgebraicTopology.SingularHomology

noncomputable section

open ContinuousMap (Homotopic Homotopy)
open Set Function _root_.Topology TopologicalSpace NatChainComplex AugmentedSemisimplicialSet
  AugmentedSemisimplicialSet.Tuple SimplexInterpolation
open scoped unitInterval
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {n : ℕ}

lemma pushforward_comp_apply (f : C(X, Y)) (g : C(Y, Z)) (x : Chains k X n) :
    (pushforward g).f ((pushforward f).f x) = (pushforward (g.comp f)).f x :=
  congrArg (fun s => Hom.f s x) (pushforward_comp f g)

def cylinderMap (f : C(X, Y)) : C(I × X, I × Y) := (ContinuousMap.id I).prodMap f

def slice (t : I) : C(X, I × X) := (ContinuousMap.const X t).prodMk (ContinuousMap.id _)

lemma cylinderMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    (cylinderMap g).comp (cylinderMap f) = cylinderMap (g.comp f) := rfl

lemma slice_natural (f : C(X, Y)) (t : I) (x : Chains k X n) :
    (pushforward (slice t)).f ((pushforward f).f x) = (pushforward (cylinderMap f)).f
      ((pushforward (slice t)).f x) :=
  (pushforward_comp_apply f (slice t) x).trans (pushforward_comp_apply (slice t)
      (cylinderMap f) x).symm

variable (k X)

abbrev tupleSlice (t : I) : (tupleChains k X).Hom (tupleChains k (I × X)) := push (slice t (X := X))

def tuplePrism : Homotopy (tupleSlice k X 1) (tupleSlice k X 0) :=
 ConeHomotopy.homotopy _ _ (fun _ x => (0, x 0)) (by
   apply Tuple.ext_tupleChain; intro x; dsimp only [tupleSlice]; rw [push_tupleChain, push_tupleChain]; exact congrArg _ (Subsingleton.elim ..))

variable {k X}

lemma tuplePrism_natural (f : C(X, Y)) (x : (tupleChains k X).M n) :
    (push (cylinderMap f)).f ((tuplePrism k X).l x) = (tuplePrism k Y).l ((push f).f x) := by
  have a (t : I) :
      (tupleSlice k X t).trans (push (cylinderMap f)) = (push f).trans (tupleSlice k Y t) :=
    Hom.ext _ _ fun _ y => (push_comp ..).trans (push_comp f (slice t) y).symm
  exact ConeHomotopy.naturality (tupleSlice k X 1) (tupleSlice k X 0) (fun _ x => (0, x 0))
    (tupleSlice k Y 1) (tupleSlice k Y 0) (fun _ x => (0, x 0)) f (cylinderMap f) (fun _ _ => rfl)
    (a _) (a _) _

variable (k)

def standardPrism (n) :=
  (SimplexInterpolation.prod interval (standard n)).realize.f ((tuplePrism k (Δ n)).l
      (Tuple.tupleChain vertex))

variable {k}

def prism (n : ℕ) : Chains k X n →ₗ[k] Chains k (I × X) (n+1) :=
  linearExtension (fun x => (pushforward (cylinderMap x)).f (standardPrism k n))

lemma prism_basisChain (x : Simplex X n) :
    prism n (basisChain x) = (pushforward (cylinderMap x)).f (standardPrism k n) :=
  linearExtension_basisChain (k := k) _ _

lemma prism_natural (f : C(X, Y)) (x : Chains k X n) :
    (pushforward (cylinderMap f)).f (prism n x) = prism n ((pushforward f).f x) := by
  refine DFunLike.congr_fun (show (pushforward (cylinderMap f)).f ∘ₗ prism n =
      prism n ∘ₗ (pushforward f).f (k := k) from ?_) x
  apply ext_basisChain; intro x; simp only [LinearMap.comp_apply, prism_basisChain, pushforward_comp_apply, cylinderMap_comp, pushforward_basisChain]

variable {A : SimplexInterpolation X} (a : IsAffine A)
include a

lemma prism_realize (x : (tupleChains k X).M n) :
    prism n (A.realize.f x) = (SimplexInterpolation.prod interval A).realize.f
      ((tuplePrism k X).l x) := by
  refine DFunLike.congr_fun (show prism n ∘ₗ A.realize.f =
      (SimplexInterpolation.prod interval A).realize.f ∘ₗ (tuplePrism k X).l from ?_) x
  apply Tuple.ext_tupleChain; intro y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_generator, prism_basisChain,
      standardPrism,
      realize_natural (f := cylinderMap (A.interpolate y)) (SimplexInterpolation.Preserves.prod _ _ (a n y)), tuplePrism_natural, push_tupleChain,
      show (A.interpolate y) ∘ vertex = y from funext (A.map_vertex y)]

omit a
lemma slice_realize (A : SimplexInterpolation X) (t : I) (x : (tupleChains k X).M n) :
    (pushforward (slice t)).f (A.realize.f x) = (SimplexInterpolation.prod interval A).realize.f
      ((tupleSlice k X t).f x) :=
 SimplexInterpolation.realize_natural (f := slice t) (SimplexInterpolation.preserves_prodMk interval
     A _) _
include a
lemma prism_identity_zero (x : (tupleChains k X).M 0) :
    (pushforward (slice 1)).f (A.realize.f x)-(pushforward (slice 0)).f (A.realize.f x) =
     (SingularHomology.chain k (I × X)).d (prism 0 (A.realize.f x)) := by
  rw [slice_realize A, slice_realize A, prism_realize a, Hom.comm, ←map_sub,
      (tuplePrism k X).comm_zero]

lemma prism_identity_succ (x : (tupleChains k X).M (n+1)) :
    (pushforward (slice 1)).f (A.realize.f x)-(pushforward (slice 0)).f (A.realize.f x) =
     (SingularHomology.chain k (I × X)).d (prism (n+1) (A.realize.f x))+prism n
       ((SingularHomology.chain k X).d (A.realize.f x)) := by
  rw [slice_realize A, slice_realize A, prism_realize a, Hom.comm, Hom.comm, prism_realize a,
      ←map_sub, (tuplePrism k X).comm_succ, map_add]
omit a

private lemma basisChain_eq_pushforward (x : Simplex X n) :
    basisChain x = (pushforward x).f ((standard n).realize.f (Tuple.tupleChain vertex) :
        Chains k _ _) := by
  rw [realize_standard, pushforward_basisChain, ContinuousMap.comp_id]

def prismHomotopy : Homotopy (pushforward (slice 1 (X := X)) (k := k)) (pushforward (slice 0)) := by
  refine ⟨prism _, fun x => ?_, fun {n} x => ?_⟩
  · refine DFunLike.congr_fun (show (pushforward (slice 1 (X := X))).f-(pushforward (slice 0)).f =
        (SingularHomology.chain k _).d ∘ₗ prism 0 from ?_) x
    apply ext_basisChain; intro x; rw [LinearMap.sub_apply, LinearMap.comp_apply, basisChain_eq_pushforward x, slice_natural, slice_natural, ← prism_natural x, Hom.comm, ← map_sub, prism_identity_zero isAffine_standard]
  refine DFunLike.congr_fun (show (pushforward (slice 1 (X := X))).f-(pushforward (slice 0)).f =
      (SingularHomology.chain k _).d ∘ₗ prism (n+1)+prism n ∘ₗ
      (SingularHomology.chain k _).d from ?_) x
  apply ext_basisChain; intro x; rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, basisChain_eq_pushforward x, slice_natural, slice_natural, ← prism_natural x, Hom.comm, Hom.comm, ←prism_natural x, ←map_sub, prism_identity_succ isAffine_standard, map_add]

theorem homologyMap_eq_of_homotopic {f g : C(X, Y)} (h : Homotopic f g) :
    (pushforward f (k := k)).homologyMap n = (pushforward g).homologyMap n := by
  obtain ⟨t⟩ := h
  have w : (pushforward (slice 0)).trans (pushforward (k := k) t.toContinuousMap) = pushforward f :=
    (pushforward_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_zero_left))
  have e : (pushforward (slice 1)).trans (pushforward (k := k) t.toContinuousMap) = pushforward g :=
    (pushforward_comp ..).trans (congrArg _ (ContinuousMap.ext t.map_one_left))
  rw [← w, ← e, Hom.homologyMap_comp, Hom.homologyMap_comp, prismHomotopy.homologyMap_eq]

lemma homologyMap_comp_eq_id {f : C(X, Y)} {g : C(Y, X)}
    (h : Homotopic (g.comp f) (ContinuousMap.id X)) :
   (pushforward g (k:=k)).homologyMap n ∘ₗ (pushforward f).homologyMap n=LinearMap.id := by rw [← Hom.homologyMap_comp,pushforward_comp,homologyMap_eq_of_homotopic h,pushforward_id,Hom.homologyMap_id]

lemma quasiIso_of_homotopyInverse {f : C(X, Y)} {g : C(Y, X)}
    (h : Homotopic (g.comp f) (ContinuousMap.id X))
    (p : Homotopic (f.comp g) (ContinuousMap.id Y)) : (pushforward f (k := k)).QuasiIso := by
  intro n; let T : ReducedGroup k X n ≃ₗ[k] ReducedGroup k Y n := LinearEquiv.ofLinearMap ((pushforward (k := k) f).homologyMap n) ((pushforward g).homologyMap n) (homologyMap_comp_eq_id p) (homologyMap_comp_eq_id h)
  exact T.bijective

end

end OAI.AlgebraicTopology.SingularHomology

/-! ## Barycentric `tupleSubdivision` on tuples -/

namespace OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

noncomputable section

open Set Function _root_.Topology TopologicalSpace NatChainComplex AugmentedSemisimplicialSet
  AugmentedSemisimplicialSet.Tuple SimplexInterpolation
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {n : ℕ}
variable (A : SimplexInterpolation X)

abbrev center : Δ (n+1) := Analysis.FunctionSimplex.stdSimplex.barycenter

abbrev barycenter (a : Fin (n+1) → X) := A.interpolate a center

def tupleOperator : ∀ n, (tupleChains k X).M n →ₗ[k] (tupleChains k X).M n
 | 0 => LinearMap.id
 | n+1 => extendLinear fun a => cone (barycenter A a) (tupleOperator n ((tupleChains k X).d (Tuple.tupleChain a)))

lemma tupleOperator_generator (a : Fin (n+1)→ X) :
    tupleOperator A (n+1) (Tuple.tupleChain a) = cone (barycenter A a)
      (tupleOperator A n ((tupleChains k X).d (Tuple.tupleChain a))) := by
  rw [tupleOperator, extendLinear_tupleChain]

lemma d_tupleOperator (x : (tupleChains k X).M (n+1)) :
    (tupleChains k X).d (tupleOperator A (n+1) x) = tupleOperator A n ((tupleChains k X).d x) := by
 induction n with
 | zero => refine DFunLike.congr_fun (show (tupleChains k X).d ∘ₗ tupleOperator A 1=tupleOperator A 0 ∘ₗ (tupleChains k X).d from ?_) x; apply Tuple.ext_tupleChain; intro y; simp [tupleOperator_generator,d_cone_zero]
 | succ n ih =>
   refine DFunLike.congr_fun (show (tupleChains k X).d ∘ₗ tupleOperator A (n+1+1) =
       tupleOperator A (n+1) ∘ₗ (tupleChains k X).d from ?_) x
   apply Tuple.ext_tupleChain; intro y; rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleOperator_generator, d_cone_of_cycle]; apply (IsCycle.iff_d_eq_zero _).mpr; rw [ih, (tupleChains k X).d_d, map_zero]

def tupleSubdivision : Hom (tupleChains k X) (tupleChains k X) :=
  ⟨tupleOperator A _, d_tupleOperator A⟩

def tupleHomotopy : Homotopy (Hom.id _) (tupleSubdivision A (k := k)) :=
  ConeHomotopy.homotopy (Hom.id _) (tupleSubdivision A) (fun _ => barycenter A)
    (by simp [tupleSubdivision, tupleOperator, Hom.id])

variable (B : SimplexInterpolation Y) {f : X → Y} (h : Preserves A B f)
include h
lemma tupleOperator_natural (x : (tupleChains k X).M n) :
    (push f).f (tupleOperator A n x) = tupleOperator B n ((push f).f x) := by
 induction n with
 | zero => rw [tupleOperator,tupleOperator]; rfl
 | succ n ih =>
   refine DFunLike.congr_fun (show (push f).f ∘ₗ tupleOperator A (k := k) (n+1) =
       tupleOperator B (n+1) ∘ₗ (push f).f from ?_) x
   apply Tuple.ext_tupleChain; intro x; rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleOperator_generator, push_cone, ih, ←(push f).comm, push_tupleChain, tupleOperator_generator, show f (barycenter A x) = barycenter B _ from h (n+1) x _]

lemma tupleSubdivision_natural :
    (tupleSubdivision (k := k) A).trans (push f) = (push f).trans (tupleSubdivision B) :=
  Hom.ext _ _ fun _ x => tupleOperator_natural A B h x

lemma tupleSubdivision_natural_apply (x : (tupleChains k X).M n) :
    (push f).f ((tupleSubdivision A).f x) = (tupleSubdivision B).f ((push f).f x) :=
  tupleOperator_natural A B h x

lemma tupleHomotopy_natural (x : (tupleChains k X).M n) :
    (push f).f ((tupleHomotopy A).l x) = (tupleHomotopy B).l ((push f).f x) :=
 ConeHomotopy.naturality (Hom.id _) (tupleSubdivision A) (fun _ => barycenter A) (Hom.id _)
   (tupleSubdivision B) (fun _ => barycenter B) f f (fun n a => (h (n+1) a _).symm)
   (Hom.ext _ _ fun _ _ => rfl) (tupleSubdivision_natural A B h) _

end

end OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

namespace OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

noncomputable section

open Set Function _root_.Topology TopologicalSpace Metric NatChainComplex AugmentedSemisimplicialSet
  AugmentedSemisimplicialSet.Tuple SimplexInterpolation
open scoped unitInterval Convex
universe u v
variable {k : Type u} [CommRing k]
variable {X : Type v} {n : ℕ}
variable {P Q : Set (Fin n → X)}

lemma image_supported {p : X} {R : Set (Fin (n+1)→ X)} (h : ∀ x ∈ P, Fin.cons p x ∈ R) :
    supported (A := Tuple X) (k := k) P ≤ (supported (A := Tuple X) R).comap (cone p) :=
 map_supported_le _ _ _ fun x hx => by change cone p (Tuple.tupleChain x)∈ _; rw [cone_tupleChain]; exact generator_mem_supported _ (h x hx)

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {S S' : Set E} (H : Convex ℝ S)
-- Vertices controlled uniformly.
abbrev VerticesIn (S' : Set E) (a : Fin n → S) := ∀ i, (a i).1 ∈ S'

abbrev HasMeshBound (r : ℝ) (a : Fin n→ S) := ∀ i j, dist (a i) (a j) ≤ r

lemma interpolate_mem (w : Convex ℝ S') {a : Fin n→ S} (h : VerticesIn S' a) (v : Δ n) :
    ((ofConvex H).interpolate a v).val ∈ S' := by
 rw [ofConvex_apply, affineCombination_apply]; exact w.sum_mem (fun i _ => v.2.1 i) v.2.2 fun i _ => h i

lemma interpolate_mem_closedBall {a : Fin n→ S} {r : ℝ} (x : S) (h : ∀ i, dist x (a i) ≤ r)
    (v : Δ n) :
    dist x ((ofConvex H).interpolate a v) ≤ r := by
 rw [dist_comm]; exact interpolate_mem H (convex_closedBall x.1 r) (fun i => ((dist_comm _ _).le.trans (h i) : dist (a i) x ≤ r)) v

lemma dist_interpolate_le {a : Fin n→ S} {r : ℝ} (h : HasMeshBound r a) (v w : Δ n) :
    dist ((ofConvex H).interpolate a v) ((ofConvex H).interpolate a w) ≤ r :=
  interpolate_mem_closedBall H _
  (fun i => (dist_comm _ _).le.trans (interpolate_mem_closedBall H _ (h i) _)) _

lemma subdivision_preserves_vertices {a : Fin n→ S} (w : Convex ℝ S') (h : VerticesIn S' a) : tupleOperator (ofConvex H) n (Tuple.tupleChain a)∈supported (A:=Tuple S) (k:=k) {a | VerticesIn S' a} := by
 induction n with
 | zero => rw [tupleOperator,LinearMap.id_apply]; exact generator_mem_supported _ h
 | succ n ih =>
   rw [tupleOperator_generator, d_tupleChain, map_sum, map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   have W : VerticesIn S' (deleteVertex i a) := fun j => h (i.succAbove j)
   refine image_supported (p := barycenter _ a) ?_ (ih W)
   intro x hx j; refine Fin.cases ?_ (fun j => ?_) j
   · rw [Fin.cons_zero]; exact interpolate_mem H w h _
   rw [Fin.cons_succ]; exact hx j

def θ : ℕ → ℝ | 0 => 0 | n+1 => n / (n+1:ℝ)

lemma θ_nonneg (n) : 0 ≤ θ n := by cases n with | zero => rw [θ] | succ n => rw [θ]; positivity

lemma θ_lt_one (n) : θ n<1 := by cases n with
 | zero => simp [θ]
 | succ n => rw [θ]; apply (div_lt_one (by positivity)).mpr; linarith

lemma θ_le_succ (n) : θ n ≤ θ (n+1) := by
 cases n with
 | zero => exact θ_nonneg _
 | succ n => rw [θ,θ]; push_cast; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith

lemma center_apply (i : Fin (n+1)) : (center).val i = (n+1 : ℝ)⁻¹ := by simp [center]

lemma dist_barycenter_le {a : Fin (n+1)→ S} {r : ℝ} (h : HasMeshBound r a) (i) :
    dist (barycenter (ofConvex H) a) (a i) ≤ θ (n+1)*r := by
 change dist ((barycenter _ a).val : E) (a i).1 ≤ _
 rw [barycenter, ofConvex_apply, affineCombination_apply, dist_eq_norm]
 let g (j : Fin (n+1)) := center.val j • ((a j).1-(a i).1)
 have gi : g i=0 := by simp [g]
 have gc : (a i).1=∑ j, center.val j•(a i).1 :=
   (by rw [← Finset.sum_smul, center.property.2, one_smul] : _ = ∑ j : Fin (n+1), center.val j • (a i).1)
 have W : ∑ j : Fin (n+1), center.val j • (a j).1-(a i).1=∑ j : Fin (n+1), g j := by
   simp_rw [g, smul_sub, Finset.sum_sub_distrib]; rw [← gc]
 rw [W, ←Finset.sum_erase_add _ g (Finset.mem_univ i), gi, add_zero]
 let c := (n+1 : ℝ)
 have e (j : Fin (n+1)) : ‖g j‖ ≤ c⁻¹ * r := by
    have d := h j i
    dsimp only [g]; rw [center_apply, norm_smul, Real.norm_of_nonneg (by positivity)]; apply mul_le_mul_of_nonneg_left _ (by positivity); rw [← dist_eq_norm]; exact d
 calc
   _ ≤ ∑ j ∈ Finset.univ.erase i, c⁻¹ * r := norm_sum_le_of_le _ fun j _ => e j
   _ = θ (n+1)*r := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,Fintype.card_fin]; simp [θ,c,div_eq_mul_inv,mul_assoc]

lemma subdivision_mesh_bound {a : Fin n→ S} {r : ℝ} (v : 0 ≤ r) (h : HasMeshBound r a) : tupleOperator (ofConvex H) n (Tuple.tupleChain a) ∈ supported (A:=Tuple S) (k:=k) {a | HasMeshBound (θ n*r) a} := by
 induction n with
 | zero => rw [tupleOperator,LinearMap.id_apply]; exact generator_mem_supported _ (fun i => Fin.elim0 i)
 | succ n ih =>
   rw [tupleOperator_generator, d_tupleChain, map_sum, map_sum]; simp_rw [map_smul]
   refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
   let b := barycenter (ofConvex H) a
   let R := θ (n+1)*r
   let B := closedBall b.val R
   have W (i : Fin (n+1)) : VerticesIn B (deleteVertex i a) :=
     fun j => (dist_comm _ _).le.trans (dist_barycenter_le H h _)
   have p : HasMeshBound r (deleteVertex i a) := fun j k => h (i.succAbove j) (i.succAbove k)
   have L : tupleOperator (ofConvex H) n (Tuple.tupleChain (deleteVertex i a))∈ supported (A:=Tuple S) (k:=k) ({a | HasMeshBound (θ n*r) a}∩{a | VerticesIn B a}) := by
     rw [supported_inter]; exact ⟨ih p, subdivision_preserves_vertices H (convex_closedBall b.val R) (W i)⟩
   apply image_supported (p := b) _ L; intro x e j; refine Fin.cases ?_ (fun j => ?_) j
   · intro k; rw [Fin.cons_zero]; refine Fin.cases ?_ (fun k => ?_) k
     · rw [Fin.cons_zero, dist_self]; exact mul_nonneg (θ_nonneg _) v
     rw [Fin.cons_succ, dist_comm]; exact e.2 k
   intro k; rw [Fin.cons_succ]; refine Fin.cases ?_ (fun k => ?_) k
   · rw [Fin.cons_zero]; exact e.2 j
   rw [Fin.cons_succ]; exact (e.1 j k).trans (mul_le_mul_of_nonneg_right (θ_le_succ _) v)

end

end OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

namespace OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

noncomputable section

open Set Function _root_.Topology TopologicalSpace NatChainComplex NatChainComplex.Subcomplex
  AugmentedSemisimplicialSet AugmentedSemisimplicialSet.Tuple SimplexInterpolation
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
variable {n m : ℕ}

section
variable (y : Chains k (Δ n) m)

def extendFromStandard : Chains k X n →ₗ[k] Chains k X m :=
  linearExtension (fun x => (pushforward x).f y)

lemma extendFromStandard_basis (x : Simplex X n) :
    extendFromStandard y (basisChain x) = (pushforward x).f y :=
  linearExtension_basisChain _ _

lemma extendFromStandard_natural (f : C(X, Y)) (x : Chains k X n) :
    (pushforward f).f (extendFromStandard y x) = extendFromStandard y ((pushforward f).f x) := by
 refine DFunLike.congr_fun (show (pushforward f).f ∘ₗ extendFromStandard y =
     extendFromStandard y ∘ₗ (pushforward f).f from ?_) x
 apply ext_basisChain; intro x; simp only [LinearMap.comp_apply, extendFromStandard_basis, pushforward_basisChain, pushforward_comp_apply]

lemma extendFromStandard_supported (S : Set X) :
    (subspaceChains k S).S (n := n) ≤ ((subspaceChains k S).S).comap (extendFromStandard y) := by
 apply subspaceChains_le S; intro x hx; rw [Submodule.mem_comap, extendFromStandard_basis]; apply (supportedOn_range x y).mono
 rintro _ ⟨x, rfl⟩; exact hx _

end
variable (k)

def standardSubdivision (n) : Chains k (Δ n) n :=
  (standard n).realize.f ((tupleSubdivision (standard n)).f (Tuple.tupleChain vertex))

def standardHomotopy (n) : Chains k (Δ n) (n+1) :=
  (standard n).realize.f ((tupleHomotopy (standard n)).l (Tuple.tupleChain vertex))

variable {k}

def operator (n) : Chains k X n →ₗ[k] Chains k X n := extendFromStandard (standardSubdivision k n)

def homotopyOperator (n) : Chains k X n →ₗ[k] Chains k X (n+1) :=
  extendFromStandard (standardHomotopy k n)

lemma operator_natural (f : C(X, Y)) (x : Chains k X n) :
    (pushforward f).f (operator n x) = operator n ((pushforward f).f x) :=
  extendFromStandard_natural ..

lemma homotopyOperator_natural (f : C(X, Y)) (x : Chains k X n) :
    (pushforward f).f (homotopyOperator n x) = homotopyOperator n ((pushforward f).f x) :=
  extendFromStandard_natural ..

variable {A : SimplexInterpolation X} (s : IsAffine A)
include s
lemma operator_realize (x : (tupleChains k X).M n) :
    operator n (A.realize.f x) = A.realize.f ((tupleSubdivision A).f x) := by
 refine DFunLike.congr_fun (show operator n ∘ₗ A.realize.f = A.realize.f ∘ₗ
     (tupleSubdivision A (k := k)).f from ?_) x
 apply Tuple.ext_tupleChain; intro a; rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_generator, operator, extendFromStandard_basis, standardSubdivision, realize_natural (f := A.interpolate a) (s n a), tupleSubdivision_natural_apply _ _ (s n a), push_tupleChain, show (A.interpolate a) ∘ vertex = a from funext (A.map_vertex a)]

lemma homotopyOperator_realize (x : (tupleChains k X).M n) :
    homotopyOperator n (A.realize.f x) = A.realize.f ((tupleHomotopy A).l x) := by
 refine DFunLike.congr_fun (show homotopyOperator n ∘ₗ A.realize.f = A.realize.f ∘ₗ
     (tupleHomotopy A (k := k)).l from ?_) x
 apply Tuple.ext_tupleChain; intro a; rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_generator, homotopyOperator, extendFromStandard_basis, standardHomotopy, realize_natural (f := A.interpolate a) (s n a), tupleHomotopy_natural _ _ (s n a), push_tupleChain, show (A.interpolate a) ∘ vertex = a from funext (A.map_vertex a)]
omit s

lemma basis_eq_realize (x : Simplex X n) :
    basisChain x = (pushforward x).f ((standard n).realize.f (Tuple.tupleChain vertex) :
        Chains k _ _) := by
  rw [realize_standard, pushforward_basisChain, ContinuousMap.comp_id]

def subdivision : Hom (SingularHomology.chain k X) (SingularHomology.chain k X) := by
 refine ⟨operator _, fun {n} x => DFunLike.congr_fun (show (SingularHomology.chain k X).d ∘ₗ
       operator (n+1) = operator n ∘ₗ (SingularHomology.chain k X).d from ?_) x⟩
 apply ext_basisChain; intro x
 rw [LinearMap.comp_apply, LinearMap.comp_apply, basis_eq_realize x, ← operator_natural, Hom.comm,
     Hom.comm, ← operator_natural, Hom.comm, operator_realize isAffine_standard,
     operator_realize isAffine_standard, Hom.comm, Hom.comm]

include s
private lemma homotopy_identity_zero (x : (tupleChains k X).M 0) :
    A.realize.f x-operator 0 (A.realize.f x) = (SingularHomology.chain k X).d
      (homotopyOperator 0 (A.realize.f x)) := by
 rw [operator_realize s, homotopyOperator_realize s, Hom.comm, ← map_sub]; exact congrArg (fun z => A.realize.f z) ((tupleHomotopy A).comm_zero x)

private lemma homotopy_identity_succ (x : (tupleChains k X).M (n+1)) :
    A.realize.f x-operator (n+1) (A.realize.f x) = (SingularHomology.chain k X).d
      (homotopyOperator (n+1) (A.realize.f x))+homotopyOperator n ((SingularHomology.chain k X).d
        (A.realize.f x)) := by
 rw [operator_realize s, homotopyOperator_realize s, Hom.comm, Hom.comm, homotopyOperator_realize s, ← map_sub, ←map_add]; exact congrArg (fun z => A.realize.f z) ((tupleHomotopy A).comm_succ x)
omit s

def homotopy : Homotopy (Hom.id (SingularHomology.chain k X)) subdivision := by
 refine ⟨homotopyOperator _, fun x => DFunLike.congr_fun (show LinearMap.id-operator 0 =
       (SingularHomology.chain k X).d ∘ₗ homotopyOperator 0 from ?_) x,
                 fun {n} x => DFunLike.congr_fun (show LinearMap.id-operator (n+1) = (SingularHomology.chain k X).d ∘ₗ homotopyOperator (n+1)+homotopyOperator n ∘ₗ (SingularHomology.chain k X).d from ?_) x⟩
 · apply ext_basisChain; intro x; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, basis_eq_realize x, ←operator_natural, ←homotopyOperator_natural, Hom.comm, ← map_sub, homotopy_identity_zero isAffine_standard]
 apply ext_basisChain; intro x; rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
   basis_eq_realize x, ←operator_natural, ←homotopyOperator_natural, Hom.comm, Hom.comm, ←homotopyOperator_natural, ← map_sub, homotopy_identity_succ isAffine_standard, map_add]

lemma subdivision_mapsInto (A : Set X) :
    MapsInto (subspaceChains k A) (subspaceChains k A) subdivision :=
  fun n => extendFromStandard_supported (standardSubdivision k n) A

lemma homotopy_preserves (A : Set X) :
    Homotopy.Preserves homotopy (subspaceChains k A) (subspaceChains k A) :=
  fun n => extendFromStandard_supported (standardHomotopy k n) A

lemma subdivision_mapsInto_sum {A B : Subcomplex (SingularHomology.chain k X)}
    (a : A.MapsInto A subdivision) (b : B.MapsInto B subdivision) :
    (A.plus B).MapsInto (A.plus B) subdivision := by
 rintro n x h; obtain ⟨x, hx, y, hy, rfl⟩ := (A.mem_plus B).mp h
 rw [Submodule.mem_comap, map_add]; exact (A.mem_plus B).mpr ⟨_, a n hx, _, b n hy, rfl⟩

lemma homotopy_preserves_sum {A B : Subcomplex (SingularHomology.chain k X)}
    (a : homotopy.Preserves A A) (b : homotopy.Preserves B B) :
    homotopy.Preserves (A.plus B) (A.plus B) := by
 rintro n x h; obtain ⟨x, hx, y, hy, rfl⟩ := (A.mem_plus B).mp h
 rw [Submodule.mem_comap, map_add]; exact (A.mem_plus B).mpr ⟨_, a n hx, _, b n hy, rfl⟩

def iterate : ℕ → Hom (SingularHomology.chain k X) (SingularHomology.chain k X) | 0=> Hom.id _ | t+1 => (iterate t).trans subdivision

lemma iterate_succ (x : Chains k X n) (t) : (iterate (t+1)).f x = operator n ((iterate t).f x) := by
  rw [iterate]; rfl

lemma iterate_mapsInto {A : Subcomplex (SingularHomology.chain k X)} (a : A.MapsInto A subdivision)
    (t) :
    MapsInto A A (iterate t) := by
 induction t with | zero => rw [iterate]; exact fun n _ hx=> hx | succ t ih => rw [iterate]; exact MapsInto.comp ih a

def iteratedHomotopy : ∀ t, Homotopy (Hom.id _) (iterate (k := k) (X := X) t)
 | 0 => by rw [iterate]; exact ⟨0,fun x => by rw [LinearMap.zero_apply,map_zero,sub_self],fun x => by rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero,sub_self]⟩
 | t+1 => (iteratedHomotopy t).trans (by rw [iterate]; exact Homotopy.pre (g:=subdivision) homotopy (iterate t))

end

end OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

namespace OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision

noncomputable section

open Set Function _root_.Topology TopologicalSpace Metric Filter NatChainComplex
  NatChainComplex.Subcomplex AugmentedSemisimplicialSet AugmentedSemisimplicialSet.Tuple
  SimplexInterpolation
universe u v
variable {k : Type u} [CommRing k]
variable {X : Type v} {n : ℕ} [TopologicalSpace X]
variable {A B C : Set X}

namespace SmallChains

def standardIterate (n : ℕ) : ℕ → (tupleChains k (Δ n)).M n
 | 0=> Tuple.tupleChain vertex
 | t+1 => tupleOperator (standard n) n (standardIterate n t)

lemma iterate_basis (x : Simplex X n) (t : ℕ) :
    (iterate t).f (basisChain x) = (pushforward x).f ((standard n).realize.f
        (standardIterate n t (k := k))) := by
 induction t with
 | zero => rw [standardIterate,iterate,realize_standard,pushforward_basisChain,ContinuousMap.comp_id]; rfl
 | succ t ih => rw [iterate_succ,ih,standardIterate,← operator_natural,operator_realize isAffine_standard]; rfl

lemma iterate_mesh_bound (t) : standardIterate n t (k:=k)∈ supported (A:=Tuple (Δ n)) {a | HasMeshBound (θ n^t) a} := by
 induction t with
 | zero =>
   rw [standardIterate, pow_zero]; apply generator_mem_supported; intro i j
   change dist (vertex i).1 (vertex j).1 ≤ _
   exact le_trans (Metric.dist_le_diam_of_mem (Analysis.FunctionSimplex.bounded_stdSimplex (Fin n))
       (vertex i).2 (vertex j).2) Analysis.FunctionSimplex.diam_stdSimplex_le
 | succ t ih =>
   rw [standardIterate, pow_succ']
   apply map_supported_le _ (L:=supported (A:=Tuple (Δ n)) {a | HasMeshBound (θ n*θ n^t) a}) (f:=tupleOperator (standard n) n) _ ih
   intro a ha; exact subdivision_mesh_bound (Analysis.FunctionSimplex.convex_stdSimplex ..) (pow_nonneg (θ_nonneg _) _) ha

variable (K : Set (Δ n))

lemma eventually_small_of_preimages (x : Simplex X n) (u v : Set (Δ n)) (uo : IsOpen u)
    (vo : IsOpen v) (W : ∀ w, w ∈ u∪v)
  (a : MapsTo x u A) (b : MapsTo x v B) : ∀ᶠ t in atTop, (iterate t).f (basisChain x) ∈
    ((subspaceChains k A).plus (subspaceChains k B)).S := by
 cases n with
 | zero => exact Eventually.of_forall fun t => (subspaceChains k A).le_plus_left (subspaceChains k B) _ (supportedOn_degree_zero _)
 | succ n =>
   let c : Bool → Set _ | false=>u | true=>v
   have P : ∀ i, IsOpen (c i) := Bool.rec uo vo
   obtain ⟨δ, E, G⟩ :=
     lebesgue_number_lemma_of_metric isCompact_univ P (fun w _ => (W w).elim
         (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩))
   refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (θ_nonneg (n+1)) (θ_lt_one _)).eventually
       (gt_mem_nhds E)).mono fun t ht => ?_
   rw [iterate_basis]
   apply map_supported_le (L := ((subspaceChains k A).plus (subspaceChains k B)).S)
     (f := (pushforward x).f ∘ₗ (standard _).realize.f) _ _ (iterate_mesh_bound t)
   intro d h
   simp only [LinearMap.comp_apply]; change (pushforward x).f ((standard _).realize.f (Tuple.tupleChain d)) ∈ _
   rw [realize_generator, pushforward_basisChain]
   obtain ⟨j, l⟩ := G (d 0) (mem_univ _)
   have J (y : Δ (n+1)) : (standard _).interpolate d y ∈ c j := l (by
     rw [mem_ball, ←(standard _).map_vertex d 0]
     exact lt_of_le_of_lt (dist_interpolate_le (Analysis.FunctionSimplex.convex_stdSimplex ..) h y _) ht)
   cases j
   · exact ((subspaceChains k A).le_plus_left (subspaceChains k B)) _
       (SupportedOn.basis (fun v => a (J v)))
   exact ((subspaceChains k A).le_plus_right (subspaceChains k B)) _
     (SupportedOn.basis (fun v => b (J v)))

lemma eventually_small_basis (x : Simplex X n) (h : HasImageIn (interior A ∪ interior B) x) :
    ∀ᶠ t in atTop,
    (iterate t).f (basisChain x) ∈ ((subspaceChains k A).plus (subspaceChains k B)).S :=
 eventually_small_of_preimages x (x ⁻¹' interior A) (x ⁻¹' interior B)
   (isOpen_interior.preimage x.continuous) (isOpen_interior.preimage x.continuous)
    h (fun _ hx => interior_subset hx) (fun _ hx => interior_subset hx)

-- Eventual property is a submodule.
private def eventuallySmall (A B : Set X) : Submodule k (Chains k X n) where
 carrier := {x | ∀ᶠ t in atTop, (iterate t).f x∈ ((subspaceChains k A).plus (subspaceChains k B)).S}
 zero_mem' := Eventually.of_forall fun t => by rw [map_zero]; exact Submodule.zero_mem _
 add_mem' {x y} p q := (Filter.Eventually.and p q).mono fun t ⟨p,q⟩ => by rw [map_add]; exact Submodule.add_mem _ p q
 smul_mem' a x p := Filter.Eventually.mono p fun t w => by rw [map_smul]; exact Submodule.smul_mem _ a w

lemma eventually_small {x : Chains k X n} (p : SupportedOn (interior A ∪ interior B) x) :
    ∀ᶠ t in atTop,
  (iterate t).f x ∈ ((subspaceChains k A).plus (subspaceChains k B)).S :=
 (show x ∈ eventuallySmall A B from subspaceChains_le _ (L := eventuallySmall ..)
     (fun y h => (eventually_small_basis y h)) p)

end SmallChains

end

end OAI.AlgebraicTopology.SingularHomology.BarycentricSubdivision
