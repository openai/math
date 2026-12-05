module

public import OAI.AlgebraicTopology.SingularChains.MayerVietoris
public import OAI.AlgebraicTopology.SingularChains.LowDegrees

namespace OAI

@[expose] public section
/-!
Relative homology comparisons and degree-zero computations using the long exact sequence.
-/
namespace AlgebraicTopology.SingularChains
open Function Set Topology Chains
noncomputable section
variable {R : Type*} [CommRing R]
namespace Rank
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
 [Module R M] [Module R N] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}
lemma eq_zero_of_subsingleton_domain [Subsingleton M] (f : M→ₗ[R] N) : f=0 :=
    LinearMap.ext fun x=> by rw [Subsingleton.elim x 0]; simp
lemma eq_zero_of_subsingleton_codomain [Subsingleton N] (f : M→ₗ[R] N) : f=0 :=
    LinearMap.ext fun _=> Subsingleton.elim ..
lemma injective_of_exact (e : Exact f g) [Subsingleton M] : Injective g :=
    (LinearMap.injective_iff_eq_zero_of_exact e).mpr (eq_zero_of_subsingleton_domain f)
lemma surjective_of_exact (e : Exact f g) [Subsingleton P] : Surjective f :=
    (LinearMap.surjective_iff_eq_zero_of_exact e).mpr (eq_zero_of_subsingleton_codomain g)
def equivKernel (e : Exact f g) (h : Injective f) : M ≃ₗ[R] LinearMap.ker g :=
     (LinearEquiv.ofInjective f h).trans (LinearEquiv.ofEq _ _ e.linearMap_ker_eq.symm) -- ofInjective?
end Rank
namespace Homology
variable (R) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
lemma augmentation_natural (f : C(X, Y)) (x) : augmentation R
    (inducedLinearMap R f 0 x) = augmentation R x := by obtain ⟨c, h, rfl⟩ := (singularComplex R X).exists_representative _ x; exact augmentation_step ..
lemma in_pc [PathConnectedSpace X] (f : C(X, Y)) : Injective (inducedLinearMap R f 0) := fun x y t => (degreeZeroEquiv R X).injective ((augmentation_natural R f x).symm.trans ((congrArg (augmentation R) t).trans (augmentation_natural R f y)))
def singleton (x : X) : Homology R X 0 :=
    (singularComplex R X).cl (Paths.pointChain R x) ((singularComplex R X).cycle_zero _)
lemma sur_pc [PathConnectedSpace Y] [Nonempty X] (f : C(X, Y)) : Surjective
    (inducedLinearMap R f 0) := by
 intro v; let x : X := Classical.arbitrary X; refine ⟨(degreeZeroEquiv R Y v) • singleton R x, (degreeZeroEquiv R Y).injective ?_⟩; change augmentation R (inducedLinearMap R f 0 _) = _; rw [augmentation_natural, map_smul, show augmentation R (singleton R x) = 1 from augmentation_generator ..]; exact mul_one _
lemma both_pc [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) : Bijective
    (inducedLinearMap R f 0) := ⟨in_pc R f, sur_pc R f⟩
lemma vanish_maps [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) :
    (inducedMap R f).IsQuasiIso := by
 intro n; cases n with
 | zero => exact both_pc R f
 | succ n => have : Subsingleton ((singularComplex R X).H (n+1)) := Chains.vanishes_of_contractible ..; have : Subsingleton ((singularComplex R Y).H (n+1)) := Chains.vanishes_of_contractible ..; exact ⟨fun x y _ => Subsingleton.elim .., fun x => ⟨0, Subsingleton.elim ..⟩⟩
end Homology
namespace Rel
variable (R) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (U : Set X)
abbrev subspaceHomologyEquiv (n) : Homology R (↥U) n ≃ₗ[R] (subcomplexOf R U).complex.H n :=
    Excision.homologyEquiv_subspace ..
lemma inclusion_subspaceEquiv (n x) : (subcomplexOf R U).inclusion.homologyMap n
    (subspaceHomologyEquiv R U n x) = Homology.inducedLinearMap R
    (incl U) n x := by unfold Homology.inducedLinearMap; rw [← take_site, ChainMap.homologyMap_comp]; rfl
abbrev relativeHomology (n) := (relativeComplex R U).H n
lemma injective_inclusion_zero [PathConnectedSpace (↥U)] : Injective
    ((subcomplexOf R U).inclusion.homologyMap 0) := by
 intro x y h; obtain ⟨x, rfl⟩ := (subspaceHomologyEquiv R U 0).surjective x; obtain ⟨y, rfl⟩ := (subspaceHomologyEquiv R U 0).surjective y; exact congrArg _ (Homology.in_pc R (incl U) (by rwa [inclusion_subspaceEquiv, inclusion_subspaceEquiv] at h))
lemma surjective_inclusion_zero [Nonempty (↥U)] [PathConnectedSpace X] : Surjective
    ((subcomplexOf R U).inclusion.homologyMap 0) := by
 intro x; obtain ⟨x, rfl⟩ := Homology.sur_pc R (incl U) x; exact ⟨_, inclusion_subspaceEquiv R U 0 x⟩
lemma vanishes_subcomplex [ContractibleSpace (↥U)] (n) : Subsingleton
    ((subcomplexOf R U).complex.H (n+1)) := by have : Subsingleton (Homology R (↥U) (n+1)) := vanishes_of_contractible ..; exact (subspaceHomologyEquiv R U _).symm.injective.subsingleton

def connectingEquiv [ContractibleSpace X] (n : ℕ) : relativeHomology R U (n+2) ≃ₗ[R] Homology R
    (↥U) (n+1) := (LinearEquiv.ofBijective ((subcomplexOf R U).shortExact.connectingMap (n+1)) (by
 have : Subsingleton ((singularComplex R X).H (n+1)) := vanishes_of_contractible ..; have : Subsingleton ((singularComplex R X).H (n+2)) := vanishes_of_contractible ..; exact ⟨Rank.injective_of_exact ((subcomplexOf R U).shortExact.exact_right _), Rank.surjective_of_exact ((subcomplexOf R U).shortExact.exact_left _)⟩)).trans (subspaceHomologyEquiv R U _).symm
-- quotient by a contractible subspace induces iso always >0
lemma bijective_proj_positive_degree [ContractibleSpace (↥U)] (n) : Bijective
    ((subcomplexOf R U).quotientMap.homologyMap (n+1)) := by
 have b : Subsingleton ((subcomplexOf R U).complex.H (n+1)) := vanishes_subcomplex R U n; apply And.intro (Rank.injective_of_exact ((subcomplexOf R U).shortExact.exact_middle _)); apply (LinearMap.surjective_iff_eq_zero_of_exact ((subcomplexOf R U).shortExact.exact_right n)).mpr; cases n with
 | zero => exact (LinearMap.injective_iff_eq_zero_of_exact ((subcomplexOf R U).shortExact.exact_left 0)).mp (injective_inclusion_zero R U)
 | succ n => have := vanishes_subcomplex R U n; exact Rank.eq_zero_of_subsingleton_codomain _
lemma vanishes_zero [Nonempty (↥U)] [PathConnectedSpace X] : Subsingleton
    (relativeHomology R U 0) := by
 have h := (LinearMap.surjective_iff_eq_zero_of_exact ((subcomplexOf R U).shortExact.exact_middle 0)).mp (surjective_inclusion_zero R U); refine ⟨fun a b =>?_⟩; obtain ⟨x, rfl⟩ := (subcomplexOf R U).shortExact.surjective_zero a; obtain ⟨y, rfl⟩ := (subcomplexOf R U).shortExact.surjective_zero b; rw [h]; rfl
lemma vanishes_one [PathConnectedSpace (↥U)] [ContractibleSpace X] : Subsingleton
    (relativeHomology R U 1) := by
 have : Subsingleton ((singularComplex R X).H 1) := Chains.vanishes_of_contractible R 0; have h := Rank.injective_of_exact ((subcomplexOf R U).shortExact.exact_right 0); have w : (subcomplexOf R U).shortExact.connectingMap 0 = 0 := (LinearMap.injective_iff_eq_zero_of_exact ((subcomplexOf R U).shortExact.exact_left 0)).mp (injective_inclusion_zero R U); exact ⟨fun x y => h (by simp [w])⟩
-- restrict maps of subspaces and compose to exact squares
variable (V : Set Y) (f : C(X, Y)) (h : MapsTo f U V)
def restrictMap : C(↥U,↥V) := ⟨MapsTo.restrict _ _ _ h,f.continuous.continuousOn.mapsToRestrict h⟩ -- name
lemma inclusion_natural : (Subcomplex.mapSubcomplex (f := inducedMap R f) (A := subcomplexOf R U) (F := subcomplexOf R V) (pushforward_support R f h)).comp (subspaceMap R U) = (subspaceMap R V).comp (inducedMap R (restrictMap U V f h)) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; apply Subtype.ext; change pushforward R f n (pushforward R (incl U) n x) = pushforward R (incl V) n (pushforward R (restrictMap U V f h) n x); erw [pushforward_comp, pushforward_comp]; rfl
lemma q_pair (i : (inducedMap R f).IsQuasiIso)
    (t : (inducedMap R (restrictMap U V f h)).IsQuasiIso) :
    (inducedRelativeMap R U V f h).IsQuasiIso := by
 refine Subcomplex.quasi_tr _ i ?_; intro n; let A := Subcomplex.mapSubcomplex (f := inducedMap R f) (A := subcomplexOf R U) (F := subcomplexOf R V) (pushforward_support R f h); have H : (A.homologyMap n).comp ((subspaceMap R U).homologyMap n) = ((subspaceMap R V).homologyMap n).comp ((inducedMap R (restrictMap U V f h)).homologyMap n) := ChainMap.H_comm (inclusion_natural ..) _; have q : Bijective ((A.homologyMap n).comp ((subspaceMap R U).homologyMap n)) := by rw [H]; exact (q_on R V n).comp (t n)
 constructor
 · intro x y h; obtain ⟨x, rfl⟩ := (q_on R U n).2 x; obtain ⟨y, rfl⟩ := (q_on R U n).2 y; exact congrArg _ (q.1 h)
 intro x; obtain ⟨y, rfl⟩ := q.2 x; exact ⟨(subspaceMap R U).homologyMap n y, rfl⟩

-- change sets of relativity top/relative.
lemma homeo (e : X ≃ₜ Y) (p : IsOpen V) :
    (inducedRelativeMap R (e ⁻¹' V) V e (fun _ h=>h)).IsQuasiIso :=
    excision R (e:C(X,Y)) p e.isOpenEmbedding (by rw [show range (e:C(X,Y))=univ from e.surjective.range_eq,univ_union])
end Rel
end
end AlgebraicTopology.SingularChains

end

end OAI
