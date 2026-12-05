module

public import OAI.AlgebraicTopology.SingularChains.Subcomplex
public import OAI.AlgebraicTopology.SingularChains.Singular
public import Mathlib.LinearAlgebra.Finsupp.Supported

namespace OAI

@[expose] public section
/-!
Pointwise supports in the underlying space. Relative chains and operations.
-/
namespace AlgebraicTopology.SingularChains
open Set Function Topology Chains
noncomputable section
variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
namespace Chains
abbrev carrier {n} (S : Set (SingularSimplex X n)) : Submodule R (Chains R X n) :=
    Finsupp.supported R R S
variable {R} {S T : Set (SingularSimplex X n)}
lemma of_generator {t} (h : t ∈ S) : generator (R := R) t ∈ carrier R S :=
    Finsupp.single_mem_supported R 1 h
lemma carrier_le {M : Submodule R (Chains R X n)} (h : ∀ f ∈ S, generator f ∈ M) :
    carrier R S ≤ M := by
 rw [carrier, Finsupp.supported_eq_span_single]; apply Submodule.span_le.mpr; rintro _ ⟨f, t, rfl⟩; exact h f t
lemma mem_of_generators {M : Submodule R (Chains R X n)} (h : ∀ f, generator f ∈ M)
    (x : Chains R X n) : x ∈ M := carrier_le (S := univ) (fun f _ => h f) (by simp [carrier])
lemma carrier_union : carrier R (S ∪ T) = carrier R S ⊔ carrier R T := Finsupp.supported_union ..
-- cells contained in S.
variable (A B : Set X)
def simplicesIn (n) : Set (SingularSimplex X n) := { f | ∀ t, f t ∈ A }
variable (R)
def subcomplexOf : Subcomplex (singularComplex R X) where
 scope n := carrier R (simplicesIn A n)
 domain n _ := by
   apply carrier_le (M := (carrier R (simplicesIn A n)).comap (boundary R n)); intro f z
   change boundary R n (generator f) ∈ carrier R (simplicesIn A n); rw [boundary_generator]
   exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (of_generator (by intro t; exact z _)))
abbrev supportedIn (n) : Submodule R (Chains R X n) := (subcomplexOf R A).scope n
variable {A B R}
lemma subcomplex_mono {R : Type*} [CommRing R] (e : A ⊆ B) : subcomplexOf R A ≤ subcomplexOf R B := by
 intro n; apply Finsupp.supported_mono; intro f z t; exact e (z t)
lemma subcomplex_inter : subcomplexOf R (A ∩ B) = subcomplexOf R A ⊓ subcomplexOf R B := by
 apply Subcomplex.ext; funext n; change carrier R _ = carrier R _ ⊓ carrier R _; rw [carrier,← Finsupp.supported_inter]; congr 1; ext f; simp [simplicesIn, forall_and]
lemma mem_supportedIn_univ (x : Chains R X n) : x ∈ supportedIn R univ n := by
 change x ∈ carrier R _; rw [simplicesIn, show {f : SingularSimplex X n | ∀ t, f t ∈ (Set.univ : Set X)} = univ by simp]; simp [carrier]

-- support is precisely cellwise over union of all simplex ranges; not minimal under chain homotopy
variable (x : Chains R X n)
def supportSet : Set X := ⋃ f ∈ x.support, range f
lemma isCompact_supportSet : IsCompact (supportSet x) :=
    x.support.finite_toSet.isCompact_biUnion (fun f _ => isCompact_range f.continuous)
lemma mem_supportedIn_iff : x ∈ supportedIn R A n ↔ supportSet x ⊆ A := by
 change x ∈ carrier R _ ↔ _
 rw [Finsupp.mem_supported]; simp only [supportSet, iUnion_subset_iff, Set.range_subset_iff]
 exact ⟨fun k f h t => k h t, fun k f h => k f h⟩
lemma mem_supportedIn_support : x ∈ supportedIn R (supportSet x) n :=
    (mem_supportedIn_iff x).2 (subset_refl _)

variable (R) (f : C(X, Y))
lemma pushforward_support {U : Set Y} (k : MapsTo f A U) (n) : supportedIn R A n ≤
    (supportedIn R U n).comap (pushforward R f n) := by
 apply carrier_le; intro c l
 change pushforward R f n (generator c) ∈ carrier R _; rw [pushforward_generator]; exact of_generator (fun t => k (l t))
lemma fwd_inj (h : Injective f) (n) : Injective (pushforward R f n) := by
 rw [show pushforward R f n = Finsupp.lmapDomain R R (fun t => f.comp t) from ext (fun t => by rw [pushforward_generator]; simp [generator])]; apply Finsupp.mapDomain_injective; intro a b l; exact ContinuousMap.ext fun t => h (DFunLike.congr_fun l t)
-- embeddings induce degreewise bij on subcomplex.
lemma lift_simplex (e : IsInducing f) {U : Set Y} (c : SingularSimplex Y n) (w : ∀ t, c t ∈ U)
    (t : U ⊆ f '' A) : ∃ d : SingularSimplex X n, (∀ t, d t ∈ A) ∧ f.comp d = c := by
 choose d hd a using (fun s => t (w s)); refine ⟨⟨d, e.continuous_iff.mpr ?_⟩, hd, ContinuousMap.ext a⟩; rw [show f ∘ d = c from funext a]; exact c.continuous
lemma exact_spatial (e : IsInducing f) : (supportedIn R A n).map
    (pushforward R f n) = supportedIn R (f '' A) n := by
 apply le_antisymm (Submodule.map_le_iff_le_comap.mpr (pushforward_support R f (mapsTo_image ..) n)); apply carrier_le; intro c h; obtain ⟨t, b, rfl⟩ := lift_simplex f e c h (subset_refl (f '' A)); exact ⟨_, of_generator b, pushforward_generator R f t⟩
lemma mem_preimage_support {B : Set Y} (i : IsEmbedding f) (x : Chains R X n)
    (h : pushforward R f n x ∈ supportedIn R B n) : x ∈ supportedIn R (f ⁻¹' B) n := by
 obtain ⟨y, h, v⟩ : pushforward R f n x ∈ (supportedIn R (f ⁻¹' B) n).map (pushforward R f n) := by
   rw [exact_spatial R f i.isInducing, image_preimage_eq_inter_range]; exact (show pushforward R f n x ∈ (subcomplexOf R (B ∩ range f)).scope n from by rw [subcomplex_inter]; exact ⟨h, pushforward_support R f (fun _ _ => mem_range_self _) n (mem_supportedIn_univ x)⟩)
 exact fwd_inj R f i.injective n v ▸ h
variable (A)
def incl : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
lemma inclusion_mem_supportedIn (x : Chains R A n) : pushforward R (incl A) n x ∈ supportedIn R A n := pushforward_support R (incl A) (fun _ _=> Subtype.property _) n (mem_supportedIn_univ x) -- MapsTo implicit
lemma range_incl : LinearMap.range (pushforward R (incl A) n) = supportedIn R A n := by
 have h : supportedIn R (univ : Set A) n=⊤:= eq_top_iff.mpr (fun x _=> mem_supportedIn_univ x); rw [← Submodule.map_top,← h,exact_spatial R _ IsInducing.subtypeVal,image_univ,show range (incl A)=A from Subtype.range_coe_subtype] -- variants?
/-- chain complex on subspace identified with Subcomplex.complex. -/
def subspaceMap : ChainMap (singularComplex R (↥A)) (subcomplexOf R A).complex :=
 ⟨fun n => (pushforward R (incl A) n).codRestrict _ (inclusion_mem_supportedIn R A), fun n x => Subtype.ext (commutes_boundary R (incl A) n x)⟩
lemma b_on (n : ℕ) : Bijective ((subspaceMap R A).f n) := by
 constructor; intro x y h; exact fwd_inj R _ (show Injective (incl A) from Subtype.val_injective) n (congrArg Subtype.val h)
 intro x; have h : x.val ∈ supportedIn R A n := x.property; erw [← range_incl] at h; obtain ⟨c, h⟩ := h; exact ⟨c, Subtype.ext h⟩
lemma q_on : (subspaceMap R A).IsQuasiIso := (subspaceMap R A).quasi_of_bij (b_on R A)
theorem take_site : (subcomplexOf R A).inclusion.comp (subspaceMap R A) = inducedMap R
    (incl A) := ChainMap.ext rfl
end Chains
end
end AlgebraicTopology.SingularChains

end

end OAI
