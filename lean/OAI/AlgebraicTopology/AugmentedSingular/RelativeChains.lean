module

public import OAI.AlgebraicTopology.AugmentedSingular.Complex

namespace OAI

@[expose] public section

/-!
Support conditions on singular chains and the induced maps on relative complexes.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Set Function Topology TopologicalSpace AugmentedComplex Subcomplex FaceSystem
universe u v w w'
variable {k : Type u} [CommRing k]
variable {X : Type v} {Y : Type w} {Z : Type w'} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B A' : Set X} {D : Set Y}
variable {n m : ℕ}

def Within (A : Set X) (x : Simplex X n) := ∀ v, x v ∈ A
lemma within_comp {x : Simplex X n} (p : Within A x) (y : Simplex (Δ n) m) : Within A (x.comp y) := fun v => p (y v)

def supportedComplex (k : Type u) [CommRing k] (A : Set X) : Subcomplex (chain k X) :=
  FaceSystem.SupportedOn (fun _ => {x | Within A x}) (fun _ _ _ h => within_comp h _)
abbrev SupportedIn (A : Set X) (x : ChainGroup k X n) := x ∈ (supportedComplex k A).S
lemma mem_span_iff_supported (A : Set X) (x : ChainGroup k X n) : x ∈ carrier (A := singular X)
    {x | Within A x} ↔ SupportedIn A x := Iff.rfl

variable {x y : ChainGroup k X n}
lemma supportedComplex_eval (A : Set X) (x : ChainGroup k X n) : SupportedIn A x ↔ ∀ σ ∈
    (x : (singular X).Chains k n).support, Within A σ := carrier_def ..
lemma supportedSubcomplex_le_univ : ContainedIn (supportedComplex k A) (supportedComplex k Set.univ) := fun _ => FaceSystem.mono _ _ (fun _ _ _ => mem_univ _)
lemma supportedIn_all (x : ChainGroup k X n) : SupportedIn Set.univ x :=
    (supportedComplex_eval ..).mpr fun _ _ _ => mem_univ _
lemma contained (w : A ⊆ B) : ContainedIn (supportedComplex k A) (supportedComplex k B) := fun _ => FaceSystem.mono _ _ (fun _ h v => w (h v))
lemma meet : supportedComplex k (A ∩ B) = (supportedComplex k A).inter (supportedComplex k B) := by
  apply AugmentedComplex.Subcomplex.ext; intro n
  ext x : 1
  change SupportedIn _ x ↔ SupportedIn _ x ∧ SupportedIn _ x
  exact ⟨fun h => ⟨contained inter_subset_left n h, contained inter_subset_right n h⟩, fun ⟨h, w⟩ =>
    (supportedComplex_eval ..).mpr fun y hy v => ⟨(supportedComplex_eval ..).mp h y hy v, (supportedComplex_eval ..).mp w y hy v⟩⟩
lemma supported_inter : SupportedIn A x → SupportedIn B x → SupportedIn (A ∩ B) x := by
  intro h w; rw [SupportedIn, meet]; exact ⟨h, w⟩
lemma SupportedIn.basis {u : Simplex X n} (p : Within A u) : SupportedIn (k := k) A (basis u) :=
    basis_mem_support _ p
lemma SupportedIn.mono (p : SupportedIn A x) (w : A ⊆ B) : SupportedIn B x := contained w n p
lemma SupportedIn.add (p : SupportedIn A x) (w : SupportedIn A y) : SupportedIn A (x+y) :=
    (supportedComplex k A).S.add_mem p w
lemma SupportedIn.sub (p : SupportedIn A x) (w : SupportedIn A y) : SupportedIn A (x-y) :=
    (supportedComplex k A).S.sub_mem p w
lemma SupportedIn.smul (p : SupportedIn A x) (r : k) : SupportedIn A (r • x) :=
    (supportedComplex k A).S.smul_mem _ p
lemma SupportedIn.zero : SupportedIn A (0 : ChainGroup k X n) := (supportedComplex k A).S.zero_mem
lemma SupportedIn.δ {x : ChainGroup k X (n+1)} (p : SupportedIn A x) : SupportedIn A
    ((chain k X).d x) := (supportedComplex k A).d_mem p

lemma supported_degree_zero (x : ChainGroup k X 0) : SupportedIn A x :=
    (supportedComplex_eval ..).mpr fun _ _ v => isEmptyElim v
lemma vanish_empty (x : ChainGroup k X (n+1)) : SupportedIn ∅ x ↔ x = 0 := by
  refine ⟨fun p => ?_, fun h => h.symm ▸ SupportedIn.zero⟩
  apply Finsupp.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro z hz
  exact (supportedComplex_eval ..).mp p z hz (vertex 0)

variable (A)
lemma supported_le_of_generators {L : Submodule k (ChainGroup k X n)}
    (h : ∀ x, Within A x → basis x∈L) : (supportedComplex k A).S ≤ L := support_le (k:=k) _ h
variable {A}

variable (f : C(X, Y))
lemma push_target (x : ChainGroup k X n) : SupportedIn (Set.range f) ((mapChains f).f x) := by
  apply mem_of_support (f := (mapChains (k := k) f).f) (L := (supportedComplex k (Set.range f)).S) ?_ x
  intro x; change SupportedIn _ ((mapChains f).f (basis x) : ChainGroup k Y n); rw [map_basis]; exact SupportedIn.basis fun _ => mem_range_self _
lemma push_carry (w : MapsTo f A D) : MapsInto (supportedComplex k A) (supportedComplex k D)
    (mapChains f) := by
  intro n; apply supported_le_of_generators A; intro x hx; rw [Submodule.mem_comap, map_basis]; exact SupportedIn.basis fun v => w (hx v)
lemma push_image (w : SupportedIn A x) : SupportedIn (f '' A) ((mapChains f).f x) :=
    push_carry _ (mapsTo_image f A) n w

-- inclusion from subspace. Show range precisely masks A. General isInducing & injective.

def subtypeMap (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
lemma embed_range (w : IsEmbedding f) : LinearMap.range
    ((mapChains f).f : ChainGroup k X n →ₗ[k] ChainGroup k Y n) =
    (supportedComplex k (Set.range f)).S := by
  refine le_antisymm ?_ (supported_le_of_generators _ ?_)
  · rintro _ ⟨x, rfl⟩; exact push_target _ x
  intro y hy
  choose a ha using hy
  have hb : Continuous a := w.continuous_iff.mpr (by rw [show (f ∘ a) = (y : Δ n → Y) from funext ha]; exact y.continuous)
  refine ⟨basis (show Simplex X n from ⟨a, hb⟩),?_⟩
  rw [map_basis]; exact congrArg _ (ContinuousMap.ext ha)

lemma injective_mapChains (F : Function.Injective f) : Function.Injective
    ((mapChains f).f : ChainGroup k X n →ₗ[k] ChainGroup k Y n) := by
  let l : ChainGroup k X n →ₗ[k] ChainGroup k Y n := Finsupp.lmapDomain k k (fun x : Simplex X n => f.comp x)
  have hl : l = (mapChains f).f := ext_on_simplices fun x => by
    rw [map_basis]; apply Finsupp.mapDomain_single (b := (1 : k))
  rw [←hl]
  exact Finsupp.mapDomain_injective (f := fun x : Simplex X n => f.comp x) (fun _ _ h => ContinuousMap.ext fun t => F (DFunLike.congr_fun h t))

lemma subspaceInclusion_range (A : Set X) : LinearMap.range
    ((mapChains (subtypeMap A)).f : ChainGroup k A n →ₗ[k] ChainGroup k X n)=(supportedComplex k A).S := by
  rw [embed_range (k := k) _ IsEmbedding.subtypeVal, show Set.range (subtypeMap A) = A from Subtype.range_val]

variable (A)
def subspaceInclusion : Hom (chain k A) (supportedComplex k A).complex :=
  ⟨((mapChains (subtypeMap A)).f).codRestrict _ fun x => by rw [← subspaceInclusion_range]; exact LinearMap.mem_range_self _ _,
    fun x => Subtype.ext ((mapChains _).comm x)⟩
lemma subspaceInclusion_inc : (subspaceInclusion (k := k) A).compose
    (supportedComplex k A).inclusion = mapChains (subtypeMap A) := Hom.ext _ _ fun _ _ => rfl
lemma subspaceInclusion_eq {x : ChainGroup k A n} : (supportedComplex k A).inclusion.f
    ((subspaceInclusion A).f x) = (mapChains (subtypeMap A)).f x := rfl
lemma subspaceInclusion_bij : ∀ n, Bijective (@(subspaceInclusion (k := k) A).f n) := by
  intro n; refine ⟨fun x y h => injective_mapChains _ (show Injective (subtypeMap A) from Subtype.val_injective) ?_, fun y => ?_⟩
  · exact congrArg Subtype.val h
  have h := show y.1 ∈ LinearMap.range ((mapChains (subtypeMap A)).f : ChainGroup k A n →ₗ[k] ChainGroup k X n) from (subspaceInclusion_range A).ge y.2; obtain ⟨x,hx⟩ := h; exact ⟨x,Subtype.ext hx⟩
lemma subspaceInclusion_iso : (subspaceInclusion A (k := k)).QuasiIso :=
    Hom.quasiIso_of_bijective _ (subspaceInclusion_bij _)
-- genuine relative sequence with ambient chains on both ends; here `(zone k A).rel` is manifest quotient
lemma pair_seq : ShortExact (mapChains (k := k) (subtypeMap A))
    (supportedComplex k A).quotientMap := by
  refine ⟨fun n => injective_mapChains _ (show Injective (subtypeMap A) from Subtype.val_injective), (supportedComplex k A).shortExact.surj, fun n x => ?_⟩
  rw [(supportedComplex k A).reduced_ker, ← subspaceInclusion_range]; exact Iff.rfl
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
