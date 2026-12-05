module

public import OAI.AlgebraicTopology.AugmentedSingular.SmallChains
public import OAI.AlgebraicTopology.AugmentedComplex.SmallChains

namespace OAI

@[expose] public section

/-!
Excision for relative singular homology using chains subordinate to a cover.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular
open Set Function Topology TopologicalSpace Filter AugmentedComplex AugmentedComplex.Subcomplex Subdivide
universe u v w
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w}
 [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {A B : Set X}

lemma iteratedHomotopy_mapsInto (t : ℕ) {A : AugmentedComplex.Subcomplex (chain k X)}
    (a : MapsInto A A subdivisionMap) (b : subdivisionHomotopy.PreservesSubcomplex A A) :
    (iteratedHomotopy t).PreservesSubcomplex A A := by
 induction t with
 | zero =>
   intro n x hx; rw [Submodule.mem_comap]
   -- definitional simplification across proof cast
   change (0 : ChainGroup k X n→ₗ[k] ChainGroup k X (n+1)) x∈ _
   rw [LinearMap.zero_apply]; exact A.S.zero_mem
 | succ t ih =>
   intro n x hx; rw [Submodule.mem_comap]; change (iteratedHomotopy t).l x+subdivisionHomotopy.l ((iterateSubdivision t).f x) ∈ _
   exact A.S.add_mem (ih _ hx) (b _ (iterateSubdivision_mapsInto a t n hx))

def cellUnion (k : Type u) [CommRing k] (A B : Set X) :=
    (supportedComplex k A).plus (supportedComplex k B)
abbrev fullSubcomplex (k : Type u) [CommRing k] (X : Type v) [TopologicalSpace X] :=
    supportedComplex k (Set.univ : Set X)
lemma sum_le_union (A B : Set X) : ContainedIn (cellUnion k A B) (supportedComplex k (A ∪ B)) := fun n => sup_le (contained subset_union_left n) (contained subset_union_right n)
lemma mem_sum_iff (A B : Set X) (x : ChainGroup k X n) : x ∈
    (cellUnion k A B).S ↔ ∃ a, SupportedIn A a ∧ ∃ b, SupportedIn B b ∧ a+b = x :=
    mem_plus (supportedComplex k A) _

variable (h : A ∪ B ⊆ interior A ∪ interior B)

lemma smallChain_approximation (h : A ∪ B ⊆ interior A ∪ interior B) : Approximates
    (cellUnion k A B) (supportedComplex k (A ∪ B)) := by
  refine ⟨sum_le_union _ _, fun {n x} p c => ?_⟩
  obtain ⟨t, F⟩ := (SmallChains.eventually_small_chain (contained h _ p)).exists
  have V := iteratedHomotopy_mapsInto t (A := cellUnion k A B) (preserves_sum (subdivide_carry A) (subdivide_carry B)) (homotopy_preserves_sum (subdivisionHomotopy_keeps A) (subdivisionHomotopy_keeps B))
  refine ⟨(iteratedHomotopy t).l x, iteratedHomotopy_mapsInto t (subdivide_carry _) (subdivisionHomotopy_keeps _) _ p,?_⟩
  cases n with
  | zero => exact (show x-(chain k X).d ((iteratedHomotopy t).l x) = (iterateSubdivision t).f x by rw [←(iteratedHomotopy t).homotopy_zero, show (Hom.id _).f (A := chain k X) x = x from rfl, sub_sub_cancel]).symm ▸ F
  | succ n =>
    have e : x-(iterateSubdivision t).f x = (chain k X).d ((iteratedHomotopy t).l x)+(iteratedHomotopy t).l ((chain k X).d x) := (iteratedHomotopy t).homotopy_succ x
    rw [show x-(chain k X).d ((iteratedHomotopy t).l x) = (iteratedHomotopy t).l ((chain k X).d x)+(iterateSubdivision t).f x by rw [sub_eq_iff_eq_add]; exact (eq_add_of_sub_eq e).trans (by abel)]
    exact (cellUnion k A B).S.add_mem (V _ (((cellUnion k A B).relativeCycle_iff _).mp c)) F

lemma quasiIso_full_inclusion : (fullSubcomplex k X).inclusion.QuasiIso :=
    Hom.quasiIso_of_bijective _ (fun _ => ⟨Subtype.val_injective,
  fun x => ⟨(fullSubcomplex k X).term x (supportedIn_all _), rfl⟩⟩)

theorem quasiIso_of_interior_cover (E : Set.univ ⊆ interior A ∪ interior B) :
    (cellUnion k A B).inclusion.QuasiIso := by
 have Q := smallChain_approximation (k := k) (A := A) (B := B) ((subset_univ _).trans E); rw [show A ∪ B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
 rw [←inc_comp_inclusionMap (p := Q.le)]; exact Hom.QuasiIso.comp Q.quasiIso quasiIso_full_inclusion

-- classic relative excision for an embedding. Work with B on target and preimage on source.
variable (f : C(Y, X)) (w : IsEmbedding f)
include w

lemma supported_pushforward_iff (x : ChainGroup k Y n) : SupportedIn B
    ((mapChains f).f x) ↔ SupportedIn (f ⁻¹' B) x := by
 refine ⟨fun U => ?_, fun V => push_carry f (A := _) (D := B) (fun _ h => h) n V⟩
 have H := supported_inter U (push_target f x)
 let g := f.comp (subtypeMap (f ⁻¹' B))
 have e : Set.range g = B ∩ Set.range f  := by
   ext y; constructor
   · rintro ⟨⟨z, hz⟩, rfl⟩; exact ⟨hz, z, rfl⟩
   rintro ⟨hx, z, rfl⟩; exact ⟨⟨z, hx⟩, rfl⟩
 rw [SupportedIn,← e,← embed_range g (w.comp IsEmbedding.subtypeVal)] at H
 obtain ⟨z, hz⟩ := H; dsimp only [g] at hz; rw [← pushforward_comp] at hz
 apply (injective_mapChains f w.injective hz).symm ▸ (show SupportedIn _ ((mapChains (subtypeMap (f ⁻¹' B))).f z) from ?_); exact (subspaceInclusion_range (f ⁻¹' B)).le (show _ ∈ LinearMap.range ((mapChains (k := k) (subtypeMap (f ⁻¹' B))).f) from ⟨z, rfl⟩)

lemma relative_cycle_iff (x : ChainGroup k Y n) : (supportedComplex k B).RelativeCycle
    ((mapChains f).f x) ↔ (supportedComplex k (f ⁻¹' B)).RelativeCycle x := by
 cases n with
 | zero => exact ⟨fun _ => Cycle.degree_zero _, fun _ => Cycle.degree_zero _⟩
 | succ n => rw [relativeCycle_iff, relativeCycle_iff, Hom.comm]; exact supported_pushforward_iff f w _

omit w in
def relativePushforward (B : Set X) : Hom (supportedComplex k (f ⁻¹' B)).quotientComplex
    (supportedComplex k B).quotientComplex :=
    relativeMap (push_carry f (A := f ⁻¹' B) (D := B) (fun _ h => h))
-- (Z,Z outside K) restriction etc later

-- surj & inj homology. Include ordinary supp convention.
theorem excision (E : Set.univ ⊆ interior (Set.range f) ∪ interior B) :
    (relativePushforward f (k := k) B).QuasiIso := by
  let A := Set.range f
  have a : Approximates (cellUnion k A B) (fullSubcomplex k X) := by
    have Q := smallChain_approximation (k := k) (A := A) (B := B) ((subset_univ _).trans E); rwa [show A ∪ B = Set.univ from Set.Subset.antisymm (subset_univ _) (E.trans (union_subset_union interior_subset interior_subset))] at Q
  intro n
  let D := (supportedComplex k (f ⁻¹' B))
  let T := cellUnion k A B
  have L : ContainedIn (supportedComplex k B) T := right_le_sum (supportedComplex k A) (supportedComplex k B)
  have N (j) (x : ChainGroup k Y j) : ((mapChains f).f x) ∈ T.S := left_le_sum (supportedComplex k A) (supportedComplex k B) j (push_target f x)
  have J {j} (x : ChainGroup k Y j) : (relativePushforward f B).f (D.quotientMap.f x) = (supportedComplex k B).quotientMap.f ((mapChains f).f x) := rfl
  refine ⟨(relativePushforward ..).injective_iff.mpr ?_, (relativePushforward ..).surjective_iff.mpr ?_⟩
  · intro x p q; obtain ⟨x, rfl⟩ := D.exists_lift x
    obtain ⟨y, V⟩ := ((supportedComplex k B).relativeBoundary_iff ((mapChains f).f x)).mp q
    have W : T.RelativeCycle y := (T.relativeCycle_iff y).mpr (by simpa only [sub_add_cancel] using T.S.add_mem (L _ V) (N _ x))
    obtain ⟨z, _, Hz⟩ := a.reduce_cycle (supportedIn_all y) W; obtain ⟨r, K, s, S, b⟩ := (mem_sum_iff A B _).mp Hz
    obtain ⟨l,rfl⟩ := (show r∈ LinearMap.range ((mapChains f).f : ChainGroup k Y (n+1) →ₗ[k] ChainGroup k X (n+1)) from (embed_range f w).ge K)
    refine (D.relativeBoundary_iff x).mpr ⟨l, (supported_pushforward_iff f w _).mp ?_⟩
    rw [map_sub, ← Hom.comm]
    apply (show (chain k X).d ((mapChains f).f l)-(mapChains f).f x = (chain k X).d y-(mapChains f).f x-(chain k X).d s from ?_).symm ▸ SupportedIn.sub V S.δ
    have e := DFunLike.congr_arg (chain k X).d b; rw [map_add, map_sub, (chain k X).sq, sub_zero] at e
    rw [← e]; abel
  intro x p; obtain ⟨x, rfl⟩ := (supportedComplex k B).exists_lift x
  have W : T.RelativeCycle x := RelativeCycle.mono p L
  obtain ⟨z, _, Hz⟩ := a.reduce_cycle (supportedIn_all x) W; obtain ⟨r, K, s, S, b⟩ := (mem_sum_iff A B _).mp Hz
  obtain ⟨l,rfl⟩ := (show r∈ LinearMap.range ((mapChains f).f : ChainGroup k Y n →ₗ[k] ChainGroup k X n) from (embed_range f w).ge K)
  have e : (mapChains f).f l = x-(chain k X).d z-s := eq_sub_of_add_eq b
  refine ⟨D.quotientMap.f l, (relative_cycle_iff f w _).mp (show (supportedComplex k B).RelativeCycle ((mapChains f).f l) by rw [e]; exact RelativeCycle.sub (RelativeCycle.sub p (RelativeCycle.of (Cycle.d z))) (RelativeCycle.away S)),?_⟩
  rw [J, e,← map_sub]
  refine ((supportedComplex k B).relativeBoundary_iff _).2 ⟨-z,?_⟩
  rw [map_neg, show -(chain k X).d z-(x-(chain k X).d z-s-x) = s by abel]; exact S
end AlgebraicTopology.AugmentedSingular

end

end

end OAI
