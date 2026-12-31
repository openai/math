module

public import OAI.NumberTheory.Langlands.AG.Root
public import OAI.NumberTheory.Langlands.AG.GPush
public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
import OAI.NumberTheory.Langlands.AG.Exact

/-!
# Absolute Frobenius pushforward on G via roots
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k]

/-- Scheme theory inputs for Frobenius arguments. -/
class RootGeoAPI : Prop where
  fts (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [FTSep X] : FTSep (X.baseChange (rootTwist p))
  qp (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [QP X] : QP (X.baseChange (rootTwist p))
  affine (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [FTSep X] : Affine (X.rootProjHom p)
  proper (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (X : Space k) [FTSep X] : Proper (X.rootProjHom p)

namespace G

variable {k} {X : Space k} [FTSep X] {M : QC X} {s : Set X.Pt}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma fr_cl [GFrAPI k] (hm : M.CohOn s) :
    fr s (cl s M) = cl s ((QC.frobPush p X).obj M) :=
  GFrAPI.isFr s p hm

variable [RootGeoAPI k] [GRootAPI k] [GPushAPI k]

lemma fr_coh (hm : M.CohOn s) : ((QC.frobPush p X).obj M).CohOn s :=
  letI := RootGeoAPI.fts p X
  (root_coh p hm).push (RootGeoAPI.proper p X) (fun _ h => h)

lemma isFr_root (s : Set X.Pt) :
    IsFr ((push (X.rootProjHom p) _ s).comp (root p s)) := by
  intro q _ _ _
  obtain rfl : p = q := by
    let := ZeroCast.charP k p
    exact (ringChar.eq k p).symm.trans (by let := ZeroCast.charP k q; exact ringChar.eq k q)
  intro M hm
  have := RootGeoAPI.fts p X
  rw [LinearMap.comp_apply, root_cl p hm,
    push_affine (RootGeoAPI.proper p X) (RootGeoAPI.affine p X) _ (root_coh p hm)]
  exact fun _ h => h

include p in
lemma isFr (s : Set X.Pt) : IsFr (fr s) :=
  Classical.epsilon_spec ⟨_,isFr_root p s⟩

lemma fr_root (z : G s) : fr s z = push (X.rootProjHom p) _ s (root p s z) := by
  have h : fr s = (push (X.rootProjHom p) _ s).comp (root p s) :=
    K0.ext (fun _ hm => (isFr p s p hm).trans (isFr_root p s p hm).symm)
  exact LinearMap.congr_fun h z

variable (k)
include p

lemma frAPI : GFrAPI k where
  isFr := isFr p
  natural := by
    intro X _ s t h z
    induction z using K0.induction with
    | cl M hm =>
      rw [incl_cl h hm, isFr p t p (hm.mono h), isFr p s p hm]
      exact (incl_cl h (fr_coh p hm)).symm
    | _ => simp only [map_zero, map_add, map_smul, *]

end G
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG

open Space

namespace QC

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l) {X : Space k} {M : QC X}

lemma IsFinite.bc (hm : M.IsFinite) : ((baseChange σ).obj M).IsFinite := by
  intro A x
  exact hm (A := restrictAlg σ A) x

lemma finite_bc_iff (τ : l →+* k) (h : τ.comp σ = .id k) :
    ((baseChange σ).obj M).IsFinite ↔ M.IsFinite := by
  refine ⟨fun hm => ?_,IsFinite.bc σ⟩
  have h' : ((baseChange (τ.comp σ)).obj M).IsFinite := hm.bc τ
  rw [h] at h'
  exact h'

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma smallSupport_bc_root (M : QC X) :
    ((baseChange (rootTwist p)).obj M).smallSupport =
      ptMap (X.rootProjHom p) ⁻¹' M.smallSupport := by
  ext t
  induction t using Pt.inductionField with
  | point K x =>
    rw [smallSupport_field, Set.mem_preimage, ptMap_point]
    let A := CommAlgCat.of k K
    change _ ↔ point (X.map (rootProj p A) x) _ ∈ _
    erw [point_map]
    let B := rootAlg p A
    let b : Algebra k K := (inferInstance : Algebra k B)
    have h : primeMap (rootProj p A) (⊥ : PrimeSpectrum K) = (⊥ : PrimeSpectrum K) :=
      @Subsingleton.elim (PrimeSpectrum K) _ _ _
    rw [h]
    exact (@smallSupport_field _ _ X K _ b M x).symm

end QC

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma QC.CohOn.bc_root {X : Space k} {s : Set X.Pt} {M : QC X} (hm : M.CohOn s) :
    ((baseChange (rootTwist p)).obj M).CohOn (ptMap (X.rootProjHom p) ⁻¹' s) :=
  ⟨hm.finite.bc _, by rw [smallSupport_bc_root]; exact Set.preimage_mono hm.support⟩

lemma rootAPI (k : Type) [Field k] : GRootAPI k where
  root_coh p _ _ _ _ _ _ hm := hm.bc_root p
  root_cl p _ _ _ _ _ _ _ hm :=
    K0.lift_functor (QC.baseChange (rootTwist p)) (fun _ h => h.bc_root p) hm

lemma G.root_surjective_all [GBasic k] [GRootAPI k] (X : Space k)
    [FTSep X] [FTSep (X.baseChange (rootTwist p))] :
    Function.Surjective (root p (Set.univ : Set X.Pt)) := by
  intro z
  induction z using K0.induction with
  | zero => exact ⟨_,map_zero _⟩
  | add _ _ h h' => obtain ⟨_,rfl⟩ := h; obtain ⟨_,rfl⟩ := h'; exact ⟨_,map_add ..⟩
  | smul _ _ h => obtain ⟨_,rfl⟩ := h; exact ⟨_,map_smul ..⟩
  | cl N hn =>
    let F := QC.baseChange (X := X) (rootTwist p)
    let e := F.objObjPreimageIso N
    have := hn.finite.quotient e.inv
    have hm := (QC.finite_bc_iff _ (pfrob k p) (RingHom.ext (pfrob_pfrobEquiv_symm k p))).mp this
    exact ⟨_,(root_cl p hm.cohOn).trans (cl_iso _ e)⟩

end OAI.NumberTheory.Langlands.AG
