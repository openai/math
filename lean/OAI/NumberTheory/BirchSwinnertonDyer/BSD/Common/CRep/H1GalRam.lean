module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep

/-!
# Low-degree cohomology and restricted ramification

The projection from the absolute Galois group to the Galois group with
restricted ramification identifies H¹ of the latter with classes where
all inertia outside S belong to the kernel of the cocycle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
    {s : Set Nat.Primes} {R : Type} [CommRing R]
    (M : CRep R (GalRam K s)) {N : CRep R (GalAbs K)}

/-- Localization on H¹. -/
abbrev locH1 (r : Ref K) (v : Place K) :
    M.H1 →ₗ[R] (M.loc r v).H1 :=
  M.restH1 (GalRam.loc s r v)

lemma transportHom_locH1 (r r' : Ref K) (v : Place K) (c : M.H1) :
    (M.transportHom r r' v).H1 (M.locH1 r v c) = M.locH1 r' v c := by
  have h (σ) : GalRam.proj K s (r.transport r' v) * GalRam.loc s r v σ =
      GalRam.loc s r' v σ * GalRam.proj K s (r.transport r' v) := by
    simp only [GalRam.loc_apply, ← map_mul, r.transport_loc r' v σ]
  exact M.conjResHom_restH1 _ _ _ h c

variable (e : M.absGal ≅ N)

/-- Comparison on invariants. -/
def inflateInv : M.invariants ≃ₗ[R] N.invariants :=
  (LinearEquiv.ofBijective _ (M.restInv_bijective _ (GalRam.proj_surjective K s))).trans
    (invCongr e)

@[simp] lemma inflateInv_val (x : M.invariants) :
    (M.inflateInv e x).val = e.hom x.val := rfl

/-- Comparison on cocycles. -/
def inflateZ1 : M.Z1 →ₗ[R] N.Z1 :=
  mapZ1 (GalRam.proj K s) e.hom

@[simp] lemma inflateZ1_apply (z : M.Z1) (σ) :
    M.inflateZ1 e z σ = e.hom (z (GalRam.proj K s σ)) := rfl

/-- Comparison on H¹. -/
def inflateH1 : M.H1 →ₗ[R] N.H1 :=
  mapH1 (GalRam.proj K s) e.hom

lemma inflateH1_eq (c : M.H1) :
    M.inflateH1 e c = h1Congr e (M.restH1 (GalRam.proj K s) c) := by
  cases c; rfl

@[simp] lemma inflateH1_mk (z : M.Z1) :
    M.inflateH1 e (H1.mk z) = H1.mk (M.inflateZ1 e z) := rfl

lemma inflateH1_injective : Function.Injective (M.inflateH1 e) := by
  intro x y h
  rw [inflateH1_eq, inflateH1_eq] at h
  exact M.restH1_injective _ (GalRam.proj_surjective K s) ((h1Congr e).injective h)

lemma mem_range_inflateH1_proj (c : N.H1) :
    c ∈ (M.inflateH1 e).range ↔ GalRam.subgroup K s ≤ c.ker := by
  obtain ⟨c, rfl⟩ := (h1Congr e).surjective c
  rw [ker_h1Congr, ← GalRam.proj_ker]
  rw [← M.mem_range_restH1_ker _ (GalRam.isQuotientMap_proj K s)]
  constructor
  · rintro ⟨x, hx⟩
    rw [inflateH1_eq] at hx
    exact ⟨x, (h1Congr e).injective hx⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, M.inflateH1_eq e x⟩

lemma mem_range_inflateH1 [T2Space N] (c : N.H1) :
    c ∈ (M.inflateH1 e).range ↔ ∀ v : FPlace K, v.p ∉ s → v.inertia ≤ c.ker :=
  (M.mem_range_inflateH1_proj e c).trans
    ⟨fun h v hv => (GalRam.inertia_le_subgroup v hv).trans h,
      GalRam.subgroup_le c.isClosed_ker⟩

lemma inertia_le_inflateH1_ker (c : M.H1) (v : FPlace K) (hv : v.p ∉ s) :
    v.inertia ≤ (M.inflateH1 e c).ker :=
  (GalRam.inertia_le_subgroup v hv).trans
    ((M.mem_range_inflateH1_proj e _).mp ⟨c, rfl⟩)

/-- Comparison isomorphism at a place. -/
def inflateLocIso (r : Ref K) (v : Place K) :
    M.loc r v ≅ N.res (r.loc v) :=
  (resFunctor (r.loc v)).mapIso e

lemma inflateLocIso_hom_apply (r : Ref K) (v : Place K) (x : M) :
    (M.inflateLocIso e r v).hom x = e.hom x := rfl

lemma inflateLocIso_inv_apply (r : Ref K) (v : Place K) (x : N) :
    (M.inflateLocIso e r v).inv x = e.inv x := rfl

lemma inflateH1_loc (r : Ref K) (v : Place K) (c : M.H1) :
    N.restH1 (r.loc v) (M.inflateH1 e c) =
      h1Congr (M.inflateLocIso e r v) (M.locH1 r v c) := by
  cases c; rfl

lemma inertia_le_ker_iff (r : Ref K) (v : FPlace K) (c : N.H1) :
    v.inertia ≤ c.ker ↔
      localInertia v.Completion ≤ (N.restH1 (r.loc (.finite v)) c).ker := by
  rw [ker_restH1]
  constructor
  · intro h σ hσ
    change r.loc (.finite v) σ ∈ c.ker
    rw [(Ref.canon K).loc_eq_conj]
    exact (inferInstance : c.ker.Normal).conj_mem _ (h ⟨σ, hσ, rfl⟩) _
  · rintro h _ ⟨σ, hσ, rfl⟩
    change (Ref.canon K).loc (.finite v) σ ∈ c.ker
    rw [r.loc_eq_conj]
    exact (inferInstance : c.ker.Normal).conj_mem _ (h hσ) _

lemma unram_locH1 (r : Ref K) (c : M.H1) (v : FPlace K) (hv : v.p ∉ s) :
    localInertia v.Completion ≤ (M.locH1 r (.finite v) c).ker := by
  let e := Iso.refl M.absGal
  have h := (inertia_le_ker_iff r v _).mp (M.inertia_le_inflateH1_ker e c v hv)
  rwa [inflateH1_loc, ker_h1Congr] at h

lemma unram_inflate (e : M.absGal ≅ N) : N.UnramOutside s := by
  intro v hv σ hσ
  obtain ⟨h, _⟩ := (H1.mem_ker _ _).mp (M.inertia_le_inflateH1_ker e 0 v hv hσ)
  exact h

lemma loc_unram_inflate (e : M.absGal ≅ N) (r : Ref K) (v : FPlace K) (hv : v.p ∉ s) :
    localInertia v.Completion ≤ (N.res (r.loc (.finite v))).ρ.ker := by
  intro σ hσ
  obtain ⟨h, _⟩ := (H1.mem_ker _ _).mp
    ((inertia_le_ker_iff r v _).mp (M.inertia_le_inflateH1_ker e 0 v hv) hσ)
  exact h

section Natural
variable {M} {M' : CRep R (GalRam K s)} {N' : CRep R (GalAbs K)}
    (e' : M'.absGal ≅ N') (u : M ⟶ M') (v : N ⟶ N')
    (h : u.absGal ≫ e'.hom = e.hom ≫ v)

include h

lemma inflateH1_natural (c : M.H1) :
    M'.inflateH1 e' (u.H1 c) = v.H1 (M.inflateH1 e c) :=
  DFunLike.congr_fun (mapH1_square _ _ _ _ _ h) c

lemma inflateLocIso_natural (r : Ref K) (w : Place K) :
    u.loc r w ≫ (M'.inflateLocIso e' r w).hom =
    (M.inflateLocIso e r w).hom ≫ v.res (r.loc w) :=
  congrArg (fun f => f.res (r.loc w)) h

lemma inflateLocIso_H1_natural (r : Ref K) (w : Place K) (c : (M.loc r w).H1) :
    h1Congr (M'.inflateLocIso e' r w) ((u.loc r w).H1 c) =
      (v.res (r.loc w)).H1 (h1Congr (M.inflateLocIso e r w) c) := by
  rw [h1Congr_apply, ← LinearMap.comp_apply, ← Hom.H1_comp,
    inflateLocIso_natural e e' u v h, Hom.H1_comp, LinearMap.comp_apply, h1Congr_apply]

end Natural

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
