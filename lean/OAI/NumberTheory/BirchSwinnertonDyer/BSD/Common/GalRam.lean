module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Galois group with restricted ramification

Cut out by killing inertia outside a set of rational primes. The compact
complex will use finite `S`; we also want infinite sets like the complement of
one prime. No condition at infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function Topology

variable (K : Type) [Field K] [NumberField K] [Places K] (s : Set Nat.Primes)

def GalRam.generated : Subgroup (GalAbs K) :=
  (Subgroup.normalClosure (⋃ (v : FPlace K) (_ : v.p ∉ s), (v.inertia : Set (GalAbs K)))).topologicalClosure

-- Keep the relation itself irreducible; kernel comparisons at different
-- levels might otherwise unfold the normal closures.
opaque GalRam.rel : {N : Subgroup (GalAbs K) // N = GalRam.generated K s} :=
  ⟨_, rfl⟩

def GalRam.subgroup := (GalRam.rel K s).1

lemma GalRam.subgroup_eq : GalRam.subgroup K s = GalRam.generated K s := (GalRam.rel K s).2

instance : (GalRam.subgroup K s).Normal := by
  rw [GalRam.subgroup_eq]
  exact Subgroup.is_normal_topologicalClosure _

instance : IsClosed (GalRam.subgroup K s : Set (GalAbs K)) := by
  rw [GalRam.subgroup_eq]
  exact isClosed_closure

/-- Galois group with restricted ramification (no condition at infinity). -/
def GalRam : Type := GalAbs K ⧸ GalRam.subgroup K s
deriving Group, TopologicalSpace, IsTopologicalGroup, T2Space, CompactSpace

/-- Finite-places version. -/
abbrev GalS (S : Finset Nat.Primes) := GalRam K S

namespace GalRam

instance [SecondCountableTopology (GalAbs K)] : SecondCountableTopology (GalRam K s) :=
  inferInstanceAs (SecondCountableTopology (GalAbs K ⧸ GalRam.subgroup K s))

def proj : GalAbs K →ₜ* GalRam K s :=
  ⟨QuotientGroup.mk' (subgroup K s), (QuotientGroup.isQuotientMap_mk _).continuous⟩

lemma proj_ker : (proj K s).ker = subgroup K s := QuotientGroup.ker_mk' _

lemma isQuotientMap_proj : IsQuotientMap (proj K s) := QuotientGroup.isQuotientMap_mk _

lemma proj_surjective : Surjective (proj K s) := (isQuotientMap_proj K s).surjective

lemma isOpenMap_proj : IsOpenMap (proj K s) := QuotientGroup.isOpenMap_coe

instance : TotallySeparatedSpace (GalRam K s) := by
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y h
  obtain ⟨x,rfl⟩ := proj_surjective K s x
  obtain ⟨U, hU, hx, hy⟩ := compact_exists_isClopen_in_isOpen
    (isOpen_compl_singleton.preimage (proj K s).continuous)
    (show x ∈ proj K s ⁻¹' {y}ᶜ from h)
  exact ⟨proj K s '' U,
    ⟨(proj K s).continuous.isClosedMap _ hU.isClosed, isOpenMap_proj K s _ hU.isOpen⟩,
    ⟨x,hx,rfl⟩, by rintro ⟨z,hz,e⟩; exact hy hz e⟩

variable {K s} {t u : Set Nat.Primes}

lemma inertia_le_subgroup (v : FPlace K) (hv : v.p ∉ s) : v.inertia ≤ subgroup K s := by
  rw [subgroup_eq]
  intro σ hσ
  exact Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure (Set.mem_iUnion₂.mpr ⟨v,hv,hσ⟩))

lemma inertia_proj (v : FPlace K) (hv : v.p ∉ s) : v.inertia ≤ (proj K s).ker :=
  (proj_ker K s).symm ▸ inertia_le_subgroup v hv

lemma subgroup_le {H : Subgroup (GalAbs K)} [H.Normal] (hclosed : IsClosed (H : Set (GalAbs K)))
    (hi : ∀ v : FPlace K, v.p ∉ s → v.inertia ≤ H) : subgroup K s ≤ H := by
  rw [subgroup_eq]
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal
    (Set.iUnion₂_subset fun v hv => hi v hv)) hclosed

lemma subgroup_antitone (h : s ⊆ t) : subgroup K t ≤ subgroup K s :=
  subgroup_le inferInstance (fun v hv => inertia_le_subgroup v (mt (@h _) hv))

section Lift
variable {H : Type*} [Monoid H] [TopologicalSpace H]

lemma hom_ext {f g : GalRam K s →ₜ* H} (h : ∀ σ, f (proj K s σ) = g (proj K s σ)) : f = g := by
  ext x
  obtain ⟨σ,rfl⟩ := proj_surjective K s x
  exact h σ

variable [T1Space H] (f : GalAbs K →ₜ* H)
    (hf : ∀ v : FPlace K, v.p ∉ s → v.inertia ≤ f.ker)

def lift : GalRam K s →ₜ* H where
  toMonoidHom := QuotientGroup.lift _ f
    (subgroup_le (isClosed_singleton.preimage f.continuous) hf)
  continuous_toFun := (isQuotientMap_proj K s).continuous_iff.mpr f.continuous

@[simp]
lemma lift_proj (σ) : lift f hf (proj K s σ) = f σ := rfl

end Lift

variable (K)

def transition (h : s ⊆ t) : GalRam K t →ₜ* GalRam K s :=
  lift (proj K s) (fun v hv => inertia_proj v (mt (@h _) hv))

@[simp]
lemma transition_proj (h : s ⊆ t) (σ) :
    transition K h (proj K t σ) = proj K s σ := lift_proj _ _ _

lemma transition_surjective (h : s ⊆ t) : Surjective (transition K h) := by
  intro x
  obtain ⟨σ,rfl⟩ := proj_surjective K s x
  exact ⟨proj K t σ,transition_proj K h σ⟩

@[simp]
lemma transition_refl :
    transition K (Set.Subset.refl s) = ContinuousMonoidHom.id _ :=
  hom_ext fun _ => transition_proj K _ _

lemma transition_trans (h : s ⊆ t) (g : t ⊆ u) :
    transition K (h.trans g) = (transition K h).comp (transition K g) :=
  hom_ext fun σ => by
    change _ = transition K h (transition K g (proj K u σ))
    simp only [transition_proj]

end GalRam

namespace GalS

abbrev proj (S : Finset Nat.Primes) : GalAbs K →ₜ* GalS K S :=
  GalRam.proj K S

abbrev transition {S T : Finset Nat.Primes} (h : S ⊆ T) : GalS K T →ₜ* GalS K S :=
  GalRam.transition K (show (↑S : Set Nat.Primes) ⊆ ↑T from h)

end GalS

/-- A choice of reference place (prolongation) at each completion.
Available simultaneously to make enlargement of `S` convenient. -/
abbrev Ref := (v : Place K) → (AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion)

namespace Ref

def canon : Ref K := Place.prolong

variable {K} (r r' : Ref K) (v : Place K)

def loc : GalAbs v.Completion →ₜ* GalAbs K :=
  GalAbs.restrict (r v)

lemma loc_apply (σ) (x) : r v (r.loc v σ x) = σ (r v x) :=
  GalAbs.restrict_apply _ _ _

lemma loc_canon : (canon K).loc v = v.loc := rfl

/-- There is a unique element carrying reference r to r'. -/
lemma exists_transport : ∃! g : GalAbs K, ∀ x, r' v (g x) = r v x := by
  let := (r' v).toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq (fun x => ((r' v).commutes x).symm)
  let g := (r v).restrictNormal' (AlgebraicClosure K)
  have hg (x) : r' v (g x) = r v x := (r v).restrictNormal_commutes (AlgebraicClosure K) x
  refine ⟨g, hg, fun g' hg' => AlgEquiv.ext fun x => ?_⟩
  exact (r' v).injective ((hg' x).trans (hg x).symm)

def transport : GalAbs K := r.exists_transport r' v |>.exists.choose

lemma transport_apply (x) : r' v (r.transport r' v x) = r v x :=
  (r.exists_transport r' v).exists.choose_spec x

lemma transport_unique {g : GalAbs K} (h : ∀ x, r' v (g x) = r v x) :
    r.transport r' v = g :=
  (r.exists_transport r' v).unique (r.transport_apply r' v) h

@[simp]
lemma transport_self : r.transport r v = 1 :=
  r.transport_unique _ _ fun _ => rfl

lemma transport_trans (r'' : Ref K) :
    r.transport r'' v = r'.transport r'' v * r.transport r' v :=
  r.transport_unique _ _ (fun x => by rw [AlgEquiv.mul_apply, transport_apply, transport_apply])

lemma transport_symm : r.transport r' v = (r'.transport r v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← transport_trans, transport_self]

lemma transport_loc (σ) :
    r.transport r' v * r.loc v σ = r'.loc v σ * r.transport r' v := by
  apply AlgEquiv.ext
  intro x
  refine (show Injective (r' v) from (r' v).injective) ?_
  simp only [AlgEquiv.mul_apply, transport_apply, loc_apply]

lemma loc_eq_conj (σ) :
    r'.loc v σ = r.transport r' v * r.loc v σ * (r.transport r' v)⁻¹ := by
  rw [transport_loc, mul_inv_cancel_right]

lemma loc_injective_of_canon (h : Injective v.loc) : Injective (r.loc v) := by
  intro σ τ he
  apply h
  rw [← loc_canon, r.loc_eq_conj, he, ← loc_eq_conj]

end Ref

variable {K}

namespace GalRam

def loc (r : Ref K) (v : Place K) : GalAbs v.Completion →ₜ* GalRam K s :=
  (proj K s).comp (r.loc v)

lemma loc_apply (r : Ref K) (v : Place K) (σ) :
    loc s r v σ = proj K s (r.loc v σ) := rfl

variable {s}

lemma inertia_le_ker_loc (r : Ref K) (v : FPlace K) (hv : v.p ∉ s) :
    localInertia v.Completion ≤ (loc s r (.finite v)).ker := by
  intro σ hσ
  change proj K s (r.loc (.finite v) σ) = 1
  rw [(Ref.canon K).loc_eq_conj, map_mul, map_mul, map_inv]
  have : proj K s ((Ref.canon K).loc (.finite v) σ) = 1 :=
    inertia_proj v hv ⟨σ,hσ,rfl⟩
  rw [this, mul_one, mul_inv_cancel]

lemma transition_loc {t : Set Nat.Primes} (h : s ⊆ t) (r : Ref K) (v : Place K) (σ) :
    transition K h (loc t r v σ) = loc s r v σ :=
  transition_proj K h _

end GalRam

abbrev GalS.loc (S : Finset Nat.Primes) (r : Ref K) (v : Place K) :
    GalAbs v.Completion →ₜ* GalS K S :=
  GalRam.loc S r v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
