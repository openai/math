module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rep

/-!
# Representations and restricted ramification
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory Function Topology

variable {R : Type} [CommRing R]

section Descent
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {X Y : CRep R G}

/-- Full faithfulness half of inflation. -/
abbrev ofRes (φ : H →ₜ* G) (hs : Surjective φ)
    (f : X.res φ ⟶ Y.res φ) : X ⟶ Y :=
  ⟨f.hom, fun g x => by obtain ⟨h,rfl⟩ := hs g; exact f.comm h x, f.cont⟩

lemma isClosed_ker (X : CRep R G) [T2Space X] :
    IsClosed (X.ρ.ker : Set G) := by
  have : (X.ρ.ker : Set G) = {g | ∀ x, X.ρ g x = x} := by
    ext g
    exact LinearMap.ext_iff (f := X.ρ g) (g := (1 : Module.End R X))
  rw [this, _root_.Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_ρ continuous_id' continuous_const) continuous_const

end Descent

variable {K : Type} [Field K] [NumberField K] [Places K]
    {s t : Set Nat.Primes} {M N : CRep R (GalRam K s)}

/-- Restriction to a place via chosen reference. -/
abbrev loc (M : CRep R (GalRam K s)) (r : Ref K) (v : Place K) :
    CRep R (GalAbs v.Completion) :=
  M.res (GalRam.loc s r v)

abbrev Hom.loc (f : M ⟶ N) (r : Ref K) (v : Place K) :
    M.loc r v ⟶ N.loc r v :=
  f.res (GalRam.loc s r v)

abbrev absGal (M : CRep R (GalRam K s)) : CRep R (GalAbs K) :=
  M.res (GalRam.proj K s)

abbrev Hom.absGal (f : M ⟶ N) : M.absGal ⟶ N.absGal :=
  f.res (GalRam.proj K s)

abbrev enlarge (M : CRep R (GalRam K s)) (h : s ⊆ t) : CRep R (GalRam K t) :=
  M.res (GalRam.transition K h)

abbrev Hom.enlarge (f : M ⟶ N) (h : s ⊆ t) :
    M.enlarge h ⟶ N.enlarge h :=
  f.res (GalRam.transition K h)

lemma absGal_enlarge (h : s ⊆ t) : (M.enlarge h).absGal = M.absGal := rfl

lemma loc_enlarge (h : s ⊆ t) (r : Ref K) (v : Place K) :
    (M.enlarge h).loc r v = M.loc r v := rfl

section Descend

abbrev UnramOutside (M : CRep R (GalAbs K)) (s : Set Nat.Primes) : Prop :=
  ∀ v : FPlace K, v.p ∉ s → v.inertia ≤ M.ρ.ker

lemma unram_absGal (M : CRep R (GalRam K s)) : M.absGal.UnramOutside s := by
  intro v hv σ hσ
  have : GalRam.proj K s σ = 1 := GalRam.inertia_proj v hv hσ
  change M.ρ (GalRam.proj K s σ) = 1
  rw [this, map_one]

lemma UnramOutside.mono {M : CRep R (GalAbs K)} (h : M.UnramOutside s) (hst : s ⊆ t) :
    M.UnramOutside t :=
  fun v hv => h v (mt (@hst _) hv)

/-- Descend the action. The inflation of this is definitionally the original action. -/
abbrev descend (M : CRep R (GalAbs K)) [T2Space M] (h : M.UnramOutside s) :
    CRep R (GalRam K s) :=
  of (QuotientGroup.lift (GalRam.subgroup K s) M.ρ (GalRam.subgroup_le M.isClosed_ker h)) (by
    have hq : IsQuotientMap (Prod.map (GalRam.proj K s) (id : M → M)) :=
      ((GalRam.isOpenMap_proj K s).prodMap .id).isQuotientMap
        ((GalRam.proj K s).continuous.prodMap continuous_id)
        ((GalRam.proj_surjective K s).prodMap surjective_id)
    exact hq.continuous_iff.mpr M.cont)

lemma absGal_descend (M : CRep R (GalAbs K)) [T2Space M] (h : M.UnramOutside s) :
    (M.descend h).absGal = M := rfl

abbrev Hom.descend {M N : CRep R (GalAbs K)} [T2Space M] [T2Space N] (f : M ⟶ N)
    (hM : M.UnramOutside s) (hN : N.UnramOutside s) :
    M.descend hM ⟶ N.descend hN :=
  ofRes _ (GalRam.proj_surjective K s) f

end Descend

section FiniteLevel
variable {S T : Finset Nat.Primes}

/-- Same as `enlarge`, specialized to `GalS`. -/
abbrev enlargeS (M : CRep R (GalS K S)) (h : S ⊆ T) : CRep R (GalS K T) :=
  M.enlarge h

abbrev Hom.enlargeS {M N : CRep R (GalS K S)} (f : M ⟶ N) (h : S ⊆ T) :
    M.enlargeS h ⟶ N.enlargeS h :=
  f.enlarge h

end FiniteLevel

section Transport
variable (r r' : Ref K) (v : Place K)

def transportHom (M : CRep R (GalRam K s)) : M.loc r v ⟶ M.loc r' v where
  hom := M.absGal.ρ (r.transport r' v)
  comm σ x := by
    have h := congrArg (fun g => M.absGal.ρ g x) (r.transport_loc r' v σ)
    dsimp only at h
    rw [map_mul, map_mul] at h
    exact h
  cont := continuous_ρ continuous_const continuous_id

lemma transportHom_apply (x) :
    transportHom r r' v M x = M.absGal.ρ (r.transport r' v) x := rfl

lemma transportHom_nat (f : M ⟶ N) :
    f.loc r v ≫ transportHom r r' v N = transportHom r r' v M ≫ f.loc r' v :=
  hom_ext fun _ => (f.absGal.comm _ _).symm

lemma transportHom_self : transportHom r r v M = 𝟙 _ := by
  apply hom_ext
  intro x
  change M.absGal.ρ (r.transport r v) x = x
  rw [Ref.transport_self, map_one]
  rfl

lemma transportHom_trans (r'' : Ref K) :
    transportHom r r'' v M = transportHom r r' v M ≫ transportHom r' r'' v M := by
  apply hom_ext
  intro x
  change M.absGal.ρ (r.transport r'' v) x = _
  rw [r.transport_trans r', map_mul]
  rfl

def transportIso (M : CRep R (GalRam K s)) : M.loc r v ≅ M.loc r' v where
  hom := transportHom r r' v M
  inv := transportHom r' r v M
  hom_inv_id := (transportHom_trans ..).symm.trans (transportHom_self ..)
  inv_hom_id := (transportHom_trans ..).symm.trans (transportHom_self ..)

end Transport

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
