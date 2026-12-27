module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes

/-!
# Sha and Mordell–Weil comparison
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common BSDSpec.Elliptic Cubic CRep
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

namespace Night

def here : Points E (AlgebraicClosure ℚ) ≃+ (grp E).galPts :=
  ofPt E _

variable (K : Type) [Field K] [CharZero K]
abbrev elsewhere := ((grp E).bc (algebraMap ℚ K)).galPts

def away : Points E (AlgebraicClosure K) ≃+ elsewhere E K :=
  ofPt E (algebraMap ℚ (AlgebraicClosure K))

lemma away_act (σ : Gamma K) (x) :
    (elsewhere E K).ρ σ (away E K x) = away E K (act K σ x) :=
  map_ofPt E (σ.toAlgHom.restrictScalars ℚ) x

variable {K}

lemma away_map (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) (x) :
    (grp E).galPtsRes i (here E x) =
      away E K (WeierstrassCurve.Affine.Point.map i x) :=
  map_ofPt E i x

lemma here_act (σ : Gamma ℚ) (x) :
    (grp E).galPts.ρ σ (here E x) = here E (act ℚ σ x) :=
  map_ofPt E σ.toAlgHom x

variable {E}

lemma split_iff {z : (grp E).galPts.Z1} {f : Cochain E}
    (e : ∀ σ, z σ = here E (f σ)) (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    Split E f K ↔ (grp E).galResH1 i (H1.mk z) = 0 := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h i
    rw [GS.galResH1_mk,H1.mk_eq_zero_iff]
    refine ⟨away E K x, Z1.ext (fun σ => ?_)⟩
    erw [mapZ1_apply, coboundary_apply, e, away_act, away_map,
      hx σ _ (fun _ => (GalAbs.restrict_apply i σ _).symm), map_sub]
  · intro h j
    rw [GS.galResH1_indep _ i j, GS.galResH1_mk, H1.mk_eq_zero_iff] at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨x,rfl⟩ := (away E K).surjective x
    refine ⟨x, fun σ τ c => ?_⟩
    have et : τ = GalAbs.restrict j σ :=
      DFunLike.ext _ _ fun _ => j.injective ((c _).symm.trans (GalAbs.restrict_apply ..).symm)
    subst τ
    apply (away E K).injective
    erw [map_sub, ← away_map, ← e, ← away_act]
    exact DFunLike.congr_fun hx.symm σ

lemma mem_iff {z : (grp E).galPts.Z1} {f : Cochain E}
    (e : ∀ σ, z σ = here E (f σ)) :
    H1.mk z ∈ (grp E).sha ↔ IsSha E f := by
  rw [GS.mem_sha_iff]
  constructor
  · intro h
    refine ⟨?_, fun σ τ => ?_, ?_, fun p => ?_⟩
    · have l : IsLocallyConstant z := fun _ => z.continuous.isOpen_preimage _ (isOpen_discrete _)
      have : f = (here E).symm ∘ z := funext fun σ => by simp [e]
      exact this ▸ l.comp _
    · apply (here E).injective
      rw [map_add, ← here_act, ← e, ← e, ← e]
      exact z.mul ..
    · let v : Place ℚ := .infinite ()
      exact (split_iff (K:=ℝ) e v.prolong).mpr (h v)
    · let v : Place ℚ := .finite p
      exact (split_iff (K:=ℚ_[p]) e v.prolong).mpr (h v)
  · intro h v
    cases v with
    | infinite _ =>
      exact (split_iff e (K:=ℝ) _).mp h.real
    | finite p =>
      change Nat.Primes at p
      exact (split_iff (K:=ℚ_[p]) e _).mp (h.padic p)

lemma mk_eq {z w : (grp E).galPts.Z1} {f g : Cochain E}
    (d : ∀ σ, z σ = here E (f σ)) (e : ∀ σ, w σ = here E (g σ)) :
    H1.mk z = H1.mk w ↔ ∃ x, ∀ σ : Gamma ℚ, f σ - g σ = act ℚ σ x - x := by
  rw [H1.mk_eq_mk_iff, (here E).surjective.exists]
  refine exists_congr fun x => ?_
  rw [DFunLike.ext_iff]
  refine forall_congr' fun σ => ?_
  rw [coboundary_apply, Z1.sub_apply, here_act, d, e, ← map_sub, ← map_sub,
    (here E).injective.eq_iff, eq_comm]

abbrev Settle (E : WeierstrassCurve ℚ) := {f // IsSha E f}

def code (f : Settle E) : (grp E).galPts.Z1 :=
  Z1.mk _ (f.property.continuous.comp (here E)).continuous (fun σ τ => by
    rw [Function.comp_apply, f.property.cocycle, map_add, ← here_act]
    rfl)

def put (f : Settle E) : (grp E).Sha :=
  ⟨H1.mk (code f), (mem_iff (by intro; rfl)).mpr f.property⟩

lemma put_eq (f g : Settle E) :
    put f = put g ↔ ∃ x, ∀ σ : Gamma ℚ, f.val σ - g.val σ = act ℚ σ x - x := by
  rw [Subtype.ext_iff]
  exact mk_eq (by intro; rfl) (by intro; rfl)

variable (E)

def decode : Sha E → (grp E).Sha :=
  Quot.lift put (fun f g => (put_eq f g).mpr)

lemma bij : Function.Bijective (decode E) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    exact Quot.sound ((put_eq f g).mp h)
  · rintro ⟨c,hc⟩
    obtain ⟨z,rfl⟩ := H1.mk_surjective c
    let f : Cochain E := fun σ => (here E).symm (z σ)
    have e (σ) : z σ = here E (f σ) := by simp [f]
    let x : Settle E := ⟨f,(mem_iff e).mp hc⟩
    exact ⟨Quot.mk _ x, Subtype.ext (congrArg H1.mk (Z1.ext e).symm)⟩

end Night

/-- Comparison on Tate–Shafarevich groups as sets. -/
def shaEquiv : Sha E ≃ (grp E).Sha :=
  Equiv.ofBijective _ (Night.bij E)


@[expose] def mw : MW E ≃+ (ec E).pts ℚ :=
  ofPt E (algebraMap ℚ ℚ)


lemma torsCount : Nat.card (torsion E) = (ec E).torsCount := by
  unfold torsion
  rw [← Submodule.torsion_int]
  exact card_torsion_eq (mw E)

lemma torsion_finite : Finite (torsion E) :=
  (Nat.card_pos_iff.mp ((ec E).torsCount_pos.trans_eq (torsCount E).symm)).2

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

private lemma of_mw {I M : Type} [Fintype I] [AddCommGroup M] (P : I → M) :
    Function.Bijective (fun c : I → ℤ =>
      ((∑ i, c i • P i : M) : M ⧸ AddCommGroup.torsion M)) ↔ IsMWBasis P := by
  rw [← Submodule.torsion_int]
  let π := (Submodule.torsion ℤ M).mkQ
  change Function.Bijective (fun c : I → ℤ => π (∑ i, c i • P i)) ↔ _
  simp_rw [map_sum,map_zsmul]
  constructor
  · intro h
    let e := LinearEquiv.ofBijective (Fintype.linearCombination ℤ (π ∘ P)) h
    refine ⟨(Pi.basisFun ℤ I).map e, fun i => ?_⟩
    rw [Module.Basis.map_apply,Pi.basisFun_apply]
    simp [e, π]
  · intro h
    have f : (fun c : I → ℤ => ∑ i, c i • π (P i)) = h.basis.equivFun.symm :=
      funext fun c => by rw [Module.Basis.equivFun_symm_apply]; simp_rw [h.basis_apply]; rfl
    erw [f]
    exact LinearEquiv.bijective _

lemma isBasis_iff {r : ℕ} (P : Fin r → MW E) :
    IsBasis E P ↔ IsMWBasis (mw E ∘ P) := by
  refine (of_mw P).trans ⟨fun h => h.map _,fun h => ?_⟩
  simpa [Function.comp_def] using h.map (mw E).symm

lemma rank_eq {r : ℕ} {P : Fin r → MW E} (h : IsBasis E P) : (ec E).rank = r := by
  unfold AV.rank
  simpa using ((isBasis_iff E P).mp h).finrank_eq

lemma has_basis : ∃ (r : ℕ) (P : Fin r → MW E), IsBasis E P := by
  obtain ⟨P,hP⟩ := (ec E).exists_isMWBasis
  exact ⟨_,_,(of_mw _).mpr (hP.map (mw E).symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
