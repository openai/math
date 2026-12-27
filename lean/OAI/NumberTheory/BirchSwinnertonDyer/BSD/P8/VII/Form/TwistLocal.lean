module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Door
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalPts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TensorInertia

/-!
# Geometric points of a form at a finite place
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common IsLocalRing
open scoped LocalNorm

namespace Form

variable {K F : Type} [Field K] [NumberField K] [Places K]
  [Field F] [Algebra K F] [IsGalois K F]
  {A : AV K} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)
  (v : FPlace K) (i : F →ₐ[K] AlgebraicClosure K)

local notation "L" => v.Completion
local notation "Ω" => AlgebraicClosure L
local notation "r" => algebraMap K L
local notation "j" => RingHom.comp (algebraMap L Ω) r
local notation "s" => AlgHom.toRingHom (v.prolong.comp i)
local notation "D" => A.locAV v
local notation "J" => T.B.locAV v

variable (χ) in
@[expose] def localSign (τ : GalAbs L) : ℤˣ := χ (GalAbs.quotient i (v.loc τ))

lemma localSign_inertia [NumberField F] [Places F]
    (h : ∀ w : FPlace F, w.below K = v → w.ramificationIdx K = 1)
    (τ : GalAbs L) (ht : τ ∈ localInertia L) :
    localSign χ v i τ = 1 := by
  have hi := (v.inertia_le_fixingSubgroup_iff i).mpr (h _ (v.below_over i))
  have hloc := hi (show v.loc τ ∈ v.inertia from ⟨τ, ht, rfl⟩)
  have eq : GalAbs.quotient i (v.loc τ) = 1 :=
    AlgEquiv.ext fun x => i.injective ((GalAbs.quotient_apply ..).trans
      (hloc ⟨i x, ⟨x, rfl⟩⟩))
  rw [localSign, eq, map_one]

omit [IsGalois K F] in
private lemma ws : (s).comp (algebraMap K F) = j :=
  (v.prolong.comp i).comp_algebraMap.trans (IsScalarTower.algebraMap_eq _ _ _)

def localIso : (J).galPts ≃+ (D).galPts :=
  GS.isoPt (GS.bcMapIso T.φ _ (ws v i)) (.id Ω)

lemma localIso_action (τ : GalAbs L) (x : (J).galPts) :
    (D).galPts.ρ τ (T.localIso v i x) =
      (localSign χ v i τ : ℤ) • T.localIso v i ((J).galPts.ρ τ x) := by
  let t := τ.toAlgHom.toRingHom
  have wt : t.comp j = j := RingHom.ext fun _ => τ.commutes _
  let σ := GalAbs.quotient i (v.loc τ)
  have w (u) : s (σ u) = τ (s u) :=
    (congrArg v.prolong (GalAbs.quotient_apply ..)).trans (v.loc_apply ..)
  have e : (T.φ.hom.bcMap _ (ws v i)).bcMap t wt =
      (χ σ : ℤ) • (T.φ.hom.bcMap _ (ws v i)) := by
    rw [← GS.NatHom.zsmul_bcMap, ← T.gal]
    unfold GS.NatHom.gal GS.NatHom.mapOver
    rw [GS.NatHom.bcMap_bcMap, GS.NatHom.bcMap_bcMap]
    exact T.φ.hom.bcMap_congr (RingHom.ext fun u => (w u).symm)
  have h := (T.φ.hom.bcMap _ (ws v i)).bcMap_naturality t wt x
  rw [e] at h
  exact h.symm

lemma local_good
    (odd : ((2 : ℕ) : LocalRes L) ≠ 0)
    (g : (D).Good)
    (hr : ∀ τ ∈ localInertia L, localSign χ v i τ = 1) :
    (J).Good := by
  rw [nos _ odd] at g ⊢
  intro n x hx τ ht
  apply (T.localIso v i).injective
  have he := T.localIso_action v i τ x
  rw [g n _ (by rw [← map_nsmul, hx, map_zero]) τ ht, hr τ ht] at he
  simpa using he.symm

lemma unram [NumberField F] [Places F]
    (hodd : ((2 : ℕ) : LocalRes L) ≠ 0)
    (good : (A.bc r).Good)
    (hu : ∀ w : FPlace F, w.below K = v → w.ramificationIdx K = 1) :
    (T.B.bc r).Good :=
  T.local_good v IsAlgClosed.lift hodd good (localSign_inertia v _ hu)

end Form
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
