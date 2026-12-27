module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Keel

/-!
# Linear extension of the local pairing
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

variable (E : EC ℚ) {p : Nat.Primes}

open scoped LocalNorm
open _root_.Matrix Matrix


variable (j : Warp p) {K : Type} [NontriviallyNormedField K] [LocalFld K]
  (emb : AlgebraicClosure ℚ →+* AlgebraicClosure K) (x : E.pts K)


private theorem exists_keelC :
    ∃ u : (GalAbs K → E.cofShape → ℂ) →ₗ[ℂ] ℂ, ∀ z : (E.cof.over p emb).V.Z1,
      u (fun g i => j.base (z g i)) =
        j.base (E.keelQ p emb (CRep.H1.mk z) x) := by
  let V := (E.cof.over p emb).V
  let f : V.Z1 →ₗ[ℚ_[p]] GalAbs K → E.cofShape → ℚ_[p] :=
    ⟨⟨fun z g => z g, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let g : V.Z1 →ₗ[ℚ_[p]] ℚ_[p] := {
    toFun := fun z => E.keelQ p emb (CRep.H1.mk z) x
    map_add' := by simp
    map_smul' := by simp }
  exact Port.extend_linear j.base f (fun _ _ h => Subtype.ext h) g

def keelCFImpl : (GalAbs K → E.cofShape → ℂ) →ₗ[ℂ] ℂ :=
  (exists_keelC E j emb x).choose

theorem keelCFImpl_Q (z : (E.cof.over p emb).V.Z1) :
    E.keelCFImpl j emb x (fun g i => j.base (z g i)) =
      j.base (E.keelQ p emb (CRep.H1.mk z) x) :=
  (exists_keelC E j emb x).choose_spec _

private def delta :
    (E.cofShape → ℂ) →ₗ[ℂ] (GalAbs K → E.cofShape → ℂ) where
  toFun t g :=
    ((E.cof.act p (GalAbs.ratRest emb g)).map (fun a => j.base a)) *ᵥ t - t
  map_add' _ _ := by funext g; simp [mulVec_add]; abel
  map_smul' c _ := by funext g; simp [mulVec_smul,smul_sub]

private theorem delta_lift (t : E.cofShape → ℚ_[p]) (g : GalAbs K) :
    delta E j emb (fun i => j.base (t i)) g =
      fun i => j.base ((E.cof.over p emb).V.coboundary t g i) := by
  let A : Matrix E.cofShape E.cofShape ℚ_[p] :=
    (E.cof.act p (GalAbs.ratRest emb g)).map (fun a => (a : ℚ_[p]))
  change A.map j.base *ᵥ _ - _ = fun i => j.base ((A *ᵥ t) i - t i)
  ext; simp [mulVec,dotProduct]

theorem keelCFImpl_delta (t : E.cofShape → ℂ) :
    E.keelCFImpl j emb x (fun g =>
      ((E.cof.act p (GalAbs.restrict (K := ℚ) emb.toRatAlgHom g)).map
        (fun a => j.base a)) *ᵥ t - t) = 0 := by
  classical
  change E.keelCFImpl _ _ _ (delta E j emb t) = 0
  have h (s : E.cofShape → ℚ_[p]) :
      E.keelCFImpl j emb x (delta E j emb (fun i => j.base (s i))) = 0 := by
    rw [funext (delta_lift E j emb s)]
    let s' : (E.cof.over p emb).V := s
    refine (keelCFImpl_Q E j emb x ((E.cof.over p emb).V.coboundary s')).trans ?_
    refine (congrArg (fun y => j.base (E.keelQ p emb y x)) (CRep.H1.mk_coboundary s')).trans ?_
    simp
  let s (i : E.cofShape) : E.cofShape → ℚ_[p] := Pi.single i 1
  have e : t = ∑ i, t i • (fun k => j.base (s i k)) := by
    ext; simp [s,Pi.single_apply]
  rw [e]
  simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
