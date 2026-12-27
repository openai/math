module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Vault
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.DryDock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cabin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist

/-!
# Calibration on every integral presentation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate


open PathMark Thom Cord BSDSpec.RegImage Slat Waterline

variable {E : EC ℚ} {n : ℕ}

local notation "a" => E.sap.a
local notation "ha" => E.sap.smooth
local notation "w" => ((n+1:ℕ):ℤ)

variable (k : ℕ) {r : ℕ} {D : Dia (Thom.Bfun E.sap.S r)}
  (y : D.Intro (-((2*n:ℕ):ℤ)))

abbrev plane : Cord meshQ :=
  ((air k a ha y).cordNQ (2*r)).twist r

abbrev seat : E.qp.cordOne.space →ₗ[ℚ] (plane k y).space :=
  slot k a ha y ∘ₗ (sapEq E).toLinearMap

open CategoryTheory PathMark.Character

lemma seat_apply (e : k + (n+1) = r) (v : E.qp.cordOne.space) :
    (seat k y v).val = (pinAir k a ha y).BQ
      ((B' k a ha).bqCup ((proj k a ha ≫ E.sap.ι).BQ v.val)
        ((oB k a ha).BQ (Space.slice (k+1) k).eval)) := by
  rw [QP.Hom.BQ_comp]
  exact slot_apply k a ha y (by omega) (sapEq E v)

/-- The certificate to read the regulator. -/
def ConeCert (t : Tip D) (x : Target E (n+1)) : Prop :=
  ∃ pr, ∃ h : (E.qp.cordOne.twist w).SeqQ (plane k y) (unit meshQ) (seat k y) pr,
    x = factor n • h.cls ∧ ∀ z (q : ℚ), pr z = q ↔
      (bow k a ha y t).BQ z.val =
        q • (q' k a ha r).BQ (Space.slice (r+(k+1)) r).eval

private theorem cert_of_local (e : k + (n+1) = r) (t : Tip D) (x : Target E (n+1))
    (g : localize E.sap (n+1) x = factor n • ((capture a ha y t).wt w).spark 1 w) :
    ConeCert k y t x := by
  obtain ⟨_,h,j,-,u⟩ := airfare k a ha y t (n+1) e (by omega)
    (pool_paths E E.sap) (sap_le E)
  have lo := (sapOver E).twist w
  obtain ⟨pr,s,v,q⟩ := ends (A := E.qp.cordOne.twist w) (C := unit meshQ)
    (e := LinearMap.id) h (((sapOver E).symm).twist w) (hom_id _)
    (sapEq E).symm.bijective Function.bijective_id
    (sapEq E).toLinearMap ((sapEq E).symm_apply_apply)
  refine ⟨pr, s, ?_, fun z i =>
    (iff_of_eq (congrArg (fun b : ℚ => b = i) (q z))).trans (u z i)⟩
  rw [v,Hom.pull_id,j,← map_smul,← g]
  exact (Hom.push_push_id _ lo (fun _ => LinearMap.ext fun z => (sapEq E).symm_apply_apply z) x).symm

theorem Ledger.certificate (L : Ledger E n) (e : k + (n+1) = r)
    (β : Primitive (GroupOf E r) (2*n))
    (D : Bank (GroupOf E r)) (z : D.Cell → ℤ)
    (hz : D.Presents z β.val)
    (x : Ensemble L.K) (hx : L.K.cls r β = x.val) :
    ConeCert k (flag (diag E r) (D.port β z hz))
      (routeTip (diag E r) D) (L.reg x) := by
  apply cert_of_local k _ e
  have := L.compute (le_refl E.sap) r β D z hz x hx
  rwa [down_self] at this

theorem plane_honest : (plane k y).Honest :=
  ((air k a ha y).cordNQ_honest _).twist r

theorem Ledger.honest (L : Ledger E n)
    {U : Cord meshQ} {i p}
    (h : (E.qp.cordOne.twist w).SeqQ U (unit meshQ) i p)
    (mem : h.cls ∈ L.reg.range) :
    U.Honest := by
  obtain ⟨x,hx⟩ := mem
  obtain ⟨r,hr,β,B,z,_,hz,q,hq,e⟩ := cover L.K x
  obtain ⟨_,s,f,_⟩ := L.certificate (r-(n+1)) (by omega) β B z hz (q • x) e
  rw [map_smul,hx] at f
  let hi := (hom_id (E.qp.cordOne.twist w)).smul q
  let hp := (hom_id (unit meshQ)).smul (factor n)
  obtain ⟨m,hm,hi',hp'⟩ := (h.push_eq_pull_iff s hi hp).mp (by
    rw [Hom.push_smul (hom_id _),Hom.pull_smul (hom_id _),Hom.push_id,Hom.pull_id,f])
  refine (plane_honest ..).of_injective hm (h.middle_injective s _ _ _ (hi' ()) (hp' ()) ?_ ?_)
  · exact smul_right_injective _ hq
  · exact smul_right_injective _ (factor_ne_zero n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
