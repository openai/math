module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.EulerLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probes
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBLaurent

/-! # Euler lifts of geometric bases -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.La
open Crystal LaurentPolynomial Syn

variable (p : ℕ) [Fact p.Prime]

def coordBase : CoordBase p (rGW p) where
  τ := GW.of p (T 1)
  reduction := reduction_rGW p
  regular := GW.regular p
  pb := by rw [rGW_of, Gmap_T]; exact pbG p

private lemma base_σ :
    σGW p (coordBase p).τ = (coordBase p).τ ^ p := by
  simp only [coordBase, σGW_of, ← map_pow, T_pow]
  rw [T, Gσ_single]
  rfl

private lemma base_δ :
    δGW p (coordBase p).τ = (coordBase p).τ := by
  simp only [coordBase, δGW_of, Gδ_t_forPB]

private lemma global_t : cG p (rGW p (coordBase p).τ) = T 1 := by
  simp only [coordBase, rGW_of, cG, Gmap_T]

private lemma δGg {t} (h : PB p t) (ht : t = (T 1 : Gg p)) (z) :
    h.δ z = Gδ z := by subst t; exact δ_laurent p z

abbrev globalLift : EulerLift (coordBase p) (cG p) where
  T := Gc p
  s := cGW p
  ρ := rGc p
  σ := σGc p
  δ := δGc p
  regular := regular_Gc p
  complete := inferInstance
  reduction := reduction_rGc p
  comm := (globalProbe p).comm
  pb := by rw [global_t]; exact pbGg p
  frob := frob_σGc p
  dlog x := by rw [δGg p _ (global_t p), rGc_δ]
  σ_t := by rw [← cGW_σ, base_σ, map_pow]
  δ_t := by rw [← cGW_δ, base_δ]

variable (v : Bool)

private lemma local_t :
    ((cL p).comp (ι v)) (rGW p (coordBase p).τ) = ιg v (T 1) := by
  rw [RingHom.comp_apply, cL_ι, global_t]

private lemma δLg {t} (h : PB p t) (ht : t = (ιg v (T 1) : Lg p)) (z) :
    (h.δ z).val = Lδ v z.val := by subst t; exact val_δ_Lg p v z

abbrev localLift : EulerLift (coordBase p) ((cL p).comp (ι v)) where
  T := Lc p
  s := (ιc p v).comp (cGW p)
  ρ := rLc p
  σ := σLc p
  δ := δLc p v
  regular := regular_Lc p
  complete := inferInstance
  reduction := reduction_rLc p
  comm := (localProbe p v).comm
  pb := by rw [local_t]; exact pbLg p v
  frob := frob_σLc p
  dlog x := Subtype.ext (by rw [δLg p v _ (local_t p v), rLc_δ])
  σ_t := by rw [RingHom.comp_apply, ← ιc_σ, ← cGW_σ, base_σ, map_pow, map_pow]
  δ_t := by rw [RingHom.comp_apply, ← ιc_δ, ← cGW_δ, base_δ]

lemma globalLift_probe : (globalLift p).probe = globalProbe p := rfl
lemma localLift_probe : (localLift p v).probe = localProbe p v := rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.La
