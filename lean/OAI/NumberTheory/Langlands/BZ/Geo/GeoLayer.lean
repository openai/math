module

public import OAI.NumberTheory.Langlands.BZ.Geo.GeoBox
public import OAI.NumberTheory.Langlands.BZ.Geo.GeoMeasure
import OAI.NumberTheory.Langlands.JacquetBasic
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.SmRep.IsCoinv.CoinvTensor
import OAI.NumberTheory.Langlands.SmRep.InductionTwist
import OAI.NumberTheory.Langlands.SmRep.InductionTrans
import OAI.NumberTheory.Langlands.SmRep.TwistBasic
import OAI.NumberTheory.Langlands.BZ.NormalInd

/-!
# Computing translation coinvariants of a geometric layer

Induce the original data just up to `S`. Integrating on the rectangular chart gives
a projection onto the row inducing space, realizing partial translation coinvariants.
Follow by the row Jacquet projections; this realizes full column-radical coinvariants,
and a change of variables plus modulus identity gives the action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Geo

open Langlands

open Langlands.SmRep

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b c d : ℕ} (g : Blocks.Grid a b c d)
  (h : c+d=a+b) (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

local notation "T" => π.outer τ
local notation "α" => jacquet _ _ g.ab π
local notation "β" => jacquet _ _ g.cd τ
local notation "T'" => SmRep.outer α β

/-- Intermediate induced representation. -/
def stage : SmRep (S (K := K) g h) :=
  ((rowInfl π τ).pull (hp g h)).cind (hs g h)

def q : T →ₗ[ℂ] T' :=
  TensorProduct.map (jacquetProj _ _ g.ab π) (jacquetProj _ _ g.cd τ)

abbrev uu : U K g.ab × U K g.cd →ₜ* M K a b :=
  (U K g.ab).subtypeₜ.prodMap (U K g.cd).subtypeₜ

lemma isCoinv_q : (π.outer τ).IsCoinv (uu g) 1 (q g π τ) := by
  have hq := (isCoinv_jacquetProj _ _ g.ab π).outer (isCoinv_jacquetProj _ _ g.cd τ)
  have e : (1 : U K g.ab →ₜ* ℂˣ).coprod (1 : U K g.cd →ₜ* ℂˣ) = 1 := by
    ext
    simp
  rw [e] at hq
  exact hq

lemma q_block (r : R K g) (x : T) :
    q g π τ ((T).ρ (rowBlock g r) x) =
      ((deltaHalf (ab g r) : ℂ) * (deltaHalf (cd g r) : ℂ)) •
        (T').ρ (ab g r, cd g r) (q g π τ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | tmul x y =>
    rw [outer_ρ_tmul, q, TensorProduct.map_tmul, TensorProduct.map_tmul, outer_ρ_tmul]
    simp only [rowBlock]
    rw [jacquetProj_block, jacquetProj_block, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]

local notation "σ" => stage g h π τ

/-- Evaluation at one. -/
def ev : σ →ₗ[ℂ] T :=
  ((rowInfl π τ).pull (hp g h)).evalCind (hs g h) 1

lemma ev_hs (p : H (K := K) g h) (m : M K a b)
    (hm : proj (row a b) (hp g h p) = m) (v : σ) :
    ev g h π τ ((σ).ρ (hs g h p) v) =
      (deltaHalf m : ℂ) • (T).ρ m (ev g h π τ v) := by
  subst m
  exact (congrArg (fun t ↦ ((rowInfl π τ).pull (hp g h)).evalCind (hs g h) t v)
    ((one_mul _).trans (mul_one _).symm)).trans (evalCind_mul _ _ p _ v)

def imageRad (z : Mat K c d) : U K g.ab × U K g.cd :=
  (rad g.ab (TL g.ac g.bd z), rad g.cd (BR g.ac g.bd z))

omit [LocalFld K] [IsUltrametricDist K] in
lemma imageRad_surj (p : U K g.ab × U K g.cd) :
    ∃ z, BL g.ac g.bd z = 0 ∧ imageRad g z = p := by
  obtain ⟨u,w⟩ := p
  obtain ⟨x,rfl⟩ := rad_surj g.ab u
  obtain ⟨y,rfl⟩ := rad_surj g.cd w
  exact ⟨assemble g.ac g.bd x 0 0 y, by simp, by simp [imageRad]⟩

lemma ev_W {z : Mat K c d} (hz : BL g.ac g.bd z = 0) (v : σ) :
    ev g h π τ ((σ).ρ (us g h (rad h z)) v) =
      (T).ρ (uu g (imageRad g z)) (ev g h π τ v) := by
  have e : proj (row a b) (hp g h (wh g h z hz)) = uu g (imageRad g z) :=
    proj_wh g h hz
  have ed : deltaHalf (uu g (imageRad g z)) = 1 := by
    rw [deltaHalf_apply]
    have e1 : MGL.det (uu g (imageRad g z)).1 = 1 := MGL.det_rad₂ g.ab _
    have e2 : MGL.det (uu g (imageRad g z)).2 = 1 := MGL.det_rad₂ g.cd _
    rw [e1,e2,map_one,map_one,mul_one]
  rw [← hs_wh g h hz, ev_hs g h π τ _ _ e, ed, Units.val_one, one_smul]

local notation "F" => ev g h π τ
local notation "p₀" => q g π τ

lemma ev_R (r : R K g) (v : σ) :
    p₀ (F ((σ).ρ (rs g h r) v)) =
      rowDelta g r • (T').ρ (ab g r, cd g r) (p₀ (F v)) := by
  have e := ev_hs g h π τ (rh g h r) (rowBlock g r) (proj_rh g h r) v
  change F ((σ).ρ (rs g h r) v) = _ at e
  rw [e, map_smul, q_block, smul_smul]
  rfl

lemma ev_act (r : R K g) (x : X K g) (v : σ) :
    p₀ (F ((σ).ρ (xs g h (act g r x)) ((σ).ρ (rs g h r) v))) =
      rowDelta g r • (T').ρ (ab g r, cd g r) (p₀ (F ((σ).ρ (xs g h x) v))) := by
  obtain ⟨z,hz,e⟩ := act_xs g h r x
  rw [← ρ_mul, e, ρ_mul, ρ_mul, ev_W g h π τ hz, (isCoinv_q g π τ).apply_ρ, ev_R]
  simp

open _root_.MeasureTheory in
private lemma chart_integral [MeasurableSpace K] [BorelSpace K]
    (μ : Measure (Mat K g.C g.B)) [μ.IsAddHaarMeasure] :
    ∃ I : σ →ₗ[ℂ] T, (σ).IsCoinv (xs g h) 1 I ∧
      (∀ z, BL g.ac g.bd z = 0 → ∀ v, I ((σ).ρ (us g h (rad h z)) v) =
        (T).ρ (uu g (imageRad g z)) (I v)) ∧
      (∀ r v, p₀ (I ((σ).ρ (rs g h r) v)) =
        ((jac g r : ℂ) * rowDelta g r) • (T').ρ (ab g r,cd g r) (p₀ (I v))) := by
  have hc : Chart (xs g h) F :=
    Cell.chart (doubleCoset_H g h) (disjoint_H g h) exhausts_mat
      ((rowInfl π τ).pull (hp g h))
  obtain ⟨I,hI,hi⟩ := integral_mat hc μ
  refine ⟨I,hI,fun z hz v ↦ ?_, fun r v ↦ ?_⟩
  · refine eq_dual fun ℓ ↦ ?_
    rw [← LinearMap.comp_apply ℓ ((T).ρ _), hi, hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [← ρ_mul, comm_xs, ρ_mul, ev_W g h π τ hz]
    rfl
  · refine eq_dual fun ℓ ↦ ?_
    rw [map_smul, ← LinearMap.comp_apply ℓ, ← LinearMap.comp_apply ℓ,
      ← LinearMap.comp_apply (ℓ.comp ((T').ρ _)), hi, hi]
    simp only [LinearMap.comp_apply]
    rw [integral_act g μ r
      (fun x ↦ ℓ (p₀ (F ((σ).ρ (xs g h x) ((σ).ρ (rs g h r) v)))))]
    simp_rw [ev_act, map_smul, integral_smul, smul_eq_mul]
    rw [mul_assoc]

local notation "D" => deltaHalf.comp (incl (K := K) g)

open _root_.MeasureTheory in
lemma stage_coinv :
    ∃ p : σ →ₗ[ℂ] ((biInfl g α β).twist D), (σ).IsCoinv (us g h) 1 p ∧
      ∀ r v, p ((σ).ρ (rs g h r) v) = ((biInfl g α β).twist D).ρ r (p v) := by
  borelize K
  obtain ⟨I,hi,hW,hR⟩ := chart_integral g h π τ Measure.addHaar
  have hq := isCoinv_q g π τ
  have hcoinv : (σ).IsCoinv (us g h) 1 ((p₀).comp I) := by
    refine ⟨hq.surjective.comp hi.surjective, fun u v ↦ ?_, ?_⟩
    · obtain ⟨z,hz,x,rfl⟩ := split_u g h u
      rw [map_mul, ρ_mul, LinearMap.comp_apply, hW z hz, hq.apply_ρ]
      rw [show us g h (xu g h x) = xs g h x from rfl, hi.apply_ρ]
      simp
    intro Y _ _ p hp
    obtain ⟨t,ht⟩ := hi.factor p (fun x ↦ hp (xu g h x))
    have ht' (b' : U K g.ab × U K g.cd) y : t ((T).ρ (uu g b') y) = t y := by
      obtain ⟨z,hz,rfl⟩ := imageRad_surj g b'
      obtain ⟨v,rfl⟩ := hi.surjective y
      rw [← hW z hz,ht,ht,hp]
      simp
    obtain ⟨l,hl⟩ := hq.factor t (fun b' y ↦ by simpa using ht' b' y)
    exact ⟨l, fun v ↦ (hl (I v)).trans (ht v)⟩
  refine ⟨(p₀).comp I, hcoinv, fun r v ↦ ?_⟩
  have e := hR r v
  rw [jac_mul_rowDelta, mul_smul] at e
  exact e

/-! ### Assembly via induction in stages -/

lemma J_cind_stage :
    (J h ((σ).cind (sq g h))).IsIso (goalLayer g π τ) := by
  have hn : NormalInd (sq g h) (up h) (us (K := K) g h) :=
    ⟨closed_sq g h, fun _ ↦ rfl, up_normal h⟩
  obtain ⟨p,hp,ep⟩ := stage_coinv g h π τ
  have e : (((σ).cind (sq g h)).coinv (up h) 1 (bl h)).IsIso
      ((goalLayer g π τ).twist deltaHalf) :=
    (hn.baseChange (square_S g h) (doubleCoset_S g h)
      (δ := (biInfl g α β).twist D) hp ep).trans
        ((biInfl g α β).cindTwist (incl g) deltaHalf).isIso
  have e' := e.twist deltaHalf⁻¹
  rw [twist_twist_inv] at e'
  exact e'

lemma layer : LayerClaim g π τ h := by
  have e : ((σ).cind (sq g h)).IsIso
      (((rowInfl π τ).pull (hp g h)).cind (hq g h)) :=
    (((rowInfl π τ).pull (hp g h)).cindTrans (hs g h) (closed_sq g h)).isIso
  exact ⟨H (K := K) g h, _, _, hp g h, hq g h, square_H g h,
    ((exactOp_J h).iso e.symm).trans (J_cind_stage g h π τ)⟩

end OAI.NumberTheory.Langlands.BZ.Geo
