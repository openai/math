module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondStockFlowPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

/-!
# Flow comparison in Stock

* Polarization of oscillatory Hessians and a small primitive
  by null cancellation; see `spill_eq`, `cancellation`, `hook`.
* Ray field derivatives and flow comparison; see `Twins.diff_cv`,
  `weak`, `Quiet.transfer`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Bend

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped TensRing

open Set Filter Topology

/-! ## Hessian contractions -/

open Cyl

@[expose] public section

abbrev Hess := Fin 4 → Fin 4 → Mat 4

def hess (g : GField) (x : X 4) : Hess := fun i j => pds [i, j] g x

def wave (u : Mat 4) (H : Hess) : Mat 4 := ∑ i, ∑ j, u i j • H i j

def gauge (u : Mat 4) (H : Hess) : Mat 4 := fun a b =>
  ∑ i, ∑ j, u i j * (H a i j b - H a b i j / 2)

/-- Wave contraction of the Hessian. -/
def box (g : GField) (x : X 4) : Mat 4 :=
  wave (g x).inv (hess g x)

/-- Contraction from differentiated harmonic constraint. -/
def harm (g : GField) (x : X 4) : Mat 4 :=
  gauge (g x).inv (hess g x)

/-- Comparison through first jets, plus the two Hessian contractions used in
the cancellation argument. -/
structure SymbolCmp (g : ℋ GField) (x : ℋ (X 4)) (g₀ : GField) (x₀ : X 4) : Prop where
  temp : Ev (TemporalAt 2 g x)
  temp₀ : TemporalAt 2 g₀ x₀
  metric : CvJet 1 g x g₀ x₀
  wave : Cv (box g x) (box g₀ x₀)
  gauge : Cv (harm g x) (harm g₀ x₀)

end

section
variable {u : ℋ (Mat 4)} {u₀ : Mat 4} {H : ℋ Hess} {H₀ : Hess}

lemma cv_wave (hu : Cv u u₀) (h : Cv H H₀) : Cv (wave u H) (wave u₀ H₀) := by
  unfold wave
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((hu.apply_nhds i).apply_nhds j).smul ((h.apply_nhds i).apply_nhds j)

lemma cv_gauge (hu : Cv u u₀) (h : Cv H H₀) : Cv (gauge u H) (gauge u₀ H₀) :=
  have hh (a b i j) := h.apply_nhds a |>.apply_nhds b |>.apply_nhds i |>.apply_nhds j
  tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hu.apply_nhds i).apply_nhds j).mul ((hh a i j b).sub ((hh a b i j).div_const _))

end

lemma cv_invg {g : ℋ (Mat 4)} {g₀ : Mat 4} (h : Cv g g₀) (ht : Temporal g₀) :
    Cv g.inv g₀.inv := (Mat.continuousAt_inv ht.lorentz.det).tendsto.comp h

/-! ## From Einstein equations -/

section
open scoped ER.PolyRel.Tactic
open ER

variable {g : ℋ TenF} {g₀ : TenF} {x : ℋ (X 4)} {x₀ : X 4}

lemma ev_tempAux (ht : Temporal (tensor g₀ x₀))
    (hc : Cv (tensor g x) (tensor g₀ x₀)) (hg : Ev (CAt 2 g x)) :
    Ev (TemporalAt 2 (tensor g) x) := by
  have h : Ev (Mat.Symm (tensor g x) → Temporal (tensor g x)) :=
    hc.eventually ht.eventually
  evt [h, hg]
  exact tensor_temporalAt hg (h (tensor_symm g x))

/-- No oscillation: trivially both contractions converge. -/
public theorem of_smooth
    (ht : Temporal (tensor g₀ x₀)) (hc : CvJet 2 g x g₀ x₀) :
    SymbolCmp (tensor g) x (tensor g₀) x₀ := by
  have h : CvJet 2 (tensor g) x (tensor g₀) x₀ := hc.clm unpackCLM
  have hh : Cv (hess (tensor g) x) (hess (tensor g₀) x₀) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.cv _ le_rfl
  exact ⟨ev_tempAux ht h.val (hc.uc 2 le_rfl), tensor_temporalAt hc.reg ht,
    h.lower (by decide), cv_wave (cv_invg h.val ht) hh, cv_gauge (cv_invg h.val ht) hh⟩

abbrev Chain := Ten ℝ × Ten ℝ × Four (Ten ℝ) × Aux ℝ × Four (Aux ℝ) × ℝ × Ten ℝ

def lowJet (s : Frozen) (g : TenF) (x : X 4) : Chain :=
  (g x, invTen (g x), grad4 g x, s.a x, grad4 s.a x, s.lam x, s.f x)

def low (c : Chain) : Ten ℝ :=
  Raw.low c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2

def clow (c : Chain) : Mat 4 :=
  Raw.dC c.1 c.2.1 c.2.2.1 0 c.2.2.2.1 c.2.2.2.2.1

lemma low_reg (c : Chain) : CAt 0 low c := by
  unfold low
  polysmooth

lemma clow_reg (c : Chain) : CAt 0 clow c := by
  unfold clow
  polysmooth

lemma box_eq (s : Frozen) (g : TenF) (x : X 4) (ht : Temporal (tensor g x)) :
    box (tensor g) x = unpack ((tensor g x).inv 0 0 • s.F g x - low (lowJet s g x)) := by
  unfold Frozen.F
  dsimp only
  rw [invTen_unpack]
  change _ = unpack ((tensor g x).inv 0 0 • ((tensor g x).inv 0 0)⁻¹ • _ - _)
  rw [smul_smul, mul_inv_cancel₀ ht.inv_zero_neg.ne, one_smul]
  change _ = unpack (Raw.wave _ _ + low (lowJet s g x) - _)
  rw [add_sub_cancel_right]
  ext a b
  change _ = Raw.wave _ _ s(a, b)
  simp only [box, Bend.wave, hess, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pds_tensor,
    Raw.wave, invTen_unpack]
  rfl

lemma dC_principal (g u : Ten ℝ) (p : Four (Ten ℝ)) (q : Four (Four (Ten ℝ)))
    (a : Aux ℝ) (da : Four (Aux ℝ)) :
    Raw.dC g u p q a da - Raw.dC g u p 0 a da = fun i => Raw.lorenz u (q i) := by
  funext i
  simp only [Raw.dC, Raw.dLorenz, zero_add, Pi.add_apply, Pi.sub_apply]
  rw [Raw.lorenz_add]
  abel

lemma harm_eq (s : Frozen) (g : TenF) (x : X 4) (ht : Temporal (tensor g x))
    (hg : CAt 2 g x) (ha : CAt 1 s.a x) :
    harm (tensor g) x = grad4 (s.C g) x - clow (lowJet s g x) := by
  rw [Frozen.grad4_C hg ht.lorentz.det ha]
  change _ = Raw.dC (g x) (invTen (g x)) (grad4 g x) (hes4 g x) (s.a x) (grad4 s.a x) -
    Raw.dC (g x) (invTen (g x)) (grad4 g x) 0 (s.a x) (grad4 s.a x)
  rw [dC_principal]
  funext a b
  have hh : (half : ℝ) = 2⁻¹ := by norm_num [half]
  simp only [Raw.lorenz, hh, ← div_eq_inv_mul, harm, gauge, hess, invTen_unpack, pds_tensor]
  rfl

/-- The two Hessian contractions converge if the corresponding operators converge
and the lower order data converge. -/
public theorem of_frozen
    {s : ℋ Frozen} {s₀ : Frozen}
    (ht : Temporal (tensor g₀ x₀)) (hc : CvJet 1 g x g₀ x₀)
    (hg : Ev (CAt 2 g x)) (hg₀ : CAt 2 g₀ x₀)
    (ha : CvJet 1 s.a x s₀.a x₀) (hl : Cv (s.lam x) (s₀.lam x₀))
    (hf : Cv (s.f x) (s₀.f x₀))
    (hF : Cv (s.F g x) (s₀.F g₀ x₀))
    (hC : Cv (grad4 (s.C g) x) (grad4 (s₀.C g₀) x₀)) :
    SymbolCmp (tensor g) x (tensor g₀) x₀ := by
  have h : CvJet 1 (tensor g) x (tensor g₀) x₀ := hc.clm unpackCLM
  have he := ev_tempAux ht h.val hg
  have hu := cv_invg h.val ht
  have hi : Cv (invTen (g x)) (invTen (g₀ x₀)) :=
    continuous_pack.continuousAt.tendsto.comp hu
  have hp : Cv (grad4 g x) (grad4 g₀ x₀) :=
    tendsto_pi_nhds.mpr fun i => hc.cv [i] le_rfl
  have hd : Cv (grad4 s.a x) (grad4 s₀.a x₀) :=
    tendsto_pi_nhds.mpr fun i => ha.cv [i] le_rfl
  have hr : Cv (lowJet s g x) (lowJet s₀ g₀ x₀) :=
    hc.val.prodMk_nhds (hi.prodMk_nhds (hp.prodMk_nhds
      (ha.val.prodMk_nhds (hd.prodMk_nhds (hl.prodMk_nhds hf)))))
  refine ⟨he, tensor_temporalAt hg₀ ht, h, ?_, ?_⟩
  · rw [box_eq s₀ g₀ x₀ ht]
    have hlc := (low_reg _).continuousAt.tendsto.comp hr
    refine (continuous_unpack.continuousAt.tendsto.comp
      ((((hu.apply_nhds 0).apply_nhds 0).smul hF).sub hlc)).congr' ?_
    evt [he]
    exact (box_eq s g x he.temporal).symm
  · rw [harm_eq s₀ g₀ x₀ ht hg₀ ha.reg]
    refine (hC.sub ((clow_reg _).continuousAt.tendsto.comp hr)).congr' ?_
    evt [he, hg, ha.uc 1 le_rfl] with he hg ha
    exact (harm_eq _ _ _ he.temporal hg ha).symm

end

/-! ## Cancellation identity -/

/-- Rank-one-in-derivative-indices packet Hessian. -/
def crest (n : X 4) (D : Mat 4) : Hess := fun i j => (n i * n j) • D

lemma wave_crest (g : Mat 4) (n : X 4) (D : Mat 4) :
    wave g (crest n D) = g.bil n n • D := by
  funext i j
  simp only [wave, crest, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Mat.bil]
  tens_ring

/-- Trace reversal. -/
def rev (g D : Mat 4) : Mat 4 :=
  D - (g.trace D / 2) • g

lemma gauge_crest {g : Mat 4} (hg : g.IsMetric) (n : X 4) (D : Mat 4) (x y : X 4) :
    (gauge g.inv (crest n D)).bil x y = (n ⬝ᵥ x) * (rev g D).bil (g.inv.mv n) y := by
  rw [rev, Mat.sub_bil, Mat.smul_bil, hg.bil_inv_mv_left]
  simp only [Mat.trace, Mat.bil, gauge, crest, Pi.smul_apply, smul_eq_mul, Mat.mv, dotProduct]
  tens_ring [hg.symm.inv]

/-- The covector factor in the primitive, evaluated at `ξ`. We need it at
`t=e` (hence quadratic in `e`) and at `t=v` in an intermediate computation. -/
def blade (g : Mat 4) (ξ v e t : X 4) (D : Mat 4) : ℝ :=
  g.bil e ξ * (rev g D).bil t v - g.bil v ξ * (rev g D).bil t e

lemma rev_smul (g D : Mat 4) (s : ℝ) : rev g (s • D) = s • rev g D := by
  funext i j
  simp only [rev, Mat.trace, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  tens_ring

lemma blade_add (g : Mat 4) (ξ v e t : X 4) (D F : Mat 4) :
    blade g ξ v e t (D + F) = blade g ξ v e t D + blade g ξ v e t F := by
  have h : rev g (D + F) = rev g D + rev g F := by
    funext i j
    simp only [rev, Mat.trace, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
    tens_ring
  simp only [blade, h, Mat.add_bil]
  ring

lemma blade_smul (g : Mat 4) (ξ v e t : X 4) (D : Mat 4) (s : ℝ) :
    blade g ξ v e t (s • D) = s * blade g ξ v e t D := by
  simp only [blade, rev_smul, Mat.smul_bil, smul_eq_mul]
  ring

lemma blade_zero (g : Mat 4) (ξ v e t : X 4) : blade g ξ v e t 0 = 0 := by
  simpa only [zero_smul, zero_mul] using blade_smul g ξ v e t 0 0

/-- Error terms expressed in terms of the two contractions. -/
def spill (g : Mat 4) (ξ v e l : X 4) (W F : Mat 4) : ℝ :=
  g.bil v ξ * F.bil l v + g.bil e l * (blade g ξ v e v W -
    2 * (g.bil e ξ * F.bil v v - g.bil v ξ * F.bil v e))

section
variable {g D : Mat 4} {v l n e : X 4} {r b δ : ℝ}

lemma project (hg : g.IsMetric) (hl : g.bil v l = 0)
    (he : r • e = g.inv.mv n - b • v) :
    n ⬝ᵥ l = r * g.bil e l := by
  rw [← smul_eq_mul, ← Mat.bil_smul_left, he, Mat.bil_sub_left, Mat.bil_smul_left,
    hl, smul_zero, sub_zero, hg.bil_inv_mv_left]

lemma blade_v (hg : g.IsMetric) (hv : g.bil v v = 0)
    (he : r • e = g.inv.mv n - b • v) (hD : D.Symm) (ξ : X 4) :
    (n ⬝ᵥ ξ) * D.bil v v =
      r * blade g ξ v e v D + g.bil v ξ * (rev g D).bil (g.inv.mv n) v := by
  have h : (rev g D).bil v v = D.bil v v := by
    rw [rev, Mat.sub_bil, Mat.smul_bil, hv, smul_zero, sub_zero]
  have hs : (rev g D).Symm := hD.sub (hg.symm.smul _)
  rw [blade, ← hg.bil_inv_mv_left, ← (eq_sub_iff_add_eq.mp he)]
  simp only [Mat.bil_add_left, Mat.bil_smul_left, hs.bil v e, h, smul_eq_mul]
  ring

lemma blade_e (ξ : X 4) (D : Mat 4)
    (he : r • e = g.inv.mv n - b • v) :
    g.bil e ξ * (rev g D).bil (g.inv.mv n) v - g.bil v ξ * (rev g D).bil (g.inv.mv n) e
      = r * blade g ξ v e e D + b * blade g ξ v e v D := by
  rw [← (eq_sub_iff_add_eq.mp he)]
  simp only [blade, Mat.bil_add_left, Mat.bil_smul_left, smul_eq_mul]
  ring

/-- Cancellation at every relative angle of ray and oscillation directions. -/
lemma spill_eq (hg : g.IsMetric) (hv : g.bil v v = 0) (hl : g.bil v l = 0)
    (he : r • e = g.inv.mv n - b • v)
    (hr : g.inv.bil n n + δ = r^2 + 2 * (n ⬝ᵥ v) * b)
    (hD : D.Symm) (ξ : X 4) :
    (n ⬝ᵥ l) * ((n ⬝ᵥ ξ) * D.bil v v) -
        2 * (n ⬝ᵥ v) * (n ⬝ᵥ l) * blade g ξ v e e D =
      spill g ξ v e l (wave g.inv (crest n D) + δ • D) (gauge g.inv (crest n D)) := by
  simp only [spill, wave_crest, gauge_crest hg]
  rw [blade_v hg hv he hD, project hg hl he, ← add_smul, hr, blade_smul]
  linear_combination 2 * g.bil e l * (n ⬝ᵥ v) * blade_e ξ D he

end

/-! ## Regularizing the denominator -/

/-- Metric, affine velocity, projector row. -/
abbrev Foot := Mat 4 × X 4 × X 4

namespace Foot

abbrev g (s : Foot) := s.1
abbrev v (s : Foot) := s.2.1
abbrev l (s : Foot) := s.2.2

structure Sound (s : Foot) : Prop where
  temp : Temporal s.g
  null : s.g.bil s.v s.v = 0
  time : s.v 0 ≠ 0
  ortho : s.g.bil s.v s.l = 0

def b (s : Foot) (n : X 4) := s.g.inv.mv n 0 / s.v 0

def u (s : Foot) (n : X 4) := s.g.inv.mv n - s.b n • s.v

def r (s : Foot) (n : X 4) (δ : ℝ) := Real.sqrt (s.g.bil (s.u n) (s.u n) + δ)

def e (s : Foot) (n : X 4) (δ : ℝ) := (s.r n δ)⁻¹ • s.u n

namespace Sound

variable {s : Foot} (h : s.Sound) (n : X 4) {δ : ℝ}

include h

lemma met : s.g.IsMetric := h.temp.lorentz.isMetric

lemma time_u : s.u n 0 = 0 := by
  rw [u, Pi.sub_apply, Pi.smul_apply, b, smul_eq_mul, div_mul_cancel₀ _ h.time, sub_self]

lemma base_pos (hd : 0 < δ) : 0 < s.g.bil (s.u n) (s.u n) + δ := by
  obtain ⟨B, hB, hle⟩ := temporal_slice_coercive 3 (temporalSize s.g)
  have := (sq_nonneg _).trans (hle _ h.temp le_rfl _ (h.time_u n))
  exact add_pos_of_nonneg_of_pos ((mul_nonneg_iff_of_pos_left hB).mp this) hd

lemma pos (hd : 0 < δ) : 0 < s.r n δ := Real.sqrt_pos_of_pos (h.base_pos n hd)

lemma sq (hd : 0 < δ) :
    s.g.inv.bil n n + δ = s.r n δ ^ 2 + 2 * (n ⬝ᵥ s.v) * s.b n := by
  rw [r, Real.sq_sqrt (h.base_pos n hd).le]
  simp only [u, Mat.bil_sub_left, Mat.bil_sub_right, Mat.bil_smul_left, Mat.bil_smul_right,
    h.met.bil_inv_mv, h.null, smul_eq_mul]
  rw [h.met.symm.bil s.v, h.met.bil_inv_mv_left]
  ring

lemma mul_e (hd : 0 < δ) : s.r n δ • s.e n δ = s.g.inv.mv n - s.b n • s.v :=
  smul_inv_smul₀ (h.pos n hd).ne' _

lemma project_e (hd : 0 < δ) :
    n ⬝ᵥ s.l = s.r n δ * s.g.bil (s.e n δ) s.l :=
  project h.met h.ortho (h.mul_e n hd)

lemma unit (hd : 0 < δ) :
    s.g.bil (s.e n δ) (s.e n δ) + δ / s.r n δ ^ 2 = 1 := by
  simp only [e, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
  have hp := h.pos n hd
  field_simp
  exact (Real.sq_sqrt (h.base_pos n hd).le).symm

end Sound

end Foot

structure Anchor (s : ℋ Foot) (s₀ : Foot) : Prop where
  sound : Ev s.Sound
  sound₀ : s₀.Sound
  cv : Cv s s₀

lemma Anchor.exists_e {s : ℋ Foot} {s₀ : Foot} (h : Anchor s s₀)
    (n : ℋ (X 4)) {δ : ℋ ℝ} (hd : Ev (0 < δ)) :
    ∃ e₀, Cv (s.e n δ) e₀ := by
  have hc : Cv (temporalSize s.g) (temporalSize s₀.g) :=
    h.sound₀.temp.temporalSize_cont.tendsto.comp (continuous_fst.continuousAt.tendsto.comp h.cv)
  obtain ⟨B, hB, hle⟩ := temporal_slice_coercive 3 (temporalSize s₀.g + 1)
  have he : Ev (s.e n δ ∈ Metric.closedBall 0 (Real.sqrt B)) := by
    evt [h.sound, hc.eventually_lt_const (lt_add_one _), hd] with hs hl hd
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz : s.e n δ 0 = 0 := by rw [Foot.e, Pi.smul_apply, hs.time_u, smul_zero]
    refine Real.le_sqrt_of_sq_le ((hle _ hs.temp hl.le _ hz).trans ?_)
    refine mul_le_of_le_one_right hB.le ?_
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ δ / s.r n δ ^ 2)).trans
      (hs.unit n hd).le
  obtain ⟨_, _, he'⟩ := exists_cv_mem (isCompact_closedBall ..) he
  exact ⟨_, he'⟩

/-! ## Limit cancellation -/

def coeff (ξ : X 4) (p : Foot × X 4) : Mat 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := blade p.1.g ξ p.1.v p.2 p.2
      map_add' := fun D F => blade_add _ _ _ _ _ D F
      map_smul' := fun s D => blade_smul _ _ _ _ _ D s }

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}

lemma blade_reg {g D : E → Mat 4} {v e t : E → X 4} (ξ : X 4)
    (hg : CAt k g x) (hv : CAt k v x) (he : CAt k e x) (ht : CAt k t x) (hD : CAt k D x)
    (hd : (g x).det ≠ 0) :
    CAt k (fun y => blade (g y) ξ (v y) (e y) (t y) (D y)) x := by
  have hr : CAt k (fun y => rev (g y) (D y)) x :=
    hD.sub (((hg.trace hd hD).div_const 2).smul hg)
  exact ((hg.bil he (CAt.const ξ)).mul (hr.bil ht hv)).sub
    ((hg.bil hv (CAt.const ξ)).mul (hr.bil ht he))

lemma spill_reg {g W F : E → Mat 4} {v e l : E → X 4} (ξ : X 4)
    (hg : CAt k g x) (hv : CAt k v x) (he : CAt k e x) (hl : CAt k l x)
    (hW : CAt k W x) (hF : CAt k F x) (hd : (g x).det ≠ 0) :
    CAt k (fun y => spill (g y) ξ (v y) (e y) (l y) (W y) (F y)) x :=
  ((hg.bil hv (CAt.const ξ)).mul (hF.bil hl hv)).add ((hg.bil he hl).mul
    ((blade_reg ξ hg hv he hv hW hd).sub ((CAt.const (2 : ℝ)).mul
      (((hg.bil he (CAt.const ξ)).mul (hF.bil hv hv)).sub
      ((hg.bil hv (CAt.const ξ)).mul (hF.bil hv he))))))

end

lemma coeff_reg (ξ : X 4) {s : Foot} (h : s.Sound) (e : X 4) :
    CAt 1 (coeff ξ) (s, e) := by
  have hj : CAt 2 (Function.uncurry fun p D => coeff ξ p D) ((s, e), 0) :=
    blade_reg ξ contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd.fst
      contDiffAt_fst.snd contDiffAt_fst.snd contDiffAt_snd h.met.det
  simpa only [ContinuousLinearMap.fderiv] using
    hj.fderiv (CAt.const (k := 1) 0) le_rfl

lemma spill_vanish {s : ℋ Foot} {s₀ : Foot} (h : Anchor s s₀)
    {e : ℋ (X 4)} {e₀ : X 4} (he : Cv e e₀)
    {W F : ℋ (Mat 4)} (hW : Cv W 0) (hF : Cv F 0) (ξ : X 4) :
    Cv (spill s.g ξ s.v e s.l W F) 0 := by
  have hr : CAt 0 (fun p : Foot × X 4 × Mat 4 × Mat 4 =>
      spill p.1.g ξ p.1.v p.2.1 p.1.l p.2.2.1 p.2.2.2) (s₀, e₀, 0, 0) :=
    spill_reg ξ contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_snd.fst
      contDiffAt_fst.snd.snd contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd h.sound₀.met.det
  have hz : spill s₀.g ξ s₀.v e₀ s₀.l 0 0 = 0 := by
    simp only [spill, Mat.zero_bil, blade_zero, mul_zero, sub_zero, add_zero]
  have h' : Cv (s, e, W, F) (s₀, e₀, (0 : Mat 4), (0 : Mat 4)) :=
    h.cv.prodMk_nhds (he.prodMk_nhds (hW.prodMk_nhds hF))
  rw [← hz]
  exact h'.post hr.continuousAt

lemma wave_sub (u : Mat 4) (H K : Hess) : wave u (H - K) = wave u H - wave u K := by
  simp only [wave, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma gauge_sub (u : Mat 4) (H K : Hess) : gauge u (H - K) = gauge u H - gauge u K := by
  funext i j
  simp only [gauge, Pi.sub_apply]
  tens_ring

/-- Both packet symbol errors tend to zero. -/
structure Polarized (o : ℋ Osc) (x : ℋ (X 4)) (g : ℋ (Mat 4)) : Prop where
  good : Osc.Good o x
  wave : Cv (wave g.inv (crest (o.n x) (o.D x))) 0
  gauge : Cv (gauge g.inv (crest (o.n x) (o.D x))) 0

section
variable {g : ℋ GField} {g₀ : GField} {x : ℋ (X 4)} {x₀ : X 4} {o : ℋ Osc}

theorem smooth_hess (h : Osc.Models o g x g₀ x₀) :
    Cv (hess g x - crest (o.n x) (o.D x)) (hess g₀ x₀) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h.hess i j

theorem polarized (h : Osc.Models o g x g₀ x₀) (hs : SymbolCmp g x g₀ x₀) :
    Polarized o x (g x) := by
  have hu := cv_invg hs.metric.val hs.temp₀.temporal
  have hh := smooth_hess h
  refine ⟨h.good, ?_, ?_⟩
  · rw [← sub_self (box g₀ x₀)]
    have hw := hs.wave.sub (cv_wave hu hh)
    refine hw.congr' ?_
    evt []
    rw [wave_sub]
    exact sub_sub_cancel _ _
  · rw [← sub_self (harm g₀ x₀)]
    have hw := hs.gauge.sub (cv_gauge hu hh)
    refine hw.congr' ?_
    evt []
    rw [gauge_sub]
    exact sub_sub_cancel _ _

end

/-- Primitive linear in `D`, intended for `D = B` the packet potential. -/
def pulse (ξ : X 4) (s : Foot) (n : X 4) (δ : ℝ) (D : Mat 4) : ℝ :=
  (n ⬝ᵥ s.l) * blade s.g ξ s.v (s.e n δ) (s.e n δ) D

/-- Target (singular Hessian) term. -/
def kick (ξ : X 4) (s : Foot) (n : X 4) (D : Mat 4) : ℝ :=
  (n ⬝ᵥ s.l) * ((n ⬝ᵥ ξ) * D.bil s.v s.v)

theorem cancellation {s : ℋ Foot} {s₀ : Foot} (h : Anchor s s₀)
    {o : ℋ Osc} {x : ℋ (X 4)} (hp : Polarized o x s.g) (ξ : X 4) :
    Cv (kick ξ s (o.n x) (o.D x) -
      2 * (o.n x ⬝ᵥ s.v) * pulse ξ s (o.n x) o.δ (o.D x)) 0 := by
  have hd := hp.good.pos
  have hz : Cv (o.δ • o.D x) 0 := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hp.good.small.congr' ?_)
    evt [hd]
    rw [norm_smul, Real.norm_of_nonneg hd.le]
  have hw := hp.wave.add hz
  rw [add_zero] at hw
  obtain ⟨_, he⟩ := h.exists_e (o.n x) hd
  refine (spill_vanish h he hw hp.gauge ξ).congr_ev ?_
  evt [h.sound, hp.good.symm, hd] with hs hD hd
  rw [pulse, ← mul_assoc]
  exact (spill_eq hs.met hs.null hs.ortho (hs.mul_e _ hd) (hs.sq _ hd) hD ξ).symm

section Pulse

/-! ## Directional derivatives of the pulse

The coefficient of the potential is proportional to n·ℓ (so vanishes
on exact co-propagation). Use this zero to offset the cost of differentiating the
regularized denominator. We implement the estimate by scaling *the
direction of differentiation* before applying the chain rule.
-/

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Convenient shorthand for derivative in one direction. -/
def d (z w : E) (f : E → F) : F := fderiv ℝ f z w

lemma d_dir (z w : E) (m : ℝ) (f : E → F) :
    d z (m • w) f = m • d z w f := map_smul _ _ _

lemma d_const_smul (z w : E) (m : ℝ) (f : E → F) (hf : DifferentiableAt ℝ f z) :
    d z w (fun t => m • f t) = m • d z w f := by
  change fderiv ℝ (m • f) z w = _
  rw [fderiv_const_smul hf]
  rfl

lemma d_line {z w : E} {f : E → F} {v : F} (hf : CAt 1 f z)
    (eqn : ∀ t : ℝ, f (z + t • w) = f z + t • v) : d z w f = v := by
  refine ((hf.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt w).unique ?_
  simp only [HasLineDerivAt, eqn]
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (f z)

lemma d_pair {f : E → F × G} {x : E} {L : E →L[ℝ] F × G} (h : HasFDerivAt f L x)
    (v : E) :
    (d x v (fun y => (f y).1), d x v (fun y => (f y).2)) = L v := by
  rw [d, d, h.fst.fderiv, h.snd.fderiv]
  rfl

/-- A jet converging on one direction (even if the whole derivative doesn't). -/
structure Touch (z w : ℋ E) (f : ℋ (E → F)) (y v : F) : Prop where
  reg : Ev (DifferentiableAt ℝ f z)
  cv : Cv (f z) y
  dv : Cv (d z w f) v

namespace Touch

variable {z w : ℋ E} {f : ℋ (E → F)} {y v : F}

lemma pair (h : Touch z w f y v) {g : ℋ (E → G)} {a b : G}
    (k : Touch z w g a b) :
    Touch z w (fun t => (f t, g t)) (y, a) (v, b) := by
  refine ⟨?_, h.cv.prodMk_nhds k.cv, (h.dv.prodMk_nhds k.dv).congr' ?_⟩
  · evt [h.reg, k.reg] with hf hg
    exact hf.prodMk hg
  · evt [h.reg, k.reg] with hf hg
    rw [d, d, d, (hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
    rfl

lemma post (h : Touch z w f y v) {g : F → G} (hg : CAt 1 g y) :
    Touch z w (fun t => g (f t)) (g y) (d y v g) := by
  have hr : Ev (DifferentiableAt ℝ g (f z)) := by
    evt [h.cv.eventually (hg.eventually (by decide))] with hr
    exact hr.differentiableAt (by decide)
  refine ⟨?_, h.cv.post hg.continuousAt, ?_⟩
  · evt [h.reg, hr] with hf hg
    exact hg.comp z hf
  · refine ((h.cv.post (hg.continuousAt_fderiv (by decide))).clm_apply h.dv).congr_ev ?_
    evt [h.reg, hr] with hf hg
    unfold d
    rw [fderiv_fun_comp z hg hf]
    rfl

lemma post0 (h : Touch z w f y 0) {g : F → G} (hg : CAt 1 g y) :
    Touch z w (fun t => g (f t)) (g y) 0 := by
  simpa only [d, map_zero] using h.post hg

lemma vanish (h : Touch z w f y v) {g : ℋ (E → G)} (k : Touch z w g 0 0)
    (p : F × G → H) (hp : CAt 1 p (y, 0)) (hz : ∀ x, p (x, 0) = 0) :
    Touch z w (fun t => p (f t, g t)) 0 0 := by
  have hd : d (y, 0) (v, 0) p = 0 := by
    refine d_line hp fun t => ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, hz]
  simpa only [hd, hz] using (h.pair k).post hp

lemma const {c : ℋ F} (h : Cv c y) : Touch z w (fun _ => c) y 0 := by
  refine ⟨?_, h, ?_⟩
  · evt []
    exact differentiableAt_const _
  · simp only [d, fderiv_fun_const]
    exact tendsto_const_nhds

lemma congr (h : Touch z w f y v) {g : ℋ (E → F)} (he : Ev (f = g)) :
    Touch z w g y v := by
  refine ⟨?_, h.cv.congr_ev ?_, h.dv.congr_ev ?_⟩
  · evt [he, h.reg] with he hr
    exact he ▸ hr
  · evt [he]; rw [he]
  · evt [he]; rw [he]

lemma slow (h : Touch z w f y v) {m : ℋ ℝ} (hm : Cv m 0) :
    Touch z (m • w) f y 0 := by
  have hd := hm.smul h.dv
  rw [zero_smul] at hd
  exact ⟨h.reg, h.cv, hd.congr' (by evt []; rw [d_dir])⟩

end Touch

lemma u_reg {s : Foot} (h : s.Sound) (n : X 4) :
    CAt 1 (fun p : Foot × X 4 => p.1.u p.2) (s, n) := by
  have hg : CAt 1 (fun p : Foot × X 4 => p.1.g) (s, n) := contDiffAt_fst.fst
  have hv : CAt 1 (fun p : Foot × X 4 => p.1.v) (s, n) := contDiffAt_fst.snd.fst
  have hq := (hg.matInv h.met.det).mv contDiffAt_snd
  exact hq.sub (((contDiffAt_pi.mp hq 0).div (contDiffAt_pi.mp hv 0) h.time).smul hv)

lemma u_smul (s : Foot) (n : X 4) (c : ℝ) :
    s.u (c • n) = c • s.u n := by
  simp only [Foot.u, Foot.b, Mat.mv_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    mul_smul, smul_sub]

lemma dot_reg (s : Foot) (n : X 4) :
    CAt 1 (fun p : Foot × X 4 => p.2 ⬝ᵥ p.1.l) (s, n) := by
  exact contDiff_dot.contDiffAt.comp _ (contDiffAt_snd.prodMk contDiffAt_fst.snd.snd)

/-- Renormalization. -/
def renorm (p : Foot × X 4 × ℝ) : X 4 :=
  (Real.sqrt (p.1.g.bil p.2.1 p.2.1 + p.2.2))⁻¹ • p.2.1

lemma renorm_reg {s : Foot} {e : X 4} {δ : ℝ} (h : s.g.bil e e + δ = 1) :
    CAt 1 renorm (s, e, δ) := by
  have hg : CAt 1 (fun p : Foot × X 4 × ℝ => p.1.g) (s, e, δ) := contDiffAt_fst.fst
  have he : CAt 1 (fun p : Foot × X 4 × ℝ => p.2.1) (s, e, δ) := contDiffAt_snd.fst
  have hn : 0 < s.g.bil e e + δ := h.symm ▸ zero_lt_one
  exact ((((hg.bil he he).add contDiffAt_snd.snd).sqrt hn.ne').inv
    (Real.sqrt_pos_of_pos hn).ne').smul he

lemma renorm_eq (s : Foot) (n : X 4) (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    renorm (s, r⁻¹ • s.u n, δ / r^2) = s.e n δ := by
  have h : s.g.bil (r⁻¹ • s.u n) (r⁻¹ • s.u n) + δ / r^2 =
      r⁻¹^2 * (s.g.bil (s.u n) (s.u n) + δ) := by
    rw [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul]
    ring
  unfold renorm
  dsimp only
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  rfl

lemma cv_bil {g : ℋ (Mat 4)} {g₀ : Mat 4} {x y : ℋ (X 4)} {x₀ y₀ : X 4}
    (hg : Cv g g₀) (hx : Cv x x₀) (hy : Cv y y₀) :
    Cv (g.bil x y) (g₀.bil x₀ y₀) :=
  Cv.post (hg.prodMk_nhds (hx.prodMk_nhds hy)) Mat.smooth_bil.continuous.continuousAt

section
variable {z w : ℋ E} {s : ℋ (E → Foot)} {s₀ s' : Foot} {n : ℋ (E → X 4)} {β : ℋ ℝ}

lemma small_proj (hs : Touch z w s s₀ s')
    (hn : Touch z w (fun t => β • n t) 0 0) :
    Touch z w (fun t => β • (n t ⬝ᵥ (s t).l)) 0 0 := by
  refine (hs.vanish hn _ (dot_reg _ _) (fun _ => zero_dotProduct _)).congr ?_
  evt []
  funext t
  exact smul_dotProduct _ _ _

/-- Compensate the cost of normalizing `u` by multiplying by n·ℓ
(here by slowing the derivative direction). -/
lemma slow_shift (ha : Anchor (s z) s₀) (hs : Touch z w s s₀ s')
    (dn : Ev (DifferentiableAt ℝ n z)) (hn : Touch z w (fun t => β • n t) 0 0)
    {δ : ℋ ℝ} (hd : Ev (0 < δ)) {e₀ : X 4} (he : Cv ((s z).e (n z) δ) e₀) :
    Touch z ((β * (n z ⬝ᵥ (s z).l)) • w)
      (fun t => ((s z).r (n z) δ)⁻¹ • (s t).u (n t)) e₀ 0 := by
  let f : ℋ (E → X 4) := fun t => (s t).u (n t)
  have df : Ev (DifferentiableAt ℝ f z) := by
    evt [ha.sound, hs.reg, dn] with ha ds dn
    exact ((u_reg ha _).differentiableAt (by decide)).comp z (ds.prodMk dn)
  have hu : Touch z w (fun t => β • f t) 0 0 := by
    have hz (x : Foot) : x.u 0 = 0 := by
      simpa only [zero_smul] using u_smul x 0 0
    refine (hs.vanish hn _ (u_reg ha.sound₀ 0) hz).congr ?_
    evt []
    funext t
    exact u_smul _ _ _
  have hg : Cv ((s z).g) s₀.g := ha.cv.post continuous_fst.continuousAt
  have hl : Cv ((s z).l) s₀.l := ha.cv.post continuous_snd.snd.continuousAt
  have hx := (cv_bil hg he hl).smul hu.dv
  rw [smul_zero] at hx
  refine ⟨?_, he, hx.congr' ?_⟩
  · evt [df]
    exact df.const_smul (((s z).r (n z) δ)⁻¹)
  · evt [ha.sound, hd, df] with ha hd df
    rw [d_dir, d_const_smul _ _ _ _ df, d_const_smul _ _ _ _ df, ha.project_e _ hd,
      smul_smul, smul_smul]
    congr 1
    have hp := ha.pos (n z) hd
    field_simp

/-- So the blade coefficient is slow when differentiated in this direction. -/
lemma slow_coeff (ha : Anchor (s z) s₀) (hs : Touch z w s s₀ s')
    (dn : Ev (DifferentiableAt ℝ n z)) (hn : Touch z w (fun t => β • n t) 0 0)
    {δ : ℋ ℝ} (hd : Ev (0 < δ)) {e₀ : X 4} (he : Cv ((s z).e (n z) δ) e₀)
    (ξ : X 4) :
    Touch z ((β * (n z ⬝ᵥ (s z).l)) • w)
      (fun t => coeff ξ (s t, (s t).e (n t) δ)) (coeff ξ (s₀, e₀)) 0 := by
  have hg : Cv ((s z).g) s₀.g := ha.cv.post continuous_fst.continuousAt
  have hc : Cv (δ / (s z).r (n z) δ ^ 2) (1 - s₀.g.bil e₀ e₀) := by
    refine (tendsto_const_nhds.sub (cv_bil hg he he)).congr' ?_
    evt [ha.sound, hd] with ha hd
    exact (sub_eq_of_eq_add' (ha.unit _ hd).symm)
  have hunit : s₀.g.bil e₀ e₀ + (1 - s₀.g.bil e₀ e₀) = 1 := by ring
  have ht := hs.slow (small_proj hs hn).cv
  have hu := slow_shift ha hs dn hn hd he
  have hh := (ht.pair (hu.pair (Touch.const hc))).post0 (renorm_reg hunit)
  have hz : renorm (s₀, e₀, 1 - s₀.g.bil e₀ e₀) = e₀ := by
    simp only [renorm, hunit, Real.sqrt_one, inv_one, one_smul]
  rw [hz] at hh
  have hz' := hh.congr (g := fun t => (s t).e (n t) δ) (by
    evt [ha.sound, hd] with ha hd
    funext t
    exact renorm_eq _ _ _ (ha.pos _ hd))
  exact (ht.pair hz').post0 (coeff_reg ξ ha.sound₀ e₀)

end

/-- An asymptotically vanishing primitive, at one point and direction. -/
structure Hook (z w : ℋ E) (f : ℋ (E → F)) (v : ℋ F) : Prop where
  reg : Ev (DifferentiableAt ℝ f z)
  cv : Cv (f z) 0
  err : Cv (d z w f - v) 0

namespace Hook

variable {z w : ℋ E} {f : ℋ (E → F)} {v : ℋ F}

/-- Can apply a varying linear map to the primitive, provided the map converges
and its derivative times the size of the primitive tends to zero. -/
lemma apply (h : Hook z w f v) {m : ℋ ℝ} (hm : Ev (‖f z‖ = ‖m‖))
    {A : ℋ (E → F →L[ℝ] G)} {A₀ : F →L[ℝ] G}
    (ha : Touch z (m • w) A A₀ 0) :
    Hook z w (fun t => A t (f t)) (A z v) := by
  refine ⟨?_, ?_, ?_⟩
  · evt [h.reg, ha.reg] with hf ha
    exact ha.clm_apply hf
  · simpa only [map_zero] using ha.cv.clm_apply h.cv
  · have hd : Cv ((d z w A) (f z)) 0 := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp ha.dv)
      evt [hm]
      refine ((d z w A).le_opNorm (f z)).trans ?_
      rw [hm, d_dir, norm_smul, mul_comm]
    have hs := (ha.cv.clm_apply h.err).add hd
    rw [map_zero, add_zero] at hs
    refine hs.congr' ?_
    evt [h.reg, ha.reg] with hf ha
    rw [map_sub, sub_add_eq_add_sub]
    unfold d
    rw [(ha.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv]
    rfl

/-- Use scalar-times-potential as a primitive, when the variation of
the scalar won't matter. -/
lemma feed {a : ℋ (E → ℝ)} (hf : Ev (DifferentiableAt ℝ f z))
    (ha : Ev (DifferentiableAt ℝ a z))
    (hs : Touch z w (fun t => ‖f z‖ • a t) 0 0)
    (he : Cv (a z • (d z w f - v)) 0) :
    Hook z w (fun t => a t • f t) (a z • v) := by
  refine ⟨?_, ?_, ?_⟩
  · evt [ha, hf]
    exact ha.smul hf
  · refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hs.cv)
    evt []
    rw [norm_smul, norm_smul, norm_norm, mul_comm]
  · have hd : Cv (d z w a • f z) 0 := by
      refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hs.dv)
      evt [ha]
      rw [d_const_smul _ _ _ _ ha, norm_smul, norm_smul, norm_norm, mul_comm]
    have hc := he.add hd
    rw [zero_add] at hc
    refine hc.congr' ?_
    evt [ha, hf]
    rw [smul_sub, sub_add_eq_add_sub]
    unfold d
    rw [fderiv_fun_smul ha hf]
    rfl

lemma shift (h : Hook z w f v) {u : ℋ F} (he : Cv (u - v) 0) :
    Hook z w f u := by
  have hc := h.err.sub he
  rw [sub_self] at hc
  refine ⟨h.reg, h.cv, hc.congr' ?_⟩
  evt []
  abel

end Hook

/-- Thus multiply B by n·ℓ (`feed`); the result can be passed through
the blade (`apply`) by `slow_coeff`. -/
lemma hook_pulse {z w : ℋ E} {s : ℋ (E → Foot)} {s₀ s' : Foot}
    {n : ℋ (E → X 4)} {δ : ℋ ℝ} {B : ℋ (E → Mat 4)} {V : ℋ (Mat 4)} (ξ : X 4)
    (ha : Anchor (s z) s₀) (hs : Touch z w s s₀ s') (hd : Ev (0 < δ))
    (dn : Ev (DifferentiableAt ℝ n z)) (db : Ev (DifferentiableAt ℝ B z))
    (hn : Touch z w (fun t => ‖B z‖ • n t) 0 0)
    (herr : Cv ((n z ⬝ᵥ (s z).l) • (d z w B - V)) 0) :
    Hook z w (fun t => pulse ξ (s t) (n t) δ (B t)) (pulse ξ (s z) (n z) δ V) := by
  let a : ℋ (E → ℝ) := fun t => n t ⬝ᵥ (s t).l
  have da : Ev (DifferentiableAt ℝ a z) := by
    evt [hs.reg, dn] with ds dn
    exact ((dot_reg (s z) (n z)).differentiableAt (by decide)).comp z
      (f := fun t => (s t, n t)) (ds.prodMk dn)
  have hf := Hook.feed db da (small_proj hs hn) herr
  obtain ⟨_, he⟩ := ha.exists_e (n z) hd
  have hm : Ev (‖a z • B z‖ = ‖‖B z‖ * a z‖) := by
    evt []
    rw [norm_smul, norm_mul, norm_norm, mul_comm]
  have hc := hf.apply hm (slow_coeff ha hs dn hn hd he ξ)
  simp only [map_smul] at hc
  exact hc

lemma cv_mv {d e : ℕ} {u : ℋ (Mat d e)} {u₀ : Mat d e}
    {v : ℋ (X e)} {v₀ : X e} (hu : Cv u u₀) (hv : Cv v v₀) :
    Cv (u.mv v) (u₀.mv v₀) :=
  Cv.post (hu.prodMk_nhds hv) Mat.smooth_mv.continuous.continuousAt

section
variable {z w : ℋ E} {o : ℋ Osc} {x : ℋ (E → X 4)}
  (ho : Osc.Good o (x z)) (dx : Ev (DifferentiableAt ℝ x z))
  {v₀ : X 4} (hv : Cv (d z w x) v₀)

include ho dx hv

lemma amp_touch (hn : Ev (DifferentiableAt ℝ o.n (x z))) :
    Touch z w (fun t => ‖o.B (x z)‖ • o.n (x t)) 0 0 := by
  have hj : Cv (‖o.B (x z)‖ • jac o.n (x z)) 0 := by
    refine squeeze_zero_norm' ?_ ho.amp
    evt []
    rw [norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · evt [hn, dx]
    exact (hn.comp z dx).const_smul ‖o.B (x z)‖
  · refine squeeze_zero_norm' ?_ ho.amp
    evt []
    rw [norm_smul, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  · have h := cv_mv hj hv
    rw [Mat.zero_mv] at h
    refine h.congr_ev ?_
    evt [hn, dx]
    rw [Mat.smul_mv, jac_mv, d_const_smul _ _ _ (fun t => o.n (x t)) (hn.comp z dx)]
    unfold d
    rw [fderiv_fun_comp z hn dx]
    rfl

lemma slope_d (hb : Ev (DifferentiableAt ℝ o.B (x z)))
    {l : ℋ (X 4)} {l₀ : X 4} (hl : Cv l l₀) :
    Cv ((o.n (x z) ⬝ᵥ l) • (d z w (fun t => o.B (x t)) -
      (o.n (x z) ⬝ᵥ d z w x) • o.D (x z))) 0 := by
  let err : ℋ (Fin 4 → Mat 4) := fun i => pd i o.B (x z) - o.n (x z) i • o.D (x z)
  have he (i j : Fin 4) : Cv (o.n (x z) j • err i) 0 := by
    refine squeeze_zero_norm' ?_ (ho.slope i)
    evt []
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)
  have h : Cv (∑ i : Fin 4, ∑ j : Fin 4, (d z w x i * l j) • (o.n (x z) j • err i))
      (∑ i : Fin 4, ∑ j : Fin 4, (v₀ i * l₀ j) • (0 : Mat 4)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hv.apply_nhds i).mul (hl.apply_nhds j)).smul (he i j)
  simp only [smul_zero, Finset.sum_const_zero] at h
  refine h.congr_ev ?_
  evt [hb, dx]
  unfold d
  rw [fderiv_fun_comp z hb dx,
      ContinuousLinearMap.comp_apply, fderiv_eq_sum o.B]
  funext i j
  simp only [err, dotProduct, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  tens_ring!

end

/-- Scalar entry of the matrix primitive for the ODE. -/
def primitive (ξ : X 4) (s : Foot) (o : Osc) (x : X 4) : ℝ :=
  pulse ξ s (o.n x) o.δ (o.B x)

/-- The primitive is small; its directional derivative is the contribution
from oscillatory second derivatives, up to a term converging to zero. -/
theorem hook {z w : ℋ E} {o : ℋ Osc} {x : ℋ (E → X 4)} {s : ℋ (E → Foot)}
    {s₀ s' : Foot} {τ : ℋ ℝ} {τ₀ : ℝ}
    (ha : Anchor (s z) s₀) (hs : Touch z w s s₀ s') (ht : Cv τ τ₀)
    (hp : Polarized o (x z) (s z).g)
    (dx : Ev (DifferentiableAt ℝ x z)) (hw : Ev (d z w x = τ • (s z).v)) (ξ : X 4) :
    Hook z w (fun t => primitive ξ (s t) o (x t))
      (τ / 2 * kick ξ (s z) (o.n (x z)) (o.D (x z))) := by
  rcases Ev.or_iff.mp hp.good.reg with h | h
  · obtain ⟨dn, db⟩ := Ev.and_iff.mp h
    have hl : Cv ((s z).l) s₀.l := ha.cv.post continuous_snd.snd.continuousAt
    have hv : Cv ((s z).v) s₀.v := ha.cv.post continuous_snd.fst.continuousAt
    have hc : Cv (d z w x) (τ₀ • s₀.v) :=
      (ht.smul hv).congr' (by evt [hw]; exact hw.symm)
    have regn : Ev (DifferentiableAt ℝ (fun t => o.n (x t)) z) := by
      evt [dn, dx]; exact dn.comp z dx
    have regb : Ev (DifferentiableAt ℝ (fun t => o.B (x t)) z) := by
      evt [db, dx]; exact db.comp z dx
    have hr := hook_pulse ξ ha hs hp.good.pos regn regb
      (amp_touch hp.good dx hc dn) (slope_d hp.good dx hc db hl)
    have he := (ht.div_const 2).mul (cancellation ha hp ξ)
    rw [mul_zero] at he
    refine hr.shift (he.congr' ?_)
    evt [hw]
    rw [hw, dotProduct_smul]
    unfold pulse
    rw [blade_smul, smul_eq_mul]
    ring
  · have hz : Ev ((fun t => primitive ξ (s t) o (x t)) =ᶠ[𝓝 z] 0) := by
      evt [dx, h]
      filter_upwards [dx.continuousAt.eventually h.1] with t ht
      change pulse _ _ _ _ _ = 0
      rw [pulse, ht, Pi.zero_apply, blade_zero, mul_zero]
    refine ⟨?_, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
    · evt [hz]; exact (differentiableAt_const 0).congr_of_eventuallyEq hz
    · evt [hz]; exact hz.self_of_nhds.symm
    · evt [hz, h]
      rw [d, hz.fderiv_eq, fderiv_zero, kick, h.2, Mat.zero_bil,
        mul_zero, mul_zero, mul_zero, sub_zero]
      rfl

end Pulse

open Ray

section Patch

/-! ## Ray equations as a smooth map on first jets -/

abbrev Base := Mat 4 × X 3
abbrev Derivs := Fin 4 → Mat 4
abbrev State := Base × Derivs
abbrev Out := Phase 3 × ℝ

def force (b : Base) (p : Derivs) : X 3 := fun i =>
  clock b.1 0 b.2 / 2 * (p i.succ).bil (vel b.1 0 b.2) (vel b.1 0 b.2)

def gain (b : Base) (p : Derivs) : ℝ := (b.2 ⬝ᵥ force b p) / len b.2 ^ 2

def ang (b : Base) (p : Derivs) : X 3 := force b p - gain b p • b.2

/-- Part linear in metric derivatives. -/
def vert (b : Base) (p : Derivs) : Out := ((0, ang b p), gain b p)

/-- Direction and rate ODE at a point, from first jet and momentum alone. -/
def engine (s : State) : Out :=
  ((speed s.1.1 0 s.1.2, ang s.1 s.2), gain s.1 s.2)

def base (g : GField) (t : ℝ) (z : Phase 3) : Base := (g (event t z), z.2)

def state (g : GField) (t : ℝ) (z : Phase 3) : State :=
  (base g t z, fun i => pd i g (event t z))

def field (g : GField) (t : ℝ) (z : Phase 3) : Out :=
  (drhs g t z, rate g t z)

lemma field_eq {g : GField} {t : ℝ} {z : Phase 3} (h : Ray.Good g 0 t z) :
    field g t z = engine (state g t z) := by
  have hf : (rhs g 0 t z).2 = force (base g t z) (state g t z).2 := by
    rw [h.rhs_eq, fderiv_zero]
    unfold rhsJet delta
    funext i
    dsimp only
    change -(_ * ((0 : ℝ) - _)) = _
    rw [zero_sub, mul_neg, neg_neg]
    rfl
  have hq : rate g t z = gain (base g t z) (state g t z).2 := by rw [rate, hf]; rfl
  unfold field drhs
  rw [hq]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero]
    exact h.rhs_fst
  · simp only [Prod.snd_sub, Prod.smul_snd, hf]
    rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {b : E → Base} (hb : CAt 1 b x)
  (hg : Temporal (b x).1) (hn : (b x).2 ≠ 0)

include hb hg hn

lemma along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Mat 4 → ℝ → X 3 → F}
    (hf : Temporal (b x).1 → 0 < radicand (b x).1 0 (b x).2 →
      CAt ⊤ (fun q => f q.1 q.2.1 q.2.2) ((b x).1, (0 : ℝ), (b x).2)) :
    CAt 1 (fun y => f (b y).1 0 (b y).2) x := by
  have hz : CAt 1 (fun y => ((b y).1, (0 : ℝ), (b y).2)) x :=
    hb.fst.prodMk (contDiffAt_const.prodMk hb.snd)
  exact (((hf hg ((radicand_zero_pos hg).mpr hn)).lower le_top).comp x hz)

end

lemma reg {s : State} (hg : Temporal s.1.1) (hn : s.1.2 ≠ 0) : CAt 1 engine s := by
  have hb : CAt 1 Prod.fst s := contDiffAt_fst
  have hv := along hb hg hn (f := vel) vel_reg
  have ht := along hb hg hn (f := clock) clock_reg
  have hf : CAt 1 (fun t : State => force t.1 t.2) s := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hp : CAt 1 (fun t : State => t.2 i.succ) s := contDiffAt_pi.mp contDiffAt_snd _
    exact ((ht.div_const 2).mul (hp.bil hv hv) :)
  have hd : CAt 1 (fun t : State => t.1.2 ⬝ᵥ force t.1 t.2) s :=
    contDiff_dot.contDiffAt.comp _ (hb.snd.prodMk hf)
  have hl : CAt 1 (fun t : State => len t.1.2 ^ 2) s :=
    contDiff_len_sq.contDiffAt.comp _ hb.snd
  have hr : CAt 1 (fun t : State => gain t.1 t.2) s :=
    hd.div hl (pow_ne_zero _ (len_pos.mpr hn).ne')
  exact ((along hb hg hn (f := speed) speed_reg).prodMk
    (hf.sub (hr.smul hb.snd))).prodMk hr

lemma affine (b : Base) (p q : Derivs) (r : ℝ) :
    engine (b, p + r • q) = engine (b, p) + r • vert b q := by
  have hf : force b (p + r • q) = force b p + r • force b q := by
    funext i
    simp only [force, Pi.add_apply, Pi.smul_apply, Mat.add_bil, Mat.smul_bil, smul_eq_mul]
    ring
  have hg : gain b (p + r • q) = gain b p + r * gain b q := by
    rw [gain, gain, gain, hf, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  simp only [engine, vert, ang, hf, hg, Prod.smul_mk, Prod.mk_add_mk,
    smul_zero, add_zero, smul_eq_mul, add_smul, smul_sub, mul_smul]
  congr 2
  abel

lemma vertical {s : State} (hg : Temporal s.1.1) (hn : s.1.2 ≠ 0) (p : Derivs) :
    d s (0, p) engine = vert s.1 p := by
  refine d_line (reg hg hn) fun t => ?_
  rcases s with ⟨b, q⟩
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  exact affine b q p t

abbrev Scene := ℝ × Phase 3

def eventL : Scene →L[ℝ] X 4 :=
  (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).prod
      ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)))

def insertH (H : Hess) (v : Phase 3) : Derivs :=
  fun j => ∑ i, event 0 v i • H i j

def var (g : GField) (x : X 4) (v : Phase 3) : State :=
  ((d x (event 0 v) g, v.2), insertH (hess g x) v)

def variation (g : GField) (t : ℝ) (z v : Phase 3) : Out :=
  (d z v (drhs g t), d z v (rate g t))

/-- Phase derivative of the ray direction and rate fields. -/
lemma chain {g : GField} {t : ℝ} {z : Phase 3}
    (h : Ray.Good g 0 t z) (v : Phase 3) :
    variation g t z v = d (state g t z) (var g (event t z) v) engine := by
  have he : field g t =ᶠ[𝓝 z] engine ∘ state g t := by
    have hc : ContinuousAt (fun w => (t, w)) z :=
      continuousAt_const.prodMk_nhds continuousAt_id
    filter_upwards [hc.eventually h.eventually] with w hw
    exact field_eq hw
  have hpair := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have hx : HasFDerivAt (event t) _ z := eventL.hasFDerivAt.comp z hpair
  have hg := h.metric.smooth
  have hb := ((hg.differentiableAt (by decide)).hasFDerivAt.comp z hx).prodMk hasFDerivAt_snd
  have hp (i : Fin 4) :=
    (((hg.pd i (show 1 + 1 ≤ 2 from le_rfl)).differentiableAt
      (by decide)).hasFDerivAt.comp z hx)
  have hs : HasFDerivAt (state g t) _ z := hb.prodMk (hasFDerivAt_pi.mpr hp)
  have hf : DifferentiableAt ℝ engine (state g t z) :=
    (reg h.metric.temporal h.snd_ne).differentiableAt (by decide)
  have deriv := (hf.hasFDerivAt.comp z hs).congr_of_eventuallyEq he
  refine (d_pair deriv v).trans ?_
  rw [ContinuousLinearMap.comp_apply, d]
  congr 1
  refine Prod.ext rfl ?_
  funext j
  change fderiv ℝ (pd j g) (event t z) (event 0 v) = _
  rw [fderiv_eq_sum]; rfl

/-! ## Comparison up to the Hessian error -/

/-- Paired phases with convergence through metric first jets. -/
structure Twins (g : ℋ GField) (t : ℋ ℝ) (z : ℋ (Phase 3))
    (g₀ : GField) (t₀ : ℝ) (z₀ : Phase 3) : Prop where
  good : Ev (Ray.Good g 0 t z)
  good₀ : Ray.Good g₀ 0 t₀ z₀
  met : CvJet 1 g (event t z) g₀ (event t₀ z₀)
  phase : Cv z z₀

variable {g : ℋ GField} {g₀ : GField} {t : ℋ ℝ} {t₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}

lemma Twins.base_cv (h : Twins g t z g₀ t₀ z₀) :
    Cv (base g t z) (base g₀ t₀ z₀) :=
  h.met.val.prodMk_nhds (h.phase.post continuous_snd.continuousAt)

lemma Twins.state_cv (h : Twins g t z g₀ t₀ z₀) :
    Cv (state g t z) (state g₀ t₀ z₀) :=
  h.base_cv.prodMk_nhds (tendsto_pi_nhds.mpr fun i => h.met.cv [i] le_rfl)

lemma Twins.reg (h : Twins g t z g₀ t₀ z₀) :
    CAt 1 engine (state g₀ t₀ z₀) :=
  Bend.reg h.good₀.metric.temporal h.good₀.snd_ne

lemma Twins.cv (h : Twins g t z g₀ t₀ z₀) : Cv (field g t z) (field g₀ t₀ z₀) := by
  rw [field_eq h.good₀]
  refine (h.state_cv.post h.reg.continuousAt).congr_ev ?_
  evt [h.good] with hg
  exact (field_eq hg).symm

def shrink (L : ℝ) (x : Base) (H : Hess) (v : Phase 3) : State := (L • x, insertH H v)

lemma shrink_eq (L : ℝ) (g : GField) (x : X 4) (v : Phase 3) (F : Hess) :
    L • (var g x v - (0, insertH F v)) =
      shrink L (d x (event 0 v) g, v.2) (L • (hess g x - F)) v := by
  unfold var shrink
  rw [Prod.mk_sub_mk, sub_zero, Prod.smul_mk]
  congr 1
  funext j
  simp only [insertH, Pi.smul_apply, Pi.sub_apply, ← Finset.sum_sub_distrib,
    Finset.smul_sum, ← smul_sub, smul_smul]
  simp_rw [mul_comm L]

lemma insertH_zero (v : Phase 3) : insertH 0 v = 0 := by
  funext i
  simp only [insertH, Pi.zero_apply, smul_zero, Finset.sum_const_zero]

lemma Twins.var_cv (h : Twins g t z g₀ t₀ z₀)
    {L : ℋ ℝ} {l : ℝ} {F : ℋ Hess} (hL : Cv L l)
    (hF : Cv (L • (hess g (event t z) - F)) (l • hess g₀ (event t₀ z₀))) (v : Phase 3) :
    Cv (L • (var g (event t z) v - (0, insertH F v)))
      (l • var g₀ (event t₀ z₀) v) := by
  have he := shrink_eq l g₀ (event t₀ z₀) v 0
  rw [insertH_zero, Prod.mk_zero_zero, sub_zero, sub_zero] at he
  rw [he]
  simp only [shrink_eq]
  have hd : Cv (d (event t z) (event 0 v) g) (d (event t₀ z₀) (event 0 v) g₀) :=
    (h.met.fderiv_cv le_rfl).clm_apply cv_const
  exact (hL.smul (hd.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.smul ((hF.apply_nhds i).apply_nhds j))

/-- After subtracting a fault `F` and scaling by `L`, suppose Hessian
converges. So does phase derivative, after subtracting the vertical term
due to `F` and scaling by `L`. -/
lemma Twins.diff_cv (h : Twins g t z g₀ t₀ z₀)
    {L : ℋ ℝ} {l : ℝ} {F : ℋ Hess} (hL : Cv L l)
    (hF : Cv (L • (hess g (event t z) - F)) (l • hess g₀ (event t₀ z₀))) (v : Phase 3) :
    Cv (L • (variation g t z v - vert (base g t z) (insertH F v)))
      (l • variation g₀ t₀ z₀ v) := by
  rw [chain h.good₀, ← d_dir]
  have hc := h.state_cv.post (h.reg.continuousAt_fderiv (by decide))
  refine (hc.clm_apply (h.var_cv hL hF v)).congr_ev ?_
  evt [h.good] with hg
  have he : d (state g t z) (0, insertH F v) engine =
      vert (base g t z) (insertH F v) :=
    vertical hg.metric.temporal hg.snd_ne _
  rw [map_smul, map_sub, chain hg, ← he]
  rfl

/-! ## Vertical derivative at a polarized crest -/

def row (p : X 3) (i : Fin 3) : X 4 :=
  X.cons 0 (Pi.single i 1 - p i • p)

def foot (i : Fin 3) (b : Base) : Foot :=
  (b.1, vel b.1 0 b.2, row b.2 i)

def hit (b : Base) (n : X 4) (D : Mat 4) : Mat 3 :=
  fun i j => clock b.1 0 b.2 / 2 * kick (Pi.single j.succ 1) (foot i b) n D

lemma row_ortho (τ : ℝ) {p : X 3} (hp : len p = 1) (i : Fin 3) :
    X.cons τ p ⬝ᵥ row p i = 0 := by
  rw [row, X.dot_cons, dotProduct_sub, dotProduct_single, dotProduct_smul,
    ← len_sq_dot, hp, smul_eq_mul]
  ring

lemma sound {g : GField} {t : ℝ} {z : Phase 3}
    (h : Ray.Good g 0 t z) (hp : freq z = 1) (i : Fin 3) :
    (foot i (base g t z)).Sound := by
  refine ⟨h.metric.temporal, ?_, h.velocity_pos.ne', ?_⟩
  · exact h.bil_velocity.trans (neg_zero)
  · change (g _).bil (velocity g 0 t z) (row z.2 i) = 0
    rw [h.metric.temporal.lorentz.isMetric.symm.bil, Mat.bil_eq_dot, h.mv_velocity,
      dotProduct_comm]
    exact row_ortho _ hp i

lemma insert_crest (n : X 4) (D : Mat 4) (v : Phase 3) (j : Fin 4) :
    insertH (crest n D) v j = ((X.tail n ⬝ᵥ v.1) * n j) • D := by
  have he : X.tail n ⬝ᵥ v.1 = event 0 v ⬝ᵥ n := by
    nth_rw 2 [← X.cons_tail n]
    rw [event, X.dot_cons, zero_mul, zero_add, dotProduct_comm]
  rw [he, dotProduct, Finset.sum_mul, Finset.sum_smul]
  unfold insertH crest
  simp only [smul_smul, mul_assoc]

/-- The position → angle block of the vertical term in `diff_cv`;
precisely the matrix of kicks (times half the clock). -/
lemma vert_crest {b : Base} (hp : len b.2 = 1)
    (n : X 4) (D : Mat 4) (v : Phase 3) :
    (vert b (insertH (crest n D) v)).1 = (0, (hit b n D).mv v.1) := by
  let c := clock b.1 0 b.2 / 2 * D.bil (vel b.1 0 b.2) (vel b.1 0 b.2)
  have hf : force b (insertH (crest n D) v) = (c * (X.tail n ⬝ᵥ v.1)) • X.tail n := by
    funext i
    rw [force, insert_crest, Mat.smul_bil, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change _ = (c * _) * n i.succ
    dsimp only [c]
    ring
  have hi (i : Fin 3) : hit b n D i = (c * (n ⬝ᵥ row b.2 i)) • X.tail n := by
    funext j
    rw [hit, kick, dotProduct_single, Pi.smul_apply, smul_eq_mul]
    dsimp only [foot, Foot.l, Foot.v, X.tail, c]
    ring
  refine Prod.ext rfl ?_
  funext i
  change ang b _ i = hit b n D i ⬝ᵥ v.1
  have hr : n ⬝ᵥ row b.2 i = X.tail n i - b.2 i * (b.2 ⬝ᵥ X.tail n) := by
    nth_rw 1 [← X.cons_tail n]
    rw [row, X.dot_cons, mul_zero, zero_add, dotProduct_sub, dotProduct_single,
      dotProduct_smul, dotProduct_comm, smul_eq_mul, mul_one]
  rw [ang, gain, hf, dotProduct_smul, hp, one_pow, div_one,
    hi, smul_dotProduct, hr]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Hook.pi {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {x w : ℋ E} {f : ℋ (E → ι → F)} {v : ℋ (ι → F)}
    (h : ∀ i, Hook x w (fun y => f y i) (v i)) :
    Hook x w f v := by
  have hr : Ev (∀ i, DifferentiableAt ℝ (fun y => f y i) x) :=
    eventually_all.mpr fun i => (h i).reg
  have hf : Ev (DifferentiableAt ℝ f x) := by
    evt [hr]; exact differentiableAt_pi.mpr hr
  refine ⟨hf, tendsto_pi_nhds.mpr (fun i => (h i).cv), tendsto_pi_nhds.mpr fun i => ?_⟩
  refine (h i).err.congr' ?_
  evt [hf]
  unfold d
  rw [fderiv_apply hf]
  rfl

def ray (g : GField) (t : ℝ) (z : Phase 3) : Scene := (1, drhs g t z)

/-- Corresponding primitive for the direction equation. -/
def patch (g : GField) (o : Osc) : FlowPatch :=
  fun p i j => primitive (Pi.single j.succ 1) (foot i (base g p.1 p.2))
    o (event p.1 p.2)

lemma foot_reg {b : Base} (hg : Temporal b.1) (hn : b.2 ≠ 0)
    (i : Fin 3) : CAt 1 (foot i) b := by
  have hv := along (show CAt 1 id b from contDiffAt_id) hg hn (f := vel) vel_reg
  refine contDiffAt_fst.prodMk (hv.prodMk ?_)
  unfold row
  have hs : CAt 1 Prod.snd b := contDiffAt_snd
  have hr : CAt 1 (fun p : Base => ((0 : ℝ), Pi.single i 1 - p.2 i • p.2)) b :=
    contDiffAt_const.prodMk (contDiffAt_const.sub
      ((contDiffAt_pi.mp hs i).smul hs))
  exact X.contDiff_cons.contDiffAt.comp b hr

lemma Twins.touch (h : Twins g t z g₀ t₀ z₀) :
    ∃ v, Touch (t, z) (ray g t z)
      (fun p => base g p.1 p.2) (base g₀ t₀ z₀) v := by
  have hr : Cv (ray g t z) (ray g₀ t₀ z₀) :=
    tendsto_const_nhds.prodMk_nhds (h.cv.post continuous_fst.continuousAt)
  have hd := (h.met.fderiv_cv le_rfl).clm_apply (hr.post eventL.continuous.continuousAt)
  have hp := hd.prodMk_nhds (hr.post continuous_snd.snd.continuousAt)
  have hg : Ev (DifferentiableAt ℝ g (eventL (t, z))) := by
    evt [h.good] with hg
    exact hg.metric.smooth.differentiableAt (by decide)
  refine ⟨_, ?_, h.base_cv, hp.congr' ?_⟩
  · evt [hg]
    exact (hg.comp _ eventL.differentiableAt).prodMk differentiableAt_snd.snd
  · evt [hg]
    have he : HasFDerivAt (fun p => base g p.1 p.2) _ (t, z) :=
      (hg.hasFDerivAt.comp _ eventL.hasFDerivAt).prodMk
        (hasFDerivAt_snd.comp _ hasFDerivAt_snd)
    rw [d, he.fderiv]
    rfl

lemma base_ray {g : GField} {t : ℝ} {z : Phase 3} (h : Ray.Good g 0 t z) :
    eventL (ray g t z) = tick g 0 t z • velocity g 0 t z := by
  change event 1 (drhs g t z) = _
  rw [← h.base]
  unfold event drhs
  rw [Prod.fst_sub, Prod.smul_fst]
  simp only [smul_zero, sub_zero]

variable {o : ℋ Osc}

lemma Twins.patch_hook (h : Twins g t z g₀ t₀ z₀)
    (hf : Ev (freq z = 1)) (hf₀ : freq z₀ = 1)
    (hp : Polarized o (event t z) (g (event t z))) :
    Hook (t, z) (ray g t z) (patch g o)
      (hit (base g t z) (o.n (event t z)) (o.D (event t z))) := by
  obtain ⟨_, hb⟩ := h.touch
  have hg : Temporal (base g₀ t₀ z₀).1 := h.good₀.metric.temporal
  have hn : (base g₀ t₀ z₀).2 ≠ 0 := h.good₀.snd_ne
  have ht : Cv (tick g 0 t z) (tick g₀ 0 t₀ z₀) := by
    have hi : CAt 1 id (base g₀ t₀ z₀) := contDiffAt_id
    exact h.base_cv.post (along hi hg hn (f := clock) clock_reg).continuousAt
  refine Hook.pi fun i => Hook.pi fun j => ?_
  have hs := hb.post (foot_reg hg hn i)
  have ha : Anchor (foot i (base g t z)) (foot i (base g₀ t₀ z₀)) := by
    refine ⟨?_, sound h.good₀ hf₀ _, hs.cv⟩
    evt [h.good, hf] with hz hf
    exact sound hz hf _
  refine hook (s := fun p => foot i (base g p.1 p.2)) (z := (t, z)) (w := ray g t z)
    (x := fun p => eventL p) (o := o) ha hs ht hp ?_ ?_ (Pi.single j.succ 1)
  · evt []; exact eventL.differentiableAt
  · evt [h.good] with hz
    rw [d, eventL.fderiv]
    exact base_ray hz

lemma Twins.patch_res (h : Twins g t z g₀ t₀ z₀)
    (hf : Ev (freq z = 1))
    (hm : Osc.Models o g (event t z) g₀ (event t₀ z₀))
    (he : Cv (d (t, z) (ray g t z) (patch g o) -
      hit (base g t z) (o.n (event t z)) (o.D (event t z))) 0)
    (v : Phase 3) :
    Cv ((patch g o).res g t z v) (d z₀ v (drhs g₀ t₀)) := by
  have hc := h.diff_cv (F := crest (o.n (event t z)) (o.D (event t z)))
    (L := fun [Cur] => 1) (l := 1) cv_const
    (by simp only [one_smul]; exact smooth_hess hm) v
  simp only [one_smul] at hc
  have ha := hc.post continuous_fst.continuousAt
  have hb := cv_mv he (cv_const (a := v.1))
  rw [Mat.zero_mv] at hb
  have hz : Cv (0 : ℋ (X 3)) 0 := tendsto_const_nhds
  have hd := ha.sub (hz.prodMk_nhds hb)
  rw [Prod.mk_zero_zero, sub_zero] at hd
  refine hd.congr' ?_
  evt [hf]
  rw [Prod.fst_sub, vert_crest (b := base g t z) hf, Mat.sub_mv,
    sub_sub, Prod.mk_add_mk, add_sub_cancel, zero_add]
  rfl

lemma freq_one (hz : Cv z z₀) (hf : Ev (freq z = 1)) : freq z₀ = 1 :=
  tendsto_nhds_unique
    (hz.post (continuous_len.comp continuous_snd).continuousAt)
    (tendsto_const_nhds.congr' (by evt [hf]; exact hf.symm))

lemma twins (hz : Cv z z₀) (hf : Ev (freq z = 1))
    (hg : Ev (TemporalAt 2 g (event t z))) (hg₀ : TemporalAt 2 g₀ (event t₀ z₀))
    (hm : CvJet 1 g (event t z) g₀ (event t₀ z₀)) : Twins g t z g₀ t₀ z₀ := by
  refine ⟨?_, good_null.mpr ⟨hg₀, freq_pos.mp ?_⟩, hm, hz⟩
  · evt [hf, hg]
    exact good_null.mpr ⟨hg, freq_pos.mp (by rw [hf]; exact zero_lt_one)⟩
  · rw [freq_one hz hf]; exact zero_lt_one

/-- Oscillatory Hessian criterion for weak comparison on all relevant
phases. The polarization hypothesis is inferred from PDE information in
applications. -/
public theorem weak {D : Set (ℝ × Phase 3)}
    (hr : RayCmp g 0 g₀)
    (hp : ∀ p ∈ D, Packets g (tube 1) g₀ (event p.1 p.2))
    (hs : ∀ p ∈ D, ∀ x : ℋ (X 4), Cv x (event p.1 p.2) → Ev (x ∈ tube 1) →
      SymbolCmp g x g₀ (event p.1 p.2)) :
    WeakCmp g Corr.id 0 g₀ D := by
  have hw : FlowPatch.Budget 0 (fun _ => 0) := by
    constructor
    · evt []; exact continuous_const
    · evt []; exact fun _ => le_rfl
    · intro a b _
      refine ⟨0, ?_⟩
      evt []
      rw [intervalIntegral.integral_zero]
  refine hr.patched hw fun p hp' => ?_
  obtain ⟨o, ho⟩ := hp p hp'
  have hc : Tendsto (fun q : Scene => event q.1 q.2) (𝓝[D] p) (𝓝 (event p.1 p.2)) :=
    (eventL.continuous.tendsto p).mono_left nhdsWithin_le_nhds
  refine ⟨patch g o, ?_⟩
  filter_upwards [hc.eventually ho, self_mem_nhdsWithin] with q hq hq'
  intro t z ht hz he
  have hx : Cv (event t z) (event q.1 q.2) := by
    simp only [sub_zero] at ht
    exact Cv.post (ht.prodMk_nhds hz) eventL.continuous.continuousAt
  have hm : Ev (event t z ∈ tube 1) := by
    evt [he]; exact tube_mem_cons.mpr he.2
  have hf := (Ev.and_iff.mp he).1
  have hcmp := hs q hq' _ hx hm
  have htw := twins hz hf hcmp.temp hcmp.temp₀ hcmp.metric
  have hmodel := hq _ hx hm
  have hpatch := htw.patch_hook hf (freq_one hz hf) (polarized hmodel hcmp)
  refine ⟨htw.cv.post continuous_fst.continuousAt, hpatch.reg, hpatch.cv, fun v => ?_⟩
  simp only [add_zero, inv_one, one_smul]
  have hc' := htw.patch_res hf hmodel hpatch.err v
  simpa only [sub_self, d] using hc'.sub (tendsto_const_nhds (x := d q.2 v (drhs g₀ q.1)))

end Patch

open MeasureTheory

/-! ## A budget for Hessian errors -/

structure Slack (w : ℝ → ℝ) : Prop where
  cont : Continuous w
  nonneg : ∀ t, 0 ≤ w t
  unit : ∀ t, (∫ u in t..t+1, w u) ≤ 1

lemma Slack.interval {w : ℝ → ℝ} (h : Slack w) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) (hn : b ≤ a + n) : (∫ u in a..b, w u) ≤ n := by
  refine (intervalIntegral.integral_mono_interval le_rfl hab hn (.of_forall h.nonneg)
    (h.cont.intervalIntegrable ..)).trans ?_
  clear hn
  induction n with
  | zero => rw [Nat.cast_zero, add_zero, intervalIntegral.integral_same]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals (h.cont.intervalIntegrable a (a+n))
        (h.cont.intervalIntegrable ..)]
    exact add_le_add ih (h.unit _)

lemma budget {w : ℋ (ℝ → ℝ)} (h : Ev (Slack w)) (c : ℋ ℝ) :
    FlowPatch.Budget c w := by
  constructor
  · evt [h]; exact h.cont
  · evt [h]; exact h.nonneg
  · intro a b hab
    obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
    refine ⟨n, ?_⟩
    evt [h]
    exact h.interval (by linarith only [hab]) n (by linarith only [hn])

/-- Hessian error controlled by a small `L¹`-in-time budget. -/
@[expose] public def Tight (g : ℋ GField) (g₀ : GField) : Prop :=
  ∀ ε > (0 : ℝ), Ev (
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
      (∀ t, (∫ u in t..t+1, w u) ≤ ε) ∧
      ∀ x ∈ tube 1, dist (tape 2 g x) (tape 2 g₀ x) ≤ w (x 0))

/-- Normalized budget: after dividing by (1 + w) Hessian error tends to zero. -/
structure SlackFit (w : ℋ (ℝ → ℝ)) (g : ℋ GField) (g₀ : GField) : Prop where
  slack : Ev (Slack w)
  cv (x : ℋ (X 4)) (hx : Ev (x ∈ tube 1)) :
    Cv ((1 + w (x 0))⁻¹ • (hess g x - hess g₀ x)) 0

lemma slack_fit {g : ℋ GField} {g₀ : GField} (h : Tight g g₀) :
    ∃ w : ℋ (ℝ → ℝ), SlackFit w g g₀ := by
  unfold Tight at h
  obtain ⟨ε, he, hp, hu⟩ := Spillover.tiny_pos _ h
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp hu
  let w : ℋ (ℝ → ℝ) := fun t => u t / ε
  have hw : Ev (Slack w) := by
    evt [hp, hu]
    refine ⟨hu.1.div_const _, fun t => div_nonneg (hu.2.1 t) hp.le, fun t => ?_⟩
    unfold w
    rw [intervalIntegral.integral_div]
    exact (div_le_one hp).mpr (hu.2.2.1 t)
  refine ⟨w, hw, fun x hx => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    squeeze_zero_norm' ?_ he⟩
  evt [hp, hu, hw, hx]
  have hd : ‖pds [i, j] g x - pds [i, j] g₀ x‖ ≤ u (x 0) := by
    have := hu.2.2.2 x hx
    rw [dist_eq_norm] at this
    exact (norm_le_pi_norm (tape 2 g x - tape 2 g₀ x) ⟨[i, j], le_rfl⟩).trans this
  change ‖(1 + w (x 0))⁻¹ • (pds [i, j] g x - pds [i, j] g₀ x)‖ ≤ ε
  have hq : 0 < 1 + w (x 0) := add_pos_of_pos_of_nonneg zero_lt_one (hw.nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), inv_mul_le_iff₀ hq]
  refine hd.trans ?_
  rw [add_mul, show w (x 0) * ε = u (x 0) from div_mul_cancel₀ _ hp.ne']
  exact le_add_of_nonneg_left (by positivity)

/-! ## Integrated comparison -/

/-- Settings for the integrated Hessian criterion; allow comparison
modulo a large time shift by periodicity. -/
public structure Quiet (s : Side) (g : ℋ GField) (c : ℋ ℝ) (g₀ : GField) : Prop where
  good : Ev (GoodSide 2 s g)
  good₀ : GoodSide 2 s g₀
  periodic : Ev (Periodic g₀ c)
  met : MetCmp 1 g c g₀
  tight : Tight g g₀

variable {s : Side} {g : ℋ GField} {g₀ : GField} {c : ℋ ℝ}
  {t : ℋ ℝ} {z : ℋ (Phase 3)} {t₀ : ℝ} {z₀ : Phase 3}

lemma self_met (hg : GoodSide 2 s g₀) (hp : Ev (Periodic g₀ c)) :
    MetCmp 2 g₀ c g₀ := by
  intro t t₀ x x₀ ht hx he
  have hm := (tube_mem_cons (t := t₀)).mpr (hx.mem_closed (ball_compact 1).isClosed he)
  exact recenter_jet hp (CvJet.fixed (hg.good _ hm).smooth
    (Cv.post (ht.prodMk_nhds hx) X.continuous_cons.continuousAt))

lemma Quiet.twins (h : Quiet s g c g₀) (ht : Cv (t - c) t₀) (hz : Cv z z₀)
    (he : Ev (freq z = 1 ∧ z.1 ∈ ball 1)) : Twins g t z g₀ t₀ z₀ := by
  obtain ⟨hf, hz'⟩ := Ev.and_iff.mp he
  have hx := hz.post continuous_fst.continuousAt
  have hm := (tube_mem_cons (t := t₀)).mpr (hx.mem_closed (ball_compact 1).isClosed hz')
  refine Bend.twins hz hf ?_ (h.good₀.good _ hm) (h.met ht hx hz')
  evt [h.good, hz'] with hg hz
  exact hg.good _ (tube_mem_cons.mpr hz)

lemma Slack.many (p : ℋ ℝ) (hp : Ev (0 ≤ p)) : ∃ l, Cv (1 + p)⁻¹ l := by
  have he : Ev ((1 + p)⁻¹ ∈ Icc (0 : ℝ) 1) := by
    evt [hp]
    exact ⟨by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right hp)⟩
  obtain ⟨l, _, h⟩ := exists_cv_mem isCompact_Icc he
  exact ⟨l, h⟩

lemma vert_zero (b : Base) : vert b 0 = 0 := by
  simpa only [smul_zero, add_zero, one_smul, left_eq_add] using affine b 0 0 1

lemma Quiet.diff (h : Quiet s g c g₀) {w : ℋ (ℝ → ℝ)} (hw : SlackFit w g g₀)
    (ht : Cv (t - c) t₀) (hz : Cv z z₀) (he : Ev (freq z = 1 ∧ z.1 ∈ ball 1))
    (v : Phase 3) :
    Cv ((1 + w t)⁻¹ • (variation g t z v - variation g₀ t₀ z₀ v)) 0 := by
  obtain ⟨l, hl⟩ := Slack.many (w t) (by
    evt [hw.slack] with h
    exact h.nonneg _)
  have hm := self_met h.good₀ h.periodic ht (hz.post continuous_fst.continuousAt)
    (Ev.and_iff.mp he).2
  have hv : Cv (hess g₀ (event t z)) (hess g₀ (event t₀ z₀)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hm.cv [i, j] le_rfl
  have hs := hw.cv (event t z) (by evt [he]; exact tube_mem_cons.mpr he.2)
  have heq (t : ℝ) (z : Phase 3) : event t z 0 = t := X.cons_zero ..
  simp only [heq, smul_sub] at hs
  have ha := hs.add (hl.smul hv)
  simp only [sub_add_cancel, zero_add] at ha
  have hc := (h.twins ht hz he).diff_cv (F := 0) hl (by simp only [sub_zero]; exact ha) v
  simp only [insertH_zero, vert_zero, sub_zero] at hc
  have hd := hc.sub (hl.smul (cv_const (a := variation g₀ t₀ z₀ v)))
  simp only [sub_self, ← smul_sub] at hd
  exact hd

theorem Quiet.rate (h : Quiet s g c g₀) {w : ℋ (ℝ → ℝ)} (hw : SlackFit w g g₀)
    (p : Scene) : FlowPatch.Rate g c g₀ w p := by
  intro t z ht hz he
  have htw := h.twins ht hz he
  exact ⟨htw.cv.post continuous_snd.continuousAt,
    fun v => (h.diff hw ht hz he v).post continuous_snd.continuousAt⟩

/-- Thus get weak comparison; also the rate comparison for full derivatives. -/
public theorem Quiet.transfer (h : Quiet s g c g₀) :
    WeakCmp g Corr.id c g₀ univ ∧
      ∃ w : ℋ (ℝ → ℝ), FlowPatch.Budget c w ∧ ∀ p, FlowPatch.Rate g c g₀ w p := by
  obtain ⟨w, hw⟩ := slack_fit h.tight
  refine ⟨?_, w, budget hw.slack _, h.rate hw⟩
  refine (MetCmp.ray h.met h.good h.good₀).patched (budget hw.slack c) fun _ _ =>
    ⟨0, Eventually.of_forall fun p => ?_⟩
  intro t z ht hz he
  have htw := h.twins ht hz he
  refine ⟨htw.cv.post continuous_fst.continuousAt, ?_, tendsto_const_nhds, fun v => ?_⟩
  · evt []; exact differentiableAt_const _
  refine ((h.diff hw ht hz he v).post continuous_fst.continuousAt).congr_ev ?_
  evt []
  have heq : FlowPatch.dot 0 g t z = 0 := by
    rw [FlowPatch.dot, fderiv_zero]; rfl
  rw [FlowPatch.res, heq, Mat.zero_mv, Prod.mk_zero_zero, sub_zero]
  rfl

public theorem met_of_tape
    (hp : Ev (Periodic g₀ c)) (hg₀ : GoodSide 2 s g₀) (hg : Ev (GoodSide 2 s g))
    (hc : ∀ ε > (0 : ℝ), Ev (∀ x ∈ tube 1, dist (tape 1 g x) (tape 1 g₀ x) ≤ ε)) :
    MetCmp 1 g c g₀ := by
  intro t t₀ x x₀ ht hx he
  have hm := (self_met hg₀ hp ht hx he).lower (show 1 ≤ 2 from by decide)
  have hyn : Ev (X.cons t x ∈ tube 1) := by
    evt [he]
    exact tube_mem_cons.mpr he
  refine ⟨?_, hm.reg, fun v hv => ?_⟩
  · intro n hn
    evt [hg, hyn]
    exact (hg.good _ hyn).smooth.lower (hn.trans (by decide))
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    evt [hyn, hc _ (half_pos hε), Metric.tendsto_nhds.mp (hm.cv v hv) _ (half_pos hε)]
      with hy he₁ he₂
    have he := he₁ _ hy
    refine (dist_triangle _ _ _).trans_lt
      ((add_lt_add_of_le_of_lt ?_ he₂).trans_eq (add_halves ε))
    rw [dist_eq_norm] at he ⊢
    exact (norm_le_pi_norm (tape 1 g (X.cons t x) - tape 1 g₀ (X.cons t x))
      ⟨v, by exact_mod_cast hv⟩).trans he

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Bend
