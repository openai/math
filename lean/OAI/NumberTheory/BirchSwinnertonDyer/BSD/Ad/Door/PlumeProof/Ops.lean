module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Plume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Cascade.Cascade
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Plume operations

For the implicit equation, separate terms so
`d f + f² D(f) + z ∑ uᵢ(f) bᵢ = 0` and use Cascade.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeProof
open PowerSeries Filter Topology
local notation "Ω" => AlgebraicClosure ℚ
variable {f g : ℂ → ℂ}

public lemma id : Plume (fun z => z) :=
  ⟨analyticAt_id, _, .var, by rw [series_id,map_X]⟩

public lemma const (a : Ω) : Plume (fun _ => qbarComplex a) :=
  ⟨analyticAt_const, _, .const a, by rw [series_const,map_C]; rfl⟩

public lemma add (hf : Plume f) (hg : Plume g) : Plume (f+g) := by
  obtain ⟨P,p,ep⟩ := hf.lifts
  obtain ⟨Q,q,eq⟩ := hg.lifts
  exact ⟨hf.analytic.add hg.analytic, _, p.add q, by rw [map_add,map_add,ep,eq]⟩

public lemma mul (hf : Plume f) (hg : Plume g) : Plume (f*g) := by
  obtain ⟨P,p,ep⟩ := hf.lifts
  obtain ⟨Q,q,eq⟩ := hg.lifts
  exact ⟨hf.analytic.mul hg.analytic, _, p.mul q, by
    rw [map_mul,ep,eq,series_mul hf.analytic hg.analytic]⟩

public lemma slope (hf : Plume f) : Plume (dslope f 0) := by
  obtain ⟨P,p,ep⟩ := hf.lifts
  refine ⟨analytic_dslope hf.analytic, mk (fun n => coeff (n+1) P),
    p.shift (fun n => coeff_mk ..), ?_⟩
  ext n
  rw [coeff_map,coeff_mk,← coeff_map,ep,series_step hf.analytic,map_add,
    coeff_succ_X_mul,coeff_C]
  simp

public lemma diff (hf : Plume f) : Plume (deriv f) := by
  obtain ⟨P,p,ep⟩ := hf.lifts
  exact ⟨hf.analytic.deriv, _, p.deriv, by rw [map_derivative,ep,series_deriv hf.analytic]⟩

public lemma comp (hf : Plume f) (hg : Plume g) (h0 : g 0 = 0) : Plume (f ∘ g) := by
  obtain ⟨P,p,ep⟩ := hf.lifts
  obtain ⟨Q,q,eq⟩ := hg.lifts
  have ha : AnalyticAt ℂ f (g 0) := h0.symm ▸ hf.analytic
  have hz : constantCoeff Q = 0 := by
    apply qbarComplex.toRingHom.injective
    rw [← map_constantCoeff,eq,constantCoeff_series hg.analytic,h0,map_zero]
  exact ⟨ha.comp hg.analytic, _, p.subst q hz, by
    rw [map_subst _ _ hz,ep,eq,series_comp hf.analytic hg.analytic h0]⟩

lemma zero : Plume (fun _ => 0) := by simpa using const 0

lemma val (hf : Plume f) : Plume (fun _ => f 0) := by
  obtain ⟨a,ha⟩ := hf.const_alg
  rw [← ha]; exact const a

lemma recip (hf : Plume f) : Plume (fun _ => (f 0)⁻¹) := by
  obtain ⟨a,ha⟩ := hf.const_alg
  rw [← ha,← map_inv₀]; exact const _

lemma minusRecip (hf : Plume f) : Plume (fun _ => -(f 0)⁻¹) := by
  obtain ⟨a,ha⟩ := hf.const_alg
  rw [← ha,← map_inv₀,← map_neg]; exact const _

lemma step (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa using sub_smul_dslope f 0 z

public lemma inv (hf : Plume f) (h0 : f 0 ≠ 0) : Plume f⁻¹ := by
  let g (z : ℂ) := (f z)⁻¹ - (f 0)⁻¹
  have hg : Plume g := by
    have ha : Plume (fun y => y + (f 0)⁻¹) := add id (recip hf)
    have hb : Plume (fun z => dslope f 0 z * -(f 0)⁻¹) := mul (slope hf) (minusRecip hf)
    apply Cascade.plume (fun _ : Unit => ha) (fun _ => hb) zero
      ((hf.analytic.inv h0).sub analyticAt_const) (sub_self _)
    filter_upwards [hf.analytic.continuousAt.eventually_ne h0] with z hz
    simp
    field_simp; linear_combination step f z
  exact (add hg (recip hf)).congr (.of_forall fun _ => sub_add_cancel ..)

lemma implicitAnalytic (F : ℂ × ℂ → ℂ) (ha : AnalyticAt ℂ F (0,0)) {d : ℂ}
    (hd : HasDerivAt (fun y => F (0,y)) d 0) (hn : d ≠ 0) :
    ∃ f, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ ∀ᶠ z in 𝓝 0, F (z,f z) = F (0,0) := by
  have hinv : (fderiv ℂ F (0,0) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    have hh : HasFDerivAt (fun y => F (0,y)) (fderiv ℂ F (0,0) ∘L .inr ℂ ℂ ℂ) 0 :=
      HasFDerivAt.comp _ ha.differentiableAt.hasFDerivAt (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
    rw [hh.unique hd.hasFDerivAt]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hn), rfl⟩
  have hc := ha.contDiffAt (n := ⊤)
  have ht : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_, (hc.contDiffAt_implicitFunction ht hinv).analyticAt,
    hc.implicitFunction_apply_self ht hinv,
    hc.eventually_apply_implicitFunction ht hinv⟩

public lemma implicit {ι : Type*} [Fintype ι] {u v : ι → ℂ → ℂ}
    (hu : ∀ i, Plume (u i)) (hv : ∀ i, Plume (v i))
    (h0 : (∑ i, u i 0 * v i 0) = 0)
    (hd : (∑ i, deriv (u i) 0 * v i 0) ≠ 0) :
    ∃ f, Plume f ∧ f 0 = 0 ∧
      (∑ i, deriv (u i) 0 * v i 0) * deriv f 0 +
        (∑ i, u i 0 * deriv (v i) 0) = 0 ∧
      ∀ᶠ z in 𝓝 0, (∑ i, u i (f z) * v i z) = 0 := by
  let F (p : ℂ × ℂ) := ∑ i, u i p.2 * v i p.1
  let r (y : ℂ) := F (0,y)
  let d := ∑ i, deriv (u i) 0 * v i 0
  change d ≠ 0 at hd
  have hr0 : r 0 = 0 := h0
  have hdr : HasDerivAt r d 0 :=
    HasDerivAt.fun_sum fun i _ => (hu i).analytic.differentiableAt.hasDerivAt.mul_const (v i 0)
  have ha : AnalyticAt ℂ F (0,0) := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hu' : AnalyticAt ℂ (u i) ((0,0) : ℂ × ℂ).2 := (hu i).analytic
    have hv' : AnalyticAt ℂ (v i) ((0,0) : ℂ × ℂ).1 := (hv i).analytic
    exact (hu'.comp analyticAt_snd).mul (hv'.comp analyticAt_fst)
  obtain ⟨f,hf,hf0,he⟩ := implicitAnalytic F ha hdr hd
  have he' : ∀ᶠ z in 𝓝 0, (∑ i, u i (f z) * v i z) = 0 :=
    he.mono fun _ hz => hz.trans hr0
  have hr : Plume r := by
    change Plume (fun y => ∑ i, u i y * v i 0)
    have : Plume (∑ i, u i * (fun _ => v i 0)) :=
      Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => mul (hu i) (val (hv i)))
    exact this.congr (.of_forall fun y => by simp [Finset.sum_apply])
  let D := dslope (dslope r 0) 0
  have hr' (y : ℂ) : r y = y*d + y^2 * D y := by
    have h := step (dslope r 0) y
    rw [dslope_same,hdr.deriv] at h
    dsimp [D]
    linear_combination hr0 - step r y - y*h
  have hj : Plume (fun _ => -d⁻¹) := by rw [← hdr.deriv]; exact minusRecip (diff hr)
  have hb (i : ι) : Plume (fun z => dslope (v i) 0 z * -d⁻¹) := mul (slope (hv i)) hj
  have hc : Plume (fun y => D y * -d⁻¹) := mul (slope (slope hr)) hj
  refine ⟨f,Cascade.plume hu hb hc hf hf0 ?_,hf0,?_,he'⟩
  · filter_upwards [he'] with z hz
    have hh : z * ∑ i, u i (f z) * dslope (v i) 0 z = -r (f z) := by
      conv_rhs => rw [← zero_sub, ← hz]
      rw [Finset.mul_sum]
      change _ = _ - ∑ i, u i (f z) * v i 0
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,step,mul_sub]
    simp only [← mul_assoc, ← Finset.sum_mul, hh, hr']
    field_simp; ring
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hdz : HasDerivAt (fun z => ∑ i, u i (f z) * v i z) 0 0 :=
      (hasDerivAt_const 0 (0:ℂ)).congr_of_eventuallyEq he'
    refine HasDerivAt.unique ?_ hdz
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hh : HasDerivAt (u i) (deriv (u i) 0) (f 0) := by
      rw [hf0]; exact (hu i).analytic.differentiableAt.hasDerivAt
    rw [mul_right_comm _ (v i 0)]
    simpa [hf0] using! (hh.comp 0 hf.differentiableAt.hasDerivAt).mul
      (hv i).analytic.differentiableAt.hasDerivAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeProof
