module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.CyclicCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System.SystemCusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Line.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Calculus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Maximum

/-!
Global criterion via RS maximum principle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

namespace System
open Volume Ad.RS

variable (V : System ι a)

private lemma isom (γ : Loop a) (u : Univ a) :
    (V.MC γ)ᴴ * V.metric (γ • u) * V.MC γ = V.metric u := by
  have h : IsUnit (V.MC γ) := ((Group.isUnit γ).map V.M).map (extendMat ℂ)
  have e : (V.MC γ)⁻¹ * V.MC γ = 1 :=
    Matrix.nonsing_inv_mul _ (mat_det_unit h)
  unfold metric
  rw [V.equivariant,(V.polar u).metric_push h (V.invariant_complex γ),
      mul_assoc,mul_assoc,e,mul_one,← mul_assoc,← conjTranspose_mul,e,
      conjTranspose_one,one_mul]

section
variable [Fact Uᶜ.Finite]

private lemma plotAt {f : ℂ → Univ a} {z} (h : HolAt f z) : PlotAt f z :=
  ⟨h.eventually.mono fun _ t => t.continuousAt,
   holAt_complex.mp ((Line.ét_z _).holAt.comp h)⟩

private lemma charts : Charts a := by
  intro u
  obtain ⟨p,hp⟩ := exists_chart u
  have mem := p.map_target hp
  exact ⟨p,p.symm u,p.right_inv hp,plotAt (p.holAt mem),
    (p.map_nhds_eq mem).trans (by rw [p.right_inv hp])⟩

private lemma le_high (C D : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in atTop, C + D * Real.log y ≤ ε * y := by
  have hl : Tendsto (fun y => Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h : Tendsto (fun y => C / y + D * (Real.log y / y)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop tendsto_id).add (hl.const_mul D)
  filter_upwards [eventually_gt_atTop 0, h.eventually_le_const e] with y p b
  rwa [← div_le_iff₀ p,add_div,mul_div_assoc]

private lemma growth {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : Matrix ι κ ℂ} (full : Full L) (i : Line.End U)
    {ε : ℝ} (e : 0 < ε) :
    ∃ y, ∀ z : ℂ, y ≤ z.im → |z.re| ≤ z.im →
      logVol L (V.metric (Line.tube a i z)) ≤ ε * z.im := by
  have h : ∀ᶠ z in VHS.high, Line.bottom U < z.im :=
    high_im.eventually (eventually_gt_atTop _)
  have c := V.cusp
    (h.mono fun z hz => plotAt (Line.ét_tube a i z hz).holAt)
    (h.mono fun _ hz => (Line.delta_tube a i hz).symm)
  obtain ⟨n,b⟩ := c.ortho_growth 1
  obtain ⟨C,d⟩ := full.bound
  rw [← high_iff]
  filter_upwards [high_im.eventually (eventually_gt_atTop 0),
    high_im.eventually (le_high C (2 * (Fintype.card κ : ℝ) * n) e),
    eventually_inf_principal.mp b] with z p k g re
  specialize g (show |z.re| ≤ 1*z.im from by simpa) _ (V.ortho _)
  exact (d (V.ortho _).white (pow_pos p n)
    (le_trans (le_add_of_nonneg_left (norm_nonneg _)) g)).trans
    (by rw [Real.log_pow,← mul_assoc]; exact k)

open scoped Laplacian in
private lemma test {f : ℂ → ℝ} {z : ℂ} (an : AnalyticAt ℝ f z) (b : 0 ≤ lap f z) :
    ContDiffAt ℝ 2 f z ∧ 0 ≤ Δ f z :=
  ⟨an.contDiffAt,by rw [laplacian_Dv an.contDiffAt]; exact b⟩

private lemma vol : V.ConstantVolume := by
  intro κ _ _ L full det
  let f := logVol L ∘ V.metric
  obtain ⟨x⟩ : Nonempty (Univ a) := inferInstance
  refine ⟨f x, fun u => (Line.arena a).constant_of_sub (f := f) ?_ ?_ ?_ u x⟩
  · intro γ y
    obtain ⟨_,e,d⟩ := det γ
    exact Volume.invariant (V.isom γ y) e d
  · intro i ε e
    obtain ⟨y,h⟩ := V.growth full i e
    refine ⟨max y 1,fun z hz => h z (max_lt_iff.mp hz.1).1.le ?_⟩
    rw [abs_of_nonneg hz.2.1]
    exact hz.2.2.le.trans (max_lt_iff.mp hz.1).2.le
  · intro y _
    apply subAt_of_plots
    refine .of_forall fun _ p z hp _ => ?_
    have ok := V.good_event (plotAt hp)
    have r := ok.self_of_nhds.regular
    rw [show f ∘ p = logVol L ∘ (V.plot p).h from rfl]
    exact test (full.jet_vol r 0).an (full.lap_nonneg r (Plot.harmonic ok))

end

theorem cyclic_result (hU : Uᶜ.Finite) (p : ℤ)
    (hline : ∀ u, Module.finrank ℂ (V.F u p) ≤ 1)
    (hspan : (⨆ u, V.F u p) = ⊤)
    (x : ι → ℚ) (hx : x ≠ 0)
    (u : Univ a) (hxu : (fun i => (x i : ℂ)) ∈ V.F u 0) :
    Submodule.span ℚ (Set.range fun γ => extendMat ℚ (V.M γ) *ᵥ x) = ⊤ := by
  have : Fact Uᶜ.Finite := ⟨hU⟩
  exact V.cyclic_of_vol charts V.vol p hline hspan x hx u hxu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
