module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspMeridians
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogGrowth
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SectorBounds
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Moderate growth of Legendre periods
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator
open PurePeriod Geo FlagGeneration.LogLattice

-- Adapted from Geo.An.Proper (cocompact_of_not_convergent).
private lemma infinity_of_not {Y : Type} {u : Ultrafilter Y} {v : Y → ℂ}
    (h : ¬∃ b, Tendsto v u (𝓝 b)) :
    Tendsto (fun y => (v y)⁻¹) u (𝓝[≠] 0) := by
  refine tendsto_inv₀_cobounded'.comp (f := v) ?_
  rw [Metric.cobounded_eq_cocompact]
  change (u.map v : Filter ℂ) ≤ _
  refine hasBasis_cocompact.ge_iff.mpr fun K hK => Ultrafilter.compl_mem_iff_notMem.mpr fun he => ?_
  obtain ⟨b,_,hb⟩ := hK.ultrafilter_le_nhds' (u.map v) he
  exact h ⟨b,hb⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable {Y : Type} [SACoord Y] [TopologicalSpace Y] [SASpace Set.univ Y]
  {u : Ultrafilter Y} {B : Y → ℝ}
  {a : Y → (line E).H.Mark} {X : Panel 2 (line E).H Ix}

private lemma chart : IsLocalHomeomorph (coord (E := E)) :=
  (Homeomorph.funUnique Unit ℂ).isLocalHomeomorph.comp
    ((line E).isOpenEmbedding_coord.isLocalHomeomorph.comp (line E).H.covering.isLocalHomeomorph)

private lemma ordinary (h : IsLegendre X) (ca : Continuous a)
    (sa : SA Set.univ (coord ∘ a)) {c} (tc : Tendsto (coord ∘ a) u (𝓝 c)) (g : den c ≠ 0) :
    Soft u B (fun y => (X.P (a y)).val) := by
  obtain ⟨s,rfl⟩ : ∃ s : (line E).H.Mark, coord s = c := by
    have gd : (fun _ => c) ∈ (line E).good := by
      simpa [good_iff,den,sub_eq_zero] using g
    obtain ⟨s,l⟩ := (line E).H.surjective ((line E).point _ gd)
    exact ⟨s,congrFun ((congrArg (line E).coord l).trans ((line E).coord_point _ _)) ()⟩
  obtain ⟨f,sf,e⟩ := chart s
  have ok : coord s ∈ f.target := e.symm ▸ f.map_source sf
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (f.open_target.mem_nhds ok)
  let p y := dist (coord (a y)) (coord s) < r
  refine transfer ca (p := p) ((sa.dist SA.const_univ).lt SA.const_univ)
    (tc (Metric.ball_mem_nhds _ hr)) (f.symm ∘ (coord ∘ a))
    (f.continuousOn_symm.comp (chart.continuous.comp ca).continuousOn (fun _ k => sub k))
    (fun _ k => (congrFun e _).trans (f.right_inv (sub k))) ?_
  exact .of_tendsto (((Units.continuous_val.comp h.sound.cont).tendsto _).comp
    ((f.symm.continuousAt ok).tendsto.comp tc))

private lemma turn_norm : Soft turn cost (fun z => ‖z‖) :=
  (turn_axis.trans (cost_growth.mono turn_le_high)).norm

private lemma far (h : IsLegendre X) (ca : Continuous a)
    (sa : SA Set.univ (coord ∘ a))
    (tc : Tendsto (fun y => (coord (a y))⁻¹) u (𝓝[≠] 0))
    (g : Soft u B (coord ∘ a)) :
    Soft u B (fun y => (X.P (a y)).val) := by
  obtain ⟨m,M,r,e⟩ := meridian_inf X
  refine transfer_turn ca _ ((chart.continuous.comp ca).inv₀ (fun y => (good _).1))
    sa.inv tc (by simpa) m (fun w => w⁻¹) e (by simp) r.cont ?_
  have e' : (fun z => (coord (m z))⁻¹) =ᶠ[high] q :=
    e.mono fun _ ez => (congrArg Inv.inv ez).trans (inv_inv _)
  have v := (h.flip_equation r.cont).soft analyticAt_id e'
  let b z := (icoord (m z))⁻¹
  have eq (z) : (b z).val = coord (m z) := by simp [b,icoord]
  have sb : Soft high cost (fun z => (gauge (b z)).val) := by
    apply gauge_soft
    · simp_rw [eq]
      exact Soft.self.of_le (e.mono fun z ez => by rw [ez, norm_inv]; exact le_rfl)
    · simp_rw [eq]
      exact Soft.of_tendsto (qzero.congr' e'.symm)
  refine (((v.mono turn_le_high).trans turn_norm).mul (sb.mono turn_le_high)).congr
    (.of_forall fun z => ?_)
  simp [flip,b,mul_assoc]

private lemma cusp (h : IsLegendre X) (ca : Continuous a)
    (sa : SA Set.univ (coord ∘ a)) {c} (tc : Tendsto (coord ∘ a) u (𝓝 c)) (hc : den c = 0)
    (g : Soft u B (fun y => (den (coord (a y)))⁻¹)) :
    Soft u B (fun y => (X.P (a y)).val) := by
  obtain ⟨m,M,r,e⟩ := meridian X c
  let w y := coord (a y) - c
  have tw : Tendsto w u (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sub_self c ▸ tc.sub_const c,
      .of_forall fun y => sub_ne_zero.mpr (fun eq => den_coord _ ((congrArg den eq).trans hc))⟩
  refine transfer_turn ca w ((chart.continuous.comp ca).sub continuous_const)
    (sa.sub SA.const_univ) tw ?_ m (fun t => c+t) e (by simp [w]) r.cont ?_
  · let d (x : ℂ) := x^2 + x*c + c^2 - 1
    have sd : Soft u B (d ∘ coord ∘ a) :=
      .of_tendsto (((show Continuous d by unfold d; fun_prop).tendsto _).comp tc)
    refine (sd.mul g).congr (.of_forall fun y => eq_inv_of_mul_eq_one_right ?_)
    have f : w y * d (coord (a y)) = den (coord (a y)) := by
      unfold w d
      unfold den at hc ⊢
      linear_combination -hc
    simp only [Function.comp_apply]
    rw [← mul_assoc,f,mul_inv_cancel₀ (den_coord _)]
  · exact (((h.equation r.cont).soft (analyticAt_const.add analyticAt_id) e).mono
      turn_le_high).trans turn_norm

public lemma IsLegendre.moderate {Z : Panel 2 (line E).H Ix} (h : IsLegendre Z) :
    Moderate Z.P := by
  intro T _ _ _ b cb sb g gb
  have sa : SA Set.univ (coord ∘ b) := sb ((line E).X ())
  open Growth in
    suffices s : Soft ⊤ g.base (fun y => ((Z.P ∘ b) y).val) by
      simp only [Pair, mat_iff_bound, bound_iff_soft]
      exact ⟨s, inv_soft s (fun y => h.det _ (line E).H.zero)⟩
    refine Soft.ultra fun l le => ?_
    by_cases t : ∃ c, Tendsto (coord ∘ b) l (𝓝 c)
    · obtain ⟨c,tc⟩ := t
      rcases ne_or_eq (den c) 0 with hc | hc
      · exact ordinary h cb sa tc hc
      · refine cusp h cb sa tc hc (((gb (line E).inv).soft.mono le).congr
          (.of_forall fun y => ((line E).apply_inv _).trans (congrArg Inv.inv ?_)))
        simp [line, Plain.eval, den]
        rfl
    · exact far h cb sa (infinity_of_not t) ((gb ((line E).X ())).soft.mono le)

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
