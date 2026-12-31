module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Cluster.Crown
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Listen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Upper price at motion configurations

For the motion claims of Sensor Comparison, even when going beyond sensor geometry
(e.g., adding an intercept which might lose negativity of the head intercept).
If the new geometry/profiles are valid in the sense of the excess condition,
we can dominate by a valid batch with a real cost. Thus also in any comparison
involving products of such sensors and a background, price bounded above as in
Sensor Comparison (generic or local as appropriate).
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {N L : Type} [Finite L] [Nontrivial N] [VerticalSystem]

theorem Cluster.majorant [TestAPI] (r : Cluster N L) (hy : ∀ i x, IsIntegral ℤ (r.y i x))
    (w : r.W → Plane) (hw : 0 ∈ Set.range w)
    {f : r.I → Plane → ℝ} (hf : ∀ i, IsDepth (f i)) (ha : r.Affordable w f) (c s) :
    ∃ (u : Cluster N L) (d : ℝ), u.Valid ∧
      ∀ S : Samples N, r.paint S c s w f ≤ S.shift (u.support S 0) d := by
  let m : Model r.I r.J r.W := ⟨w,0, fun _ => -1, 0⟩
  have hg q : 0 ≤ m.g q := by
    obtain ⟨j,e⟩ := hw
    simpa only [Model.g,m,e, inner_zero_left] using
      (le_ciSup (Finite.bddAbove_range (fun j => ⟪w j,q⟫)) j)
  have hm : m.Valid := by
    refine ⟨hw, fun i => neg_neg_of_pos zero_lt_one, fun i => ?_⟩
    have he (q) : ENNReal.ofReal (m.f i q - m.g q) = 0 := by
      apply ENNReal.ofReal_of_nonpos
      refine sub_nonpos.mpr ((min_le_left ..).trans (le_trans ?_ (hg q)))
      simp [Model.head,m]
    simp_rw [he]
    simp
  let d := ∑ i, ∫⁻ q, ENNReal.ofReal (f i q - m.g q) ∂Λ Plane
  have hd : d < ⊤ := ENNReal.sum_lt_top.mpr (fun i _ => ha i)
  refine ⟨{ r with c := c, s := s, m := m }, d.toReal, ⟨hm,hy⟩, fun S => ?_⟩
  change S.pull _ (S.vert _ (_ * _)) ≤
    S.shift (S.pull _ (S.vert _ (_ * S.score _ _ (s+0)))) _
  rw [add_zero, ← Samples.pull_shift, ← Samples.vert_shift, ← Samples.shift_mul]
  refine S.pull_mono _ (S.vert_mono _ (fun p k => mul_le_mul' ?_ le_rfl))
  let y i x := S.emb p k (r.F.emb (r.y i x))
  let f' i q := 1 * m.f i q + 0
  change (sense _ _ y w f).val ≤
    (sense _ _ y (fun j => (1 : ℝ) • w j) f').val.shift d.toReal
  have e := sense_gap hm (S.loc p k) r.apt y zero_le_one (fun i => m.isDepth 1 0 i) hf
  simp only [one_smul] at e ⊢
  rw [← Probe.gap_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hd.ne]
  exact e.trans (Finset.sum_le_sum fun _ _ => lintegral_mono fun q =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (le_max_of_le_right ((one_mul _).ge)) _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
