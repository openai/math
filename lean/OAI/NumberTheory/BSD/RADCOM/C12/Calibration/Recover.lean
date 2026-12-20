module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigidity
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Score
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Propagate
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
import Mathlib.MeasureTheory.Measure.Support

/-! # Recovering the metric -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open scoped Quaternion
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {D : Coh} {a : ℕ} {I : Type} [Fintype I] {Z : Type*}
  {s : Z → ℍ} {c : CalBase D a I Z}
  {L : c.FineLabel} {d : c.Condition} {g : Gauges c.S Z}

open Set MeasureTheory Filter

private theorem eq_of_levels {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} (hx : x ∈ μ.support)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {T : Set ℝ} (ht : _root_.Dense T)
    (h : ∀ t ∈ T, {y | t < f y} =ᵐ[μ] {y | t < g y}) : f x = g x := by
  have nonneg (t) : 0 ≤ (f x - t) * (g x - t) := by
    refine closure_minimal (t := {s | 0 ≤ (f x - s) * (g x - s)}) ?_
      (isClosed_le continuous_const
        ((continuous_const.sub continuous_id).mul (continuous_const.sub continuous_id))) (ht t)
    · intro t tmem
      refine Measure.support_subset_of_isClosed
        (isClosed_le continuous_const ((hf.sub continuous_const).mul (hg.sub continuous_const)))
        ?_ hx
      filter_upwards [h t tmem] with y hy
      have e : t < f y ↔ t < g y := iff_of_eq hy
      rcases lt_or_ge t (f y) with p|p
      · exact mul_nonneg (sub_nonneg.mpr p.le) (sub_nonneg.mpr (e.mp p).le)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p)
          (sub_nonpos.mpr (not_lt.mp (e.not.mp (not_lt.mpr p))))
  refine sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith only [nonneg ((f x + g x) / 2)]

variable [D.Core] [D.C.Linear KB] {R : ℝ} {σ : QCol (Fin a) → ℝ}
  (hc : c.Good s) (hd : d.Good L) (hr : Rigid d s σ)

section
include hc hd hr

private theorem opt (ρ : Setting Z) (x : I → ℤ) (t : ℝ) {J} (hJ : MeasurableSet J)
    (hi : ∀ p ∈ J, t ≤ σ (c.reading s ρ x p) ^ 2)
    (lo : ∀ p ∈ Jᶜ, σ (c.reading s ρ x p) ^ 2 ≤ t) :
    (c.D ρ x).Opt t (L.cut J) := by
  have call := hr.call ρ x (Or.inl rfl) hJ.compl t (by simpa only [Int.cast_one, one_mul])
  have put := hr.put ρ x (Or.inl rfl) hJ t (by simpa only [Int.cast_one, one_mul])
  rw [one_smul] at call put
  have b := hd.unary ρ J
  refine ⟨b.reg _, ?_⟩
  change D.deg _ _ - t * _ = (D.D _).H t
  rw [← ((hc.ex ρ).bundle _).slope_call, ← hd.full, ← union_compl_self J,
    hd.add ρ hJ hJ.compl disjoint_compl_right, SLaw.call_add, call, add_zero]
  rw [SLaw.put_eq, (b.ex.bundle _).slope_mass, (b.ex.bundle _).slope_moment, b.rank, b.d,
    sub_eq_zero] at put
  rw [put,mul_comm]

variable [One Z] {Out : D.G.Cut → Prop} {p : c.S.Fine}
  (hs : s 1 = 1) (hl : c.FineAction L) (pre : c.Prefix Out) (out : ∀ J, Out (L.cut J))
  (score : g.Score s R σ) (hp : p ∈ L.law.support)
include hs hl pre out score hp

private theorem score_int (x : I → ℤ) :
    σ (c.S.read 1 p (fun i => x i)) = ‖c.S.read 1 p (fun i => x i)‖ := by
  let f := fun l => σ (c.S.read 1 l (fun i => x i)) ^ 2
  let y := fun v : c.S.Val => ‖v.val.vec (fun i => x i)‖ ^ 2
  have fc : Continuous f := (score.continuous.comp
    (c.S.continuous_read continuous_const continuous_id continuous_const)).pow 2
  have yc : Continuous y := (c.S.continuous_vec continuous_id continuous_const).norm.pow 2
  apply (sq_eq_sq₀ (score.nonneg _) (norm_nonneg _)).mp
  rw [c.S.norm_read, norm_one, mul_one]
  refine eq_of_levels hp fc (yc.comp continuous_fst) (pre x) ?_
  intro t ht
  change c.PrefixAt Out x t at ht
  let J := {l | t < f l}
  have m : MeasurableSet J := measurableSet_lt measurable_const fc.measurable
  have o (ρ : Setting Z) (h : ρ.val s = 1) :
      (c.D ρ x).Opt t (L.cut J) := by
    apply opt hc hd hr ρ x t m
    · intro l hj
      rw [reading, h]
      exact le_of_lt hj
    · intro l hj
      rw [reading, h]
      exact not_lt.mp hj
  have ox := o .lhs rfl
  have oy := ht.opt _ (out _) ox (o .rhs ((Setting.val_rhs s).trans hs))
  have my : MeasurableSet (c.high x t) := measurableSet_lt measurable_const yc.measurable
  refine (L.cut_eq_iff m (measurable_fst my)).mp ?_
  rw [← L.cut_fst my, hl.y]
  have j : (c.D .lhs x).Good := ((hc.ex .lhs).bundle _).good
  exact le_antisymm ((j.le_hi ox).trans (ht.lhs.ge.trans (j.lo_le oy)))
    ((j.le_hi oy).trans (ht.lhs.ge.trans (j.lo_le ox)))

private theorem score_norm : σ = (‖·‖) := by
  funext v
  obtain ⟨x,rfl⟩ := c.S.read_surjective one_ne_zero p v
  have cont := (c.S.read 1 p).continuous_of_finiteDimensional
  refine of_scaled_integers (fun x => σ (c.S.read 1 p x) = ‖c.S.read 1 p x‖)
    (isClosed_eq (score.continuous.comp cont) cont.norm) ?_ x
  intro r rpos y
  rw [map_smul, norm_smul, score.scale rpos, Real.norm_of_nonneg rpos.le,
    score_int hc hd hr hs hl pre out score hp y]

end

include hc in
omit [D.Core] [D.C.Linear KB] in
private theorem law_ne_zero (L : c.FineLabel) : L.law ≠ 0 := by
  intro e
  have w := L.law_real_univ
  rw [e, Ob.Hom.rr_one] at w
  exact hc.pos.ne (by simpa using w)

omit [D.Core] [D.C.Linear KB] in
private theorem thick_ball (ha : Accounts L d g) {p} (hp : p ∈ L.law.support)
    {r : ℝ} (h : 0 < r) : g.Thick (Metric.ball p r) := by
  refine ⟨measurableSet_ball,?_⟩
  rw [ha.weight, Label.len_cut, L.len_proj measurableSet_ball]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  exact (Measure.mem_support_iff_forall _).mp hp _ (Metric.ball_mem_nhds p h)

universe u

public theorem calibrate [GaugesThm.{u}] [RigidityThm.{u}] : CalibrateThm.{u} where
  calibrate hs hs' _ L _ _ hc hl hd pre out := by
    obtain ⟨g,hg,ha⟩ := GaugesThm.exists_gauges hs hc hl hd
    obtain ⟨R,hf⟩ := hg.exists_fineBound
    obtain ⟨σ,hσ⟩ := hg.exists_score hf
    have hr := RigidityThm.rigid hd hg ha hf hσ
    obtain ⟨p,hp⟩ := Measure.nonempty_support (law_ne_zero hc L)
    have e := score_norm hc hd hr hs' hl pre out hσ hp
    subst σ
    exact ⟨g,R,p,hg,ha,hf,hσ,hr,thick_ball ha hp⟩

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
