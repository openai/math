module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain
import OAI.NumberTheory.Langlands.WireSys.AttainedTest
import OAI.NumberTheory.Langlands.WireSys.Sample.CommonSpectator
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Attainment of the horizontal core

Given common spectators it suffices to descend a cut with exact
replica identity. Its whole action family still satisfies that
identity. Descend it pointwise and check this is a core family,
by cylindrical scaling of fees and measurement distances.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open scoped Ac
open WireSys Filter Topology Arith

variable {R : Arith} [R.Coherent] [R.NeutralTensor]

public theorem Arith.cheap_iff {X : R.N} (f : ℝ → R.wires.pred X) :
    (R.ofN X).Cheap f ↔ Tendsto (fun n => R.levy 0 (f n)) atTop (𝓝 0) := by
  let A := R.ofN X
  rw [Metric.tendsto_nhds]
  have hdist n : dist (R.levy 0 (f n)) 0 = A.degree.levy 0 (f n) := by
    rw [Real.dist_eq, sub_zero, levy,
      abs_of_nonneg (Degree.levy_nonneg _ (R.wireDeg_nonpos' _) _ _)]
  simp_rw [hdist]
  constructor
  · intro h ε hε
    filter_upwards [h (ε/3) (by positivity)] with n hn
    obtain ⟨y,hxy,hy⟩ := hn
    rw [zero_sub] at hy
    exact (A.degree.levy_le_of_le hxy hy _).trans_lt (by rw [Real.exp_zero,div_one]; linarith)
  · intro h ε hε
    filter_upwards [h ε hε] with n hn
    obtain ⟨y,hxy,hy⟩ := A.degree.witness_of_levy_lt (R.wireDeg_nonpos' X) hn
    rw [Real.exp_zero,one_mul] at hy
    exact ⟨y,hxy.le, by rw [zero_sub]; exact hy.le⟩

namespace Sample
variable {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
    {s : Sample P G} {X Y : R.N}

section
variable [GermSpecAPI]
omit [R.Coherent] in
private theorem distance (γ : ReturnGerm P) (hg : γ.Good) (b : ℝ)
    (x y : ℝ → R.wires.pred X) :
    γ.distance (R.ofN (X ⊗ₒ Y)) b
        (fun n => R.wires.ten.cyl Y (x n)) (fun n => R.wires.ten.cyl Y (y n)) =
      γ.distance (R.ofN X) b x y * R.wires.mass Y := by
  rw [γ.distance_eq, γ.distance_eq, neutral_mass]
  simp_rw [R.wires_cyl]
  change dist (γ.bar ((R.ofN X).tensor (R.ofN Y)) _ _) (γ.bar _ _ _) = _
  rw [← hg.left_bar, ← hg.left_bar]
  exact (GermCylinderAPI.cyl_left γ _ _).dist_map _ _


private theorem family [R.IsDense] (pr : R.Pricing) (hv : P.ValidOn s.uses)
    (hy : 0 < R.wires.mass Y) (x : TimeGroup G → R.wires.pred X)
    (h : s.IsCoreFamily (R.ofN (X ⊗ₒ Y)) (fun z => R.wires.ten.cyl Y (x z))) :
    s.IsCoreFamily (R.ofN X) x where
  neutral := R.neutral_ofN X
  visible z := (R.ofN X).dense (x z)
  continuous := by
    refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (h.continuous.tendsto z) _ (mul_pos hε hy)] with w hw
    change dist (R.wires.ten.cyl Y (x w)) (R.wires.ten.cyl Y (x z)) < _ at hw
    rw [R.wires.dist_cyl] at hw
    exact lt_of_mul_lt_mul_right hw hy.le
  cheap z := by
    have ht := (cheap_iff (X := X ⊗ₒ Y) _).mp (h.cheap z)
    simp_rw [pr.levy_cyl] at ht
    refine (cheap_iff (X := X) _).mpr ?_
    simpa only [mul_div_cancel_right₀ _ hy.ne', zero_div] using ht.div_const (R.wires.mass Y)
  matching ε hε := by
    obtain ⟨c,hc,hh⟩ := h.matching _ (mul_pos hε hy)
    refine ⟨c,hc,fun z γ hs b hb hb' => ?_⟩
    have hm := hh z γ hs hb hb'
    rw [distance γ (hs.good hv), ← mul_assoc] at hm
    exact le_of_mul_le_mul_right hm hy


variable [R.IsDense] [R.wires.Attained] [IsTopologicalGroup G]

private theorem exact_core (pr : R.Pricing) (hv : P.ValidOn s.uses) (ha : s.Action)
    (hy : 0 < R.wires.mass Y) (p : s.D.sub.sys.pred (X ⊗ₒ Y))
    (hp : s.D.sub.sys.ten.cyl12 Y p = s.D.sub.sys.ten.cyl13 Y p) :
    ∃ x, s.D.sub.sys.ten.cyl Y x = p := by
  let i := s.D.sub.incl
  have hc := (ha.D_mem (i p)).mp (s.D.sub.incl_mem p)
  let f : TimeGroup G → R.wires.pred (X ⊗ₒ Y) := fun z => s.act _ z (i p)
  have hz (z) : ∃ x, R.wires.ten.cyl Y x = f z := by
    let j := i.comp (s.D.action.act z)
    have hj : f z = j p :=
      (ha.D_eval z (i p)).symm.trans (s.D.eval_of_mem z (s.D.sub.incl_mem p))
    rw [hj]
    apply R.wires.descend_eq hy
    have he := congrArg j.app hp
    simpa only [TensorPP.cyl13, TensorPP.cyl12, j.app_map, j.app_cyl] using he
  choose x hx using hz
  have hcx := family pr hv hy x (by rw [funext hx]; exact hc.family)
  have hx1 := (ha.D_mem _).mpr hcx.core_one
  exact ⟨⟨x 1,hx1⟩, i.injective ((hx 1).trans hc.act_one)⟩


public theorem Action.D_attained (ha : s.Action) (hv : P.ValidOn s.uses)
    (pr : R.Pricing) (hc : R.CommonSpectators) :
    s.D.sub.sys.Attained := by
  let := ha.D_complete
  rw [attained_iff_sequential]
  intro X a h
  obtain ⟨Y,hy,e⟩ := hc.neutral (fun n => (a n).Y)
    (fun n => (a n).pos.trans_eq (s.D.sub.incl.mass_eq _))
  exact h.realize (hy.trans_eq (s.D.sub.incl.mass_eq _).symm) e (exact_core pr hv ha hy)

end
end Sample
end OAI.NumberTheory.Langlands.ArithmeticIntersections
