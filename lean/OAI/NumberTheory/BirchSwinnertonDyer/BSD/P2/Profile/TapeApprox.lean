module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeGrid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass

/-!
# Two stages of packet approximation

For a general profile at fixed level, we use

1. compact upper semicontinuous inner approximants, then
2. step outer approximants,

so we can maintain geometric control. The slight enlargements or
height losses in these steps are useful e.g. for the rectangle law.
Here we'll measure convergence just in the mass norm.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology MeasureTheory

namespace BSD.P2.Profile
open Film

variable {F : Level} {p q : Profile}

/-- Basic upper semicontinuous profile. -/
structure Usc (p : Profile) : Prop extends Basic p where
  usc : UpperSemicontinuous p

/-- Lusin inner approximation: keep the profile on a compact part of its graph. -/
theorem exists_usc (hp : 0 ≤ p) (hpF : p.AtLevel F) {ε : ℝ} (hε : 0 < ε) :
    ∃ q, q ≤ p ∧ q.AtLevel F ∧ q.Usc ∧ |q - p|.mu < ε := by
  let g (z : TimeAxis) : F.Time × ℝ := (F.resTime z, p z)
  have gm : Measurable g := F.continuous_resTime.measurable.prodMk p.measurable
  have ge : Function.FactorsThrough g F.resTime :=
    fun _ _ e => Prod.ext e (hpF e)
  let μ := volume.withDensity (fun z => ENNReal.ofReal (p z))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity p.integrable.lintegral_lt_top.ne
  let S : Set (F.Time × ℝ) := {x | x.2 = p.down F x.1}
  have Sm : MeasurableSet S :=
    measurableSet_eq_fun measurable_snd ((p.measurable_down F).comp measurable_fst)
  have Smem (z) : g z ∈ S := (hpF.down_resTime z).symm
  obtain ⟨K, hsub, hK, hl⟩ := Sm.exists_isCompact_sdiff_lt
    (measure_ne_top (μ.map g) S) (ENNReal.ofReal_pos.mpr hε).ne'
  let X := g ⁻¹' K
  have Xm : MeasurableSet X := gm hK.measurableSet
  let f := X.indicator p.toFun
  have fn (z) : 0 ≤ f z := indicator_nonneg (fun z _ => hp z) z
  have fl (z) : f z ≤ p z := by
    by_cases hz : z ∈ X
    · rw [show f z = _ from indicator_of_mem hz _]
    · rw [show f z = _ from indicator_of_notMem hz _]
      exact hp z
  have fF : Function.FactorsThrough f F.resTime := by
    intro x y e
    classical
    simp only [f, X, indicator, mem_preimage, ge e, hpF e]
  let q : Profile := {
    toFun := f
    level' := ⟨F,fF⟩
    meas := fun _ => (p.measurable.indicator Xm).comp (by fun_prop)
    tail := p.tail.mono fun z => by
      rw [abs_of_nonneg (fn z), abs_of_nonneg (hp z)]
      exact fl z
  }
  refine ⟨q, fl, fF, ⟨⟨fn, ?_⟩, ?_⟩, ?_⟩
  · have hc : Continuous (fun x : F.Time × ℝ => |x.1.t|) := by fun_prop
    obtain ⟨C,hC⟩ := (hK.image hc).bddAbove
    refine ⟨C, fun z hz => ?_⟩
    have : z ∈ X := by_contra fun h => hz (indicator_of_notMem h _)
    exact hC ⟨g z, this, rfl⟩
  · change UpperSemicontinuous f
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro a
    rcases le_or_gt a 0 with ha|ha
    · rw [eq_univ_of_forall (s := f ⁻¹' Ici a) (fun z => ha.trans (fn z))]
      exact isClosed_univ
    have : f ⁻¹' Ici a = F.resTime ⁻¹' (Prod.fst '' (K ∩ Prod.snd ⁻¹' Ici a)) := by
      ext z
      constructor
      · intro (h : a ≤ f z)
        have hz : z ∈ X := by_contra fun hn => (ha.trans_le h).ne' (indicator_of_notMem hn _)
        exact ⟨g z, ⟨hz, h.trans (fl z)⟩, rfl⟩
      · rintro ⟨x,⟨hxk,hxa⟩,hx⟩
        have : x = g z := by
          have hx' : x.2 = p.down F x.1 := hsub hxk
          rw [hx, hpF.down_resTime] at hx'
          exact Prod.ext hx hx'
        subst x
        exact show a ≤ f z from le_trans hxa (indicator_of_mem (show z ∈ X from hxk) _).ge
    rw [this]
    exact ((hK.inter_right (isClosed_Ici.preimage continuous_snd)).image
      continuous_fst).isClosed.preimage F.continuous_resTime
  · have : g ⁻¹' (S \ K) = Xᶜ := by
      ext z; exact and_iff_right (Smem z)
    rw [Measure.map_apply gm (Sm.diff hK.measurableSet), this, withDensity_apply _ Xm.compl,
      ← lintegral_indicator Xm.compl] at hl
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
    rw [mu, ofReal_integral_eq_lintegral_ofReal |q-p|.integrable (.of_forall (fun _ => abs_nonneg _))]
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hl
    change ENNReal.ofReal |X.indicator p.toFun z - p z| = _
    by_cases hz : z ∈ X
    · rw [indicator_of_mem hz, sub_self, abs_zero, ENNReal.ofReal_zero,
          indicator_of_notMem (show z ∉ Xᶜ from not_not.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_mem (show z ∈ Xᶜ from hz),
          zero_sub, abs_neg, abs_of_nonneg (hp z)]

namespace Usc
variable (h : p.Usc)

private lemma sample_exists (h : p.Usc) (I : Stripe F) :
    ∃ z ∈ closure I.set, IsMaxOn p (closure I.set) z :=
  (h.usc.upperSemicontinuousOn _).exists_isMaxOn
    (I.nonempty_set.mono subset_closure) I.cell.isCompact_closure_set

/-- A sample attaining the maximum on a closed stripe. -/
def sample (h : p.Usc) (I : Stripe F) := (h.sample_exists I).choose

lemma sample_mem (I : Stripe F) : h.sample I ∈ closure I.set :=
  (h.sample_exists I).choose_spec.1

lemma le_sample (I : Stripe F) {z} (hz : z ∈ closure I.set) : p z ≤ p (h.sample I) :=
  (h.sample_exists I).choose_spec.2 hz

private lemma radius (I : Stripe F) {C : ℝ} {z} (hz : z ∈ I.set)
    (hC : |(h.sample I).t| ≤ C) : |z.t| ≤ 0.54 + C :=
  calc
    _ ≤ |z.t - (h.sample I).t| + |(h.sample I).t| := by
      simpa using abs_add_le (z.t - (h.sample I).t) (h.sample I).t
    _ ≤ _ := add_le_add ((I.abs_sub_le (subset_closure hz) (h.sample_mem I)).trans I.len_le) hC

/-- Outer step approximation. -/
def outer (h : p.Usc) (F : Level) (m : Mesh) : Step F m where
  h i := p (h.sample (m.stripe i))
  nn i := h.nonneg _
  finite := by
    obtain ⟨C,hC⟩ := h.compact
    refine (m.finite_meet F (0.54 + C)).subset ?_
    intro i (hi : 0 < p (h.sample (m.stripe i)))
    obtain ⟨z,hz⟩ := (m.stripe i).nonempty_set
    exact ⟨z,hz,h.radius _ hz (hC _ hi.ne')⟩

lemma outer_h (m : Mesh) (i) : (h.outer F m).h i = p (h.sample (m.stripe i)) := by rfl

lemma outer_apply (F : Level) (m : Mesh) (z) :
    (h.outer F m).prof z = p (h.sample (m.stripe (m.index F z))) :=
  Step.prof_apply _ _

lemma le_outer (F : Level) (m : Mesh) : p ≤ (h.outer F m).prof := by
  intro z
  rw [outer_apply]
  exact h.le_sample _ (subset_closure (m.mem_stripe F z))

variable {m : ℕ → Mesh} (hF : p.AtLevel F) (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0))
include hF hm

lemma tendsto_outer (z) :
    Tendsto (fun n => (h.outer F (m n)).prof z) atTop (𝓝 (p z)) := by
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun _ => lt.trans_le (h.le_outer _ _ z), ?_⟩
  intro b hb
  filter_upwards [hF.eventually_stripe hm z (P := (· < b)) (h.usc z b hb)] with n hn
  rw [outer_apply]
  exact hn _ (h.sample_mem _)

lemma tendsto_mu_outer :
    Tendsto (fun n => (h.outer F (m n)).prof.mu) atTop (𝓝 p.mu) := by
  obtain ⟨C,hC⟩ := h.compact
  obtain ⟨B,hB⟩ := p.bounded
  let S : Set TimeAxis := TimeType.t ⁻¹' Icc (-(0.54 + C)) (0.54 + C)
  have hS : IsCompact S := TimeType.isCompact_preimage_t isCompact_Icc
  refine tendsto_integral_of_dominated_convergence (S.indicator fun _ => B)
    (fun _ => Profile.integrable _ |>.1)
    ((integrableOn_const hS.measure_lt_top.ne).integrable_indicator hS.measurableSet)
    ?_ (.of_forall (h.tendsto_outer hF hm))
  intro n
  refine .of_forall fun z => ?_
  rw [outer_apply, Real.norm_eq_abs]
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]; exact hB _
  · have : p (h.sample ((m n).stripe ((m n).index F z))) = 0 := by
      by_contra ne
      exact hz (abs_le.mp (h.radius _ ((m n).mem_stripe F z) (hC _ ne)))
    rw [indicator_of_notMem hz, this, abs_zero]

lemma tendsto_mass_error_outer :
    Tendsto (fun n => |(h.outer F (m n)).prof - p|.mu) atTop (𝓝 0) := by
  have e := (h.tendsto_mu_outer hF hm).sub_const p.mu
  rw [sub_self] at e
  refine e.congr fun n => ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (h.le_outer _ _)), mu_sub]

end Usc

/-! We sometimes work with the mass pseudo-norm on all profiles.
Instances are scoped; this is an implementation convenience. -/
namespace MassTopology

scoped instance : SeminormedAddCommGroup Profile where
  norm p := |p|.mu
  dist p q := |p - q|.mu
  dist_self := by simp
  dist_comm x y := by rw [abs_sub_comm]
  dist_triangle x y z := by rw [← mu_add]; exact mu_mono fun a => abs_sub_le (x a) (y a) (z a)
  dist_eq x y := by change _ = |-x+y|.mu; rw [add_comm, ← sub_eq_add_neg, abs_sub_comm]

end MassTopology
open scoped MassTopology

lemma norm_mass (p : Profile) : ‖p‖ = |p|.mu := rfl

lemma dist_mass (p q : Profile) : dist p q = |p-q|.mu := rfl

@[fun_prop] lemma continuous_mu : Continuous mu := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro p q
  rw [Real.dist_eq, ← mu_sub, NNReal.coe_one, one_mul]
  exact abs_mu_le _

namespace MassTopology

scoped instance : NormedSpace ℝ Profile where
  norm_smul_le a p := by
    rw [norm_mass, norm_mass, Real.norm_eq_abs, ← mu_smul]
    apply mu_mono
    intro z; simp [abs_mul]

scoped instance : ContinuousSup Profile where
  continuous_sup := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
    rintro ⟨p,q⟩ ⟨p',q'⟩
    rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    refine le_trans ?_ (add_le_add (le_max_left ..) (le_max_right ..))
    rw [dist_mass, dist_mass, dist_mass, ← mu_add]
    refine mu_mono fun z => ?_
    exact (abs_max_sub_max_le_max (p z) (q z) (p' z) (q' z)).trans
      (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

scoped instance : ContinuousInf Profile where
  continuous_inf := by
    have h : Continuous (fun p : Profile × Profile => -(-p.1 ⊔ -p.2)) :=
      (continuous_fst.neg.sup continuous_snd.neg).neg
    simpa only [neg_sup, neg_neg] using h

end MassTopology

lemma Usc.tendsto_outer_mass (h : p.Usc)
    {m : ℕ → Mesh} (hF : p.AtLevel F) (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0)) :
    Tendsto (fun n => (h.outer F (m n)).prof) atTop (𝓝 p) :=
  tendsto_iff_dist_tendsto_zero.mpr (h.tendsto_mass_error_outer hF hm)

/-- Approximate on arbitrary fine meshes with sample control. -/
lemma approx_step (hp : 0 ≤ p) (hF : p.AtLevel F)
    {m : ℕ → Mesh} (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s : Step F (m n), dist s.prof p < ε ∧
      ∀ i, ∃ z ∈ closure ((m n).stripe i).set, s.h i ≤ p z := by
  obtain ⟨q, le, qF, hq, h⟩ := exists_usc hp hF (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp (hq.tendsto_outer_mass qF hm) _ (half_pos hε)] with n hn
  exact ⟨hq.outer F (m n), (dist_triangle _ q _).trans_lt
    (add_halves ε ▸ add_lt_add hn h), fun i => ⟨_, hq.sample_mem _, le _⟩⟩

/-- Approximation with sample control along a given mesh sequence. -/
lemma exists_steps (hp : 0 ≤ p) (hF : p.AtLevel F)
    {m : ℕ → Mesh} (hm : Tendsto (fun n => (m n).d) atTop (𝓝 0)) :
    ∃ s : ∀ n, Step F (m n), Tendsto (fun n => (s n).prof) atTop (𝓝 p) ∧
      ∀ n i, ∃ z ∈ closure ((m n).stripe i).set, (s n).h i ≤ p z := by
  let ok (n) (t : Step F (m n)) :=
    ∀ i, ∃ z ∈ closure ((m n).stripe i).set, t.h i ≤ p z
  have aux (n) : ∃ s, ok n s ∧ ∀ t, ok n t →
      dist s.prof p < dist t.prof p + (m n).d := by
    obtain ⟨q, le, -, hq, -⟩ := exists_usc hp hF zero_lt_one
    let g (s : Step F (m n)) := dist s.prof p
    let X := g '' {s | ok n s}
    have hx : X.Nonempty :=
      Nonempty.image g ⟨hq.outer F _, fun i => ⟨_, hq.sample_mem _, le _⟩⟩
    have hb : BddBelow X := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
    obtain ⟨_, ⟨s,hs,rfl⟩, h⟩ := exists_lt_of_csInf_lt hx (lt_add_of_pos_right _ (m n).pos)
    exact ⟨s,hs,fun t ht => h.trans_le (add_le_add_left (csInf_le hb ⟨t,ht,rfl⟩) _)⟩
  choose s hs hb using aux
  refine ⟨s, Metric.tendsto_nhds.mpr fun ε hε => ?_, hs⟩
  filter_upwards [approx_step hp hF hm (half_pos hε),
    hm.eventually (gt_mem_nhds (half_pos hε))] with n ha hd
  obtain ⟨t, lt, ht⟩ := ha
  exact (hb n t ht).trans (by simpa using add_lt_add lt hd)

lemma Rises.tendsto {f : ℕ → Profile} (h : p.Rises f) : Tendsto f atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have g := h.mu.const_sub p.mu
  rw [sub_self] at g
  refine g.congr fun n => ?_
  rw [dist_comm, dist_mass, abs_of_nonneg (sub_nonneg.mpr (h.le n)), mu_sub]

lemma dist_right (p q : Profile) (z) :
    dist (p.right z) (q.right z) = dist p q := by
  rw [dist_mass, ← right_sub, ← right_abs, mu_right, dist_mass]

lemma continuous_right_fixed (z) : Continuous (fun p : Profile => p.right z) :=
  (isometry_iff_dist_eq.mpr (fun p q => dist_right p q z)).continuous

end BSD.P2.Profile

end OAI.NumberTheory.BirchSwinnertonDyer
