module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Heat.Natural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Compare
import Mathlib.MeasureTheory.Integral.Indicator

/-! # A near minimizer

At fixed level and closed ball, minimize the proximal objective
`cost` over regular fields. The midpoint argument gives a sequence with
summable d2 distances of consecutive terms and a measurable a.e. limit
(`exists_trial`). If that limit agrees a.e. with a competitor, the
competitor is a minimizer, by a separate lower semicontinuity argument
(`Trial.minimal`).

This file doesn't try to prove regularity of the limit itself; instead we'll
identify it with the output of a Lipschitz scheme.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular.Heat
open scoped UpperHalfPlane MatrixGroups

/-- Fixed level and ball proximal minimization problem. -/
structure Box (X : Type*) [MetricSpace X] where
  K : Subgroup group
  normal : K.Normal
  finite : K.FiniteIndex
  o : X
  B : ℝ
  f : ℍ → X
  L : ℝ≥0
  period : IsPeriod K f
  bound : ∀ p, dist (f p) o ≤ B
  lip : LipschitzWith L f

attribute [instance] Box.normal Box.finite

variable {r : ℝ} {L : ℝ≥0}
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {f g : ℍ → X}

structure Eligible (u : Box X) (x : ℍ → X) : Prop where
  reg : arena.Reg x
  period : IsPeriod u.K x
  bound : ∀ p, dist (x p) u.o ≤ u.B

def cost (f g : ℍ → X) : ℝ := coeff * arena.J g + d2sq f g

def slack (n : ℕ) : ℝ := (1/4)^n

lemma tendsto_slack : Tendsto slack atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Near-minimizing sequence with a.e. limit. -/
structure Trial (u : Box X) where
  seq : ℕ → ℍ → X
  ok : ∀ n, Eligible u (seq n)
  near : ∀ n, ∀ y, Eligible u y → cost u.f (seq n) ≤ cost u.f y + slack n
  x : ℍ → X
  tendsto : ∀ᵐ z, Tendsto (fun n ↦ seq n z) atTop (𝓝 (x z))
  bound : ∀ z, dist (x z) u.o ≤ u.B
  measurable : StronglyMeasurable x

section
omit [CompleteSpace X] [WSpace X]

lemma closed_mix {o x y : X} {B t : ℝ} (ht : t ∈ Icc 0 1)
    (hx : dist x o ≤ B) (hy : dist y o ≤ B) : dist (mix t x y) o ≤ B := by
  rw [dist_comm] at *
  apply (dist_mix_le ht ..).trans
  have := sub_nonneg.mpr ht.2
  have := ht.1
  linear_combination (1-t)*hx + t*hy

section
omit [CAT0 X]

lemma eligible_lip (u : Box X) {x : ℍ → X} (hl : LipschitzWith L x)
    (hp : IsPeriod u.K x) (hb : ∀ z, dist (x z) u.o ≤ u.B) : Eligible u x :=
  ⟨reg_lip hl hp.finPeriod (isBounded_closedBall.subset (range_subset_iff.mpr hb)),hp,hb⟩

lemma Box.ok (u : Box X) : Eligible u u.f := eligible_lip u u.lip u.period u.bound

lemma Box.reg (u : Box X) : arena.Reg u.f := u.ok.reg

end
end

variable {u : Box X}

omit [CompleteSpace X] [WSpace X] in
lemma Eligible.mix (hf : Eligible u f) (hg : Eligible u g) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Eligible u (fun z ↦ mix t (f z) (g z)) :=
  ⟨hf.reg.mix hg.reg (.const t),
    (hf.period.prodMk hg.period).comp (fun p ↦ CAT.mix t p.1 p.2),
    fun z ↦ closed_mix ht (hf.bound z) (hg.bound z)⟩

lemma cost_mix {k : ℍ → X} {t : ℝ} (ht : t ∈ Icc 0 1)
    (hk : arena.Reg k) (hf : arena.Reg f) (hg : arena.Reg g) :
    cost k (fun z ↦ mix t (f z) (g z)) ≤
      (1-t) * cost k f + t * cost k g - t*(1-t)*d2sq f g := by
  have := coeff_pos
  unfold cost
  linear_combination d2sq_mix ht hk hf hg + coeff * (hf.J_mix hg ht)

private lemma exists_seq (u : Box X) :
    ∃ seq : ℕ → ℍ → X, (∀ n, Eligible u (seq n)) ∧
      (∀ n, ∀ y, Eligible u y → cost u.f (seq n) ≤ cost u.f y + slack n) ∧
      ∀ n, d2sq (seq n) (seq (n+1)) ≤ 4 * slack n := by
  let s := cost u.f '' {y | Eligible u y}
  let b := sInf s
  have hb y (hy : Eligible u y) : b ≤ cost u.f y := by
    refine csInf_le ⟨0,?_⟩ ⟨y,hy,rfl⟩
    rintro _ ⟨w,(hw : Eligible u _),rfl⟩
    exact add_nonneg (mul_nonneg coeff_pos.le hw.reg.J_nonneg) (d2sq_nonneg ..)
  have hex n : ∃ x, Eligible u x ∧ cost u.f x < b + slack n := by
    have he : b < b + slack n := lt_add_of_pos_right _ (by unfold slack; positivity)
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt (show s.Nonempty from ⟨_,u.f,u.ok,rfl⟩) he
    exact ⟨_,hx,h⟩
  choose seq hs ht using hex
  refine ⟨_,hs, fun n y hy ↦ (ht n).le.trans (by gcongr; exact hb y hy), fun n ↦ ?_⟩
  have hm : 1/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hm' := (hb _ ((hs n).mix (hs (n+1)) hm)).trans
    (cost_mix hm u.reg (hs n).reg (hs (n+1)).reg)
  have he : slack (n+1) ≤ slack n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  linarith [ht n, ht (n+1)]

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
private lemma cauchy {seq : ℕ → ℍ → X} (hs : ∀ n, Eligible u (seq n))
    (hd : ∀ n, d2sq (seq n) (seq (n+1)) ≤ 4 * slack n) :
    ∀ᵐ z, CauchySeq (fun n ↦ seq n z) := by
  let g (n : ℕ) (z : ℍ) := (2:ℝ)^n * dist (seq n z) (seq (n+1) z)^2
  have hg n : Continuous (g n) := continuous_const.mul
    ((near (hs n).reg (hs (n+1)).reg).cont.pow 2)
  have hnon n z : 0 ≤ g n z := by dsimp [g]; positivity
  have hme n := (hg n).measurable.ennreal_ofReal
  have hgeo := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  have hb n : (∫⁻ z in arena.fundK u.K, ENNReal.ofReal (g n z)) ≤
      ENNReal.ofReal (4 * u.K.index * ((1/2)^n)) := by
    have hn := near (hs n).reg (hs (n+1)).reg
    have hi : IntegrableOn (g n) (arena.fundK u.K) :=
      (hn.integrable (area_fundK_lt_top _)).integrable.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (hnon n))]
    apply ENNReal.ofReal_le_ofReal
    rw [show (g n) = fun z ↦ _ from rfl, integral_const_mul]
    have hd' := hd n
    rw [d2sq_eq hn.cont (period_dist (hs n).period (hs (n+1)).period),
      div_le_iff₀ (index_pos _)] at hd'
    apply (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    rw [show (1:ℝ)/2 = 2 * (1/4) by norm_num, mul_pow, slack]
    exact le_of_eq (by ring)
  have hae : ∀ᵐ z ∂volume.restrict (arena.fundK u.K),
      (∑' n, ENNReal.ofReal (g n z)) < ∞ := by
    apply ae_lt_top (Measurable.tsum hme)
    rw [lintegral_tsum (fun n ↦ (hme n).aemeasurable)]
    apply ne_of_lt ((ENNReal.tsum_le_tsum hb).trans_lt _)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgeo.mul_left _)]
    exact ENNReal.ofReal_lt_top
  rw [ae_restrict_iff' (arena.measurable_fundK _)] at hae
  filter_upwards [ae_all_iff.mpr (fun γ : u.K ↦
    ((period_area u.K).preserving arena γ).quasiMeasurePreserving.ae hae)] with z hz
  obtain ⟨γ,hγ,_⟩ := arena.tiles_fundK u.K z
  have hs' := ENNReal.summable_toReal (hz γ hγ).ne
  simp_rw [ENNReal.toReal_ofReal (hnon _ _)] at hs'
  exact cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ by
    dsimp [g]
    have he n : seq n (γ • z) = seq n z := (hs n).period γ γ.property z
    rw [he,he,div_pow,one_pow,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg ((2:ℝ)^n * dist (seq n z) (seq (n+1) z) - 1/2)]) (hs'.add hgeo))

lemma exists_trial (u : Box X) : Nonempty (Trial u) := by
  classical
  obtain ⟨seq,hs,hn,hd⟩ := exists_seq u
  obtain ⟨s,hsub,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp (cauchy hs hd))
  let F (n : ℕ) := s.piecewise u.f (seq n)
  have hF z : CauchySeq (fun n ↦ F n z) := by
    by_cases hz : z ∈ s
    · simp [F,hz,cauchySeq_const]
    · simpa [F,hz] using (not_not.mp (mt (@hsub z) hz))
  choose x hx using fun z ↦ cauchySeq_tendsto_of_complete (hF z)
  refine ⟨⟨_,hs,hn,x,?_,?_,?_⟩⟩
  · filter_upwards [show ∀ᵐ z, z ∉ s by simpa only [ae_iff, not_not, _root_.Set.ofPred_mem_eq] using h0]
      with z hz
    simpa only [F, piecewise_eq_of_notMem _ _ _ hz] using hx z
  · intro z
    apply le_of_tendsto' ((hx z).dist tendsto_const_nhds)
    intro n
    by_cases hz : z ∈ s
    · simpa [F,hz] using u.bound z
    · simpa [F,hz] using (hs n).bound z
  · exact stronglyMeasurable_of_tendsto _ (fun n ↦
      u.lip.continuous.stronglyMeasurable.piecewise hm
        (continuous_of_nice (hs n).reg.nice).stronglyMeasurable) (tendsto_pi_nhds.mpr hx)


/-! ### Lower semicontinuity of J for a.e. convergence at fixed level

Given two fields f and g, move them toward each other, both with ratio
`t = (1 - r/d)⁺` (zero for d=0), where d is pointwise distance. Total J
doesn't increase by paired interpolation (`(1-2t)d` is 1-Lipschitz
in d). The first result agrees with f for d < r. The other is within r of f.
-/

variable {K : Subgroup group} [K.Normal] [K.FiniteIndex]

private lemma dir_comp_le {d : ℍ → ℝ} (hd : arena.Reg d) {p : ℝ → ℝ}
    (hp : LipschitzWith 1 p) :
    arena.energy (dir ℝ) (p ∘ d) ≤ arena.energy (dir ℝ) d := by
  refine ENNReal.toReal_mono hd.finite.ne (arena.total_mono ((hd.post hp).per.mass arena _)
    (hd.per.mass arena _) (Measure.le_iff.mpr fun s hs ↦ ?_))
  simpa using dir_le hs (fun z _ ↦ hd.nice z) (f:=p ∘ d) (fun _ _ _ _ ↦ hp.dist_le_mul ..)

omit [K.Normal] [K.FiniteIndex] in
private lemma clamp_pair (hf : arena.Reg f) (hg : arena.Reg g)
    (pf : IsPeriod K f) (pg : IsPeriod K g) (hr : 0 < r) :
    ∃ a b, arena.Reg a ∧ IsPeriod K a ∧ arena.Reg b ∧ IsPeriod K b ∧
      (∀ z, dist (f z) (g z) < r → a z = f z) ∧ (∀ z, dist (b z) (f z) ≤ r) ∧
      arena.J a + arena.J b ≤ arena.J f + arena.J g := by
  let d z := dist (f z) (g z)
  let T x := 1 - r / max r x
  have hr' x : 0 < max r x := hr.trans_le (le_max_left ..)
  have ht x : T x ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (hr' x)).mpr (le_max_left ..)),
      sub_le_self _ (div_nonneg hr.le (hr' x).le)⟩
  have hl : LipBdd T := by
    apply lipBdd_proper
    intro x
    have h : ContDiffAt ℝ 1 (fun w ↦ r / w) (max r x) :=
      contDiffAt_const.div contDiffAt_id (hr' x).ne'
    exact lipAt_const.sub (h.lipAt.comp ((LipschitzWith.const r).max LipschitzWith.id).lipAt)
  have hm x : (1 - T x) * x = min x r := by
    rw [show 1 - T x = r / max r x from sub_sub_cancel _ _]
    rcases le_total x r with h|h
    · rw [min_eq_left h, max_eq_left h, div_self hr.ne', one_mul]
    · rw [min_eq_right h, max_eq_right h, div_mul_cancel₀ _ (hr.trans_le h).ne']
  have hs : arena.Reg (T ∘ d) := (hf.dist hg).post_bdd hl
  refine ⟨_, _, hf.mix hg hs, (pf.prodMk pg).comp (fun p ↦ mix (T (dist p.1 p.2)) p.1 p.2),
    hg.mix hf hs, (pf.prodMk pg).comp (fun p ↦ mix (T (dist p.1 p.2)) p.2 p.1), ?_, ?_, ?_⟩
  · intro z hz
    have he : T (d z) = 0 := by simp [T,max_eq_left (show d z ≤ r from hz.le),hr.ne']
    simp [he]
  · intro z
    rw [Function.comp_apply,dist_mix_right (ht _), dist_comm (g z)]
    exact (hm (d z)).le.trans (min_le_right ..)
  · refine (hf.J_pair hg hs (fun _ ↦ ht _)).trans (add_le_of_nonpos_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (by norm_num)))
    refine dir_comp_le (hf.dist hg) (p:=fun x ↦ (1 - 2*T x)*x) ?_
    have he x : (1 - 2*T x)*x = min x (2*r - x) := by
      rcases le_total x r with h|h <;> have := hm x
      · rw [min_eq_left h] at this
        rw [min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h] at this
        rw [min_eq_right (by linarith)]; linarith
    simp_rw [he]
    simpa using LipschitzWith.id.min ((LipschitzWith.const (2*r)).sub LipschitzWith.id)

lemma J_unif (hf : arena.Reg f) (pf : IsPeriod K f) {c} (hc : c < arena.J f) :
    ∃ r > 0, ∀ g, arena.Reg g → IsPeriod K g →
      (∀ z, dist (g z) (f z) ≤ r) → c < arena.J g := by
  by_contra! hn
  obtain ⟨d,hd,ht⟩ : ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) :=
    ⟨slack, fun _ ↦ by unfold slack; positivity, tendsto_slack⟩
  choose g hg pg hb hc' using fun n ↦ hn _ (hd n)
  have hu : TendstoUniformly g f atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (ht.eventually (gt_mem_nhds hε)).mono
      (fun n hn z ↦ (dist_comm ..).trans_lt ((hb n z).trans_lt hn))
  obtain ⟨n,hn⟩ := (hf.J_lsc pf (.of_forall fun n ↦ ⟨hg n,pg n⟩)
    hu.tendstoLocallyUniformly hc).exists
  exact (hc' n).not_gt hn

lemma mass_finite (e : Primitive X) (hf : arena.Reg f) (pf : IsPeriod K f) :
    e.mass f (arena.fundK K) < ∞ :=
  (arena.total_lt_top (pf.mass arena e.toCharge)).mp (hf.finite_primitive e)

lemma J_ae_lsc (hf : arena.Reg f) (pf : IsPeriod K f) {g : ℕ → ℍ → X}
    (hg : ∀ n, arena.Reg (g n)) (pg : ∀ n, IsPeriod K (g n))
    (ht : ∀ᵐ z, Tendsto (fun n ↦ g n z) atTop (𝓝 (f z)))
    {c} (hc : c < arena.J f) :
    ∀ᶠ n in atTop, c < arena.J (g n) := by
  have hc' : (c + arena.J f)/2 < arena.J f := by linarith
  obtain ⟨r,hr,h⟩ := J_unif hf pf hc'
  let s n := {z | dist (f z) (g n z) < r}
  have hs n : IsOpen (s n) := isOpen_lt (near hf (hg n)).cont continuous_const
  have hm := arena.measurable_fundK K
  let e := W.radial (f (Classical.arbitrary ℍ))
  have hμ : e.mass f ≪ volume :=
    fun v hv ↦ nonpos_iff_eq_zero.mp ((e.bound f v).trans (by simp [dir_ac_area f hv]))
  have hfin := (mass_finite e hf pf).ne
  have ht' : Tendsto (fun n ↦ (e.mass f).real (arena.fundK K ∩ s n) / K.index)
      atTop (𝓝 (arena.J f)) := by
    rw [hf.J_eq e,arena.energy_eq _ pf]
    refine ((ENNReal.tendsto_toReal hfin).comp (tendsto_measure_of_ae_tendsto_indicator _ hm
      (fun n ↦ hm.inter (hs n).measurableSet) hm hfin (.of_forall fun _ ↦ inter_subset_left)
      ?_)).div_const _
    filter_upwards [hμ.ae_le ht] with z hz
    filter_upwards [Metric.tendsto_nhds.mp hz r hr] with n hn
    exact and_iff_left ((dist_comm ..).trans_lt hn)
  filter_upwards [ht'.eventually (lt_mem_nhds hc')] with n hn
  obtain ⟨a,b,ha,pa,hb,pb,he,hb',hp⟩ := clamp_pair hf (hg n) pf (pg n) hr
  have ha' : (c + arena.J f)/2 < arena.J a := by
    rw [ha.J_eq e,arena.energy_eq _ pa]
    apply lt_of_lt_of_le hn (div_le_div_of_nonneg_right _ (index_pos K).le)
    refine ENNReal.toReal_mono (mass_finite e ha pa).ne (le_trans ?_
      (measure_mono (inter_subset_left (t:=s n))))
    exact (e.congr (hm.inter (hs n).measurableSet) (fun z hz ↦
      mem_of_superset ((hs n).mem_nhds hz.2) (fun _ hw ↦ (he _ hw).symm))).le
  linarith [h b hb pb hb']

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma Box.diam (u : Box X) {a b : X} (ha : dist a u.o ≤ u.B) (hb : dist b u.o ≤ u.B) :
    dist a b ≤ 2 * u.B :=
  (dist_triangle_right ..).trans ((add_le_add ha hb).trans (two_mul _).symm.le)

omit [CAT0 X] [CompleteSpace X] [WSpace X] in
lemma tendsto_d2 (hf : Eligible u f) {g : ℕ → ℍ → X} (hg : ∀ n, Eligible u (g n))
    (ht : ∀ᵐ z, Tendsto (fun n ↦ g n z) atTop (𝓝 (f z))) :
    Tendsto (fun n ↦ d2sq u.f (g n)) atTop (𝓝 (d2sq u.f f)) := by
  rw [d2sq_eq (near u.reg hf.reg).cont (period_dist u.period hf.period)]
  simp_rw [fun n ↦ d2sq_eq (near u.reg (hg n).reg).cont (period_dist u.period (hg n).period)]
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2*u.B)^2)
    (fun n ↦ ((near u.reg (hg n).reg).cont.pow 2).aestronglyMeasurable)
    (integrableOn_const (area_fundK_lt_top _).ne) (fun n ↦ .of_forall fun z ↦ ?_) ?_
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg (u.diam (u.bound z) ((hg n).bound z)) _
  · filter_upwards [ae_restrict_of_ae ht] with z hz using (tendsto_const_nhds.dist hz).pow 2

lemma Trial.minimal (t : Trial u) (hf : Eligible u f) (he : t.x =ᵐ[volume] f)
    (hg : Eligible u g) : cost u.f f ≤ cost u.f g := by
  have ht : ∀ᵐ z, Tendsto (fun n ↦ t.seq n z) atTop (𝓝 (f z)) := by
    filter_upwards [t.tendsto, he] with z hz hz'
    rwa [← hz']
  rw [cost, ← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ coeff_pos]
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  rw [le_div_iff₀ coeff_pos, mul_comm, le_sub_iff_add_le, ← add_zero (cost _ _)]
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.add (tendsto_d2 hf t.ok ht))
    (tendsto_const_nhds.add tendsto_slack)
  filter_upwards [J_ae_lsc hf.reg hf.period (fun n ↦ (t.ok n).reg) (fun n ↦ (t.ok n).period)
    ht hc] with n hn
  exact (add_le_add (mul_le_mul_of_nonneg_left hn.le coeff_pos.le) le_rfl).trans (t.near n g hg)

end Modular.Heat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
