module
public import OAI.NumberTheory.BSD.C10.Stage.Sample
public import OAI.NumberTheory.BSD.C10.DSL.Config
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace OAI.NumberTheory.BSD.C10.Sample

@[expose] public section

variable (Ω : Sample)

structure Quad where
  idx : Idx
  point : idx → Ω
  wt : idx → ℝ
  pos : ∀ i, 0 < wt i
  sum_wt : ∑ i, wt i = 1

namespace Quad

variable {Ω} (q : Quad Ω)

def mean : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, q.wt i * f (q.point i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c _ := by simp [Finset.mul_sum, mul_left_comm _ c]

lemma mean_apply (f : Ω → ℝ) : q.mean f = ∑ i, q.wt i * f (q.point i) := rfl


instance : Nonempty q.idx := by
  by_contra! h
  simpa using q.sum_wt

@[simp] lemma mean_const (c : ℝ) : q.mean (fun _ => c) = c := by
  rw [mean_apply, ← Finset.sum_mul, q.sum_wt, one_mul]

lemma mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : q.mean f ≤ q.mean g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h _) (q.pos i).le)

@[simp] lemma mean_add (f g : Ω → ℝ) :
    q.mean (fun x => f x + g x) = q.mean f + q.mean g :=
  map_add q.mean f g

@[simp] lemma mean_sub (f g : Ω → ℝ) :
    q.mean (fun x => f x - g x) = q.mean f - q.mean g :=
  map_sub q.mean f g

@[simp] lemma mean_neg (f : Ω → ℝ) :
    q.mean (fun x => - f x) = - q.mean f :=
  map_neg q.mean f

@[simp] lemma mean_const_mul (c : ℝ) (f : Ω → ℝ) :
    q.mean (fun x => c * f x) = c * q.mean f :=
  map_smul q.mean c f

@[simp] lemma mean_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    q.mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, q.mean (f i) := by
  rw [← map_sum]
  congr; ext; rw [Finset.sum_apply]

abbrev pow (I : Idx) : Quad (Ω.pow I) where
  idx := .of (I → q.idx)
  point i a := q.point (i a)
  wt i := ∏ a, q.wt (i a)
  pos i := Finset.prod_pos fun _ _ => q.pos _
  sum_wt := by
    refine (Fintype.prod_sum (fun _ : I => q.wt)).symm.trans ?_
    simp [q.sum_wt]

lemma pow_point (I : Idx) (i : I → q.idx) :
    (q.pow I).point i = fun a => q.point (i a) := rfl

lemma pow_wt (I : Idx) (i : I → q.idx) :
    (q.pow I).wt i = ∏ a, q.wt (i a) := rfl

end Quad

/-- Weak convergence of quadratures to the sample law. -/
def QuadLimit {Ω} (q : ℕ → Quad Ω) :=
  ∀ ⦃f : Ω → ℝ⦄, Continuous f →
    Tendsto (fun n => (q n).mean f) atTop (𝓝 (Ω.mean f))

end

section Construction

variable {Ω : Sample}

private structure Models (F : Ω → Ω) (J : Idx) (point : J → Ω) (wt : J → ℝ) : Prop where
  meas : Measurable F
  inj : Function.Injective point
  mass : ∀ j, Ω.law.real (F ⁻¹' {point j}) = wt j
  cover : ∀ᵐ x ∂Ω.law, ∃ j, F x = point j

private lemma Models.integral {F : Ω → Ω} {J : Idx} {point : J → Ω} {wt : J → ℝ}
    (h : Models F J point wt) (f : Ω → ℝ) :
    ∫ x, f (F x) ∂Ω.law = ∑ j, wt j * f (point j) := by
  let cell j := F ⁻¹' {point j}
  have hm j : MeasurableSet (cell j) := h.meas (measurableSet_singleton _)
  let g j := (cell j).indicator (fun _ => f (point j))
  calc
    _ = ∫ x, ∑ j, g j x ∂Ω.law := by
      refine integral_congr_ae ?_
      filter_upwards [h.cover] with x hx
      obtain ⟨j,hj⟩ := hx
      change f (F x) = ∑ k, g k x
      rw [Finset.sum_eq_single j]
      · rw [hj]; exact (Set.indicator_of_mem (show x ∈ cell j from hj) (fun _ => f (point j))).symm
      · intro k _ hk
        exact Set.indicator_of_notMem (fun he => hk (h.inj (he.symm.trans hj))) _
      · simp
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ =>
        show Integrable (g j) Ω.law from (integrable_const _).indicator (hm j))]
      apply Finset.sum_congr rfl
      intro j _
      unfold g
      rw [integral_indicator (hm j), setIntegral_const, smul_eq_mul,
        show Ω.law.real (cell j) = wt j from h.mass j]

private abbrev models (F : Ω → Ω) (q : Quad Ω) :=
  Models F q.idx q.point q.wt

private lemma exists_models (F : SimpleFunc Ω Ω) : ∃ q, models F q := by
  classical
  have := F.finite_range.fintype
  let good (p : Set.range F) := Ω.law (F ⁻¹' {p.val}) ≠ 0
  let J := Idx.of (Subtype good)
  let v (j : J) := j.val.val
  let wt (j : J) := Ω.law.real (F ⁻¹' {v j})
  have h : Models F J v wt := by
    refine ⟨F.measurable, fun _ _ he => Subtype.ext (Subtype.ext he), fun _ => rfl, ?_⟩
    have ae : ∀ᵐ x ∂Ω.law, ∀ p : Set.range F, F x = p.val → good p := by
      rw [ae_all_iff]
      intro p
      by_cases h : good p
      · exact Eventually.of_forall fun _ _ => h
      · have h' : ∀ᵐ x ∂Ω.law, F x ≠ p.val := by
          rw [ae_iff]
          simpa [good, Set.preimage] using h
        exact h'.mono fun _ hx he => (hx he).elim
    filter_upwards [ae] with x hx
    exact ⟨⟨⟨F x,x,rfl⟩, hx _ rfl⟩, rfl⟩
  exact ⟨⟨J, v, wt, fun j => ENNReal.toReal_pos j.property (measure_ne_top _ _),
    by simpa using (h.integral (fun _ => 1)).symm⟩, h⟩

private lemma pow_models (I : Idx) {F : Ω → Ω} {q : Quad Ω} (h : models F q) :
    models (fun (x : Ω.pow I) a => F (x a)) (q.pow I) where
  meas := Measurable.of_eval fun a => h.meas.comp (measurable_pi_apply a)
  inj := fun _ _ he => funext fun a => h.inj (congrFun he a)
  mass i := by
    have e :
        (fun (x : Ω.pow I) a => F (x a)) ⁻¹' {(q.pow I).point i} =
        Set.univ.pi (fun a => F ⁻¹' {q.point (i a)}) := by
      ext x; exact ⟨fun he a _ => congrFun he a,
        fun he => funext fun a => he a (Set.mem_univ a)⟩
    rw [e, measureReal_def]
    change ((Measure.pi (fun _ : I => Ω.law)) _).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun a _ => h.mass _
  cover := by
    have : ∀ᵐ x ∂(Ω.pow I).law, ∀ a, ∃ j, F (x a) = q.point j :=
      ae_all_iff.mpr fun a =>
        (measurePreserving_eval (fun _ => Ω.law) a).quasiMeasurePreserving.ae h.cover
    filter_upwards [this] with x hx
    choose i hi using hx
    exact ⟨i, funext hi⟩

private lemma models_limit {F : ℕ → Ω → Ω} {q : ℕ → Quad Ω}
    (h : ∀ n, models (F n) (q n))
    (lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 x)) : QuadLimit q := by
  intro f hf
  rw [Ω.mean_eq_cont hf]
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine (tendsto_integral_of_dominated_convergence (F := fun n x => f (F n x))
    (fun _ => C)
    (fun n => (hf.measurable.comp (h n).meas).aestronglyMeasurable)
    (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => hC _ (Set.mem_univ _))
    (Eventually.of_forall fun x => (hf.tendsto x).comp (lim x))).congr ?_
  exact fun n => Models.integral (h n) _

end Construction

public section

variable (Ω : Sample)

theorem exists_quad : ∃ q : ℕ → Quad Ω, QuadLimit q ∧
    ∀ I : Idx, QuadLimit (fun n => (q n).pow I) := by
  have hm : StronglyMeasurable (fun x : Ω => x) :=
    continuous_id.stronglyMeasurable
  obtain ⟨F,hF⟩ := hm
  choose q h using fun n => exists_models (F n)
  exact ⟨q, models_limit h hF, fun I => models_limit
    (fun n => pow_models I (h n))
    (fun x => tendsto_pi_nhds.mpr (fun a => hF (x a)))⟩

def quad : ℕ → Quad Ω := Ω.exists_quad.choose

theorem quad_limit : QuadLimit Ω.quad := Ω.exists_quad.choose_spec.1
theorem quad_limit_pow (I : Idx) : QuadLimit (fun n => (Ω.quad n).pow I) :=
  Ω.exists_quad.choose_spec.2 _

/-- Approximate integrable lsc functions from below by continuous ones, with
arbitrarily small integral loss. -/
theorem exists_minorant {f : Ω → ℝ} (hf : LowerSemicontinuous f)
    (hi : Integrable f Ω.law) {c : ℝ} (hc : c < Ω.mean f) :
    ∃ g : Ω → ℝ, Continuous g ∧ (∀ x, g x < f x) ∧ c < Ω.mean g := by
  let := TopologicalSpace.metrizableSpaceMetric Ω
  obtain ⟨a, _, ha⟩ := (hf.lowerSemicontinuousOn _).exists_isMinOn
    Set.univ_nonempty isCompact_univ
  let F (n : ℕ) (x y : Ω) := f y + n * dist x y
  have lo n x y : f a ≤ F n x y :=
    (ha (Set.mem_univ y)).trans (le_add_of_nonneg_right (by positivity))
  let g n x := ⨅ y, F n x y
  have upper n x y : g n x ≤ F n x y :=
    ciInf_le (f := F n x) ⟨_, Set.forall_mem_range.mpr (lo n x)⟩ y
  have le n x : g n x ≤ f x := (upper n x x).trans_eq (by simp [F])
  have cont n : Continuous (g n) := by
    refine (LipschitzWith.of_le_add_mul' n fun x y => ?_).continuous
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun z => sub_le_iff_le_add.mpr ((upper n x z).trans ?_)
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg n))).trans_eq
        (by unfold F; ring)
  have lim x : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    refine tendsto_order.mpr ⟨?_, fun _ hd =>
      Eventually.of_forall fun n => (le n x).trans_lt hd⟩
    intro d hd
    obtain ⟨b,hdb,hb⟩ := exists_between hd
    obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp (hf x b hb)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((b - f a) / r))] with n hn
    refine hdb.trans_le (le_ciInf fun y => ?_)
    rcases lt_or_ge (dist x y) r with h | h
    · exact (hrb (dist_comm x y ▸ h)).le.trans (le_add_of_nonneg_right (by positivity))
    · exact (sub_le_iff_le_add'.mp ((div_le_iff₀ hr).mp hn)).trans
        (add_le_add (ha (Set.mem_univ y))
          (mul_le_mul_of_nonneg_left h (by positivity)))
  have conv : Tendsto (fun n => Ω.mean (g n)) atTop (𝓝 (Ω.mean f)) := by
    simp_rw [Ω.mean_eq_cont (cont _), Ω.mean_integral hi]
    apply tendsto_integral_of_dominated_convergence (fun x => |f x| + |f a|)
      _ (hi.abs.add (integrable_const _)) _ (Eventually.of_forall lim)
    · exact fun n => (cont n).aestronglyMeasurable
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        have : f a ≤ g n x := le_ciInf (lo n x)
        constructor
        · linarith [neg_le_abs (f a), abs_nonneg (f x)]
        · exact ((le n x).trans (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨n,hn⟩ := (tendsto_order.mp conv |>.1 c hc).exists
  obtain ⟨ε,hε,h⟩ := exists_between (sub_pos.mpr hn)
  refine ⟨fun x => g n x - ε, (cont n).sub continuous_const,
    fun x => (sub_lt_self _ hε).trans_le (le n x), ?_⟩
  rw [mean_sub, mean_const]; linarith

variable {T : Type*} [TopologicalSpace T] {f : T → Ω → ℝ} {t : T}

lemma minorant_eventually
    (hf : ∀ x, LowerSemicontinuousAt (fun p => f p.1 p.2) (t, x))
    (hi : Integrable (f t) Ω.law)
    {c : ℝ} (hc : c < Ω.mean (f t)) :
    ∃ g : Ω → ℝ, Continuous g ∧ c < Ω.mean g ∧
      ∀ᶠ u in 𝓝 t, ∀ x, g x < f u x := by
  have h : LowerSemicontinuous (f t) := fun x =>
    (hf x).comp (g := fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨g,hg,lt,d⟩ := Ω.exists_minorant h hi hc
  refine ⟨g,hg,d,Ω.eventually_all_nhds fun x => ?_⟩
  obtain ⟨b,hb,hb'⟩ := exists_between (lt x)
  filter_upwards [hf x b hb', ((hg.comp continuous_snd).tendsto (t,x)).eventually
    (gt_mem_nhds hb)] with p hp hq
  exact lt_trans hq hp

lemma lowerSemicontinuous_mean
    (hf : LowerSemicontinuous (fun p : T × Ω => f p.1 p.2))
    (hi : ∀ t, Integrable (f t) Ω.law) :
    LowerSemicontinuous (fun t => Ω.mean (f t)) := by
  intro t c hc
  obtain ⟨g,hg,h,h'⟩ := Ω.minorant_eventually (fun _ => hf _) (hi t) hc
  filter_upwards [h'] with u hu
  refine h.trans_le ?_
  rw [Ω.mean_eq_cont hg, Ω.mean_integral (hi u)]
  exact integral_mono (Ω.integrable_cont hg) (hi u) fun x => (hu x).le

namespace QuadLimit

variable {Ω} {q : ℕ → Quad Ω}

lemma lower (lim : QuadLimit q)
    (hf : ∀ x, LowerSemicontinuousAt (fun p => f p.1 p.2) (t, x))
    (hi : Integrable (f t) Ω.law)
    {c : ℝ} (hc : c < Ω.mean (f t)) :
    ∀ᶠ p in atTop ×ˢ 𝓝 t, c < (q p.1).mean (f p.2) := by
  obtain ⟨g,hg,h,h'⟩ := Ω.minorant_eventually hf hi hc
  filter_upwards [tendsto_snd.eventually h',
    tendsto_fst.eventually ((lim hg).eventually (lt_mem_nhds h))] with p hp hu
  exact lt_of_lt_of_le hu ((q p.1).mean_mono fun x => (hp x).le)

lemma vary (lim : QuadLimit q)
    (hf : ∀ x, ContinuousAt (fun p => f p.1 p.2) (t, x)) :
    Tendsto (fun p => (q p.1).mean (f p.2)) (atTop ×ˢ 𝓝 t)
      (𝓝 (Ω.mean (f t))) := by
  have hi : Integrable (f t) Ω.law :=
    Ω.integrable_cont (continuous_iff_continuousAt.mpr fun x =>
      (hf x).comp (f := fun y => (t,y))
        (continuous_const.prodMk continuous_id).continuousAt)
  refine tendsto_order.mpr ⟨fun _ => lim.lower (fun x =>
    (hf x).lowerSemicontinuousAt) hi, ?_⟩
  intro c hc
  simpa using lim.lower (f := fun u x => - f u x)
    (fun x => (hf x).neg.lowerSemicontinuousAt) hi.neg (c := -c) (by simpa using hc)

end QuadLimit

end

end OAI.NumberTheory.BSD.C10.Sample
