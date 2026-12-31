module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsAWiener

/-!
# Fresh random variables, strong Markov, exit times
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

set_option autoImplicit false

/-!
## Fresh

A few tools for "fresh randomness" proofs.
-/

section

open Set Function

variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

/-- The law of `(X,Y)` is unchanged if `Y` is replaced by a fresh draw from `Q`. -/
public structure Fresh (P : Measure Ω) (X : Ω → A) (Y : Ω → B)
    (Q : Measure B) : Prop where
  fst : Measurable X
  snd : Measurable Y
  rect : ∀ {S T}, MeasurableSet S → MeasurableSet T →
    P (X ⁻¹' S ∩ Y ⁻¹' T) = P (X ⁻¹' S) * Q T

namespace Fresh

variable {P : Measure Ω} {Q : Measure B} {X : Ω → A} {Y : Ω → B}

public lemma mp [IsProbabilityMeasure P] (h : Fresh P X Y Q) :
    MeasurePreserving Y P Q := by
  refine ⟨h.snd, ?_⟩
  ext T mT
  rw [Measure.map_apply h.snd mT]
  simpa using h.rect MeasurableSet.univ mT

public lemma left (h : Fresh P X Y Q) {A' : Type} [MeasurableSpace A']
    {f : A → A'} (mf : Measurable f) : Fresh P (f ∘ X) Y Q :=
  ⟨mf.comp h.fst, h.snd, fun mS mT => h.rect (mf mS) mT⟩

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

lemma resample_iff (mX : Measurable X) (mY : Measurable Y) :
    Fresh P X Y Q ↔ P.map (fun ω => (X ω, Y ω)) =
      (P.prod Q).map (fun z => (X z.1, z.2)) := by
  have rhs {S T} (mS : MeasurableSet S) (mT : MeasurableSet T) :
      (P.prod Q).map (fun z => (X z.1, z.2)) (S ×ˢ T) = P (X ⁻¹' S) * Q T := by
    rw [Measure.map_apply (by fun_prop) (mS.prod mT)]
    exact Measure.prod_prod (μ := P) (ν := Q) (X ⁻¹' S) T
  constructor
  · intro h
    apply Measure.ext_prod
    intro S T mS mT
    rw [Measure.map_apply (mX.prodMk mY) (mS.prod mT), rhs mS mT]
    exact h.rect mS mT
  · intro h
    refine ⟨mX, mY, fun mS mT => ?_⟩
    rw [← rhs mS mT, ← h, Measure.map_apply (mX.prodMk mY) (mS.prod mT)]
    rfl

public lemma lintegral (h : Fresh P X Y Q)
    (f : A × B → ℝ≥0∞) (mf : Measurable f) :
    ∫⁻ ω, f (X ω, Y ω) ∂P = ∫⁻ ω, ∫⁻ b, f (X ω, b) ∂Q ∂P := by
  have m : Measurable fun z : Ω × B => (X z.1, z.2) :=
    (h.fst.comp measurable_fst).prodMk measurable_snd
  rw [← lintegral_map mf (h.fst.prodMk h.snd),
    (resample_iff h.fst h.snd).mp h, lintegral_map mf m]
  exact lintegral_prod _ (mf.comp m).aemeasurable

public lemma integral (h : Fresh P X Y Q)
    (f : A × B → ℝ) (mf : Measurable f)
    (hi : Integrable (fun ω => f (X ω, Y ω)) P) :
    ∫ ω, f (X ω, Y ω) ∂P = ∫ ω, ∫ b, f (X ω, b) ∂Q ∂P := by
  have m : Measurable fun z : Ω × B => (X z.1, z.2) :=
    (h.fst.comp measurable_fst).prodMk measurable_snd
  have m' := h.fst.prodMk h.snd
  have hm := (resample_iff h.fst h.snd).mp h
  rw [← integral_map m'.aemeasurable mf.aestronglyMeasurable, hm,
    integral_map m.aemeasurable mf.aestronglyMeasurable]
  apply integral_prod
  apply (integrable_map_measure mf.aestronglyMeasurable m.aemeasurable).mp
  rw [← hm]
  exact (integrable_map_measure mf.aestronglyMeasurable m'.aemeasurable).mpr hi

end Fresh

section Limit
variable [TopologicalSpace A] [BorelSpace A]

lemma map_integral_limit {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → A} {F : ℕ → Ω → A}
    (mf : Measurable f) (mF : ∀ n, Measurable (F n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (φ : BoundedContinuousFunction A ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂P.map (F n)) atTop (𝓝 (∫ x, φ x ∂P.map f)) := by
  have m := φ.continuous.measurable

  rw [integral_map mf.aemeasurable m.aestronglyMeasurable]
  simp_rw [integral_map (mF _).aemeasurable m.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
    (fun n => (m.comp (mF n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => φ.norm_coe_le_norm _)
    (h.mono fun ω hw => (φ.continuous.tendsto _).comp hw)

public lemma map_eq_limit [HasOuterApproxClosed A]
    {P : Measure Ω} {Q : Measure B} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {f : Ω → A} {g : B → A} {F : ℕ → Ω → A} {G : ℕ → B → A}
    (mf : Measurable f) (mg : Measurable g)
    (mF : ∀ n, Measurable (F n)) (mG : ∀ n, Measurable (G n))
    (hf : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hg : ∀ᵐ b ∂Q, Tendsto (fun n => G n b) atTop (𝓝 (g b)))
    (he : ∀ n, P.map (F n) = Q.map (G n)) :
    P.map f = Q.map g := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  apply tendsto_nhds_unique (map_integral_limit mf mF hf φ)
  simp_rw [he]
  exact map_integral_limit mg mG hg φ

end Limit

public lemma Fresh.limit [TopologicalSpace A] [TopologicalSpace B]
    [BorelSpace (A × B)] [HasOuterApproxClosed (A × B)]
    {P : Measure Ω} {Q : Measure B} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {x : Ω → A} {y : Ω → B} {X : ℕ → Ω → A} {Y : ℕ → Ω → B}
    (mx : Measurable x) (my : Measurable y)
    (hx : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (x ω)))
    (hy : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (y ω)))
    (h : ∀ n, Fresh P (X n) (Y n) Q) :
    Fresh P x y Q := by
  rw [Fresh.resample_iff mx my]
  refine map_eq_limit (mx.prodMk my) ((mx.comp measurable_fst).prodMk measurable_snd)
    (fun n => (h n).fst.prodMk (h n).snd)
    (fun n => ((h n).fst.comp measurable_fst).prodMk measurable_snd) ?_ ?_
    (fun n => (Fresh.resample_iff (h n).fst (h n).snd).mp (h n))
  · filter_upwards [hx, hy] with ω tx ty using tx.prodMk_nhds ty
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx] with z tx
    exact tx.prodMk_nhds tendsto_const_nhds

end

/-!
## Markov

Strong Markov for finite stopping times, and stopped moment identities.
-/

section

namespace Wiener

open WPath Set

public lemma fresh (t : ℝ≥0) : Fresh W (stop t) (shift t) W where
  fst := measurable_stop _
  snd := measurable_shift _
  rect mS mT := by
    rw [(isW.indep t).measure_inter_preimage_eq_mul _ _ mS mT,
      ← Measure.map_apply (measurable_shift _) mT, isW.map_shift]

/-- The strong Markov assertion for one time; only keeping the time
and stopped value from the past. -/
@[expose] public def Renew (τ : WPath → ℝ≥0) : Prop :=
  Fresh W (fun w => (τ w, w (τ w))) (fun w => shift (τ w) w) W

public lemma meval {τ : WPath → ℝ≥0} (m : Measurable τ) :
    Measurable fun w : WPath => w (τ w) :=
  continuous_eval.measurable.comp (measurable_id.prodMk m)

public lemma Renew.limit {τ : WPath → ℝ≥0} {σ : ℕ → WPath → ℝ≥0}
    (m : Measurable τ) (h : ∀ᵐ w ∂W, Tendsto (fun n => σ n w) atTop (𝓝 (τ w)))
    (hrs : ∀ n, Renew (σ n)) : Renew τ := by
  refine Fresh.limit (m.prodMk (meval m))
    (continuous_shift.measurable.comp (m.prodMk measurable_id)) ?_ ?_ hrs
  · exact h.mono fun w hw => hw.prodMk_nhds ((w.continuous.tendsto _).comp hw)
  · exact h.mono fun w hw =>
      (continuous_shift.tendsto _).comp (hw.prodMk_nhds tendsto_const_nhds)

public lemma partition {α : Type} [MeasurableSpace α] (μ : Measure α)
    {i : α → ℕ} (mi : Measurable i) {S} (mS : MeasurableSet S) :
    μ S = ∑' n, μ ({w | i w = n} ∩ S) := by
  have e : (⋃ n, {w | i w = n} ∩ S) = S := by ext; simp
  exact (congrArg μ e.symm).trans (measure_iUnion
    (fun _ _ h => disjoint_left.mpr fun _ hx hy => h (hx.1.symm.trans hy.1))
    (fun _ => (mi (measurableSet_singleton _)).inter mS))

lemma renew_discrete {i : WPath → ℕ} (mi : Measurable i) (g : ℕ → ℝ≥0)
    (hi : ∀ n w, i (stop (g n) w) = n ↔ i w = n) :
    Renew (g ∘ i) := by
  let X (w : WPath) := (g (i w), w (g (i w)))
  let Y (w : WPath) := shift (g (i w)) w
  have m : Measurable (g ∘ i) := (measurable_of_countable _).comp mi
  have mx : Measurable X := m.prodMk (meval m)
  have my : Measurable Y := continuous_shift.measurable.comp (m.prodMk measurable_id)
  change Fresh W X Y W
  refine ⟨mx, my, ?_⟩
  intro S T mS mT
  rw [partition W mi ((mx mS).inter (my mT)), partition W mi (mx mS), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_

  let A := {w | i w = n} ∩ X ⁻¹' S
  have mA : MeasurableSet A := (mi (measurableSet_singleton n)).inter (mx mS)
  have e : stop (g n) ⁻¹' A = A := by
    ext w
    change i (stop (g n) w) = n ∧ X (stop (g n) w) ∈ S ↔ i w = n ∧ X w ∈ S
    rw [hi]
    refine and_congr_right fun hn => ?_
    unfold X
    rw [(hi n w).mpr hn, hn]
    simp [stop]
  have e' : A ∩ Y ⁻¹' T = A ∩ shift (g n) ⁻¹' T := by
    ext w
    refine and_congr_right fun hw => ?_
    change shift (g (i w)) w ∈ T ↔ _
    rw [show i w = n from hw.1]
    rfl
  rw [← inter_assoc]
  change W (A ∩ Y ⁻¹' T) = W A * W T
  rw [e', ← e]
  exact (fresh _).rect mA mT

/-- For the natural filtration; `adapted` says stopping the path at `t`
preserves the stopping time through `t`. Approximate from above by
countable-valued stopping times. -/
public theorem strong {τ : WPath → ℝ≥0} (m : Measurable τ)
    (adapted : ∀ t w, τ (stop t w) ≤ t ∨ τ w ≤ t → τ (stop t w) = τ w) :
    Renew τ := by
  let i (n : ℕ) (t : ℝ≥0) := ⌈t * (n+1)⌉₊
  let g (n k : ℕ) : ℝ≥0 := k / (n+1)
  have lo n t : t ≤ g n (i n t) := (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)

  refine Renew.limit (σ := fun n => g n ∘ (i n ∘ τ)) m ?_ (fun n => ?_)
  · refine Eventually.of_forall fun w => ?_
    have tend : Tendsto (fun n : ℕ => τ w + 1/(n+1)) atTop (𝓝 (τ w)) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (τ w)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend
      (fun n => lo n (τ w)) (fun n => ?_)
    change g n _ ≤ _
    unfold g
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one zero_le).le
  · have mi : Measurable (i n) :=
      (show Monotone (i n) from fun _ _ h =>
        Nat.ceil_mono (mul_le_mul_of_nonneg_right h zero_le)).measurable
    apply renew_discrete (mi.comp m)
    intro k w
    simp only [Function.comp_apply]
    have b t (h : i n t = k) : t ≤ g n k := by rw [← h]; exact lo n t
    exact ⟨fun h => by rwa [← adapted _ w (.inl (b _ h))],
      fun h => by rwa [adapted _ w (.inr (b _ h))]⟩

lemma eval_sq (t : ℝ≥0) : ∫ w : WPath, (w t)^2 ∂W = t := by
  have h := (isW.pre.hasLaw_eval t).variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral (isW.pre.aemeasurable t),
    isW.pre.integral_eval] at h
  simpa only [sub_zero] using h

lemma eval_sq_int (t : ℝ≥0) : Integrable (fun w : WPath => (w t)^2) W := by
  rcases eq_or_ne t 0 with rfl|h
  · exact (integrable_const (0:ℝ)).congr (isW.zero.mono fun w hw => by simp [hw])
  · by_contra hn
    exact h (NNReal.eq ((eval_sq t).symm.trans (integral_undef hn)))

lemma centered₁ (t : ℝ≥0) (x : ℝ) : ∫ w : WPath, x + w t ∂W = x := by
  rw [integral_add (integrable_const _) (isW.pre.integrable_eval _),
    isW.pre.integral_eval]
  simp

lemma centered₂ (t : ℝ≥0) (x c : ℝ) :
    ∫ w : WPath, (x + w t)^2 - c ∂W = x^2 + t - c := by
  simp_rw [add_sq]
  have hi := (isW.pre.integrable_eval t).const_mul (2*x)
  have hj : Integrable (fun w : WPath => x^2 + 2*x*w t) W := (integrable_const _).add hi
  have hk : Integrable (fun w : WPath => x^2 + 2*x*w t + w t ^ 2) W := hj.add (eval_sq_int t)
  rw [integral_sub hk (integrable_const c),
    integral_add hj (eval_sq_int t), integral_add (integrable_const _) hi,
    integral_const_mul, isW.pre.integral_eval, eval_sq]
  simp

/-- Instead of martingale stopping, observe directly that if τ ≤ T then
the law at T is given by taking the stopped time/value and adding an
independent path evaluated at T-τ. -/
lemma optional {τ : WPath → ℝ≥0} (hr : Renew τ) {T : ℝ≥0} (ht : ∀ w, τ w ≤ T)
    (F : ℝ → ℝ) (mF : Measurable F) (hi : Integrable (fun w : WPath => F (w T)) W) :
    ∫ w : WPath, F (w T) ∂W = ∫ w, ∫ v : WPath, F (w (τ w) + v (T - τ w)) ∂W ∂W := by
  let f (z : (ℝ≥0 × ℝ) × WPath) := F (z.1.2 + z.2 (T - z.1.1))
  have mf : Measurable f :=
    mF.comp (show Continuous (fun z : (ℝ≥0 × ℝ) × WPath => z.1.2 + z.2 (T - z.1.1))
      by fun_prop).measurable
  have e (w) : F (w T) = f ((τ w, w (τ w)), shift (τ w) w) := by
    simp [f, shift, add_tsub_cancel_of_le (ht w)]
  simp_rw [e]
  exact Fresh.integral hr f mf (hi.congr (Eventually.of_forall e))

public theorem Renew.first {τ : WPath → ℝ≥0} (hr : Renew τ)
    {T : ℝ≥0} (ht : ∀ w, τ w ≤ T) :
    ∫ w, w (τ w) ∂W = 0 := by
  have h := optional hr ht id measurable_id (isW.pre.integrable_eval T)
  simp only [id_eq, centered₁, isW.pre.integral_eval] at h
  exact h.symm

public theorem Renew.second {τ : WPath → ℝ≥0} (hr : Renew τ)
    {T : ℝ≥0} (ht : ∀ w, τ w ≤ T) :
    ∫ w, (w (τ w))^2 - τ w ∂W = 0 := by
  have h := optional hr ht (fun x => x^2 - T) (by fun_prop)
    ((eval_sq_int T).sub (integrable_const _))
  rw [integral_sub (eval_sq_int T) (integrable_const _), eval_sq] at h
  have e (w) (x : ℝ) : x + ((T - τ w : ℝ≥0) : ℝ) - T = x - τ w := by
    rw [NNReal.coe_sub (ht w)]
    ring
  simp_rw [centered₂, e] at h
  rw [← h]
  simp

end Wiener

end

/-!
## Exit

Brownian exit from a bounded interval.
-/

namespace Wiener
namespace Exit

open Set WPath

variable (l r : ℝ)

def out (w : WPath) := {t | w t ∉ Ioo l r}

lemma closed_out (w : WPath) : IsClosed (out l r w) :=
  isOpen_Ioo.isClosed_compl.preimage w.continuous

def time (w : WPath) := sInf (out l r w)

def cap (T : ℝ≥0) (w : WPath) := sInf (insert T (out l r w))

variable {l r} {T : ℝ≥0} {w : WPath}

lemma lower (S : Set ℝ≥0) : BddBelow S := ⟨0, fun _ _ => zero_le⟩

lemma first (hne : (out l r w).Nonempty) : IsLeast (out l r w) (time l r w) :=
  ⟨(closed_out ..).csInf_mem hne (lower _), fun _ => csInf_le (lower _)⟩

lemma first_cap : IsLeast (insert T (out l r w)) (cap l r T w) := by
  have hc : IsClosed (insert T (out l r w)) := by
    rw [← singleton_union]
    exact isClosed_singleton.union (closed_out ..)
  exact ⟨hc.csInf_mem (insert_nonempty ..) (lower _), fun _ => csInf_le (lower _)⟩

lemma capped (l r T w) : cap l r T w ≤ T := first_cap.2 (mem_insert ..)

lemma cap_le_time (hne : (out l r w).Nonempty) : cap l r T w ≤ time l r w :=
  first_cap.2 (.inr (first hne).1)

lemma cap_eq (hne : (out l r w).Nonempty) (ht : time l r w ≤ T) :
    cap l r T w = time l r w := by
  apply le_antisymm (cap_le_time hne)
  rcases (first_cap (l := l) (r := r) (w := w) (T := T)).1 with he | ho
  · rw [he]
    exact ht
  · exact (first hne).2 ho

lemma mcap (l r T) : Measurable (cap l r T) := by
  apply measurable_of_Iic
  intro t
  by_cases ht : T ≤ t
  · have : (cap l r T) ⁻¹' Iic t = univ := eq_univ_of_forall fun w => (capped ..).trans ht
    rw [this]
    exact MeasurableSet.univ
  have e : (cap l r T) ⁻¹' Iic t =
      {w : WPath | MapsTo w (Icc 0 t) (Ioo l r)}ᶜ := by
    ext w
    constructor
    · intro (hw : cap l r T w ≤ t) hg
      rcases (first_cap (l := l) (r := r) (w := w) (T := T)).1 with he | ho
      · exact ht (he.symm.trans_le hw)
      · exact ho (hg ⟨zero_le, hw⟩)
    · intro hb
      by_contra hn
      apply hb
      intro u hu
      by_contra hout
      exact hn ((first_cap.2 (.inr hout)).trans hu.2)
  rw [e]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Ioo).measurableSet.compl

lemma cap_local {v : WPath} {t} (h : ∀ s, s ≤ t → v s = w s)
    (ht : cap l r T w ≤ t) :
    cap l r T v ≤ cap l r T w := by
  apply first_cap.2
  rcases (first_cap (l := l) (r := r) (w := w) (T := T)).1 with he | ho
  · exact .inl he
  · right
    change v _ ∉ _
    rw [h _ ht]
    exact ho

lemma renew (l r T) : Renew (cap l r T) := by
  apply strong (mcap ..)
  intro t w h
  have e s (hs : s ≤ t) : stop t w s = w s := by simp [stop, min_eq_right hs]
  rcases h with h|h
  · have h' := cap_local (fun s hs => (e s hs).symm) h
    exact le_antisymm (cap_local e (h'.trans h)) h'
  · have h' := cap_local e h
    exact le_antisymm h' (cap_local (fun s hs => (e s hs).symm) (h'.trans h))

lemma endpoint (hne : (out l r w).Nonempty) (hstart : w 0 ∈ Ioo l r) :
    w (time l r w) = l ∨ w (time l r w) = r := by
  have ho : w (time l r w) ∉ Ioo l r := (first hne).1
  rcases le_or_gt (w (time l r w)) l with hlo|hgt
  · obtain ⟨t, ht, h⟩ := intermediate_value_Icc' zero_le w.continuous.continuousOn
      (mem_Icc.mpr ⟨hlo, hstart.1.le⟩)
    have hx : w t ∉ Ioo l r := by simp [h]
    exact .inl (by rwa [← le_antisymm ht.2 ((first hne).2 hx)])
  · have hi : r ≤ w (time l r w) := le_of_not_gt fun h => ho ⟨hgt, h⟩
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le w.continuous.continuousOn
      (mem_Icc.mpr ⟨hstart.2.le, hi⟩)
    have hx : w t ∉ Ioo l r := by simp [h]
    exact .inr (by rwa [← le_antisymm ht.2 ((first hne).2 hx)])

variable (K : ℝ)

def small := {w : WPath | w 1 ≤ 2*K}

lemma ms : MeasurableSet (small K) := measurableSet_le (measurable_eval _) measurable_const

lemma small_lt : W (small K) < 1 := by
  have pos : 0 < W (small K)ᶜ := by
    have hp : 0 < gaussianReal 0 1 (Ioi (2*K)) := by
      apply pos_iff_ne_zero.mpr
      intro hn
      have := gaussianReal_absolutelyContinuous' 0 one_ne_zero hn
      simp at this
    rw [← (isW.pre.hasLaw_eval 1).map_eq,
      Measure.map_apply (measurable_eval _) measurableSet_Ioi] at hp
    exact hp.trans_le (measure_mono (fun w h => not_le.mpr (show 2*K < w 1 from h)))
  have h := ENNReal.add_lt_add_left (measure_ne_top W (small K)) pos
  rwa [measure_add_measure_compl (ms K), measure_univ, add_zero] at h

def quiet (n : ℕ) := {w : WPath | ∀ i : ℕ, i < n → w (i+1) - w i ≤ 2*K}

lemma mq (n) : MeasurableSet (quiet K n) := by
  unfold quiet
  simp_rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_eval _).sub (measurable_eval _)) measurable_const

lemma decay (n) : W (quiet K n) = (W (small K))^n := by
  induction n with
  | zero => simp [quiet]
  | succ n ih =>
    have es : stop n ⁻¹' quiet K n = quiet K n := by
      ext w
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      have h₁ : (i : ℝ≥0) ≤ n := by exact_mod_cast hi.le
      have h₂ : (i : ℝ≥0)+1 ≤ n := by exact_mod_cast hi
      simp [stop, min_eq_right h₁, min_eq_right h₂]
    have e : quiet K (n+1) = quiet K n ∩ shift n ⁻¹' small K := by
      ext w
      constructor
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n n.lt_succ_self⟩
      · rintro ⟨h, h'⟩ i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hj|rfl
        · exact h i hj
        · exact h'
    rw [pow_succ, ← ih, e, ← es]
    exact (fresh _).rect (mq ..) (ms _)

-- Pathwise bound on all interval exit times by the first large
-- integer-time increment; its square has an integrable majorant.

lemma envelope :
    ∃ D, Integrable D W ∧
      ∀ᵐ w ∂W, ∀ n, w ∈ quiet K n → ((n : ℕ) + (1 : ℝ))^2 ≤ D w := by
  let c (n : ℕ) := 2 * ((n:ℝ)^2 + 1)
  let q := (W (small K)).toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have lt : q < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
      ENNReal.one_ne_top).mpr (small_lt K)
  have hs : Summable fun n => c n * q^n := by
    have hn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
    simp only [c, mul_assoc, add_mul, one_mul]
    exact ((summable_pow_mul_geometric_of_norm_lt_one 2 hn).add
      (summable_geometric_of_lt_one hq lt)).mul_left _
  let f n := (quiet K n).indicator fun _ => ENNReal.ofReal (c n)
  have mf n : Measurable (f n) := measurable_const.indicator (mq ..)
  let F w := ∑' n, f n w
  have mF : Measurable F := Measurable.tsum mf
  have hF : ∫⁻ w, F w ∂W < ∞ := by
    have hc n : 0 ≤ c n := by unfold c; positivity
    have hn n : ∫⁻ w, f n w ∂W = ENNReal.ofReal (c n * q^n) := by
      unfold f
      rw [lintegral_indicator_const (mq ..), decay, ENNReal.ofReal_mul (hc n),
        ENNReal.ofReal_pow hq, show ENNReal.ofReal q = _ from
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
    unfold F
    rw [lintegral_tsum fun i => (mf i).aemeasurable,
      tsum_congr hn, ← ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (hc n) (pow_nonneg hq n)) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨fun w => (F w).toReal, ⟨mF.ennreal_toReal.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans_lt hF
  · filter_upwards [ae_lt_top mF hF.ne] with w hw
    intro n hn
    have hle : ((n:ℝ)+1)^2 ≤ c n := by
      unfold c; linarith only [sq_nonneg ((n:ℝ)-1)]
    apply hle.trans
    apply (ENNReal.ofReal_le_iff_le_toReal hw.ne).mp
    have : f n w ≤ F w := ENNReal.le_tsum (f := fun i => f i w) n
    simpa [f, hn] using this

variable {K}

lemma finite_exit (hl : -K ≤ l) (hr : r ≤ K) {D : ℝ}
    (hd : ∀ n : ℕ, w ∈ quiet K n → ((n:ℝ)+1)^2 ≤ D) :
    (out l r w).Nonempty ∧ (time l r w : ℝ)^2 ≤ D := by
  classical
  have ex : ∃ i : ℕ, 2*K < w (i+1) - w i := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt D
    exact (hd n (fun i _ => h i)).not_gt
      (by linarith only [hn, sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n])
  let n := Nat.find ex
  have bound := hd n (fun i hi => le_of_not_gt (Nat.find_min ex hi))
  have hit : ∃ s ∈ out l r w, s ≤ n+1 := by
    by_cases hc : w n ∈ Ioo l r
    · refine ⟨_, ?_, le_rfl⟩
      have h : 2*K < w (n+1) - w n := Nat.find_spec ex
      intro hc'
      linarith only [h, hc.1, hc'.2, hl, hr]
    · exact ⟨_, hc, le_self_add⟩
  obtain ⟨s, hs, hs'⟩ := hit
  have ne : (out l r w).Nonempty := ⟨_, hs⟩
  have ht := ((first ne).2 hs).trans hs'
  exact ⟨ne, (pow_le_pow_left₀ (time l r w).2 (by exact_mod_cast ht) 2).trans bound⟩

lemma cap_bound (hl : -K ≤ l) (hr : r ≤ K) (hstart : w 0 ∈ Ioo l r)
    (hne : (out l r w).Nonempty) : |w (cap l r T w)| ≤ K := by
  have hlt := hstart.1.trans hstart.2
  apply abs_le.mpr
  rcases lt_or_eq_of_le (cap_le_time (T := T) hne) with h|h
  · have hi : w (cap l r T w) ∈ Ioo l r :=
      not_not.mp fun ho => h.not_ge ((first hne).2 ho)
    exact ⟨hl.trans hi.1.le, hi.2.le.trans hr⟩
  · rw [h]
    rcases endpoint hne hstart with e|e <;> rw [e]
    · exact ⟨hl, hlt.le.trans hr⟩
    · exact ⟨hl.trans hlt.le, hr⟩

lemma dct_zero {F : ℕ → WPath → ℝ} {f D : WPath → ℝ}
    (m : ∀ n, Measurable (F n)) (iD : Integrable D W)
    (h : ∀ n, ∀ᵐ w ∂W, |F n w| ≤ D w)
    (lim : ∀ᵐ w ∂W, ∀ᶠ n in atTop, F n w = f w)
    (z : ∀ n, ∫ w, F n w ∂W = 0) : ∫ w, f w ∂W = 0 := by
  apply tendsto_nhds_unique (tendsto_integral_of_dominated_convergence D
    (fun n => (m n).aestronglyMeasurable) iD h
    (lim.mono fun _ hl => tendsto_const_nhds.congr' (EventuallyEq.symm hl)))
  simp_rw [z]
  exact tendsto_const_nhds

/-- Embedding of two-point laws by exit. A single integrable envelope
dominates the squared exit times as long as the endpoints are bounded by K. -/
@[expose] public def Embeds (K : ℝ) (D : WPath → ℝ) : Prop :=
  ∀ {l r : ℝ}, -K ≤ l → r ≤ K → l < 0 → 0 < r →
    ∃ τ : WPath → ℝ≥0, Measurable τ ∧ Renew τ ∧
      (∀ᵐ w ∂W, (w (τ w) = l ∨ w (τ w) = r) ∧ (τ w : ℝ)^2 ≤ D w) ∧
      (∫ w, w (τ w) ∂W) = 0 ∧
      (∫ w, (w (τ w))^2 - τ w ∂W) = 0

public theorem embed (K) :
    ∃ D, Integrable D W ∧ (∀ᵐ w ∂W, 0 ≤ D w) ∧ Embeds K D := by
  obtain ⟨D, iD, hd⟩ := envelope K
  refine ⟨D, iD, hd.mono (fun w hw => (sq_nonneg _).trans (hw 0 (by simp [quiet]))), ?_⟩
  intro l r hl hr lneg rpos
  have hs := isW.zero.mono fun w hw => show w 0 ∈ Ioo l r by rw [hw]; exact ⟨lneg,rpos⟩
  have hf := hd.mono fun w hw => finite_exit hl hr hw
  let c (n : ℕ) := cap l r n
  have lim : ∀ᵐ w ∂W, ∀ᶠ n in atTop, c n w = time l r w := by
    filter_upwards [hf] with w hw
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (time l r w))] with n hn
    exact cap_eq hw.1 hn

  have m : AEMeasurable (time l r) W := aemeasurable_of_tendsto_metrizable_ae atTop
    (f := c) (fun _ => (mcap ..).aemeasurable)
    (lim.mono fun _ ho => tendsto_const_nhds.congr' (EventuallyEq.symm ho))
  let τ := m.mk _
  have lim' : ∀ᵐ w ∂W, ∀ᶠ n in atTop, c n w = τ w :=
    (lim.and m.ae_eq_mk).mono fun _ h => h.1.mono fun _ hn => hn.trans h.2
  refine ⟨τ, m.measurable_mk, ?_, ?_, ?_, ?_⟩
  · exact Renew.limit m.measurable_mk (σ := c)
      (lim'.mono fun _ ho => tendsto_const_nhds.congr' (EventuallyEq.symm ho)) fun _ => renew ..
  · filter_upwards [hf, hs, m.ae_eq_mk] with w hw hs he
    rw [← show _ = τ w from he]
    exact ⟨endpoint hw.1 hs, hw.2⟩
  · exact dct_zero (F := fun n w => w (c n w)) (fun n => meval (mcap ..))
      (integrable_const K)
      (fun _ => (hs.and hf).mono fun _ h => cap_bound hl hr h.1 h.2.1)
      (lim'.mono fun w h => h.mono fun _ hn => congrArg w hn)
      (fun _ => (renew ..).first (capped _ _ _))

  · refine dct_zero (F := fun n w => (w (c n w))^2 - c n w)
      (fun _ => ((meval (mcap ..)).pow_const 2).sub
        (NNReal.continuous_coe.measurable.comp (mcap ..)))
      ((integrable_const (K^2)).add ((integrable_const 1).add iD)) (fun n => ?_)
      (lim'.mono fun w h => h.mono fun n hn => by rw [hn])
      (fun _ => (renew ..).second (capped _ _ _))
    filter_upwards [hf, hs] with w hw hs
    apply (abs_sub _ _).trans
    rw [abs_pow, abs_of_nonneg (NNReal.coe_nonneg (c n w))]
    apply add_le_add (pow_le_pow_left₀ (abs_nonneg _) (cap_bound hl hr hs hw.1) 2)
    apply (show (c n w : ℝ) ≤ time l r w from cap_le_time hw.1).trans
    change _ ≤ 1 + D w
    linarith only [hw.2, sq_nonneg ((time l r w : ℝ)-1/2)]

end Exit
end Wiener

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
