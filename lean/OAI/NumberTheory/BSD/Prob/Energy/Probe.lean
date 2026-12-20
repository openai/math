module

public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}

variable {D}

/-! ## Support extends to the regular domain -/

lemma Supports.len_eq (h : D.Supports P) : len P = D.d ⊤ := by
  have f (a : ℝ) : a * D.d ⊤ ≤ a * len P := by
    rw [← spread_anchor, ← pair_anchor]
    exact h _ (D.simple_anchor _)
  linarith [f 1, f (-1)]

lemma Supports.d_le (h : D.Supports P) (hx : D.reg x) : D.d x ≤ pair P (indic x) := by
  rw [← spread_ind]; exact h _ (D.simple_ind hx)

lemma Supports.layer_le (h : D.Supports P) {t : ℝ} (hx : D.reg (cut Q t)) :
    layer D.d Q t ≤ layer (fun U => pair (ind U) P) Q t := by
  rw [layer, layer, ind_top, pair_anchor_left, one_mul, h.len_eq, HeckeWeil.AR.pair_comm]
  exact sub_le_sub (h.d_le hx) le_rfl

lemma Supports.spread_le (h : D.Supports P) (hq : D.Regular Q) :
    D.spread Q ≤ pair P Q := by
  rw [HeckeWeil.AR.pair_comm, ← integral_layer_pair]
  exact integral_mono_ae hq.int (integrable_layer_pair ..) (hq.reg.mono fun _ => h.layer_le)

lemma supports_iff :
    D.Supports P ↔ len P = D.d ⊤ ∧ ∀ x, D.reg x → D.d x ≤ pair P (indic x) := by
  refine ⟨fun h => ⟨h.len_eq, fun _ => h.d_le⟩, fun h Q hq => ?_⟩
  rw [HeckeWeil.AR.pair_comm, ← integral_layer_pair]
  refine integral_mono hq.regular.int (integrable_layer_pair ..) fun t => ?_
  rw [layer, layer, ind_top, pair_anchor_left, one_mul, h.1, HeckeWeil.AR.pair_comm]
  exact sub_le_sub (h.2 _ (hq.reg t)) le_rfl

lemma Supports.tight_iff (h : D.Supports P) (hq : D.Regular Q) :
    D.spread Q = pair P Q ↔
      ∀ᵐ t ∂volume, D.d (cut Q t) = pair P (indic (cut Q t)) := by
  rw [spread, ShaFiniteness.spread, HeckeWeil.AR.pair_comm, ← integral_layer_pair,
    integral_eq_iff_of_ae_le hq.int (integrable_layer_pair ..)
      (hq.reg.mono fun _ => h.layer_le)]
  apply eventually_congr
  exact .of_forall fun t => by
    rw [layer, layer, ind_top, pair_anchor_left, one_mul, h.len_eq, HeckeWeil.AR.pair_comm, sub_left_inj]

lemma Supports.gap (h : D.Supports P) (hq : D.Regular Q) :
    D.obj Q + dist P Q ^ 2 / 2 ≤ size P ^ 2 / 2 := by
  rw [obj]; linarith [h.spread_le hq, pair_eq P Q]

/-! ## Optimizing sequences -/

lemma Simple.le_obj_chord (hp : D.Simple P) (hq : D.Simple Q) (t : I) :
    (1-(t : ℝ))*D.obj P + t*D.obj Q + (1-(t : ℝ))*t*dist P Q ^ 2/2 ≤
      D.obj (HeckeWeil.AR.chord P Q t) := by
  unfold obj
  rw [size_sq_chord]
  linarith [hp.le_spread_chord hq t]

lemma Bound.dist_sq (h : D.Bound b) (hp : D.Simple P) (hq : D.Simple Q) :
    dist P Q ^ 2 ≤ 4*(b-D.obj P + (b-D.obj Q)) := by
  have m := (hp.le_obj_chord hq halfTime).trans (h _ (hp.chord hq _))
  rw [show (halfTime : ℝ) = 1/2 by rfl] at m
  linarith

private lemma probe_spec (h : D.Finite) :
    D.Supports D.probe ∧ size D.probe ^ 2 = 2 * D.energy := by
  apply Classical.epsilon_spec (p := fun P => D.Supports P ∧ size P ^ 2 = 2 * D.energy)
  obtain ⟨z,hz,hobj⟩ := h.exists_seq
  have hc : CauchySeq z := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      (hobj.eventually_const_lt (show D.energy - ε^2/8 < D.energy by cash [sq_pos_of_pos hε]))
    exact ⟨n, fun i hi j hj =>
      lt_of_pow_lt_pow_left₀ (n := 2) hε.le (by
        linarith [hn i hi, hn j hj, h.bound.dist_sq (hz i) (hz j)])⟩

  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete hc
  have hsize := continuous_size.continuousAt.tendsto.comp hP
  refine ⟨P, fun Q hq => ?_, ?_⟩
  · -- cadd fixed test
    have hp := continuous_pair.continuousAt.tendsto.comp (hP.prodMk_nhds (tendsto_const_nhds (x := Q)))
    suffices D.spread Q ≤ pair P Q + 0 * size Q ^ 2 / 2 by simpa using this
    apply ge_of_tendsto (f := fun t => pair P Q + t * size Q ^ 2 / 2) (x := 𝓝[>] (0 : ℝ))
      (ContinuousWithinAt.tendsto (by fun_prop))
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    suffices D.energy + t * D.spread Q ≤ D.energy + t * pair P Q + (t * size Q)^2/2 by cash
    apply le_of_tendsto_of_tendsto' (hobj.add_const _)
      (((hp.const_mul t).const_add _).add_const _)
    intro n
    change D.obj (z n) + _ ≤ D.energy + t * pair (z n) Q + _
    have u := h.bound _ ((hz n).cadd (hq.dil t))
    rw [obj, size_sq_cadd, size_dil ht.le, pair_dil_right ht.le] at u
    rw [obj, ← spread_dil _ _ ht.le]
    linarith [(hz n).le_spread_cadd (hq.dil t)]
  · let c := √(2*D.energy)
    have hs : c ^ 2 = 2 * D.energy := Real.sq_sqrt (by linarith [h.energy_nonneg])

    have hh : D.energy ≤ c * size P - size P ^ 2 / 2 :=
      le_of_tendsto_of_tendsto' hobj
        ((hsize.const_mul _).sub ((hsize.pow 2).div_const 2))
        (fun n => sub_le_sub (h.growth _ (hz n)) le_rfl)
    have e : (size P - c)^2 = 0 := by linarith [sq_nonneg (size P - c)]
    rwa [sub_eq_zero.mp (sq_eq_zero_iff.mp e)]

lemma Finite.supports (h : D.Finite) : D.Supports D.probe := (probe_spec h).1

lemma Finite.size_sq (h : D.Finite) : size D.probe ^ 2 = 2 * D.energy := (probe_spec h).2

lemma Finite.len_probe (h : D.Finite) : len D.probe = D.d ⊤ := h.supports.len_eq

lemma finite_iff_supports : D.Finite ↔ ∃ P, D.Supports P :=
  ⟨fun h => ⟨_, h.supports⟩, by rintro ⟨_,h⟩; exact h.finite⟩

lemma Finite.gap (h : D.Finite) (hp : D.Regular P) :
    D.obj P + dist D.probe P ^ 2 / 2 ≤ D.energy := by
  linarith [h.supports.gap hp, h.size_sq]

lemma Finite.obj_le (h : D.Finite) (hp : D.Regular P) : D.obj P ≤ D.energy := by
  linarith [h.gap hp, sq_nonneg (dist D.probe P)]

lemma Bound.obj_le (h : D.Bound b) (hp : D.Regular P) : D.obj P ≤ b :=
  (h.finite.obj_le hp).trans h.energy_le

lemma Growth.size_le (h : D.Growth b) (hb : 0 ≤ b) : size D.probe ≤ b := by
  nlinarith [h.finite.size_sq, h.bound.energy_le]

lemma Growth.spread_le (h : D.Growth b) (hb : 0 ≤ b) (hp : D.Regular P) :
    D.spread P ≤ b * size P :=
  (h.finite.supports.spread_le hp).trans ((pair_le ..).trans
    (mul_le_mul_of_nonneg_right (h.size_le hb) (size_nonneg _)))

lemma Finite.dist_le (h : D.Finite) (hp : D.Regular P) :
    dist D.probe P ≤ √(2 * (D.energy-D.obj P)) :=
  Real.le_sqrt_of_sq_le (by linarith [h.gap hp])

lemma Finite.approx (h : D.Finite) (hp : D.Regular P) (hq : D.Regular Q)
    {ε : ℝ} (hε : D.energy ≤ D.obj P + ε) :
    D.spread Q ≤ pair P Q + √(2 * ε) * size Q := by
  calc
    _ ≤ pair D.probe Q := h.supports.spread_le hq
    _ ≤ pair P Q + dist D.probe P * size Q := by
      linarith [(abs_le.mp (abs_pair_sub_left D.probe P Q)).2]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((h.dist_le hp).trans (Real.sqrt_le_sqrt (by linarith))) (size_nonneg _))

lemma Finite.tendsto_probe (h : D.Finite) {ι : Type*} {l : Filter ι} {f : ι → F L}
    (hr : ∀ᶠ i in l, D.Regular (f i)) (hm : Tendsto (fun i => D.obj (f i)) l (𝓝 D.energy)) :
    Tendsto f l (𝓝 D.probe) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hr.mono fun i hi => (dist_comm (f i) D.probe).trans_le (h.dist_le hi))
  simpa using ((hm.const_sub D.energy).const_mul 2).sqrt

lemma Finite.approx_probe (h : D.Finite) :
    ∃ f : ℕ → F L, (∀ n, D.Simple (f n)) ∧ Tendsto f atTop (𝓝 D.probe) ∧
      Tendsto (fun n => D.spread (f n)) atTop (𝓝 (size D.probe ^ 2)) := by
  obtain ⟨f,hf,hm⟩ := h.exists_seq
  have ht := h.tendsto_probe (.of_forall fun n => (hf n).regular) hm

  refine ⟨f,hf,ht,?_⟩
  rw [show size D.probe ^ 2 = D.energy + size D.probe ^ 2 / 2 by linarith [h.size_sq]]
  simpa [obj, Function.comp_def] using
    hm.add (((continuous_size.continuousAt.tendsto.comp ht).pow 2).div_const 2)

lemma Supports.pair_probe (h : D.Supports P) : size D.probe ^ 2 ≤ pair P D.probe := by
  obtain ⟨f,hf,ht,hs⟩ := h.finite.approx_probe
  have c : Continuous (pair P) := continuous_pair.comp (continuous_const.prodMk continuous_id)
  have ht' : Tendsto (fun n => pair P (f n)) atTop (𝓝 (pair P D.probe)) :=
    c.continuousAt.tendsto.comp ht
  exact le_of_tendsto_of_tendsto' hs ht' (fun n => h _ (hf n))

lemma Supports.dist_sq (h : D.Supports P) :
    dist P D.probe ^ 2 ≤ size P ^ 2 - 2 * D.energy := by
  linarith [h.pair_probe, h.finite.size_sq, pair_eq P D.probe]

lemma Supports.eq_probe (h : D.Supports P) (hs : size P ^ 2 ≤ 2 * D.energy) : P = D.probe :=
  eq_of_pair (hs.trans ((h.finite.size_sq).symm.trans_le h.pair_probe)) h.pair_probe

lemma Maximizer.obj_eq (h : D.Maximizer P) : D.obj P = D.energy :=
  le_antisymm (h.finite.obj_le h.regular) h.bound.energy_le

lemma Maximizer.eq_probe (h : D.Maximizer P) : P = D.probe := by
  have e := h.finite.dist_le h.regular
  simpa [h.obj_eq, eq_comm] using e

lemma Maximizer.size_sq (h : D.Maximizer P) : size P ^ 2 = 2 * D.energy := by
  rw [h.eq_probe, h.finite.size_sq]

lemma Maximizer.supports (h : D.Maximizer P) : D.Supports P := by
  rw [h.eq_probe]; exact h.finite.supports

lemma Maximizer.spread_eq (h : D.Maximizer P) : D.spread P = size P ^ 2 := by
  have e := h.obj_eq
  rw [obj] at e
  linarith [h.size_sq]

lemma Supports.maximizer (h : D.Supports P) (hp : D.Regular P) (he : size P ^ 2 ≤ D.spread P) :
    D.Maximizer P :=
  ⟨hp, by rw [obj]; exact fun _ hq => (h.bound _ hq).trans (by linarith)⟩

lemma Maximizer.d_tight (h : D.Maximizer P) :
    ∀ᵐ t ∂volume, D.d (cut P t) = pair P (indic (cut P t)) :=
  (h.supports.tight_iff h.regular).mp (by rw [h.spread_eq, pair_self])

/-! ## Transfer -/

section mono

variable {E : Degree L}

lemma Supports.of_le (h : E.Supports P)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x) :
    D.Supports P :=
  supports_iff.mpr ⟨h.len_eq.trans ht.symm,
    fun _ hx => (hm _ hx).2.trans (h.d_le (hm _ hx).1)⟩

lemma Bound.of_le (h : E.Bound b)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x) :
    D.Bound b := by

  intro P hp
  exact ((h.finite.supports.of_le ht hm).bound _ hp).trans (by
    rw [h.finite.size_sq]
    linarith [h.energy_le])

lemma Finite.of_le (h : E.Finite)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x) :
    D.Finite := (h.bound.of_le ht hm).finite

lemma Finite.energy_le (h : E.Finite)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x) :
    D.energy ≤ E.energy := (h.bound.of_le ht hm).energy_le

lemma Finite.probe_dist_sq (h : E.Finite)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x) :
    dist E.probe D.probe ^ 2 ≤ 2 * (E.energy-D.energy) := by
  linarith [(h.supports.of_le ht hm).dist_sq, h.size_sq]

lemma Finite.probe_eq (h : E.Finite)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x ∧ D.d x ≤ E.d x)
    (he : E.energy ≤ D.energy) :
    D.probe = E.probe :=
  ((h.supports.of_le ht hm).eq_probe (by rw [h.size_sq]; linarith)).symm

lemma Regular.spread_mono (hp : D.Regular P) (hq : E.Regular P)
    (ht : D.d ⊤ = E.d ⊤) (hm : ∀ x, D.reg x → E.reg x → D.d x ≤ E.d x) :
    D.spread P ≤ E.spread P := by

  apply integral_mono_ae hp.int hq.int
  filter_upwards [hp.reg, hq.reg] with t h k
  rw [layer, layer, ht]
  exact sub_le_sub (hm _ h k) le_rfl

end mono

end OAI.NumberTheory.BSD.Degree
