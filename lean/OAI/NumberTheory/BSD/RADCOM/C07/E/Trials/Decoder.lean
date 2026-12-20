module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Recovery
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Trial decoding

Phase masks are complemented accessible events; this yields
projectors. Prove calibration from the quadratic inequality for all
such masks. Packages the Decoder service.
-/

open MeasureTheory Set Filter
open scoped Topology Quaternion RealInnerProductSpace

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet OAI.NumberTheory.HeckeWeil.AR Decode

namespace Cell.Good

variable {C : Sheet} [C.Length] {c : Cell C} (h : c.Good)
variable {M N : Set Zraw}
include h

section projectors

variable [C.Complete]

lemma mask_union (m : MeasurableSet M) (n : MeasurableSet N) :
    c.mask (M ∪ N) = c.mask M ⊓ c.mask N :=
  h.cut_union (h.access_mask m) (h.access_mask n)

lemma mask_inter (m : MeasurableSet M) (n : MeasurableSet N) :
    c.mask (M ∩ N) = c.mask M ⊔ c.mask N :=
  h.cut_inter (h.access_mask m) (h.access_mask n)

lemma proj (m : MeasurableSet M) :
    (c.proj M).ProjOn c.host (c.mask Mᶜ) ∧ (c.proj M).ker = c.mask M := by
  have d : Disjoint (c.mask Mᶜ) (c.mask M) := by
    rw [disjoint_iff, ← h.mask_union m.compl m, compl_union_self]
    exact h.cut_univ
  have s := h.mask_inter m.compl m
  rw [compl_inter_self, show c.mask ∅ = _ from h.cut_empty] at s
  have p := Ob.projOn_project d s.symm
  apply Classical.epsilon_spec (p := fun a : {a : C.Arr // a :ₒ c.host ⟶ c.host} =>
    a.1.ProjOn c.host (c.mask Mᶜ) ∧ a.1.ker = c.mask M)
  exact ⟨⟨_, p.toOn⟩, p, Ob.ker_project d s.symm⟩

lemma proj_univ : c.proj univ = c.host.id := by
  obtain ⟨p, -⟩ := h.proj MeasurableSet.univ
  apply p.toProj.uniq c.host.projOn_id.toProj
  · rw [p.im, compl_univ, show c.mask ∅ = _ from h.cut_empty]
    simp
  · simp

lemma proj_compl (m : MeasurableSet M) :
    c.proj Mᶜ = c.host.id - c.proj M := by
  obtain ⟨p, k⟩ := h.proj m
  obtain ⟨q, l⟩ := h.proj m.compl
  have e : c.proj Mᶜ = (c.proj M).rest :=
    q.toProj.uniq p.toProj.rest
      (by rw [p.toProj.im_rest, k, q.im, compl_compl])
      (by rw [p.toProj.ker_rest, p.im, l])
  rw [e, Arr.rest, p.src]

lemma map_cut (m : MeasurableSet M) {X} (hx : c.Access X) :
    (c.proj M).map (c.cut X) ≤ c.cut X := by
  obtain ⟨p, k⟩ := h.proj m
  rw [p.toProj.stable_iff (h.cut_le hx), p.im, k, mask, mask,
    ← h.cut_union hx (h.access_mask m.compl), ← h.cut_union hx (h.access_mask m),
    ← h.cut_inter (c.seeds.union hx (h.access_mask m.compl))
      (c.seeds.union hx (h.access_mask m)), ← union_inter_distrib_left]
  rw [show c.maskEvent Mᶜ = (c.maskEvent M)ᶜ from rfl, compl_inter_self, union_empty]

public lemma comap_cut (m : MeasurableSet M) {X} (hx : c.Access X) :
    (c.proj M).comap (c.cut X) = c.cut (c.maskEvent M ∩ X) := by
  obtain ⟨p, k⟩ := h.proj m
  rw [h.cut_inter (h.access_mask m) hx]
  have e := (c.proj M).comap_map (c.cut X)
  rw [p.toProj.map_eq_inf (h.map_cut m hx), Arr.comap_inf, Arr.comap_im,
    inf_eq_left.mpr (Arr.comap_le_full ..), k, p.src,
    inf_eq_left.mpr (h.cut_le hx)] at e
  exact e

lemma proj_inter (m : MeasurableSet M) (n : MeasurableSet N) :
    c.proj (M ∩ N) = c.proj M ⊚ c.proj N := by
  obtain ⟨p, k⟩ := h.proj m
  obtain ⟨q, -⟩ := h.proj n
  obtain ⟨r, l⟩ := h.proj (m.inter n)
  have pq := p.comp q (h.map_cut m (h.access_mask n.compl))
  apply r.toProj.uniq pq.toProj
  · rw [pq.im, r.im, compl_inter, h.mask_union m.compl n.compl]
  · rw [Arr.ker_comp (q.tgt.trans p.src.symm), k, l, mask,
      h.comap_cut n (h.access_mask m), inter_comm M N]
    exact le_rfl

end projectors

lemma rv_label : RV c.model.label :=
  (h.laws.coord_rv.pair h.laws.rv_g).comp
    (g := fun p => ((p.1.1, p.2), p.1.2)) (by fun_prop)

public lemma label_law : MeasurePreserving c.model.label c.μ c.law := ⟨h.rv_label.meas, rfl⟩

lemma finite_law : IsFiniteMeasure c.law := by
  have := h.finite
  unfold law
  infer_instance

lemma bounded : ∃ K : Set Sample, IsCompact K ∧ ∀ᵐ s ∂c.law, s ∈ K :=
  let ⟨_,k,r⟩ := h.rv_label.compact
  ⟨_,k,(ae_map_iff h.rv_label.meas.aemeasurable k.measurableSet).mpr (.of_forall r)⟩

omit h in
@[local fun_prop] private lemma base_cont : Continuous base := by unfold base; fun_prop

lemma base_law : MeasurePreserving base c.law (volume.restrict (rect c.box)) :=
  ⟨base_cont.measurable, by
    rw [law, Measure.map_map base_cont.measurable h.rv_label.meas]
    exact h.laws.coord_law.map_eq⟩

variable [C.Complete]

lemma len_proj (m : MeasurableSet M) :
    len (c.proj M) = c.ρ * c.law.real (Prod.fst ⁻¹' M) := by
  rw [← h.label_law.measureReal_preimage (measurable_fst m).nullMeasurableSet]
  change _ = _ * c.μ.real (c.maskEvent M)
  rw [← h.mass_cut (h.access_mask m), mass, mul_div_cancel₀ _ h.ρ_pos.ne', eq_sub_iff_add_eq]
  obtain ⟨p,k⟩ := h.proj m
  simpa only [k, p.src, mask] using (c.proj M).len_add_ker

lemma mass_mask (m : MeasurableSet M) (e) :
    c.mass (c.mask M ⊔ c.kern e) = c.μ.real (c.maskEvent M ∩ event e) := by
  rw [mask, ← h.cut_event e, ← h.cut_inter (h.access_mask m) (c.access_event e),
    h.mass_cut (c.seeds.inter (h.access_mask m) (c.access_event e))]

lemma mass_clock (m : MeasurableSet M) {A} (ha : A ≤ c.box) :
    c.mass (c.mask M ⊔ c.clk A) =
      c.law.real ((Prod.fst ⁻¹' M) ∩ base ⁻¹' rect A) := by
  rw [← h.label_law.measureReal_preimage
    ((measurable_fst m).inter (base_cont.measurable (measurable_rect _))).nullMeasurableSet]
  exact (h.mass_mask m (clock A)).trans
    (measureReal_congr (EventuallyEqSet.inter (.refl ..) (h.laws.coord_ae ha).symm))

omit h in
private lemma int_dot {μ : Measure Ω} {f : Ω → ℍ} (i : Integrable f μ) (q : ℍ) :
    ⟪q,∫ ω, f ω ∂μ⟫ = ∫ ω, ⟪q, f ω⟫ ∂μ :=
  ((innerSL ℝ q).integral_comp_comm i).symm

lemma response_eq (m : MeasurableSet M) (t) :
    c.response t M = ∫ ω in c.maskEvent M, c.V t ω ∂c.μ := by
  have := h.finite
  nth_rw 1 [← recompose (∫ ω in c.maskEvent M, c.V t ω ∂c.μ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int_dot (rv_V c t).int, integral_V]
  rw [← funext (fun s => h.mass_mask m (success t i s))]
  rfl

section
omit h

/--
Localize the quadratic inequality to a continuous quaternion parameter.
If one choice saturates in total, all first variations there vanish even
after restricting to any mask.
-/
private lemma saturate {μ : Measure Ω} [IsFiniteMeasure μ]
    {z : Ω → Zraw} {a b : Ω → ℝ} {v : Ω → ℍ}
    (hz : RV z) (ha : RV a) (hb : RV b) (hv : RV v)
    (pos : ∀ (q : ℍ) (M : Set Zraw), MeasurableSet M →
      0 ≤ (∫ ω in z ⁻¹' M, a ω ∂μ) - 2 * ⟪q, ∫ ω in z ⁻¹' M, v ω ∂μ⟫ +
        (∫ ω in z ⁻¹' M, b ω ∂μ) * ‖q‖^2)
    {s : Zraw → ℍ} (hs : Continuous s)
    (mom : (∫ ω, ⟪s (z ω), v ω⟫ ∂μ) = ∫ ω, a ω ∂μ)
    (sq : (∫ ω, b ω * ‖s (z ω)‖^2 ∂μ) = ∫ ω, a ω ∂μ)
    (m : MeasurableSet M) :
    (∫ ω in z ⁻¹' M, v ω ∂μ) = (∫ ω in z ⁻¹' M, b ω • s (z ω) ∂μ) ∧
      (∫ ω in z ⁻¹' M, b ω * ‖s (z ω)‖^2 ∂μ) = ∫ ω in z ⁻¹' M, a ω ∂μ := by
  let F (q : Zraw → ℍ) ω := a ω - 2 * ⟪q (z ω), v ω⟫ + b ω * ‖q (z ω)‖^2
  have good {q : Zraw → ℍ} (hq : Continuous q) {E} (he : MeasurableSet E) :
      0 ≤ ∫ ω in z ⁻¹' E, F q ω ∂μ := by
    apply localize hz (ha.pair (hb.pair hv))
      (fun x => x.2.1 - 2 * ⟪q x.1,x.2.2.2⟫ + x.2.2.1 * ‖q x.1‖^2) (by fun_prop) _ he
    intro x N hn
    dsimp
    rw [integral_add, integral_sub, integral_const_mul, integral_mul_const, ← int_dot hv.int]
    · exact pos _ _ hn
    all_goals exact RV.int (by fun_prop)
  have fs : RV (F s) := by unfold F; fun_prop
  have eq (ν : Measure Ω) [IsFiniteMeasure ν] :
      (∫ ω, F s ω ∂ν) = (∫ ω, a ω ∂ν) - 2 * (∫ ω, ⟪s (z ω), v ω⟫ ∂ν) +
        ∫ ω, b ω * ‖s (z ω)‖^2 ∂ν := by
    unfold F
    rw [integral_add, integral_sub, integral_const_mul]
    all_goals exact RV.int (by fun_prop)
  have zero : (∫ ω in z ⁻¹' M, F s ω ∂μ) = 0 := by
    have e := integral_add_compl (hz.meas m) (fs.int (μ := μ))
    rw [eq μ, sq, mom, ← preimage_compl] at e
    linarith only [e, good hs m, good hs m.compl]

  have variation {q : Zraw → ℍ} (hq : Continuous q) :
      (∫ ω in z ⁻¹' M, ⟪q (z ω), v ω⟫ ∂μ) =
        ∫ ω in z ⁻¹' M, ⟪q (z ω), b ω • s (z ω)⟫ ∂μ := by
    let slope ω := 2 * (⟪q (z ω), b ω • s (z ω)⟫ - ⟪q (z ω), v ω⟫)
    have slopeRV : RV slope := by unfold slope; fun_prop
    have disc : discrim (∫ ω in z ⁻¹' M, b ω * ‖q (z ω)‖^2 ∂μ)
        (∫ ω in z ⁻¹' M, slope ω ∂μ) 0 ≤ 0 := by
      apply discrim_le_zero
      intro x
      have h := good (q := fun z => s z + x • q z) (by fun_prop) m
      have f ω : F (fun z => s z + x • q z) ω =
          b ω * ‖q (z ω)‖^2 * (x*x) + slope ω * x + F s ω := by
        unfold F slope
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_add_sq_real,
          real_inner_smul_right, real_inner_comm (s _), norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
        ring
      simp_rw [f] at h
      rw [integral_add, integral_add, integral_mul_const, integral_mul_const, zero] at h
      · exact h
      all_goals exact RV.int (by fun_prop)
    simp [discrim] at disc
    unfold slope at disc
    rw [integral_const_mul, integral_sub] at disc
    · linarith only [disc]
    all_goals exact RV.int (by fun_prop)

  constructor
  · apply ext_inner_left ℝ
    intro q
    rw [int_dot hv.int, int_dot (RV.int (by fun_prop))]
    exact variation continuous_const
  · rw [eq, variation hs] at zero
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at zero
    linarith only [zero]

end

variable {t} (ht : c.Legal t) (hp : c.PSD t)

omit h in
private def A (t : Trial) (x : ℝ × ℝ) := Real.exp x.1 * D t.e t.l x

omit h in
@[local fun_prop] private lemma cont_A (t) : Continuous (A t) := by unfold A; fun_prop

omit [C.Complete] in
private lemma intLaw {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : MeasurableSet M) {f : Sample → E} (hf : Continuous f) :
    (∫ s in Prod.fst ⁻¹' M, f s ∂c.law) = ∫ ω in c.maskEvent M, f (c.model.label ω) ∂c.μ :=
  setIntegral_map (measurable_fst m) hf.measurable.aestronglyMeasurable
    h.rv_label.meas.aemeasurable

include ht hp

lemma saturated (m : MeasurableSet M) :
    c.response t M = (∫ s in Prod.fst ⁻¹' M, d t.e t.l (base s) • s.1.2 ∂c.law) ∧
      (∫ ω in c.maskEvent M, A t (c.model.coord ω) * ‖c.model.g ω‖^2 ∂c.μ) =
        ∫ ω in c.maskEvent M, A t (c.model.coord ω) ∂c.μ := by
  have := h.finite
  let z ω := (c.model.label ω).1
  let s (x : Zraw) := Real.sqrt (Real.exp x.1) • x.2
  let a ω := A t (c.model.coord ω)
  let b ω := D t.e t.l (c.model.coord ω)

  have sq ω : b ω * ‖s (z ω)‖^2 = a ω * ‖c.model.g ω‖^2 := by
    unfold a b A s z Model.label; dsimp
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨e,f⟩ := saturate (μ := c.μ) (a := a) (b := b) (s := s) (z := z)
    (h.rv_label.comp continuous_fst) (h.laws.coord_rv.comp (cont_A t))
    (h.laws.coord_rv.comp (by fun_prop)) (rv_V c t)
    (fun q N n => by
      have i := hp n 1 q
      rw [h.response_eq n, one_pow, mul_one, mul_one, h.intLaw n (by fun_prop),
        h.intLaw n (by fun_prop)] at i
      exact i)
    (by unfold s; fun_prop)
    (by
      unfold s z Model.label; dsimp
      simp_rw [real_inner_smul_left]
      rw [Cell.μ, h.laws.mixed ht (r := fun x => Real.sqrt (Real.exp x.1)) (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      dsimp [d, a, A]
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)])
    (by simp_rw [sq]; exact h.laws.second (cont_A t)) m
  simp_rw [sq] at f
  rw [h.response_eq m, h.intLaw m (by fun_prop)]
  refine ⟨e.trans (integral_congr_ae (.of_forall fun ω => ?_)), f⟩
  dsimp [s, z, b, d, Model.label, base]
  rw [smul_smul, mul_comm]

lemma unit (he : t.l * c.box.h < t.e) : ∀ᵐ s ∂c.law, ‖s.1.2‖ = 1 := by
  apply (ae_map_iff h.rv_label.meas.aemeasurable
    (measurableSet_eq_fun measurable_fst.snd.norm measurable_const)).mpr
  change ∀ᵐ ω ∂c.μ, ‖c.model.g ω‖ = 1
  have := h.finite
  let a ω := A t (c.model.coord ω)
  let b ω := a ω * ‖c.model.g ω‖^2
  have pos ω : 0 < a ω := by
    apply mul_pos (Real.exp_pos _) (D_pos ?_)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.laws.coord_mem ω).2.2
      (c.box.nuHi_pos.le.trans ht.slope)) he
  have ha : RV a := h.laws.coord_rv.comp (cont_A t)
  have hb : RV b := (ha.pair h.laws.rv_g).comp (g := fun x => x.1 * ‖x.2‖^2) (by fun_prop)
  let M : Set Zraw := {x | 1 ≤ ‖x.2‖^2}
  have m : MeasurableSet M := measurableSet_le measurable_const (by fun_prop)
  have me := (h.access_mask m).meas
  have e : (fun ω => b ω - a ω) =ᵐ[c.μ.restrict (c.maskEvent M)] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (hb.int.sub ha.int)).mp ?_
    · apply (ae_restrict_iff' me).mpr
      exact .of_forall fun ω hω => sub_nonneg.mpr (le_mul_of_one_le_right (pos ω).le hω)
    · simp only [Pi.sub_apply, integral_sub hb.int ha.int]
      exact sub_eq_zero.mpr (h.saturated ht hp m).2

  have e' : (fun ω => a ω - b ω) =ᵐ[c.μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (ha.int.sub hb.int)).mp ?_
    · filter_upwards [(ae_restrict_iff' me).mp e] with ω hω
      apply sub_nonneg.mpr
      rcases le_total 1 (‖c.model.g ω‖^2) with k|k
      · exact (sub_eq_zero.mp (hω k)).le
      · exact mul_le_of_le_one_right (pos ω).le k
    · simp only [Pi.sub_apply, integral_sub ha.int hb.int]
      exact sub_eq_zero.mpr (h.laws.second (cont_A t)).symm
  filter_upwards [e'] with ω hω
  have s : ‖c.model.g ω‖^2 = 1 := by
    apply mul_left_cancel₀ (pos ω).ne'
    rw [mul_one]; exact (sub_eq_zero.mp hω).symm
  nlinarith only [s, norm_nonneg (c.model.g ω)]

end Cell.Good

public theorem provideDecoder : Decoder where
  decoded h := {
    proj_spec := fun m => (h.proj m).1
    ker_proj := fun m => (h.proj m).2
    proj_univ := h.proj_univ
    proj_compl := h.proj_compl
    proj_inter := h.proj_inter
    map_kern := fun m e => by
      rw [← h.cut_event e]
      exact h.map_cut m (Cell.access_event ..)
    finite := h.finite_law
    bounded := h.bounded
    base_law := h.base_law
    len_proj := h.len_proj
    mass_clock := h.mass_clock
    mask_limit := fun m => h.closure_cut (h.access_mask m)
    calibration := fun t p _ m => (h.saturated t p m).1
    unit := h.unit
  }
  simultaneous h h' _ _ _ m := m.simultaneous h h'

end OAI.NumberTheory.BSD.RADCOM.Trials
