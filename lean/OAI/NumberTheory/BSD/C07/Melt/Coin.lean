module

public import OAI.NumberTheory.BSD.C07.Trial.Ctx
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial
open Set MeasureTheory HeckeWeil.AR

/-- Validity of a rung in the measurement ladder (includes bare
pencil event at `none`). -/
def Dial.Legal (d : Dial) (B : Box) (e : Option ℝ) : Prop :=
  ∀ x ∈ e, d.Good B x

@[simp] lemma Dial.legal_some {d : Dial} {B : Box} {e : ℝ} :
    d.Legal B (some e) ↔ d.Good B e := by simp [Dial.Legal]

@[simp] lemma Dial.legal_none (d : Dial) (B : Box) : d.Legal B none := by simp [Dial.Legal]

def Dial.pulse (d : Dial) (e : Option ℝ) (z : ℝ × ℝ) : ℝ :=
  e.elim ((2 + 6 * (δ : ℝ) + 4 * δ^2) / 64) (d.A · z.1 z.2)

@[simp] lemma Dial.pulse_some (d : Dial) (e : ℝ) (z) :
    d.pulse (some e) z = d.A e z.1 z.2 := rfl

@[simp] lemma Dial.pulse_none (d : Dial) (z) :
    d.pulse none z = ((2 + 6 * (δ : ℝ) + 4 * δ^2) / 64) := rfl

lemma Dial.pulse_nonneg (d : Dial) (e : Option ℝ) (z) : 0 ≤ d.pulse e z := by
  have := δ_pos
  cases e with
  | none => rw [pulse_none]; positivity
  | some e =>
    rw [pulse_some, Dial.A]
    have := d.D_nonneg e z.1 z.2
    have := d.a_pos
    have := d.c_pos
    positivity

@[fun_prop] lemma Dial.pulse_continuous (d : Dial) (e : Option ℝ) :
    Continuous (d.pulse e) := by
  cases e with
  | none => exact continuous_const
  | some e =>
    have := d.a_pos
    have := d.c_pos
    change Continuous (fun z : ℝ × ℝ => d.A e z.1 z.2)
    unfold Dial.A Dial.D
    fun_prop (disch := intros; positivity)

variable {B : Box} {μ : Measure (ℝ × ℝ)}

lemma Dial.pulse_integrable (d : Dial) (e : Option ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ z ∂μ, z ∈ B.Ioc) : Integrable (d.pulse e) μ := by
  set T := Set.Icc B.band.lo B.band.hi ×ˢ Set.Icc 0 B.h
  have hμ' : ∀ᵐ z ∂μ, z ∈ T :=
    hμ.mono fun _ hz => ⟨Set.Ioc_subset_Icc_self hz.1, Set.Ioc_subset_Icc_self hz.2⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hμ']
  exact (d.pulse_continuous e).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

variable {L L' : Type*} [RankLat L] [RankLat L']

/-- Pair of readings against `w`. -/
structure Pays (B : Box) (slot : Box → L) (d : Dial) (e : Option ℝ)
    (X : Bool → L) (w : L) : Prop where
  mass : IsBoxMass B slot w (boxMass B slot w)
  sum : ∑ σ, len (w ⊓ X σ) =
    2 * ∫ z, d.pulse e z ∂boxMass B slot w

variable {slot : Box → L} {slot' : Box → L'} {w : L} {w' : L'} {r : ℝ}
  {d : Dial} {e : Option ℝ} {X : Bool → L} {X' : Bool → L'}

/-- Introduce `Pays` when the old cut is amplified. -/
lemma Pays.intro_amp (hm : IsBoxMass B slot w μ)
    (r0 : 0 ≤ r)
    (ha : ∀ b ≤ B, len (w' ⊓ slot' b) = r * len (w ⊓ slot b))
    (hs : ∑ σ, len (w' ⊓ X' σ) = 2 * r * ∫ z, d.pulse e z ∂μ) :
    Pays B slot' d e X' w' := by
  let c := r.toNNReal
  have hc : (c : ℝ) = r := Real.coe_toNNReal _ r0
  have hm' : IsBoxMass B slot' w' (c • μ) := by
    refine ⟨?_, ?_, ?_⟩
    · have := hm.finite; infer_instance
    · rw [ae_iff, Measure.smul_apply, (ae_iff.mp hm.ae), smul_zero]
    · intro b hb
      rw [measureReal_nnreal_smul_apply, hc, hm.law hb, ha b hb]
  constructor
  · rw [hm'.boxMass_eq]; exact hm'
  · rw [hm'.boxMass_eq, integral_smul_nnreal_measure, NNReal.smul_def, hc, smul_eq_mul, hs,
      mul_assoc]

variable {f : L → L'} {s : Set L}

/-- Pulse integral is modular on an old patch containing box slots. -/
lemma pays_modular (pay : ∀ w, Gen s w → Pays B slot d e X w)
    (dist : FlatSpec f s) (slots : ∀ b ≤ B, Gen s (slot b))
    {v : L} (hw : Gen s w) (hv : Gen s v) :
    (∫ z, d.pulse e z ∂boxMass B slot (w ⊓ v)) +
    (∫ z, d.pulse e z ∂boxMass B slot (w ⊔ v)) =
    (∫ z, d.pulse e z ∂boxMass B slot w) +
    (∫ z, d.pulse e z ∂boxMass B slot v) := by
  have h : boxMass B slot (w ⊓ v) + boxMass B slot (w ⊔ v) =
      boxMass B slot w + boxMass B slot v := by
    refine Box.measure_ext_real
      (ae_add_measure_iff.mpr ⟨ae_boxMass .., ae_boxMass ..⟩)
      (ae_add_measure_iff.mpr ⟨ae_boxMass .., ae_boxMass ..⟩) ?_
    intro b hb
    rw [measureReal_add_apply, measureReal_add_apply,
      (pay _ (.inf hw hv)).mass.law hb, (pay _ (.sup hw hv)).mass.law hb,
      (pay _ hw).mass.law hb, (pay _ hv).mass.law hb]
    simp_rw [inf_comm _ (slot b)]
    rw [dist.distrib (slots _ hb) hw hv,
      ← len_val (slot b ⊓ w) (slot b ⊓ v),
      inf_inf_inf_comm (slot b) w (slot b) v, inf_idem]
  rw [← integral_add_measure, ← integral_add_measure, h]
  all_goals exact d.pulse_integrable _ (ae_boxMass ..)

private lemma Pays.sum' (σ : Bool) (pay : Pays B slot d e X w) :
    len (X σ ⊓ w) + len (X (!σ) ⊓ w) =
      2 * ∫ z, d.pulse e z ∂boxMass B slot w := by
  rw [← pay.sum, Fintype.sum_bool, inf_comm _ w, inf_comm _ w]
  cases σ
  · exact add_comm ..
  · rfl

/-- Old patch includes slots. For a pair of readings paying locally and
generically, a one-sided specialization bound then suffices: we get
alignment and exact specialization. -/
lemma pays_aligned (scale : Scales f 1)
    (slots : ∀ b ≤ B, Gen s (slot b))
    (spec_slot : ∀ b ≤ B, f (slot b) = slot' b)
    (old : FlatSpec f s)
    (le : ∀ σ, f (X σ) ≤ X' σ)
    (pay : ∀ w, Gen s w → Pays B slot d e X w)
    (pay' : ∀ w, Gen s w → Pays B slot' d e X' (f w))
    (σ : Bool) :
    Aligned f s (X σ) ∧ f (X σ) = X' σ := by
  refine Aligned.of_pair scale (X (!σ)) (X' σ) (X' (!σ))
    (fun w => 2 * ∫ z, d.pulse e z ∂boxMass B slot w)
    (le _) (le _) (fun w hw => (pay _ hw).sum' σ) ?_ ?_
  · intro w hw
    have h : boxMass B slot w = boxMass B slot' (f w) := by
      apply Box.measure_ext_real (ae_boxMass ..) (ae_boxMass ..)
      intro b hb
      rw [(pay _ hw).mass.law hb, (pay' _ hw).mass.law hb, ← spec_slot _ hb,
        ← old.map_inf hw (slots _ hb), scale.len_eq, one_mul]
    rw [(pay' _ hw).sum', one_mul, h]
  · intro w v hw hv
    rw [← mul_add, ← mul_add, pays_modular pay old slots hw hv]

def Single (B : Box) (slot : Box → L) (d : Dial) (e : ℝ)
    (x : Sig → L) : Prop :=
  ∀ {b}, b ≤ B → ∀ q, ∑ σ, len (slot b ⊓ x (q,σ)) =
    2 * (total L / B.m) * ∫ z, d.A e z.1 z.2 ∂b.vol

lemma pays_single {e : ℝ} {x : Sig → L}
    (slots : ∀ b ≤ B, boxMass B slot (slot b) = ENNReal.ofReal (total L / B.m) • b.vol)
    (pay : ∀ b ≤ B, ∀ q, Pays B slot d e (fun σ => x (q,σ)) (slot b)) :
    Single B slot d e x := by
  intro b hb q
  rw [(pay _ hb q).sum, slots b hb, integral_smul_measure, ENNReal.toReal_ofReal
    (div_nonneg (total_nonneg L) B.m_pos.le), smul_eq_mul, ← mul_assoc]
  rfl

private lemma mass_pair {e : ℝ} {x : Sig → L}
    (h : Single B slot d e x)
    (m : ∀ k, IsBoxMass B slot (x k) (boxMass B slot (x k)))
    (q : Fin 4) :
    boxMass B slot (x (q,true)) + boxMass B slot (x (q,false)) =
      ENNReal.ofReal (2 * (total L / B.m)) •
      B.vol.withDensity (fun z => ENNReal.ofReal (d.pulse e z)) := by
  apply Box.measure_ext (ae_add_measure_iff.mpr ⟨ae_boxMass .., ae_boxMass ..⟩)
  · rw [ae_iff, Measure.smul_apply]
    have hae : ∀ᵐ z ∂B.vol.withDensity (fun z => ENNReal.ofReal (d.pulse e z)), z ∈ B.Ioc :=
      (ae_withDensity_iff
        (d.pulse_continuous e).measurable.ennreal_ofReal).mpr
        (B.ae_vol.mono fun _ hz _ => hz)
    rw [ae_iff.mp hae, smul_zero]
  · intro b hb
    rw [← ofReal_measureReal (by exact measure_ne_top _ _), measureReal_add_apply,
      (m _).law hb, (m _).law hb, inf_comm _ (slot b), inf_comm _ (slot b),
      ← Fintype.sum_bool (f := fun σ => len (slot b ⊓ x (q,σ))), h hb,
      ENNReal.ofReal_mul (mul_nonneg (by norm_num)
        (div_nonneg (total_nonneg L) B.m_pos.le)), Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ b.measurableSet_Ioc_box, Box.vol_restrict hb,
      ← ofReal_integral_eq_lintegral_ofReal (d.pulse_integrable (some e) b.ae_vol)
        (Filter.Eventually.of_forall (d.pulse_nonneg _))]
    rfl


lemma pair_J {d d' : Dial} {e e' : ℝ} {x y : Sig → L}
    (h : Single B slot d e x)
    (pay : ∀ k q', Pays B slot d' e' (fun σ => y (q',σ)) (x k))
    (q q' : Fin 4) :
    ∑ σ, ∑ σ', len (x (q,σ) ⊓ y (q',σ')) =
    4 * (total L / B.m) * ∫ z, d.A e z.1 z.2 * d'.A e' z.1 z.2 ∂B.vol := by
  rw [Fintype.sum_bool, (pay _ _).sum, (pay _ _).sum, ← mul_add,
    ← integral_add_measure (d'.pulse_integrable (some e') (ae_boxMass ..))
      (d'.pulse_integrable _ (ae_boxMass ..)),
    mass_pair h (fun _ => (pay _ q').mass) q,
    integral_smul_measure, ENNReal.toReal_ofReal
      (mul_nonneg (by norm_num) (div_nonneg (total_nonneg L) B.m_pos.le)),
    integral_withDensity_eq_integral_toReal_smul
      (d.pulse_continuous e).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (d.pulse_nonneg _ _), smul_eq_mul,
    Dial.pulse_some]
  ring

lemma pair_of_le {d d' : Dial} {e e' : ℝ} {x y : Sig → L}
    (h : Single B slot d e x)
    (pay : ∀ k q', Pays B slot d' e' (fun σ => y (q',σ)) (x k))
    (hm : ∃ m, PairEq d e d' e' (total L / B.m) B m ∧
      ∀ k k', m k k' ≤ len (x k ⊓ y k')) :
    PairEq d e d' e' (total L / B.m) B (fun k k' => len (x k ⊓ y k')) := by
  obtain ⟨m, hm, le⟩ := hm
  apply hm.congr_m
  rintro ⟨q,σ⟩ ⟨q',σ'⟩
  have hsum := (hm.J q q').trans (pair_J h pay q q').symm
  have hσ := (Finset.sum_eq_sum_iff_of_le
    (fun _ _ => Finset.sum_le_sum (fun _ _ => le _ _))).mp hsum σ (Finset.mem_univ _)
  exact (Finset.sum_eq_sum_iff_of_le
    (fun _ _ => le _ _)).mp hσ σ' (Finset.mem_univ _)

section Subbox

variable {b : Box} {σ : L' → L}

/-- From restriction functoriality on generators (an inequality)
and single moments, get equality. -/
lemma Single.subbox {e : ℝ} {x : Sig → L} {y : Sig → L'}
    (hb : b ≤ B)
    (mass : total L' / b.m = total L / B.m)
    (s : Single B slot d e x)
    (sb : Single b slot' d e y)
    (box : BoxLaw b slot')
    (iso : ∀ z, len (σ z) = len z)
    (le : ∀ k, σ (y k) ≤ slot b ⊓ x k)
    (k : Sig) :
    σ (y k) = slot b ⊓ x k := by
  obtain ⟨q,signBit⟩ := k
  apply eq_of_len_eq (le _)
  have hs : ∑ i : Bool, len (σ (y (q, i))) =
      ∑ i : Bool, len (slot b ⊓ x (q, i)) := by
    rw [s hb q, ← mass, ← sb (b := b) le_rfl q]
    simp_rw [box.self, top_inf_eq, iso]
  exact (Finset.sum_eq_sum_iff_of_le
    (fun _ _ => len_mono (le _))).mp hs signBit (Finset.mem_univ _)

lemma pair_of_subbox {d d' : Dial} {e e' : ℝ} {x x' : Sig → L} {y y' : Sig → L'}
    (mass : total L' / b.m = total L / B.m)
    (h : PairEq d e d' e' (total L' / b.m) b (fun k k' => len (y k ⊓ y' k')))
    (iso : ∀ z, len (σ z) = len z)
    (meet : ∀ z w, σ (z ⊓ w) = σ z ⊓ σ w)
    (link : ∀ k, σ (y k) = slot b ⊓ x k)
    (link' : ∀ k, σ (y' k) = slot b ⊓ x' k) :
    PairEq d e d' e' (total L / B.m) b
      (fun k k' => len (slot b ⊓ (x k ⊓ x' k'))) := by
  rw [← mass]
  apply h.congr_m
  intro k k'
  rw [← iso, meet, link, link', inf_inf_inf_comm, inf_idem]

end Subbox
end OAI.NumberTheory.BSD.C07.Trial
