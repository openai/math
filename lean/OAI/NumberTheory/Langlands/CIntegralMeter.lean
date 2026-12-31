module

import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.VelocityChip
public import OAI.NumberTheory.Langlands.CForm.Chip
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.LForm.IntegralMeter
public import OAI.NumberTheory.Langlands.MeterScore

/-!
# Integrality and advance for meters on completed forms
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.Langlands
open scoped Ac
open EBT Set _root_.Filter

variable [GenericKit.{u}] [VelocityKit.{u}] {C : Ac.{u}} [Abel C]
variable [TauDepth C] [Measured C] [LengthComplete C] {P : FG C}

namespace CForm

open Geometry.Langlands

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {x y : CForm P} {m : Meter (Sb P) S}

/-- Integrality in the completion. -/
def IntegralMeter (x : CForm P) (m : Meter (Sb P) S) : Prop :=
  ∀ a, Integral x x (m.proj a)

omit [VelocityKit.{u}] in
theorem integralMeter_mk {X : LForm P} :
    IntegralMeter (Finish.mk X) m ↔ X.IntegralMeter m :=
  forall_congr' (fun _ => integral_mk ..)

/-- The meter is integral throughout advance by a score split by the meter. -/
theorem IntegralMeter.advance_of_splits (hx : IntegralMeter x m) {F : Score2 (Sb P)}
    (h : ∀ t, m.Splits (F.ge t)) :
    IntegralMeter (advance x F) m := by
  intro a
  exact (hx a).advance (fun t => (h t).proj_sends a)

variable {a : Set S} {F : Score2 (Sb P)} {s : ℝ}

/-- Plateau to a point. -/
theorem IntegralMeter.to_advance (hx : IntegralMeter x m) (h : m.cell a ≤ F.ge s) :
    Integral (eshift x s) (advance x F) (m.proj a) :=
  ((integral_eshift s).mpr (hx a)).to_advance (by rwa [Meter.proj_range])

/-- Plateau from a point. -/
theorem IntegralMeter.from_advance (hx : IntegralMeter x m) (ha : MeasurableSet a)
    (h : F.gt s ≤ m.cell aᶜ) :
    Integral (advance x F) (eshift x s) (m.proj a) :=
  ((integral_eshift s).mpr (hx a)).from_advance (by rwa [Meter.proj_ker _ ha])

omit [VelocityKit.{u}] in
private theorem proj_morph (m : Meter (Sb P) S) {a : Set S} (ha : MeasurableSet a) :
    m.proj aᶜ ≫ₐ (m.cell a).proj = (m.cell a).proj := by
  have : m.proj a ≫ₐ (m.cell a).proj = 0 := by
    rw [← Mor.range_le_ker_iff, Meter.proj_range, Sb.ker_proj]
  rw [m.proj_compl ha, Mor.sub_seq, Mor.aid_seq, this, sub_zero]

/-- Cancellation by the opposite reading. -/
theorem IntegralMeter.cancel {m : Meter (Sb P) ℝ} (hx : IntegralMeter x m)
    {F G : Score2 (Sb P)} (hf : F.toScore = m.score) (hg : G.toScore = m.negScore) :
    advance (advance x F) G = x := by
  apply le_antisymm
  · rw [advance_le]
    intro t
    rw [hg, Meter.ge_negScore, le_restrict]
    have h := hx.from_advance (F := F) (s := -t) (a := Iic (-t))
      measurableSet_Iic (by rw [hf, Meter.gt_score, compl_Iic])
    have h' := (integral_eshift t).mpr h
    rw [eshift_add, neg_add_cancel, eshift_zero] at h'
    simpa using (integral_restrict_self (m.cell (Iic (-t))).incl_monic _).seq h'
  · rw [le_advance]
    intro t
    rw [hg, Meter.gt_negScore, project_le]
    have h := hx.to_advance (F := F) (s := -t) (a := (Iio (-t))ᶜ)
      (by rw [hf, Meter.ge_score, compl_Iio])
    have h' := (integral_eshift t).mpr h
    rw [eshift_add, neg_add_cancel, eshift_zero] at h'
    have k := h'.seq (integral_project_self (m.cell (Iio (-t))).proj_epic _)
    rwa [proj_morph m measurableSet_Iio] at k

end CForm

open Topology

omit [GenericKit.{u}] [VelocityKit.{u}] in
private theorem tendsto_scaled_ind
    {D : Type*} [CompleteLattice D] [Ranked D] [CutOK D]
    {ι : Type*} {f : ι → D} {l : Filter ι} {x : D} {t : ℝ} (ht : 0 ≤ t) :
    letI := Ranked.metricSpace D
    Tendsto f l (𝓝 x) →
    Tendsto (fun n => (Score2.ind (f n)).scale t) l (𝓝 ((Score2.ind x).scale t)) := by
  let := Ranked.metricSpace D
  have hd (a b : D) :
      dist ((Score2.ind a).scale t) ((Score2.ind b).scale t) = t * Real.sqrt (dist a b) := by
    rw [Score2.dist_eq, Score2.toScore_scale, Score2.toScore_scale, Score.d2_scale _ _ ht]
    congr 1
    rw [← Real.sqrt_sq (Score.d2_nonneg _ _),
      Score.d2_sq (Score2.ind a).l2 (Score2.ind b).l2,
      dist_eq_rdist, Score2.toScore_ind, Score2.toScore_ind,
      Score.ind_pair_ind, Score.ind_pair_ind, Score.ind_pair_ind, inf_idem, inf_idem]
    unfold rdist gap
    rw [inf_comm b a]
    congr 1
    ring
  intro h
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  simp_rw [hd]
  simpa using h.sqrt.const_mul t

namespace CForm

theorem tendsto_chip (x : CForm P) {ι : Type*} {l : Filter ι} {f : ι → Sb P} {U}
    {t : ℝ} (ht : 0 ≤ t) :
    letI := Ranked.metricSpace (Sb P)
    Tendsto f l (𝓝 U) →
    Tendsto (fun n => chip x (f n) t) l (𝓝 (chip x U t)) := by
  let := Ranked.metricSpace (Sb P)
  intro h
  simp_rw [← advance_ind _ _ ht]
  exact (continuous_advance (continuous_const (y := x)) continuous_id).continuousAt.tendsto.comp
    (tendsto_scaled_ind ht h)

variable {S : Type*} [MeasurableSpace S]
variable (m : Meter (Sb P) S) {a : Set S}

private theorem proj_chip {x : CForm P}
    (h : Integral x x (m.proj a)) {t : ℝ} (ht : 0 ≤ t) :
    Integral (eshift x t) (chip x (m.cell a) t) (m.proj a) := by
  rw [← advance_ind _ _ ht]
  apply ((integral_eshift t).mpr h).to_advance
  rw [Meter.proj_range]
  rcases ht.eq_or_lt with e|e
  · subst t
    simp
    change _ ≤ (Score.constant 0).ge _
    simp
  · simp [Score.ge_scale _ e, div_self e.ne', not_le_of_gt zero_lt_one]

open Geometry.Langlands.Finish

private theorem chip_bound {X Y : LForm P} {t : ℝ} (ht : 0 ≤ t) {U : Sb P}
    (h : X.restrict U.incl_monic ≤ Y.restrict U.incl_monic) :
    chip (mk X) U t ≤ eshift (mk ((Y ⊓ X) ⊔ X.shift (-t))) t := by
  rw [← advance_ind _ _ ht, advance_chip_le _ ht, restrict_eshift, eshift_le_eshift]
  constructor
  · rw [← eshift_le_eshift _ _ (-t), eshift_add, add_neg_cancel, eshift_zero,
      eshift_mk, mk_le]
    exact le_sup_right
  · refine le_trans ?_ (mono_restrict _ ((mk_le (Y ⊓ X) _).mpr le_sup_left))
    rw [← inf_mk, restrict_inf, restrict_mk, restrict_mk, le_inf_iff, mk_le]
    exact ⟨h, le_rfl⟩

/-- Two complementary chips test integrality. -/
theorem proj_iff_chip {X : LForm P} (ha : MeasurableSet a) :
    X.Integral X (m.proj a) ↔
      ∀ t : ℝ, 0 ≤ t → eshift (mk X) t ≤
        chip (mk X) (m.cell a) t ⊔ chip (mk X) (m.cell aᶜ) t := by
  constructor
  · intro h t ht
    have h₁ := proj_chip m ((integral_mk ..).mpr h) ht
    have h₂ := proj_chip m ((integral_mk ..).mpr (LForm.integral_compl m ha h)) ht
    rw [← integral_aid]
    simpa [m.proj_compl ha] using
      (h₂.mono le_rfl le_sup_right).add (h₁.mono le_rfl le_sup_left)
  · intro h
    rw [LForm.integral_proj_iff_glue m ha]
    intro Y h₁ h₂
    apply inf_eq_right.mp
    apply LForm.nakayama inf_le_right
    intro t ht
    rw [← mk_le, ← eshift_le_eshift _ _ t]
    exact (h t ht).trans (sup_le (chip_bound ht h₁) (chip_bound ht h₂))

end CForm

namespace LForm

open MeasurableSpace

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {X : LForm P}
variable {m : Meter (Sb P) S}

theorem integralMeter_of_generateFrom {C₀ : Set (Set S)}
    (hC : generateFrom C₀ = ‹MeasurableSpace S›)
    (base : ∀ a ∈ C₀, X.Integral X (m.proj a)) :
    X.IntegralMeter m := by
  apply integralMeter_of_measurable
  refine Meter.event_induction hC (fun a => X.Integral X (m.proj a)) base ?_ ?_ ?_ ?_
  · rw [Meter.proj_empty]; exact integral_zero ..
  · exact fun _ ha => integral_compl m ha
  · intro a b ha hb h k
    rw [Meter.proj_union _ ha hb, Meter.proj_inter _ ha hb]
    exact (h.add k).sub (h.seq k)
  · intro u hu hm h
    rw [CForm.proj_iff_chip m (.iUnion hu)]
    intro t ht
    let := Ranked.metricSpace (Sb P)
    have h₁ := m.tendsto_cell_iUnion hu hm
    have h₂ := m.tendsto_cell_compl hu (.iUnion hu) h₁
    exact ge_of_tendsto' ((CForm.tendsto_chip _ ht h₁).sup_nhds
      (CForm.tendsto_chip _ ht h₂)) fun i => (CForm.proj_iff_chip m (hu i)).mp (h i) t ht

theorem integralMeter_prod {q : Meter (Sb P) (S × T)}
    (hl : X.IntegralMeter q.fst) (hr : X.IntegralMeter q.snd) :
    X.IntegralMeter q := by
  apply integralMeter_of_generateFrom Meter.generateFrom_prod_cylinders
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · rw [← q.proj_map measurable_fst ha]
    exact hl a
  · rw [← q.proj_map measurable_snd ha]
    exact hr a

theorem IntegralMeter.prod {n : Meter (Sb P) T}
    (hm : X.IntegralMeter m) (hn : X.IntegralMeter n) (h : m.Joint n) :
    X.IntegralMeter (m.prod n) :=
  integralMeter_prod (h.fst_prod.symm ▸ hm) (h.snd_prod.symm ▸ hn)

end LForm
end OAI.NumberTheory.Langlands
