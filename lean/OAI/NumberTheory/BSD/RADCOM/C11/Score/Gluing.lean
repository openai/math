module
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Basic
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {D : Deg C.Cut ℝ} {s : α → ℝ}

/-- Any regular cut inside the union of two disjoint events splits
into two regular cuts in the pieces. Ranks add, summed degree dominates. -/
private lemma split (h : L.Scored D s) (hd : D.Law)
    {E F U} (he : MeasurableSet E) (hf : MeasurableSet F) (dis : Disjoint E F)
    (hu : D.Reg U) (hle : U ≤ L.cut (E ∪ F)) (t) :
    D.Reg (U ⊓ L.cut E) ∧ D.Reg ((U ⊔ L.cut E) ⊓ L.cut F) ∧
    D.score t U ≤ D.score t (U ⊓ L.cut E) + D.score t ((U ⊔ L.cut E) ⊓ L.cut F) := by
  have hj := hd.sup hu (h.reg E)
  refine ⟨hd.inf hu (h.reg E), hd.inf hj (h.reg F), ?_⟩
  have a := hd.score_supermod hu (h.reg E) t
  have b := hd.score_supermod hj (h.reg F) t
  rw [sup_assoc, ← L.cut_union he hf, sup_eq_right.mpr hle] at b
  have i : Integrable (fun x => s x - t) L.law := h.integrable.sub (integrable_const t)
  have e : D.score t (L.cut (E ∪ F)) = D.score t (L.cut E) + D.score t (L.cut F) := by
    rw [h.score_cut (he.union hf), h.score_cut he, h.score_cut hf,
      setIntegral_union dis hf i.integrableOn i.integrableOn]
  linarith

private lemma glue (f : SimpleFunc α ℝ) {P : Set α → Prop}
    (h₁ : ∀ E, MeasurableSet E → ∀ z, (∀ x ∈ E, f x = z) → P E)
    (h₂ : ∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → P E → P F → P (E ∪ F)) :
    P univ := by
  suffices h : ∀ R : Finset ℝ, P (f ⁻¹' (R : Set ℝ)) by
    have e : univ = f ⁻¹' (f.range : Set ℝ) := by
      ext x
      exact iff_of_true trivial (SimpleFunc.mem_range.mpr ⟨x,rfl⟩)
    exact e.symm ▸ h f.range
  intro R
  induction R using Finset.induction with
  | empty =>
    rw [Finset.coe_empty, preimage_empty]
    exact h₁ ∅ MeasurableSet.empty 0 (by simp)
  | @insert z R hz ih =>
    rw [Finset.coe_insert, ← singleton_union, preimage_union]
    exact h₂ _ _ (f.measurableSet_preimage _) (f.measurableSet_preimage _)
      ((disjoint_singleton_left.mpr hz).preimage _)
      (h₁ _ (f.measurableSet_preimage _) z (fun _ h => h)) ih

variable {D' : Deg C.Cut ℝ} {ν : Measure α} [IsFiniteMeasure ν] {r : α → ℝ}

private structure Partner (L : Label X.End α) (D' : Deg C.Cut ℝ) (ν : Measure α) (r : α → ℝ)
    : Prop where
  integrable : Integrable r ν
  bound {E U} : MeasurableSet E → D'.Reg U → U ≤ L.cut E →
    ∀ t, D'.score t U ≤ ∫ x in E, (r x - t)⁺ ∂ν
  split {E F U} : MeasurableSet E → MeasurableSet F → Disjoint E F →
    D'.Reg U → U ≤ L.cut (E ∪ F) →
    D'.Reg (U ⊓ L.cut E) ∧ D'.Reg ((U ⊔ L.cut E) ⊓ L.cut F) ∧
      D'.deg U ≤ D'.deg (U ⊓ L.cut E) + D'.deg ((U ⊔ L.cut E) ⊓ L.cut F)

private lemma approx (h : L.Scored D s) (hd : D.Law) (p : Partner L D' ν r)
    (f : SimpleFunc α ℝ) (t : ℝ) {U} (hu : D.Reg U) (hu' : D'.Reg U) :
    D.score t U + D'.deg U ≤
      (∫ x, (s x - f x)⁺ ∂L.law) + ∫ x, (r x - (t - f x))⁺ ∂ν := by
  have i : Integrable (fun x => (s x - f x)⁺) L.law :=
    (h.integrable.sub f.integrable_of_isFiniteMeasure).pos_part
  have j : Integrable (fun x => (r x - (t - f x))⁺) ν :=
    (p.integrable.sub ((integrable_const t).sub f.integrable_of_isFiniteMeasure)).pos_part
  let P (E : Set α) := ∀ U, D.Reg U → D'.Reg U → U ≤ L.cut E →
      D.score t U + D'.deg U ≤
        (∫ x in E, (s x - f x)⁺ ∂L.law) + ∫ x in E, (r x - (t - f x))⁺ ∂ν
  suffices hg : P univ by
    simpa using hg U hu hu' (L.cut_univ.symm ▸ h.le' hd hu)
  refine glue f ?_ ?_
  · intro E he z hz V hv hv' hle
    rw [show D.score t V + D'.deg V = D.score z V + D'.score (t - z) V by
      unfold Deg.score; ring]
    exact add_le_add
      ((h.event_bound' hd he hv hle z).trans_eq (setIntegral_congr_fun he (by
        intro x hx; dsimp; rw [hz x hx])))
      ((p.bound he hv' hle (t - z)).trans_eq (setIntegral_congr_fun he (by
        intro x hx; dsimp; rw [hz x hx])))
  · intro E F he hf dis pe pf V hv hv' hle
    rw [setIntegral_union dis hf i.integrableOn i.integrableOn,
      setIntegral_union dis hf j.integrableOn j.integrableOn, add_add_add_comm]
    obtain ⟨hl,hr,a⟩ := h.split hd he hf dis hv hle t
    obtain ⟨hl',hr',b⟩ := p.split he hf dis hv' hle
    exact (add_le_add a b).trans ((add_add_add_comm ..).trans_le
      (add_le_add (pe _ hl hl' inf_le_right) (pf _ hr hr' inf_le_right)))

private lemma glue_bound (h : L.Scored D s) (hd : D.Law) (p : Partner L D' ν r)
    (hs : Integrable s ν) {U} (hu : D.Reg U) (hu' : D'.Reg U) (t : ℝ) :
    D.score t U + D'.deg U ≤ ∫ x, (s x + r x - t)⁺ ∂ν := by
  have hi := tendsto_integral_norm_approxOn_sub h.measurable h.integrable
  have hj := tendsto_integral_norm_approxOn_sub h.measurable hs
  let R := ∫ x, (s x + r x - t)⁺ ∂ν
  change _ ≤ R
  rw [show R = 0 + (R + 0) by ring]
  apply ge_of_tendsto (hi.add (tendsto_const_nhds.add hj))
  apply Eventually.of_forall
  intro n
  let f := SimpleFunc.approxOn s h.measurable (range s ∪ {0}) 0 (by simp) n
  have fi : Integrable f L.law := f.integrable_of_isFiniteMeasure
  have fj : Integrable f ν := f.integrable_of_isFiniteMeasure
  refine (h.approx hd p f t hu hu').trans (add_le_add ?_ ?_)
  · apply integral_mono (h.integrable.sub fi).pos_part (fi.sub h.integrable).norm
    intro x
    change max _ 0 ≤ ‖f x - s x‖
    rw [norm_sub_rev]
    exact max_le (le_abs_self _) (norm_nonneg _)
  · have i := int_payoff (s := fun x => s x + r x) (hs.add p.integrable) t
    have j : Integrable (fun x => ‖f x - s x‖) ν := (fj.sub hs).norm
    change _ ≤ (∫ x, (s x + r x - t)⁺ ∂ν) + ∫ x, ‖f x - s x‖ ∂ν
    rw [← integral_add i j]
    apply integral_mono (p.integrable.sub ((integrable_const t).sub fj)).pos_part (i.add j)
    intro x
    change max (r x - (t - f x)) 0 ≤ (s x + r x - t)⁺ + ‖f x - s x‖
    refine max_le ?_ (add_nonneg (posPart_nonneg _) (norm_nonneg _))
    rw [Real.norm_eq_abs]
    linarith [le_posPart (s x + r x - t), le_abs_self (f x - s x)]

public lemma add' (h : L.Scored D s) (h' : L.Scored D' r) (hd : D.Law) (hd' : D'.Law) :
    L.Scored (D + D') (fun x => s x + r x) where
  measurable := h.measurable.add h'.measurable
  integrable := h.integrable.add h'.integrable
  reg E := ⟨h.reg E, h'.reg E⟩
  eq he := by rw [integral_add h.integrable.integrableOn h'.integrable.integrableOn,
    ← h.eq he, ← h'.eq he]; rfl
  bound {U} hu t := by
    rw [show (D+D').score t U = D.score t U + D'.deg U from
      (sub_add_eq_add_sub ..).symm]
    exact h.glue_bound hd ⟨h'.integrable, h'.event_bound' hd', fun he hf dis hv hl => by
      simpa using h'.split hd' he hf dis hv hl 0⟩ h.integrable hu.1 hu.2 t

variable [Nonempty α] [C.Ab]

public lemma stable_bound (h : L.Scored D s) (hd : D.Law) {V}
    (hv : L.Stable V) {U} (hu : D.Reg U) (hle : U ≤ V) (t : ℝ) :
    D.score t U ≤ ∫ x, (s x - t)⁺ ∂(L.sub V).law := by
  let D' : Deg C.Cut ℝ := ⟨fun W => W ≤ V, fun _ => 0⟩
  have p : Partner L D' (L.sub V).law (fun _ => 0) := by
    refine ⟨integrable_const 0, ?_, ?_⟩
    · intro E W he hw hle t
      change 0 - _ ≤ _
      rw [zero_sub, ← neg_mul, zero_sub, setIntegral_const, law_sub_real hv he,
        smul_eq_mul, mul_comm _ ((-t)⁺)]
      exact mul_le_mul (le_posPart _) (len_mono (le_inf hw hle)) W.len_nonneg
        (posPart_nonneg _)
    · intro E F W _ _ dis hw _
      change W ≤ V at hw
      refine ⟨inf_le_left.trans hw, ?_, show (0:ℝ) ≤ 0 + 0 by simp⟩
      change _ ≤ V
      have main : (W ⊔ L.cut E) ⊓ L.cut F ≤ (V ⊔ L.cut E) ⊓ L.cut F :=
        inf_le_inf (sup_le_sup hw le_rfl) le_rfl
      apply main.trans
      rw [sup_inf_cut hv (L.stable_cut _), (L.cut_disjoint dis).eq_bot, sup_bot_eq]
      exact inf_le_left
  simpa only [D', add_zero] using
    h.glue_bound hd p (h.integrable.mono_measure (law_sub_le hv)) hu hle t

public lemma stable_deg (h : L.Scored D s) (hd : D.Law) {V}
    (hv : L.Stable V) (hvr : D.Reg V) :
    D.deg V ≤ ∫ x, s x ∂(L.sub V).law := by
  have i := h.integrable.mono_measure (law_sub_le hv)
  have lim : Tendsto (fun t => ∫ x, max (s x) t ∂(L.sub V).law) atBot
      (𝓝 (∫ x, s x ∂(L.sub V).law)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ i.norm ?_
    · exact .of_forall fun t => (h.measurable.max (measurable_const (a := t))).aestronglyMeasurable
    · refine (eventually_le_atBot 0).mono fun t ht => .of_forall fun x => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.mpr ⟨(neg_abs_le _).trans (le_max_left ..), max_le (le_abs_self _)
        (ht.trans (abs_nonneg _))⟩
    · exact .of_forall fun x => tendsto_const_nhds.congr'
        ((eventually_le_atBot (s x)).mono fun _ ht => (max_eq_left ht).symm)
  apply ge_of_tendsto lim
  refine .of_forall fun t => ?_
  have e (x) : max (s x) t = (s x - t)⁺ + t := by
    change _ = max _ 0 + t
    rw [← max_add_add_right, sub_add_cancel, zero_add]
  simp_rw [e]
  rw [integral_add (int_payoff i t) (integrable_const t), integral_const, smul_eq_mul,
    law_sub_real hv MeasurableSet.univ, L.cut_univ, inf_eq_left.mpr hv.1, mul_comm]
  exact sub_le_iff_le_add.mp (h.stable_bound hd hv hvr le_rfl t)

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
