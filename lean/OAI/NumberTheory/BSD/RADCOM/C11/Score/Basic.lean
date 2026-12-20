module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Lim
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Basic consequences of scoring
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {D : Deg C.Cut ℝ} {s : α → ℝ}

variable (h : L.Scored D s)
include h

public lemma full' : D.Reg X.full := L.cut_univ ▸ h.reg univ

public lemma deg_full' : D.deg X.full = ∫ x, s x ∂L.law := by
  simpa using h.eq MeasurableSet.univ

public lemma bdd' : ∃ B : ℝ, ∀ ⦃U⦄, D.Reg U → D.deg U ≤ B :=
  ⟨_, fun _ hu => (D.score_zero _).symm.trans_le (h.bound hu 0)⟩

omit h in
public lemma cutMass (L : Label X.End α) {E} (he : MeasurableSet E) :
    len (L.cut E) = L.law.real E :=
  L.len_proj he

omit h in
public lemma fullMass (L : Label X.End α) :
    len X.full = L.law.real univ := L.cut_univ ▸ cutMass L MeasurableSet.univ

public lemma len_le' {U} (hu : D.Reg U) : len U ≤ len X.full := by
  by_contra! hn
  set z := (∫ x, (s x)⁺ ∂L.law) - D.deg U
  set δ := len U - len X.full
  have hδ : 0 < δ := sub_pos.mpr hn
  obtain ⟨a, ha⟩ := exists_gt (max (z / δ) 0)
  obtain ⟨haz, ha0⟩ := max_lt_iff.mp ha
  have bad := (div_lt_iff₀ hδ).mp haz
  have hb : D.deg U - -a * len U ≤ (∫ x, (s x)⁺ ∂L.law) + len X.full * a := by
    refine (h.bound hu (-a)).trans ?_
    erw [fullMass L, ← smul_eq_mul, ← integral_const,
      ← integral_add h.integrable.pos_part (integrable_const a)]
    refine integral_mono ((h.integrable.sub (integrable_const _)).pos_part)
      (h.integrable.pos_part.add (integrable_const a)) ?_
    intro x
    change max (s x - -a) 0 ≤ (s x)⁺ + a
    exact max_le (by linarith [le_posPart (s x)]) (add_nonneg (posPart_nonneg _) ha0.le)
  dsimp only [δ, z] at bad
  linarith

public lemma le' (hd : D.Law) {U} (hu : D.Reg U) : U ≤ X.full := by
  have b := h.len_le' (hd.sup hu h.full')
  exact sup_eq_right.mp (eq_of_len_eq le_sup_right ((len_mono le_sup_right).antisymm b)).symm

private lemma sortable (hd : D.Law) : D.Sortable :=
  ⟨⟨⟨_, h.full'⟩, h.bdd', _, fun _ => h.le' hd⟩, hd.sup, hd.inf, hd.supermod⟩

public lemma score_cut {E} (he : MeasurableSet E) (t : ℝ) :
    D.score t (L.cut E) = ∫ x in E, s x - t ∂L.law := by
  rw [Deg.score, h.eq he, cutMass L he, integral_sub h.integrable.integrableOn
    (integrable_const t), setIntegral_const, smul_eq_mul, mul_comm]

omit h in
public lemma int_payoff {μ : Measure α} [IsFiniteMeasure μ] (hs : Integrable s μ) (t : ℝ) :
    Integrable (fun x => (s x - t)⁺) μ :=
  (hs.sub (integrable_const t)).pos_part

private lemma score_threshold (t : ℝ) {E} (he : MeasurableSet E)
    (h₁ : {x | t < s x} ⊆ E) (h₂ : E ⊆ {x | t ≤ s x}) {A} (ha : MeasurableSet A) :
    D.score t (L.cut (A ∩ E)) = ∫ x in A, (s x - t)⁺ ∂L.law := by
  rw [h.score_cut (ha.inter he), ← setIntegral_indicator he]
  congr 1; ext x
  by_cases hx : x ∈ E
  · rw [indicator_of_mem hx, posPart_eq_self.mpr (sub_nonneg.mpr (h₂ hx))]
  · have : s x ≤ t := le_of_not_gt fun h => hx (h₁ h)
    rw [indicator_of_notMem hx, posPart_eq_zero.mpr (sub_nonpos.mpr this)]

private lemma score_threshold_lt (t : ℝ) {A} (ha : MeasurableSet A) :
    D.score t (L.cut (A ∩ {x | t < s x})) = ∫ x in A, (s x - t)⁺ ∂L.law :=
  h.score_threshold t (h.measurable measurableSet_Ioi) subset_rfl (fun x => le_of_lt (a := t) (b := s x)) ha

private lemma score_lt (t : ℝ) :
    D.score t (L.cut {x | t < s x}) = ∫ x, (s x - t)⁺ ∂L.law := by
  simpa using h.score_threshold_lt t MeasurableSet.univ

public lemma H' (t : ℝ) : D.H t = ∫ x, (s x - t)⁺ ∂L.law := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, h.reg _, h.score_lt t⟩, ?_⟩
  rintro _ ⟨_,hr,rfl⟩
  exact h.bound hr t

public lemma opt_lt' (t : ℝ) : D.Opt t (L.cut {x | t < s x}) :=
  ⟨h.reg _, (h.score_lt t).trans (h.H' t).symm⟩

public lemma opt_le' (t : ℝ) : D.Opt t (L.cut {x | t ≤ s x}) := by
  refine ⟨h.reg _, ?_⟩
  rw [h.H']
  simpa using h.score_threshold t (E := {x | t ≤ s x}) (h.measurable measurableSet_Ici)
    (fun x => le_of_lt (a := t) (b := s x)) subset_rfl MeasurableSet.univ

public lemma least' (hd : D.Law) {t U} (hu : D.Opt t U) : L.cut {x | t < s x} ≤ U := by
  have e : {x | t < s x} = ⋃ q : {q : ℚ // t < q}, {x | (q.val : ℝ) < s x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨q,hq⟩ => q.prop.trans hq⟩
    obtain ⟨q,l,r⟩ := exists_rat_btwn hx
    exact ⟨⟨q,l⟩, r⟩
  rw [e]
  apply L.cut_iUnion_le (fun q => h.measurable measurableSet_Ioi)
  exact fun q => (h.sortable hd).opt_le hu (h.opt_lt' _) q.prop

public lemma greatest' (hd : D.Law) {t U} (hu : D.Opt t U) : U ≤ L.cut {x | t ≤ s x} := by
  have e : {x | t ≤ s x} = ⋂ q : {q : ℚ // (q : ℝ) < t}, {x | (q.val : ℝ) ≤ s x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx q => q.prop.le.trans hx, fun hx => le_of_not_gt fun hx' => ?_⟩
    obtain ⟨q,l,r⟩ := exists_rat_btwn hx'
    exact l.not_ge (hx ⟨q,r⟩)
  rw [e]
  apply L.le_cut_iInter (fun q => h.measurable measurableSet_Ici) (h.le' hd hu.1)
  exact fun q => (h.sortable hd).opt_le (h.opt_le' _) hu q.prop

public lemma lo' (hd : D.Law) (t) : D.lo t = L.cut {x | t < s x} := by
  have e : ∃ x, D.Opt t x ∧ ∀ y, D.Opt t y → len x ≤ len y :=
    ⟨_, h.opt_lt' t, fun _ hy => len_mono (h.least' hd hy)⟩
  obtain ⟨o,l⟩ := Classical.epsilon_spec e
  have r := h.least' hd o
  exact (eq_of_len_eq r ((len_mono r).antisymm (l _ (h.opt_lt' t)))).symm

public lemma hi' (hd : D.Law) (t) : D.hi t = L.cut {x | t ≤ s x} := by
  have e : ∃ x, D.Opt t x ∧ ∀ y, D.Opt t y → len y ≤ len x :=
    ⟨_, h.opt_le' t, fun _ hy => len_mono (h.greatest' hd hy)⟩
  obtain ⟨o,l⟩ := Classical.epsilon_spec e
  have r := h.greatest' hd o
  exact eq_of_len_eq r ((len_mono r).antisymm (l _ (h.opt_le' t)))

public lemma slope' : D.slope.μ = L.law.map s := by
  let a : SLaw := ⟨_, (integrable_map_measure (by fun_prop) h.measurable.aemeasurable).mpr
    h.integrable⟩
  have e : a.call = D.H := by
    ext t
    change ∫ x, (x - t)⁺ ∂L.law.map s = _
    rw [integral_map h.measurable.aemeasurable (by fun_prop), h.H']
  have r : D.slope.call = D.H :=
    Classical.epsilon_spec (⟨a,e⟩ : ∃ a : SLaw, a.call = D.H)
  exact congrArg SLaw.μ (SLaw.call_ext (congrFun (r.trans e.symm)))

public lemma put' (t) :
    D.H t - D.deg X.full + t * len X.full = ∫ x, (t - s x)⁺ ∂L.law := by
  rw [h.H', h.deg_full', fullMass L, mul_comm, ← smul_eq_mul, ← integral_const,
    sub_add, ← integral_sub h.integrable (integrable_const t),
    ← integral_sub (int_payoff h.integrable _) (h.integrable.sub' (integrable_const t))]
  congr 1; ext x
  rw [← neg_sub (s x) t, posPart_neg]
  linarith [posPart_sub_negPart (s x - t)]

public lemma event_bound' (hd : D.Law) {E U} (he : MeasurableSet E) (hu : D.Reg U)
    (le : U ≤ L.cut E) (t : ℝ) : D.score t U ≤ ∫ x in E, (s x - t)⁺ ∂L.law := by
  let V := L.cut (Eᶜ ∩ {x | t < s x})
  have hv : D.Reg V := h.reg _
  have dis : Disjoint U V :=
    (L.cut_disjoint (disjoint_compl_right.mono_right inter_subset_left)).mono_left le
  have hz : D.score t (U ⊓ V) = 0 := by
    rw [Deg.score, dis.eq_bot, Cut.len_bot, hd.deg_bot, mul_zero, sub_self]
  apply le_of_add_le_add_right (a := D.score t V)
  calc
    _ ≤ D.score t (U ⊔ V) := by
      simpa only [hz, add_zero] using hd.score_supermod hu hv t
    _ ≤ _ := by
      rw [show D.score t V = _ from h.score_threshold_lt t he.compl,
        integral_add_compl he (int_payoff h.integrable t)]
      exact h.bound (hd.sup hu hv) t

public lemma congr' {r} (hr : Measurable r) (e : s =ᵐ[L.law] r) : L.Scored D r where
  measurable := hr
  integrable := h.integrable.congr e
  reg := h.reg
  eq he := (h.eq he).trans (integral_congr_ae (ae_restrict_of_ae e))
  bound hu t := (h.bound hu t).trans_eq (integral_congr_ae (e.mono fun _ hx =>
    congrArg (fun z => (z - t)⁺) hx))

public lemma same' {D'} (e : D.Same D') : L.Scored D' s where
  measurable := h.measurable
  integrable := h.integrable
  reg _ := (e.iff _).mp (h.reg _)
  eq he := (e.eq (h.reg _)).symm.trans (h.eq he)
  bound hu t := by
    have hu := (e.iff _).mpr hu
    exact (e.score t hu).symm.trans_le (h.bound hu t)

public lemma sameLabel' {Y : C.Ob} {M : Label Y.End α} (e : L.Same M) : M.Scored D s := by
  cases e using Same.recRefl
  exact h

public lemma uniq' {r} (hr : L.Scored D r) : s =ᵐ[L.law] r :=
  h.integrable.ae_eq_of_forall_setIntegral_eq _ _ hr.integrable (fun _ he _ =>
    (h.eq he).symm.trans (hr.eq he))

public lemma map' {β : Type} [MeasurableSpace β] {f : α → β} {r}
    (hf : Measurable f) (hr : Measurable r) (e : s =ᵐ[L.law] (fun x => r (f x))) :
    (L.map f).Scored D r := by
  have k := h.congr' (hr.comp hf) e
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · rw [L.law_map hf, integrable_map_measure hr.aestronglyMeasurable hf.aemeasurable]
    exact k.integrable
  · intro E
    by_cases he : MeasurableSet E
    · rw [L.cut_map hf he]
      exact h.reg _
    · rw [cut_nonmeas _ he, ← L.cut_empty]
      exact h.reg _
  · intro E he
    rw [L.cut_map hf he, L.law_map hf,
      setIntegral_map he hr.aestronglyMeasurable hf.aemeasurable]
    exact k.eq (hf he)
  · intro U hu t
    rw [L.law_map hf, integral_map hf.aemeasurable (by fun_prop)]
    exact k.bound hu t

public lemma shift' (c : ℝ) :
    L.Scored (D.shift c) (fun x => s x + c) where
  measurable := h.measurable.add_const c
  integrable := h.integrable.add (integrable_const c)
  reg E := h.reg E
  eq he := by
    rw [D.deg_shift, cutMass L he, h.eq he, integral_add h.integrable.integrableOn
      (integrable_const c), setIntegral_const, smul_eq_mul, mul_comm]
  bound hu t := by
    rw [D.score_shift]
    simpa only [← sub_add, sub_add_eq_add_sub] using h.bound hu (t - c)

omit h in
public lemma payoff_scale {c : ℝ} (hc : 0 < c) (a t : ℝ) :
    (c * a - t)⁺ = c * (a - t / c)⁺ := by
  change max _ 0 = c * max _ 0
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub, mul_div_cancel₀ t hc.ne']

public lemma mul' {c : ℝ} (hc : 0 ≤ c) :
    L.Scored (D.map (fun x => c * x)) (fun x => c * s x) where
  measurable := h.measurable.const_mul c
  integrable := h.integrable.const_mul c
  reg E := h.reg E
  eq he := by
    rw [integral_const_mul, ← h.eq he]
    rfl
  bound {U} hu t := by
    change c * D.deg U - t * len U ≤ _
    rcases hc.eq_or_lt with rfl | hc
    · simp only [zero_mul, zero_sub, integral_const, smul_eq_mul, ← fullMass L,
        neg_mul_eq_neg_mul]
      rw [mul_comm (len X.full)]
      exact mul_le_mul (le_posPart _) (h.len_le' hu) U.len_nonneg (posPart_nonneg _)
    · simp_rw [payoff_scale hc _ t, integral_const_mul]
      have e : c * D.score (t / c) U = c * D.deg U - t * len U := by
        rw [Deg.score, mul_sub, ← mul_assoc, mul_div_cancel₀ t hc.ne']
      rw [← e]
      exact mul_le_mul_of_nonneg_left (h.bound hu _) hc.le

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
