module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityStatement
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Surplus

/-!
# Gain preserves unary scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open _root_.Filter _root_.Topology
open scoped NNReal

variable {D : DivSys} {F : Fam D} [F.Sound] {i : Bool} {M : F.Model}

open _root_.MeasureTheory

namespace Nullity

section

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private lemma thin_iff {H : Degree L} (n : H.Neutral) {X : Score L} :
    (∀ t, H (X.ge t) = 0) ↔ H.lovasz X = 0 := by
  let := Ranked.metricSpace L
  constructor
  · intro hx
    exact (congrArg _ (show H.layer X = fun _ => 0 from
      funext fun t => (n.layer_eq _ t).trans (hx t))).trans (eIntegral_zero volume)
  intro hz t
  apply le_antisymm (n.1 _)
  by_contra! h
  obtain ⟨c, h₁, h₂⟩ := exists_between h
  have ev : ∀ᶠ s in 𝓝[<] t, H (X.ge s) < c :=
    (X.tendsto_ge_left _).eventually (H.upperSemicontinuous _ _ h₁)
  obtain ⟨a, ha, u⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ev
  have p := eIntegral_indicator_const (μ := volume) (measurableSet_Ioo (a:=a) (b:=t)) c
  have v : (0:EReal) < ↑(volume (Set.Ioo a t)) := by
    rw [Real.volume_Ioo]
    exact_mod_cast ENNReal.ofReal_pos.mpr (sub_pos.mpr ha)
  refine not_le_of_gt (EReal.mul_neg_iff.mpr (.inr ⟨h₂, v⟩)) ?_
  rw [← p]
  apply hz.ge.trans
  apply eIntegral_mono
  intro s
  rw [n.layer_eq, Set.indicator_apply]
  split
  · exact le_of_lt (u ‹_›)
  · exact n.1 _


variable [Degree.GridAPI.{0}]

/-- A neutral off-axis degree bounds reserve by zero; in case of equality,
prox for the other degree preserves the thin sector. -/
lemma kernel_of {H E : Degree L} (hh : H.hn.L2) (he : E.hn.L2)
    (n : E.Neutral) {c} (h : (H.pairWith E).HasReserve c) {t : L → Prop}
    (ht : ∀ x, t x ↔ E x = 0) :
    c ≤ 0 ∧ (0 ≤ c → KernelEffects (fun X => ∀ s, t (X.ge s))
      H.potential E.potential (H+E).potential) := by
  have off {X : Score2 L} : (∀ s, t (X.ge s)) ↔ X ∈ E.potential.dom ∧ E.potential X = 0 := by
    simp only [ht, thin_iff n]
    constructor
    · intro e; simp [(E.pf he).mem_dom, (E.pf he).val, e]
    · rintro ⟨hx, e⟩; rw [(E.pf he).lovasz_eq hx, e, EReal.coe_zero]
  have np {X} (hx : X ∈ E.potential.dom) : E.potential X ≤ 0 := by
    rw [← EReal.coe_le_coe_iff, ← (E.pf he).lovasz_eq hx, EReal.coe_zero]
    exact n.lovasz_nonpos _
  constructor
  · obtain ⟨hx, k⟩ := h.v_gain zero_lt_one E.zero_mem_dom
    simpa using k.trans (np hx)
  intro hc
  have dom := (H.pf hh).plus_dom he
  refine ⟨off, np, fun {X} tx => ?_, fun {X} tx hx => ?_, ?_⟩
  · rw [dom, Set.mem_inter_iff, and_iff_left (off.mp tx).1]
  · rw [(H.pf hh).plus_val he ⟨hx, (off.mp tx).1⟩, (off.mp tx).2, add_zero]
  intro X tx a ha
  let Y := H.potential.prox a X
  obtain ⟨hy, k⟩ : Y ∈ E.potential.dom ∧ E.potential X + a * c ≤ E.potential Y :=
    h.v_gain ha (off.mp tx).1
  rw [(off.mp tx).2, zero_add] at k
  have e := (np hy).antisymm ((mul_nonneg ha.le hc).trans k)
  have yh := H.potential.prox_mem ha X
  refine ⟨off.mpr ⟨hy,e⟩,?_⟩
  apply (H+E).potential.prox_eq_of_best ha X (dom.symm ▸ ⟨yh,hy⟩)
  intro Z hz
  rw [dom] at hz
  rw [(H.pf hh).plus_val he hz, (H.pf hh).plus_val he ⟨yh,hy⟩, e, add_zero]
  refine (sub_le_sub_right (add_le_of_nonpos_right (np hz.2)) _).trans ?_
  exact (H.potential.le_M ha X hz.1).trans_eq (H.potential.M_eq ha X)

end

variable [AxisAPI]

section

variable [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

lemma prox (hm : M.Clean i) {X : Score2 F.Generic}
    (h : F.ThinScore i X.toScore) {t : ℝ≥0} (ht : 0 < t) :
    F.ThinScore i ((M.axis i).potential.prox t X).toScore := by
  have hp := Model.hasReserve_chi (M := M) (ne_of_gt ((by simp : (⊥ : EReal) < 0).trans_le hm.chi))
  have k := kernel_of (M.axis_l2 i) (M.axis_l2 (!i)) (by rw [hm.off]; exact F.neutral _)
    (c := M.chi.toReal) (by cases i; exact hp; exact hp.swap) (t := F.Thin i)
    (by rw [hm.off]; exact fun _ => Iff.rfl)
  exact ((k.2 (EReal.toReal_nonneg hm.chi)).prox h (t := t) ht).1

end

omit [AxisAPI] in
private lemma sup_closed {L : Type} [CompleteLattice L] [TopologicalSpace L]
    [SupConvergenceClass L] {p : L → Prop} (c : IsClosed {x | p x}) (b : p ⊥)
    (a : ∀ {x y}, p x → p y → p (x ⊔ y)) {s : Set L} (h : ∀ x ∈ s, p x) : p (sSup s) := by
  let f (t : Finset s) := t.sup Subtype.val
  have e : sSup s = ⨆ t, f t := by
    refine le_antisymm (sSup_le fun x hx =>
      le_iSup_of_le ({⟨x,hx⟩} : Finset s) (by simp [f])) (iSup_le fun t => ?_)
    exact Finset.sup_le (fun x _ => le_sSup x.prop)
  rw [e]
  exact c.mem_of_tendsto (tendsto_atTop_iSup (f := f) fun _ _ => Finset.sup_mono)
    (.of_forall fun t => Finset.sup_induction b (fun _ hx _ hy => a hx hy) (fun x _ => h _ x.prop))

lemma free_clean (F : Fam D) [F.Sound] (i) : F.free.Clean i :=
  ⟨F.ax.chi_free.ge, rfl⟩

lemma closed : IsClosed {x | F.Thin i x} := by
  convert (F.free.axis (!i)).upperSemicontinuous.isClosed_preimage 0 using 1
  exact Set.ext fun x => (F.neutral _).1 x |>.ge_iff_eq.symm

omit [F.Sound] [AxisAPI] in
lemma thin_bot : F.Thin i ⊥ := (F.free.axis _).bot
lemma thin_top : F.Thin i ⊤ := (F.neutral _).2

lemma thin_pair {x y} (hx : F.Thin i x) (hy : F.Thin i y) :
    F.Thin i (x ⊔ y) ∧ F.Thin i (x ⊓ y) := by
  have h := (F.free.axis (!i)).supermod x y
  unfold Thin at *
  rw [hx, hy, add_zero] at h
  have k := (F.neutral (!i)).1
  exact ⟨(k _).antisymm (h.trans (add_le_of_nonpos_right (k _))),
    (k _).antisymm (h.trans (add_le_of_nonpos_left (k _)))⟩


section

variable [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

lemma kernel (hm : M.Clean i) {x y} (c : F.Cell x y)
    (hx : F.Thin i x) (hy : F.Thin i y) :
    M.chiOn x y = 0 ∧ KernelEffects (fun X => ∀ t, F.Thin i (X.ge t).val)
      ((M.axis i).slice' c.le).potential
      ((M.axis (!i)).slice' c.le).potential
      (((M.axis false).slice' c.le) + ((M.axis true).slice' c.le)).potential := by
  let val u v := (M.chiOn u v).toReal
  have fm : M.FiniteChi := ne_of_gt ((by simp : (⊥:EReal) < 0).trans_le hm.chi)
  have reserve := Model.reserve_chi fm
  have aux {u v} (d : F.Cell u v) (hu : F.Thin i u) (hv : F.Thin i v) :
      val u v ≤ 0 ∧ (0 ≤ val u v →
        KernelEffects (fun X => ∀ t, F.Thin i (X.ge t).val)
          ((M.axis i).slice' d.le).potential
          ((M.axis (!i)).slice' d.le).potential
          (((M.axis i).slice' d.le) + ((M.axis (!i)).slice' d.le)).potential) := by
    unfold Thin at hu hv
    have off (z : RankIcc d.le) :
        (M.axis (!i)).slice' d.le z = F.free.axis (!i) z.val := by
      rw [hm.off, Degree.slice'_apply _ (by rw [hu]; simp) (by rw [hv]; simp), hu, sub_zero]
    have hp := ReserveAPI.cell reserve d
    refine kernel_of (d.axis_l2 M i) (d.axis_l2 M (!i)) ⟨fun z => ?_,?_⟩
      (by cases i; exact hp; exact hp.swap)
      (t := fun z => F.Thin i z.val) (fun z => by rw [off]; rfl)
    · rw [off]; exact (F.neutral _).1 _
    · rw [off]; exact hv
  have l : F.Cell ⊥ x := ⟨bot_le, F.rr.regular_bot, c.left⟩
  have r : F.Cell y ⊤ := ⟨le_top, c.right, F.rr.regular_top⟩
  have nn : 0 ≤ val x y := calc
    (0:ℝ) ≤ val ⊥ ⊤ := EReal.toReal_nonneg hm.chi
    _ ≤ _ := (reserve.split l (c.trans r)).trans
      ((add_le_of_nonpos_left (aux l thin_bot hx).1).trans
        ((reserve.split c r).trans (add_le_of_nonpos_right (aux r hy thin_top).1)))
  constructor
  · rw [← EReal.coe_toReal (F.rr.chiOn_ne_top M c) (F.rr.chiOn_finite fm c)]
    exact_mod_cast (aux c hx hy).1.antisymm nn
  · have k := (aux c hx hy).2 nn
    cases i
    · exact k
    · rw [add_comm]
      exact k

end

open scoped RankMetric

lemma thin_sup {s} (h : ∀ x ∈ s, F.Thin i x) : F.Thin i (sSup s) :=
  sup_closed closed thin_bot (fun hx hy => (thin_pair hx hy).1) h

lemma thin_inf {s} (h : ∀ x ∈ s, F.Thin i x) : F.Thin i (sInf s) :=
  sup_closed (L := F.Genericᵒᵈ) closed thin_top (fun hx hy => (thin_pair hx hy).2) h

end Nullity

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
