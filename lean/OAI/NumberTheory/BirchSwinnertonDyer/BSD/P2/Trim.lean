module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Narrow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Trimming by the infinity divisors
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open _root_.CategoryTheory CategoryTheory Limits SharedCat Filter Topology

lemma Pencil.baseline_def (P : Pencil) (a x) :
    P.baseline a x = (a : ℝ) / P.deg * P.divY x := by
  simp [Pencil.baseline, P.order_tY]

lemma Pencil.baseline_of_notMem (P : Pencil) (a) {x} (hx : x ∉ P.divY.support) :
    P.baseline a x = 0 := by
  simp [P.baseline_def, Finsupp.notMem_support_iff.mp hx]

variable {ι : Type}

section
variable [Finite ι] (P : ι → Pencil)

/-- Narrow by a drop in widths along infinity. -/
@[expose] def trim (b : ι → ℚ) : Narrow (Marker P) (Marker P) where
  gate := .gateAll fun i => .gateAll fun x : (P i).divY.support =>
    .shift (.atom (.jet i x)) (- (P i).baseline (b i) x)
  lift
    | .jet i x => .shift (.atom (.jet i x)) (- (P i).baseline (b i) x)
    | .pin d => .atom (.pin d)

variable {P} (b : ι → ℚ)

lemma trim_lift_pin (d) : (trim P b).lift (.pin d) = .atom (.pin d) := rfl

lemma trim_lift_jet (i x) : (trim P b).lift (.jet i x) =
    .shift (.atom (.jet i x)) (- (P i).baseline (b i) x) := rfl

lemma mem_vars_trim_gate (m : Marker P) :
    m ∈ (trim P b).gate.vars ↔ ∃ i x, x ∈ (P i).divY.support ∧ m = .jet i x := by
  simp [trim, Term.mem_vars_gateAll]

lemma mem_vars_trim_mask (e : Term (Marker P)) (n m) :
    m ∈ ((trim P b).mask e n).vars ↔ m ∈ e.vars ∨ m ∈ (trim P b).gate.vars := by
  have h (m' : Marker P) : m ∈ ((trim P b).lift m').vars ↔ m = m' := by
    cases m' <;> simp [trim]
  simp [Narrow.mask, Term.mem_vars_maskWith, h]

variable {L : Type*} [CompleteLattice L] [Score.HasGap L] (v : Marker P → Score L)

lemma level_trim_gate_fin :
    ((trim P b).gate.eval v).level 0 =
      ⨅ i, ⨅ x ∈ (P i).divY.support, (v (.jet i x)).level ((P i).baseline (b i) x) := by
  simp [trim, Term.level_gateAll, iInf_subtype]

lemma level_trim_gate (hv : ∀ i x, (v (.jet i x)).level 0 = ⊤) :
    ((trim P b).gate.eval v).level 0 =
      ⨅ i, ⨅ x, (v (.jet i x)).level ((P i).baseline (b i) x) := by
  rw [level_trim_gate_fin]
  refine iInf_congr fun i => iInf_congr fun x => ?_
  by_cases h : x ∈ (P i).divY.support
  · simp [h]
  · rw [(P i).baseline_of_notMem _ h, hv]
    simp

lemma level_trim_gate_le {b d} (h : b ≤ d) :
    ((trim P d).gate.eval v).level 0 ≤ ((trim P b).gate.eval v).level 0 := by
  simp only [level_trim_gate_fin]
  exact iInf_mono fun i => iInf₂_mono fun x _ =>
    Score.antitone _ ((P i).baseline_mono x (h i))

end

variable {a A : ι → ℚ}

namespace Canvas

private def shiftY (ha : 0 ≤ a) (h : a ≤ A) : Shift a A :=
  ⟨0,A-a,le_rfl,sub_nonneg.mpr h,ha,by simp⟩

variable {P : ι → Pencil}

private lemma offset (ha : 0 ≤ a) (h : a ≤ A) (i b) :
    (shiftY ha h).offset P i b = (P i).baseline ((A-a) i) b := by
  simp [shiftY, Shift.offset, Pencil.baseline_def]

variable [∀ i, (P i).IsArith] {C : Canvas} {p : Pole}

private lemma exists_level (e : Term (Marker P)) :
    ∀ᶠ F in atTop, ∀ m ∈ e.vars, m.AtLevel F :=
  (eventually_all_finset _).mpr (fun m _ => by
    cases m with
    | pin d => exact d.eventually_atLevel.mono (fun _ h _ => h)
    | jet i b => exact (P i).eventually_goodPoint b)

variable [Fintype ι] [DecidableEq ι]

private lemma trim_gate (ha : 0 ≤ a) (h : a ≤ A) (hp : p.Valid C.F)
    (hg : ∀ m ∈ (trim P (A-a)).gate.vars, m.AtLevel C.F) :
    ((trim P (A-a)).gate.eval (C.mark P A p)).level 0 =
      imageSubobject ((shiftY ha h).hom P C p) := by
  rw [level_trim_gate_fin, Shift.image _ hp (fun i => (P i).divY.support)]
  · simp [offset, mark]
  · intro i b hb
    rw [offset, Pencil.baseline_of_notMem _ _ hb]
  · exact fun i b hb => hg (.jet i b) ((mem_vars_trim_gate ..).mpr ⟨i,b,hb,rfl⟩)

private lemma trim_mask (ha : 0 ≤ a) (h : a ≤ A) (hp : p.Valid C.F)
    (hg : ∀ m ∈ (trim P (A-a)).gate.vars, m.AtLevel C.F)
    (e : Term (Marker P)) (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    Tendsto (fun n => size ((((trim P (A-a)).mask e n).eval (C.mark P A p)).level t))
      atTop (𝓝 (size ((e.eval (C.mark P a p)).level t))) := by
  have := (shiftY ha h).mono P hp
  refine (e.masked_push_maskWith _ (trim_gate ha h hp hg)
    (fun m _ => Term.bounded_eval _ (fun _ => mark_bounded ..)) ?_).tendsto_size _
  intro m hm s
  cases m with
  | jet i b =>
    rw [trim_lift_jet, Term.eval, Term.eval, Score.level_shift, sub_neg_eq_add, ← offset ha h]
    exact (shiftY ha h).pull_jet hp (he _ hm) s
  | pin d =>
    rw [trim_lift_pin, Term.eval, mark, mark]
    by_cases hd : d.IsPin ∧ 0 < d
    · exact (shiftY ha h).pull_pin P hp ⟨hd.1,he _ hm hd⟩ hd.2 s
    simp only [Count.pinScore_eq_zero hd, Score.level_zero]
    split
    · exact Subobject.pull_top _
    rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
    infer_instance

private lemma size_trim_gate₀ (ha : 0 ≤ a) (h : a ≤ A) (hp : p.Valid C.F)
    (hg : ∀ m ∈ (trim P (A-a)).gate.vars, m.AtLevel C.F) :
    size (((trim P (A-a)).gate.eval (C.mark P A p)).level 0) =
      Rectangle.factor a / C.c * p.width⁺ := by
  have := (shiftY ha h).mono P hp
  rw [trim_gate ha h hp hg, size_imageSubobject, rk_of_mono, len_obj,
    posPart_of_nonneg ha, volume_eq_prod, Rectangle.factor_of_nonneg ha]

private lemma size_trim_gate (hA : 0 ≤ A) (h : a ≤ A) (hp : p.Valid C.F)
    (hg : ∀ m ∈ (trim P (A-a)).gate.vars, m.AtLevel C.F) :
    size (((trim P (A-a)).gate.eval (C.mark P A p)).level 0) =
      Rectangle.factor a / C.c * p.width⁺ := by
  by_cases ha : ∀ i, 0 < a i
  · exact size_trim_gate₀ (fun i => (ha i).le) h hp hg
  have hf : Rectangle.factor a = 0 :=
    le_antisymm (le_of_not_gt (mt Rectangle.factor_pos.mp ha)) (Rectangle.factor_nonneg _)
  have hf' : Rectangle.factor a⁺ = 0 := by
    rw [← hf]
    simp [Rectangle.factor, posPart]
  rw [hf, zero_div, zero_mul]
  refine le_antisymm ((size_mono (level_trim_gate_le _ (sub_le_sub_left (le_posPart a) A))).trans
    ?_) (size_nonneg _)
  rw [size_trim_gate₀ (posPart_nonneg _) (sup_le h hA) hp, hf', zero_div, zero_mul]
  simpa only [mem_vars_trim_gate] using hg

private lemma size_eval_norm (ha : ∀ i, 0 < a i) (hc : Rectangle.factor a = C.c)
    (w : ℝ) (e : Term (Marker P)) (he : ∀ m ∈ e.vars, m.AtLevel C.F) (t : ℝ) :
    size ((e.eval (C.mark P a (w • Pole.H))).level t) = reference C.u P a w e t := by
  rw [size_eval _ (Pole.Valid.H.smul _) he, volume_eq_prod,
    ← Rectangle.factor_of_nonneg (fun i => (ha i).le), hc, div_self C.c_pos.ne', one_mul,
    Pole.width_smul, Pole.width_H, mul_one]

end Canvas

variable [Fintype ι] (u : Factorial) (P : ι → Pencil) [∀ i, (P i).IsArith]

lemma reference_trim_gate (hA : ∀ i, 0 < A i) (h : a ≤ A) (w : ℝ) :
    reference u P A w (trim P (A-a)).gate 0 =
      Rectangle.factor a / Rectangle.factor A * w⁺ := by
  classical
  obtain ⟨F,hg⟩ := (Canvas.exists_level (trim P (A-a)).gate).exists
  let C : Canvas := ⟨u,F,Rectangle.factor A,Rectangle.factor_pos.mpr hA⟩
  refine (C.size_eval_norm hA rfl _ _ hg 0).symm.trans ?_
  rw [Canvas.size_trim_gate (fun i => (hA i).le) h (Pole.Valid.H.smul _) hg,
    Pole.width_smul, Pole.width_H, mul_one]

lemma tendsto_reference_trim_mask (ha : ∀ i, 0 < a i) (h : a ≤ A) (w : ℝ)
    (e : Term (Marker P)) (t : ℝ) :
    Tendsto (fun n => reference u P A w ((trim P (A-a)).mask e n) t)
      atTop (𝓝 (Rectangle.factor a / Rectangle.factor A * reference u P a w e t)) := by
  classical
  have hA (i) : 0 < A i := (ha i).trans_le (h i)
  obtain ⟨F,hg,he⟩ := ((Canvas.exists_level (trim P (A-a)).gate).and (Canvas.exists_level e)).exists
  let C : Canvas := ⟨u,F,Rectangle.factor A,Rectangle.factor_pos.mpr hA⟩
  have hp : (w • Pole.H).Valid C.F := Pole.Valid.H.smul _
  have ht := C.trim_mask (fun i => (ha i).le) h hp hg e he t
  rw [Canvas.size_eval a hp he, Canvas.volume_eq_prod,
    ← Rectangle.factor_of_nonneg (fun i => (ha i).le),
    Pole.width_smul, Pole.width_H, mul_one] at ht
  refine ht.congr fun n => C.size_eval_norm hA rfl _ _ (fun m hm => ?_) t
  exact ((mem_vars_trim_mask ..).mp hm).elim (he m) (hg m)

lemma reference_jet_zero (ha : ∀ i, 0 < a i) (w : ℝ) (i x) :
    reference u P a w (.atom (.jet i x)) 0 = w⁺ := by
  classical
  obtain ⟨F,hx⟩ := Pencil.IsArith.goodPoint x
  let C : Canvas := ⟨u,F,Rectangle.factor a,Rectangle.factor_pos.mpr ha⟩
  have hv : Canvas.volume a / C.c = 1 := by
    rw [Canvas.volume_eq_prod, ← Rectangle.factor_of_nonneg (fun i => (ha i).le)]
    exact div_self C.c_pos.ne'
  refine (C.size_eval_norm ha rfl _ _ (by simpa [Marker.AtLevel] using hx) 0).symm.trans ?_
  rw [Term.eval, Canvas.mark, Canvas.jetScore_zero (Pole.Valid.H.smul _) hx, size_top,
    Canvas.len_obj, posPart_of_nonneg (show 0 ≤ a from fun i => (ha i).le), hv, one_mul,
    Pole.width_smul, Pole.width_H, mul_one]

lemma reference_jet_end (ha : ∀ i, 0 < a i) (w : ℝ) (i x) :
    reference u P a w (.atom (.jet i x)) (a i) = 0 := by
  classical
  obtain ⟨F,hx⟩ := Pencil.IsArith.goodPoint x
  let C : Canvas := ⟨u,F,Rectangle.factor a,Rectangle.factor_pos.mpr ha⟩
  refine (C.size_eval_norm ha rfl _ _ (by simpa [Marker.AtLevel] using hx) _).symm.trans ?_
  rw [Term.eval, Canvas.mark, Canvas.jetScore_end (Pole.Valid.H.smul _) hx, size_bot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
