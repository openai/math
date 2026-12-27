module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wire.Marker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synchrony
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
attribute [local instance 2000] Preorder.smallCategory
open Synchrony _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

variable {ι : Type} {P : ι → Pencil}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {r : ℝ} {W : Wire C} (len : W.HasLengths r)
variable {j : ∀ p, (Σ i, (P i).Point) → Score (Subobject (W.obj p))} (res : W.Restricts j)
variable (K : Canvas) (a : ι → ℚ) {p q : Pole}

abbrev ok (F : Level) : Marker P → Prop := fun m => m.AtLevel F

abbrev Over (F : Level) (e : Term (Marker P)) := ∀ m ∈ e.vars, m.AtLevel F

abbrev marks (j : ∀ p, (Σ i, (P i).Point) → Score (Subobject (W.obj p))) (p : Pole) :=
  W.mark P p (fun i x => j p ⟨i,x⟩)

section
variable [Fintype ι] [DecidableEq ι]

include len in
lemma exists_gate (j : ∀ p, (Σ i, (P i).Point) → Score (Subobject (W.obj p))) (d)
    (hp : p.Valid K.F) (hq : q.Valid K.F) (h : p ≤ q) :
    ∃ Z, Over K.F Z ∧
      (Z.eval (marks j (q + d))).level 0 = W.cut (add_le_add_left h d) ∧
      (Z.eval (K.mark P a q)).level 0 = roomCut (K.coords P a) K.F q p := by
  rcases h.eq_or_lt with rfl|hs
  · exact ⟨.const 0, by simp [Over], by simp, by simp [roomCut_self hp]⟩
  have hv := hq.sub hp
  refine ⟨(.shift (.atom (.pin (q-p))) (-1)), ?_, ?_, ?_⟩
  · simpa only [Over, Term.vars_shift, Term.vars_atom, Finset.mem_singleton, forall_eq]
      using (show (Marker.pin (P := P) (q-p)).AtLevel K.F from fun _ => hv.2)
  · simp only [Term.eval, Score.level_shift, sub_neg_eq_add, zero_add, marks]
    rw [Wire.mark_pin _ _ _ _ hv.1, Wire.cut_level (len.below _) (add_lt_add_left hs d)]
    rw [add_sub_add_right_eq_sub]
  · rw [Term.eval, Term.eval, Score.level_shift, sub_neg_eq_add, zero_add, Canvas.mark,
      pinScore_level hq hv (sub_pos.mpr hs)]
    simp

include len in
lemma sync_cut (j : ∀ p, (Σ i, (P i).Point) → Score (Subobject (W.obj p))) (d)
    (hp : p.Valid K.F) (hq : q.Valid K.F) (h : p ≤ q) :
    Sync (ok K.F) (marks j (q + d)) (K.mark P a q)
      (W.cut (add_le_add_left h d)) (roomCut (K.coords P a) K.F q p) :=
  subset_closure (exists_gate len K a j d hp hq h)

variable [∀ i, (P i).IsArith]

lemma pull_jet (hp : p.Valid K.F) (hq : q.Valid K.F) (h : p ≤ q)
    (i) (x) (hx : (P i).GoodPoint x K.F) (t) :
    ((K.mark P a q (.jet i x)).level t).pull (roomIncl (K.coords P a) K.F p q) =
      (K.mark P a p (.jet i x)).level t := by
  apply eq_of_in
  intro I z
  obtain ⟨z,hz,rfl⟩ := Canvas.read_surj hp z
  rw [in_pull, roomIncl_read hp hq h hz]
  exact (Canvas.in_jetScore hq hx (hz.mono h) t).trans (Canvas.in_jetScore hp hx hz t).symm

include len res in
lemma sync_atom (d) (hp : p.Valid K.F) (hq : q.Valid K.F) (h : p ≤ q)
    (m) (hm : ok K.F m) (t) :
    Sync (ok K.F) (marks j (q + d)) (K.mark P a q)
      (((marks j (p + d) m).level t).push (W.incl (add_le_add_left h d)))
      (((K.mark P a p m).level t).push (roomIncl (K.coords P a) K.F p q)) := by
  have hcut := sync_cut len K a j d hp hq h
  cases m with
  | jet i x =>
    rw [← pull_jet K a hp hq h i x hm]
    change Sync _ _ _ (((j _ ⟨_,x⟩).level t).push _) _
    rw [← res.pull (add_le_add_left h d), Subobject.push_pull, Subobject.push_pull]
    exact hcut.inf (sync_eval (ok := ok K.F) (.atom (.jet i x)) (by simpa using hm) t)
  | pin c =>
    unfold marks
    by_cases hc : c.IsPin ∧ 0 < c
    · have hv : c.Valid K.F := ⟨hc.1,hm hc⟩
      have hp' := hp.sub (hv.smul t⁺)
      have hp_le := depress_le p hc.2.le t
      rw [Canvas.mark, pinScore_level hp hv hc.2, roomCut,
        ← Subobject.image_comp, roomIncl_comp hp' hp hq hp_le h]
      rw [Wire.mark_pin _ _ _ _ hc.1, (len.below _).depth_level hc.2,
        Sheet.push_cut]
      rw [W.cut_congr _ (add_le_add_left (hp_le.trans h) d) (by abel)]
      exact sync_cut len K a j d hp' hq (hp_le.trans h)
    rw [Canvas.mark, pinScore_eq_zero hc, Wire.mark_pin_of_neg _ _ _ _ hc,
      Score.level_zero, Score.level_zero]
    split
    · rw [Subobject.push_top, Subobject.push_top]
      exact hcut
    · rw [Subobject.push_bot, Subobject.push_bot]
      exact sync_bot

end

/-- Split a direction into pieces on which the ratio between an earlier
drop and the direction is constant. The pieces stay over the field. -/
lemma pieces {F : Level} {a c : Pole} (ha : a.Valid F) (hc : c.Valid F) (h : 0 < c) :
    ∃ (s : Finset ℝ) (f : ℝ → Pole), s.Nonempty ∧ (∀ i, (f i).Valid F) ∧
      (∀ i ∈ s, 0 < f i) ∧ (∑ i ∈ s, f i) = c ∧
      (∀ i ∈ s, ∀ j ∈ s, ∀ x, f i x ≠ 0 → f j x ≠ 0 → i = j) ∧
      (∀ i ∈ s, ∀ x, f i x ≠ 0 → a x = i * f i x) := by
  classical
  let f i := Pole.map₂ (fun x y => if x / y = i then y else 0) (by simp) a c
  let ratio := Pole.map₂ (· / ·) (by simp) a c
  have hx (i x) (hne : f i x ≠ 0) : a x / c x = i ∧ f i x = c x := by
    by_cases e : a x / c x = i
    · exact ⟨e, _root_.ite_eq_left e⟩
    exact False.elim (hne (_root_.ite_eq_right e))
  let s₀ := ratio.finite_range.toFinset
  have he : ∑ i ∈ s₀, f i = c := by
    ext x
    rw [Pole.sum_apply, Finset.sum_eq_single_of_mem (ratio x)
      (ratio.finite_range.mem_toFinset.mpr ⟨x,rfl⟩)]
    · exact _root_.ite_eq_left rfl
    · intro i _ hne; exact _root_.ite_eq_right hne.symm
  let s := s₀.filter fun i => f i ≠ 0
  have he' : ∑ i ∈ s, f i = c := by
    refine (Finset.sum_subset (Finset.filter_subset ..) ?_).trans he
    intro i hi hn
    by_contra ne
    exact hn (Finset.mem_filter.mpr ⟨hi,ne⟩)
  refine ⟨s,f,?_,?_,?_,he',?_,?_⟩
  · exact Finset.nonempty_iff_ne_empty.mpr fun h' => h.ne (by simpa [h'] using he')
  · exact fun i => ⟨fun z => by simp [f, hc.1 z], ha.2.map₂ hc.2 _ _⟩
  · intro i hi
    refine lt_of_le_of_ne (fun x => ?_) (Finset.mem_filter.mp hi).2.symm
    exact apply_ite (fun t => 0 ≤ t) _ _ _ |>.mpr (by split; exact h.le _; exact le_rfl)
  · exact fun i _ j _ x hi hj => (hx i x hi).1.symm.trans (hx j x hj).1
  · intro i _ x hi
    exact (div_eq_iff hi).mp (by rw [(hx i x hi).2, (hx i x hi).1])

include len res in
lemma lift {F : Level} (h : p ≤ q) (ha : (q - p).Valid F) (m) (hm : ok F m) :
    ∃ e, Over F e ∧ ∀ t,
      ((e.eval (marks j q)).level t).pull (W.incl h) = (marks j p m).level t := by
  cases m with
  | jet i x => exact ⟨.atom (.jet i x), by simpa [Over] using hm, res.pull h _⟩
  | pin c =>
    by_cases hc : c.IsPin ∧ 0 < c
    · obtain ⟨s,f,hs,hf,hpos,he,hu,hb⟩ := pieces ha ⟨hc.1,hm hc⟩ hc.2
      refine ⟨.infFinset hs (fun i => ((Term.atom (.pin (f i))).shift (-i)).scale 1), ?_, ?_⟩
      · intro m hm
        rw [Term.mem_vars_infFinset] at hm
        simp only [Term.vars_scale, Term.vars_shift, Term.vars_atom, Finset.mem_singleton] at hm
        obtain ⟨i,_,rfl⟩ := hm
        exact fun _ => (hf i).2
      · simp only [marks, Term.eval_infFinset, Term.eval, Wire.mark_pin, hc.1,
          fun i => (hf i).1]
        simpa only [inv_one] using (len.below _).pull_depth_mix h hs hpos
          (a := fun _ => 1) (b := fun i => i) (fun _ _ => zero_lt_one) (d := c) (by simpa) hu hb
    refine ⟨.const 0, by simp [Over], fun t => ?_⟩
    rw [Term.eval, marks, Wire.mark_pin_of_neg _ _ _ _ hc,
      Score.level_const, Score.level_zero]
    split
    · rw [Subobject.pull_top]
    · rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]; infer_instance

variable [Fintype ι] [DecidableEq ι] [∀ i, (P i).IsArith]
include len res in
public lemma lower {p' q' : Pole}
    (hp : p.Valid K.F) (hq : q.Valid K.F) (h : p ≤ q) (h' : p' ≤ q')
    (gap : q - p = q' - p') :
    LowerPair (W.incl h') (roomIncl (K.coords P a) K.F p q)
      (fun m => m.AtLevel K.F)
      (W.mark P q' (fun i x => j q' ⟨i,x⟩)) (K.mark P a q)
      (W.mark P p' (fun i x => j p' ⟨i,x⟩)) (K.mark P a p) := by
  obtain ⟨d,rfl,rfl⟩ : ∃ d, p' = p + d ∧ q' = q + d :=
    ⟨p'-p, by abel, by rw [sub_eq_sub_iff_add_eq_add] at gap; rw [← add_sub_assoc, gap]; abel⟩
  exact {
    gate := exists_gate len K a j d hp hq h
    bounded_v m _ := W.mark_bounded _ _ _ (fun _ _ => res.bounded _ _) m
    bounded_w m _ := Canvas.mark_bounded ..
    atom := sync_atom len res K a d hp hq h
    lift := lift len res _ (gap ▸ hq.sub hp)
  }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dip
