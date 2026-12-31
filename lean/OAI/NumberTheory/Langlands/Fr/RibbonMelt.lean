module

public import OAI.NumberTheory.Langlands.Fr.RibbonBasic

/-!
Cell paint, ribbon assembly and tie invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

variable [Fintype ι] [DecidableEq ι]

namespace Cell

variable {c : Cell p ι} {d d' : ι → ℝ}

lemma diagFr_val (a : ι → Rˣ) : (diagFr a).val = diagonal (fun i => (a i).val) := rfl

lemma col_lower (c : Cell p ι) (i : ι) :
    c.lower.val.col i = (if i ∈ c.pick then c.factor.val else 1) • c.frame.val.col i := by
  rw [lower, Units.val_mul, diagFr_val]
  ext j
  simp only [col_apply, mul_diagonal, Pi.smul_apply, smul_eq_mul]
  split <;> exact mul_comm _ _

lemma Fit.lower_le (h : c.Fit) : deck c.lower ≤ deck c.frame := by
  rw [deck_le]
  intro i
  rw [col_lower]
  split
  · obtain ⟨x, hx⟩ := h.integral
    rw [← hx, algebraMap_smul]
    exact (deck c.frame).smul_mem _ (col_mem_deck ..)
  · rw [one_smul]
    exact col_mem_deck ..

lemma thread_le_lower {i : ι} (hi : i ∉ c.pick) :
    thread c.frame i ≤ deck c.lower := by
  rw [thread_le]
  simpa [col_lower, hi] using col_mem_deck c.lower i

lemma paint_le {M : Mod} :
    c.paint d ≤ M ↔ ∀ i ∈ c.pick, lag (d i) (thread c.frame i) ≤ M :=
  iSup₂_le_iff

lemma le_paint {i : ι} (hi : i ∈ c.pick) :
    lag (d i) (thread c.frame i) ≤ c.paint d :=
  paint_le.mp le_rfl i hi

lemma paint_anti (h : ∀ i ∈ c.pick, d i ≤ d' i) :
    c.paint d' ≤ c.paint d :=
  paint_le.mpr fun i hi => (lag_anti (h i hi)).trans (le_paint hi)

lemma paint_le_deck : c.paint d ≤ deck c.frame :=
  paint_le.mpr fun _ _ => lag_le_self.trans (thread_le_deck _)

lemma lag_frame_le {u : ℝ} (h : ∀ i ∈ c.pick, d i ≤ u) :
    lag u (deck c.frame) ≤ c.paint d ⊔ lag u (deck c.lower) := by
  rw [← iSup_thread, lag_iSup]
  refine iSup_le fun i => ?_
  by_cases hi : i ∈ c.pick
  · exact ((lag_anti (h i hi)).trans (le_paint hi)).trans le_sup_left
  · exact (lag_mono (thread_le_lower hi)).trans le_sup_right

end Cell

namespace Ribbon

variable {α : Type} {r s : Ribbon p ι α} {c : α → Cell p ι} {d d' : α → ι → ℝ}

lemma melt_le {M : Mod} :
    r.melt c d ≤ M ↔ deck r.last ≤ M ∧ ∀ a ∈ r.steps, (c a).paint (d a) ≤ M :=
  sup_le_iff.trans (and_congr_right' iSup₂_le_iff)

lemma last_le_melt : deck r.last ≤ r.melt c d := le_sup_left

lemma paint_le_melt {a : α} (ha : a ∈ r.steps) :
    (c a).paint (d a) ≤ r.melt c d :=
  (melt_le.mp le_rfl).2 a ha

lemma melt_anti (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, d a i ≤ d' a i) :
    r.melt c d' ≤ r.melt c d :=
  melt_le.mpr ⟨last_le_melt, fun a ha => (Cell.paint_anti (h a ha)).trans (paint_le_melt ha)⟩

lemma melt_congr (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, d a i = d' a i) :
    r.melt c d = r.melt c d' :=
  le_antisymm (melt_anti fun a ha i hi => (h a ha i hi).ge)
    (melt_anti fun a ha i hi => (h a ha i hi).le)

lemma melt_nil (h : r.steps = []) : r.melt c d = deck r.last := by simp [melt, h]

lemma melt_cons {a : α} (h : r.steps = a :: s.steps) (hl : r.last = s.last) :
    r.melt c d = (c a).paint (d a) ⊔ s.melt c d := by
  refine eq_of_forall_ge_iff fun M => ?_
  rw [melt_le, sup_le_iff, melt_le, hl, h, List.forall_mem_cons, and_left_comm]

lemma Fit.induction {motive : Ribbon p ι α → Prop} (hr : r.Fit c)
    (nil : ∀ r : Ribbon p ι α, r.steps = [] → deck r.first = deck r.last → motive r)
    (cons : ∀ (r s : Ribbon p ι α) (a : α), r.steps = a :: s.steps → r.last = s.last →
      deck r.first = deck (c a).frame → s.first = (c a).lower →
      (c a).Fit → s.Fit c → motive s → motive r) :
    motive r := by
  induction h : r.steps generalizing r with
  | nil => exact nil r h (by simpa [Fit, h, Joins] using hr)
  | cons a l ih =>
    rw [Fit, h, Joins] at hr
    exact cons r ⟨_, _, _⟩ a h rfl hr.1 rfl hr.2.1 hr.2.2 (ih hr.2.2 rfl)

lemma Fit.melt_le_first (hr : r.Fit c) (d : α → ι → ℝ) :
    r.melt c d ≤ deck r.first := by
  refine hr.induction (motive := fun r => r.melt c d ≤ deck r.first) ?_ ?_
  · intro r h h'
    rw [melt_nil h, h']
  · intro r s a h hl hu hd hc _ ih
    rw [melt_cons h hl, hu]
    rw [hd] at ih
    exact sup_le Cell.paint_le_deck (ih.trans hc.lower_le)

lemma Fit.last_le_first (hr : r.Fit c) : deck r.last ≤ deck r.first :=
  last_le_melt.trans (hr.melt_le_first 0)

lemma Fit.lag_first_le (hr : r.Fit c) {u : ℝ}
    (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, d a i ≤ u) :
    lag u (deck r.first) ≤ r.melt c d := by
  refine hr.induction (motive := fun r =>
    (∀ a ∈ r.steps, ∀ i ∈ (c a).pick, d a i ≤ u) →
    lag u (deck r.first) ≤ r.melt c d) ?_ ?_ h
  · intro r h h' _
    rw [melt_nil h, h']
    exact lag_le_self
  · intro r s a h hl hu hd _ _ ih hm
    rw [melt_cons h hl, hu]
    rw [h, List.forall_mem_cons] at hm
    rw [hd] at ih
    exact (Cell.lag_frame_le hm.1).trans (sup_le_sup le_rfl (ih hm.2))

lemma Fit.zero_melt (hr : r.Fit c)
    (h : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, d a i ≤ 0) :
    r.melt c d = deck r.first :=
  le_antisymm (hr.melt_le_first d) (by simpa using hr.lag_first_le h)

@[simps] def append (r s : Ribbon p ι α) : Ribbon p ι α :=
  ⟨r.first, s.last, r.steps ++ s.steps⟩

lemma joins_append {l l' : List α} {U L : Mod} :
    Joins c (l ++ l') U L ↔ ∃ M, Joins c l U M ∧ Joins c l' M L := by
  induction l generalizing U with
  | nil => simp [Joins]
  | cons a l ih => simp only [List.cons_append, Joins, ih, and_assoc, exists_and_left]

lemma Fit.append (hr : r.Fit c) (hs : s.Fit c) (h : deck r.last = deck s.first) :
    (r.append s).Fit c :=
  joins_append.mpr ⟨_, hr, h.symm ▸ hs⟩

lemma Ordered.append {T : ℝ} (hr : r.Ordered c d T) (hs : s.Ordered c d T)
    (h : ∀ a ∈ r.steps, ∀ b ∈ s.steps,
      ∀ i ∈ (c a).pick, ∀ j ∈ (c b).pick, d b j ≤ d a i) :
    (r.append s).Ordered c d T :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hr.mem a) (hs.mem a),
    List.pairwise_append.mpr ⟨hr.desc, hs.desc, h⟩⟩

lemma sum_append : (r.append s).sum c d = r.sum c d + s.sum c d := by simp [sum]

lemma melt_append :
    (r.append s).melt c d = (⨆ a ∈ r.steps, (c a).paint (d a)) ⊔ s.melt c d := by
  refine eq_of_forall_ge_iff fun M => ?_
  rw [melt_le, sup_le_iff, melt_le, iSup₂_le_iff, append_steps, append_last,
    List.forall_mem_append, and_left_comm]

lemma melt_append_zero (hs : s.Fit c) (h : deck r.last = deck s.first)
    (hd : ∀ a ∈ s.steps, ∀ i ∈ (c a).pick, d a i ≤ 0) :
    (r.append s).melt c d = r.melt c d := by
  rw [melt_append, hs.zero_melt hd, ← h, sup_comm]
  rfl

lemma melt_prepend_deep {T : ℝ}
    (hd : ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, T ≤ d a i) :
    (r.append s).melt c d ⊔ deep p ι T = s.melt c d ⊔ deep p ι T := by
  rw [melt_append, sup_assoc]
  exact sup_eq_right.mpr (iSup₂_le fun a ha => Cell.paint_le.mpr fun i hi =>
    (lag_anti (hd a ha i hi)).trans (lag_le_deep.trans le_sup_right))

lemma melt_mono (h : ∀ a ∈ r.steps, a ∈ s.steps) (hl : deck r.last ≤ deck s.last) :
    r.melt c d ≤ s.melt c d :=
  melt_le.mpr ⟨hl.trans last_le_melt, fun a ha => paint_le_melt (h a ha)⟩

lemma Fit.cut (hr : r.Fit c) {l k : List α} {a : α} (he : r.steps = l ++ a :: k) :
    (Ribbon.mk r.first (c a).frame l).Fit c ∧ (c a).Fit ∧
    (Ribbon.mk (c a).lower r.last k).Fit c := by
  rw [Fit, he, joins_append] at hr
  obtain ⟨M, h, h'⟩ := hr
  rw [Joins] at h'
  rw [h'.1] at h
  exact ⟨h, h'.2⟩

lemma Fit.cell (hr : r.Fit c) {a : α} (ha : a ∈ r.steps) :
    deck (c a).frame ≤ deck r.first ∧ (c a).Fit ∧ deck r.last ≤ deck (c a).lower := by
  obtain ⟨_, _, he⟩ := List.append_of_mem ha
  obtain ⟨hx, hc, hy⟩ := hr.cut he
  exact ⟨hx.last_le_first, hc, hy.last_le_first⟩

lemma Fit.lag_lower_le (hr : r.Fit c) {l k : List α} {a : α} (he : r.steps = l ++ a :: k)
    {u : ℝ} (h : ∀ b ∈ k, ∀ i ∈ (c b).pick, d b i ≤ u) :
    lag u (deck (c a).lower) ≤ r.melt c d :=
  ((hr.cut he).2.2.lag_first_le h).trans (melt_mono
    (fun _ hb => he.symm ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) le_rfl)

end Ribbon

namespace Ribbon

variable {α : Type} {rs : ℝ → Ribbon p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T S u : ℝ} {w : ℝ → α → ι → ℝ}

lemma Based.shorten (hr : Based rs c g b T) (h : S ≤ T) : Based rs c g b S :=
  ⟨hr.step, hr.fit, hr.le, hr.lower.mono h, hr.upper.mono h⟩

lemma Based.bounds_first (hr : Based rs c g b T) : Bounds g b (fun u => (rs u).first) T :=
  ⟨hr.step.map _, hr.le, hr.lower.trans
    (fun u hu => subAt_of_deck_le (hr.fit u hu).last_le_first _), hr.upper⟩

lemma Based.bounds_last (hr : Based rs c g b T) : Bounds g b (fun u => (rs u).last) T :=
  ⟨hr.step.map _, hr.le, hr.lower, fun u hu =>
    (subAt_of_deck_le (hr.fit u hu).last_le_first _).trans (hr.upper u hu)⟩

lemma Weights.depth (hw : Weights rs c T w) (hu : u ∈ slit p) :
    (rs u).Ordered c (fun a i => w u a i * Real.exp (-u)) (T * Real.exp (-u)) := by
  have hp := (Real.exp_pos (-u)).le
  obtain ⟨hm, hd⟩ := hw.ord u hu
  refine ⟨fun a ha i hi => ?_, hd.imp fun h i hi j hj =>
    mul_le_mul_of_nonneg_right (h i hi j hj) hp⟩
  exact ⟨mul_nonneg (hm a ha i hi).1 hp, mul_le_mul_of_nonneg_right (hm a ha i hi).2 hp⟩

lemma weights_const (hs : S ∈ Set.Icc 0 T) : Weights rs c T (fun _ _ _ => S) :=
  ⟨hs.1.trans hs.2, fun _ _ => continuous_const, fun _ _ => ⟨fun _ _ _ _ => hs,
    List.pairwise_of_forall (fun _ _ _ _ _ _ => le_rfl)⟩⟩

end Ribbon
end OAI.NumberTheory.Langlands.Fr
