module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.Analysis.AsymptoticField.Scalar
public import OAI.Analysis.AsymptoticField.Point
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Line graph: frequencies, adjacency, chords

Line assignments and their arithmetic. In particular, we prove that the
only quadratic collisions at a primary among active labels come from the
couplings on incident edges in that group.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FrequencyGraph

section
variable {r : FrequencyGraph} {i j : r.Idx}

/-! ### Adjacent pairs -/

lemma spin_iff : r.Spin i ↔ r.m i.1 ≠ 0 := by
  cases e : i.1.2 <;> simp [Spin, m, e]

lemma Spin.m_ne (hi : r.Spin i) : r.m i.1 ≠ 0 := spin_iff.mp hi

lemma Arrow.adj (h : r.Arrow i j) : r.Adj i j := Or.inl h

@[simp] lemma mem_neighbors : j ∈ r.neighbors i ↔ r.Adj i j := by
  classical
  simp [neighbors]

lemma Adj.symm (h : r.Adj i j) : r.Adj j i := Or.symm h

lemma Adj.group (h : r.Adj i j) : i.1.1 = j.1.1 :=
  h.elim Arrow.group fun h => h.group.symm

lemma Adj.spin (h : r.Adj i j) : r.Spin i :=
  h.elim Arrow.spin fun h => by rw [Spin, ← h.group]; exact h.spin

lemma Adj.index (h : r.Adj i j) : i.2 = 0 ↔ j.2 ≠ 0 := by
  rcases h with h | h <;> simp [h.root, h.leaf]

lemma Adj.ne (h : r.Adj i j) : i ≠ j := by
  rintro rfl
  exact iff_not_self h.index

lemma Adj.abs_m (h : r.Adj i j) : |r.m i.1| = |r.m j.1| := by
  simp [m, h.group, apply_ite abs]

lemma Adj.m_eq (h : r.Adj i j) : r.m i.1 = r.m j.1 ↔ i.1 = j.1 := by
  have : -r.mode j.1.1 ≠ r.mode j.1.1 := neg_ne_self.mpr h.symm.spin
  cases hi : i.1.2 <;> cases hj : j.1.2 <;>
    simp [m, hi, hj, h.group, Prod.ext_iff, this, this.symm]

lemma Adj.edge (h : r.Adj i j) :
    ∃ e, (i = r.root e ∧ j = r.leaf e) ∨ (i = r.leaf e ∧ j = r.root e) := by
  rcases h with h | h
  · exact ⟨⟨(i, j), h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(j, i), h⟩, Or.inr ⟨rfl, rfl⟩⟩

variable (r)

lemma arrow (e) : r.Arrow (r.root e) (r.leaf e) := e.property

lemma root_ne_leaf (e f) : r.root e ≠ r.leaf f :=
  ne_of_apply_ne Prod.snd (by rw [(r.arrow e).root]; exact (r.arrow f).leaf.symm)

/-! ### Frequencies -/

@[simp] lemma tl_at (i n σ) : Label.tl (r.atLabel i n σ) = r.line i := rfl
@[simp] lemma m_at (i n σ) : Label.m (r.atLabel i n σ) = n := rfl
@[simp] lemma shift_at (i n σ) : (r.atLabel i n σ).2 = σ := rfl

@[simp] lemma tl_primary (i) : Label.tl (r.primary i) = r.line i := rfl
@[simp] lemma tl_partner (i) : Label.tl (r.partner i) = r.line i := rfl
@[simp] lemma tl_ctrl (i j) : Label.tl (r.ctrl i j) = r.line i - r.line j := rfl

@[simp] lemma m_primary (i) : Label.m (r.primary i) = r.m i.1 := rfl
@[simp] lemma m_partner (i) : Label.m (r.partner i) = 0 := rfl
@[simp] lemma shift_primary (i) : (r.primary i).2 = 0 := rfl
@[simp] lemma shift_partner (i) : (r.partner i).2 = r.shift i := rfl
@[simp] lemma shift_ctrl (i j) : (r.ctrl i j).2 = 0 := rfl

@[simp] lemma charge_line (i) : TL.charge (r.line i) = 1 := by
  simp [line, TL.charge, TL.line]

lemma line_eval (i j) [DecidableEq r.Idx] :
    (r.line i).1 (r.index j) = if i = j then 1 else 0 := by
  simp [line, TL.line, Finsupp.single_apply]

lemma line_injective : Function.Injective r.line := by
  classical
  intro i j h
  by_contra hne
  simpa [line_eval, hne] using congrArg (fun l : TL => l.1 (r.index j)) h

lemma primary_injective : Function.Injective r.primary :=
  fun _ _ h => r.line_injective (congrArg Label.tl h)

lemma partner_injective : Function.Injective r.partner :=
  fun _ _ h => r.line_injective (congrArg Label.tl h)

lemma primary_ne_partner (i j) : r.primary i ≠ r.partner j :=
  ne_of_apply_ne Prod.snd (r.shift_ne _).symm

@[simp] lemma m_ctrl (i j) : Label.m (r.ctrl i j) = 0 := rfl
@[simp] lemma charge_at (i n σ) : Label.charge (r.atLabel i n σ) = 1 := r.charge_line i
@[simp] lemma charge_primary (i) : Label.charge (r.primary i) = 1 := r.charge_line i
@[simp] lemma charge_partner (i) : Label.charge (r.partner i) = 1 := r.charge_line i
@[simp] lemma charge_ctrl (i j) : Label.charge (r.ctrl i j) = 0 := by
  change TL.charge (r.line i - r.line j) = _
  simp

lemma at_injective (n σ) : Function.Injective (r.atLabel · n σ) :=
  fun _ _ h => r.line_injective (congrArg Label.tl h)

lemma at_sub_at (i j n σ) : r.atLabel i n σ - r.atLabel j n σ = r.ctrl i j :=
  Prod.ext (Prod.ext rfl (sub_self _)) (sub_self _)

lemma neg_ctrl (i j) : -(r.ctrl i j) = r.ctrl j i :=
  Prod.ext (Prod.ext (neg_sub ..) neg_zero) neg_zero

lemma ctrl_injective (i) : Function.Injective (r.ctrl i) :=
  fun _ _ h => r.line_injective (sub_right_injective (congrArg Label.tl h))

lemma line_sub_inj {i j i' j'} (hne : i ≠ j)
    (h : r.line i - r.line j = r.line i' - r.line j') :
    i = i' ∧ j = j' := by
  classical
  have hi : i' = i := by
    by_contra hi
    have := congrArg (fun l : TL => l.1 (r.index i)) h
    simp [line_eval, hne.symm, hi] at this
    split at this <;> contradiction
  subst i'
  exact ⟨rfl, r.line_injective (sub_right_injective h)⟩

lemma ctrl_inj {i j i' j'} (hne : i ≠ j)
    (h : r.ctrl i j = r.ctrl i' j') : i = i' ∧ j = j' :=
  r.line_sub_inj hne (congrArg Label.tl h)

lemma a_mem (i) : TL.a (r.line i) ∈ r.Interval i := r.chooseLine.choose_spec i

lemma a_pos {i} (hi : i.2 = 0) : 0 < TL.a (r.line i) := by
  have := r.a_mem i
  rw [Interval, ite_eq_left hi] at this
  exact lt_trans zero_lt_one this.1

lemma a_neg {i} (hi : i.2 ≠ 0) : TL.a (r.line i) < 0 := by
  have := r.a_mem i
  rw [Interval, ite_eq_right hi] at this
  exact lt_trans this.2 (neg_neg_of_pos zero_lt_one)

lemma a_ne (i) : TL.a (r.line i) ≠ 0 :=
  if hi : i.2 = 0 then (r.a_pos hi).ne' else (r.a_neg hi).ne

lemma coupling_symm (i j) : r.coupling i j = r.coupling j i := by
  unfold coupling
  rw [abs_sub_comm, mul_comm |TL.a _|, sub_sq_comm]

lemma abs_a (i) : |TL.a (r.line i)| ∈ Set.Ioo 1 (1 + 1 / 1000) := by
  have := r.a_mem i
  unfold Interval at this
  split at this
  · rwa [abs_of_pos (r.a_pos ‹_›)]
  · rw [abs_of_neg (r.a_neg ‹_›)]
    exact ⟨by simpa using neg_lt_neg this.2, by simpa using neg_lt_neg this.1⟩

lemma line_ne_neg (i j) : r.line i ≠ -(r.line j) :=
  ne_of_apply_ne TL.charge (by simp)

variable {r}

lemma Adj.sign (h : r.Adj i j) :
    TL.a (r.line i) * TL.a (r.line j) < 0 := by
  rcases h with h | h
  · exact mul_neg_of_pos_of_neg (r.a_pos h.root) (r.a_neg h.leaf)
  · exact mul_neg_of_neg_of_pos (r.a_neg h.leaf) (r.a_pos h.root)

lemma offset_ne (h : i ≠ j) : offset (r.primary i) ≠ offset (r.primary j) := by
  simp only [offset, tl_primary, ne_eq, div_eq_div_iff (r.a_ne _) (r.a_ne _),
    neg_mul, neg_inj]
  intro h'
  have e : TL.a (r.line i) * TL.b (r.line j) = TL.a (r.line j) * TL.b (r.line i) := by
    rw [mul_comm, ← h', mul_comm]
  classical
  have := TL.alphabet.separate (r.line i).1 (r.line j).1 e (r.index j)
  simp only [line_eval, h, ite_true, ite_false, Int.cast_zero,
    Int.cast_one, mul_one, mul_zero] at this
  exact r.a_ne i this

/-- Nondegeneracy of the interaction on each edge. -/
lemma Adj.coupling_ne (h : r.Adj i j) : r.coupling i j ≠ 0 := by
  have e : TL.a (r.line i) ≠ TL.a (r.line j) := fun e =>
    not_lt_of_ge (e ▸ mul_self_nonneg _) (e ▸ h.sign)
  unfold coupling
  apply div_ne_zero
  · exact neg_ne_zero.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr e))
  · exact mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr (r.a_ne _))
      (abs_ne_zero.mpr (r.a_ne _)))
      (pow_ne_zero _ (sub_ne_zero.mpr (offset_ne h.ne)))

/-! ### Seeds and auxiliary labels -/

lemma Adj.bent_eq (h : r.Adj i j) : r.bent i j = r.ctrl i j ↔ i.1 = j.1 := by
  rw [← h.m_eq]
  constructor
  · intro e
    simpa [bent, sub_eq_zero] using congrArg Label.m e
  · intro e
    rw [bent, primary, primary, e, at_sub_at]

variable (r)

lemma seed_injective : Function.Injective r.seed := by
  rintro (i | i | e) (j | j | f) h <;> simp only [seed] at h
  · rw [Subtype.ext (r.primary_injective h)]
  · exact False.elim (r.primary_ne_partner _ _ h)
  · simpa using congrArg Label.charge h
  · exact False.elim (r.primary_ne_partner _ _ h.symm)
  · rw [r.partner_injective h]
  · simpa using congrArg Label.charge h
  · simpa using congrArg Label.charge h
  · simpa using congrArg Label.charge h
  · have hh := r.ctrl_inj (r.root_ne_leaf _ _) h
    rw [Subtype.ext (Prod.ext hh.1 hh.2 : e.val = f.val)]

lemma seed_ne_neg (s s') : r.seed s ≠ -(r.seed s') := by
  cases s <;> cases s' <;> intro h
  all_goals
    have := congrArg Label.charge h
    simp [seed] at this
  simp only [seed, neg_ctrl] at h
  exact r.root_ne_leaf _ _ (r.ctrl_inj (r.root_ne_leaf _ _) h).1

@[simp] lemma m_seed (s) : Label.m (r.seed s) = 0 := by
  rcases s with i | i | e <;> simp [seed]
  exact not_not.mp (mt spin_iff.mpr i.property)

lemma tl_seedFreq (s) : Label.tl (r.seedFreq s) = Label.tl (r.seed s) := by
  cases s <;> rfl

lemma shift_seedFreq (s) : (r.seedFreq s).2 = (r.seed s).2 := by
  cases s <;> simp [seedFreq, seed, bent]

lemma aux_injective : Function.Injective r.aux :=
  fun _ _ h => Subtype.ext (r.seed_injective h)

lemma aux_ne_neg (s s') : r.aux s ≠ -(r.aux s') := r.seed_ne_neg _ _

@[simp] lemma m_aux (s) : Label.m (r.aux s) = 0 := r.m_seed _

/-! ### Active and critical labels -/

variable {r} {l : Label}

lemma Active.neg (h : r.Active l) : r.Active (-l) := by
  rcases h with ⟨i, h⟩ | ⟨i, j, h, rfl⟩
  · exact Or.inl ⟨i, by rw [map_neg, neg_eq_iff_eq_neg, neg_inj]; exact h.symm⟩
  · exact Or.inr ⟨_, _, h.symm, r.neg_ctrl ..⟩

@[simp] lemma active_neg : r.Active (-l) ↔ r.Active l :=
  ⟨fun h => neg_neg l ▸ h.neg, Active.neg⟩

@[simp] lemma critical_neg : r.Critical (-l) ↔ r.Critical l := by
  simp only [Critical, map_neg, neg_eq_iff_eq_neg, neg_neg]
  exact exists_congr fun _ => and_congr Iff.rfl or_comm

@[simp] lemma selected_neg : r.Selected (-l) ↔ r.Selected l := by
  simp only [Selected, map_neg, neg_eq_iff_eq_neg, neg_neg, abs_neg]
  exact exists_congr fun _ => and_congr Iff.rfl (and_congr or_comm Iff.rfl)

@[simp] lemma resonant_neg : r.Resonant (-l) ↔ r.Resonant l := by
  simp only [Resonant, neg_eq_iff_eq_neg, neg_neg]
  exact exists_congr fun _ => and_congr Iff.rfl or_comm

@[simp] lemma pureWave_neg : r.PureWave (-l) ↔ r.PureWave l := by
  simp only [PureWave, resonant_neg, neg_eq_iff_eq_neg, neg_neg]
  exact or_congr Iff.rfl (exists_congr fun _ => or_comm)

lemma Critical.neg (h : r.Critical l) : r.Critical (-l) := critical_neg.mpr h
lemma Selected.neg (h : r.Selected l) : r.Selected (-l) := selected_neg.mpr h
lemma Resonant.neg (h : r.Resonant l) : r.Resonant (-l) := resonant_neg.mpr h
lemma PureWave.neg (h : r.PureWave l) : r.PureWave (-l) := pureWave_neg.mpr h

lemma Critical.active (h : r.Critical l) : r.Active l := by
  obtain ⟨i, -, hi⟩ := h
  exact Or.inl ⟨i, hi⟩

lemma Selected.critical (h : r.Selected l) : r.Critical l := by
  obtain ⟨i, hi, hl, -⟩ := h
  exact ⟨i, hi, hl⟩

lemma Selected.m_ne (h : r.Selected l) : Label.m l ≠ 0 := by
  obtain ⟨i, hi, -, hm⟩ := h
  rwa [← abs_ne_zero, hm, abs_ne_zero, ← spin_iff]

lemma Spin.resonant (h : r.Spin i) : r.Resonant (r.primary i) :=
  ⟨i, h, Or.inl rfl⟩

lemma Resonant.selected (h : r.Resonant l) : r.Selected l := by
  obtain ⟨i, hi, rfl | rfl⟩ := h
  · exact ⟨i, hi, Or.inl rfl, rfl⟩
  · exact selected_neg.mpr ⟨i, hi, Or.inl rfl, rfl⟩

lemma Resonant.pureWave (h : r.Resonant l) : r.PureWave l := Or.inl h

lemma Adj.active_ctrl (h : r.Adj i j) : r.Active (r.ctrl i j) :=
  Or.inr ⟨_, _, h, rfl⟩

lemma not_critical_ctrl : ¬ r.Critical (r.ctrl i j) := by
  rintro ⟨_, -, h | h⟩ <;> simpa using congrArg TL.charge h

lemma Critical.charge (h : r.Critical l) : |Label.charge l| = 1 := by
  obtain ⟨_, -, hi⟩ := h
  change |TL.charge (Label.tl l)| = 1
  rcases hi with h | h <;> simp [h]

lemma Active.count_abs_one (h : r.Active l) : ∃ k, |(Label.tl l).1 k| = 1 := by
  classical
  rcases h with ⟨i, h | h⟩ | ⟨i, j, h, rfl⟩
  · exact ⟨r.index i, by simp [h, line_eval]⟩
  · exact ⟨r.index i, by simp [h, line_eval]⟩
  · exact ⟨r.index i, by simp [line_eval, h.ne.symm]⟩

lemma Active.isK (h : r.Active l) : Label.isK l := by
  obtain ⟨k, hk⟩ := h.count_abs_one
  intro h
  simp [h] at hk

lemma Active.plate_zero (h : r.Active l) : Label.j l = 0 := by
  have hz (i) : (r.line i).2 = 0 := rfl
  change (Label.tl l).2 = 0
  rcases h with ⟨i, h | h⟩ | ⟨i, j, -, rfl⟩
  · simp [h, hz]
  · simp [h, hz]
  · simp [hz]

variable (r)

lemma active_at (i n σ) : r.Active (r.atLabel i n σ) :=
  Or.inl ⟨i, Or.inl rfl⟩
lemma active_primary (i) : r.Active (r.primary i) := r.active_at ..
lemma active_partner (i) : r.Active (r.partner i) := r.active_at ..
lemma active_seed (s) : r.Active (r.seed s) := by
  cases s with
  | prim _ => exact r.active_primary _
  | mate _ => exact r.active_partner _
  | edge e => exact (r.arrow e).adj.active_ctrl

lemma active_aux (s) : r.Active (r.aux s) := r.active_seed _

lemma pureWave_seed (s) : r.PureWave (r.seed s) := Or.inr ⟨s, Or.inl rfl⟩

lemma critical_at (i n σ) : r.Critical (r.atLabel i n σ) ↔ r.Spin i := by
  simp [Critical, r.line_ne_neg, r.line_injective.eq_iff, -Prod.exists]

lemma selected_at (i n σ) :
    r.Selected (r.atLabel i n σ) ↔ r.Spin i ∧ |n| = |r.m i.1| := by
  simp [Selected, r.line_ne_neg, r.line_injective.eq_iff, -Prod.exists, ← and_assoc]

lemma resonant_at (i n σ) :
    r.Resonant (r.atLabel i n σ) ↔ r.Spin i ∧ n = r.m i.1 ∧ σ = 0 := by
  constructor
  · rintro ⟨j, hj, h | h⟩
    · obtain rfl := r.line_injective (congrArg Label.tl h)
      exact ⟨hj, congrArg Label.m h, congrArg Prod.snd h⟩
    · simpa using congrArg Label.charge h
  · rintro ⟨hi, rfl, rfl⟩
    exact hi.resonant

variable {r}

lemma PureWave.active (h : r.PureWave l) : r.Active l := by
  rcases h with h | ⟨s, rfl | rfl⟩
  · exact h.selected.critical.active
  · exact r.active_seed _
  · exact (r.active_seed _).neg

lemma Critical.cases (h : r.Critical l) :
    ∃ i n σ, r.Spin i ∧ (l = r.atLabel i n σ ∨ l = -(r.atLabel i n σ)) := by
  obtain ⟨i, hi, h | h⟩ := h
  · exact ⟨i, Label.m l, l.2, hi, Or.inl (Prod.ext (Prod.ext h rfl) rfl)⟩
  · have h' : Label.tl (-l) = r.line i := by simp [h]
    exact ⟨i, Label.m (-l), (-l).2, hi, Or.inr (neg_eq_iff_eq_neg.mp
      (Prod.ext (Prod.ext h' rfl) rfl))⟩

/-! ### Quadratic phases -/

lemma Active.charge_le (h : r.Active l) : |Label.charge l| ≤ 1 := by
  change |TL.charge (Label.tl l)| ≤ 1
  rcases h with ⟨i, h | h⟩ | ⟨i, j, -, rfl⟩
  · simp [h]
  · simp [h]
  · simp

lemma Active.charge_zero (h : r.Active l) (hz : Label.charge l = 0) :
    ∃ i j, r.Adj i j ∧ l = r.ctrl i j := by
  change TL.charge (Label.tl l) = 0 at hz
  rcases h with ⟨i, h | h⟩ | h
  · simp [h] at hz
  · simp [h] at hz
  · exact h

lemma Active.charge_one (h : r.Active l) (ho : Label.charge l = 1) :
    ∃ i, Label.tl l = r.line i := by
  rcases h with ⟨i, h | h⟩ | ⟨i, j, -, rfl⟩
  · exact ⟨i, h⟩
  · change TL.charge (Label.tl l) = 1 at ho
    simp [h] at ho
  · simp at ho

private lemma collision_aux {l l' : Label} (h : r.Active l) (h' : r.Active l')
    {n σ} (ha : l + l' = r.atLabel i n σ) (ha' : Label.charge l' = 0) :
    ∃ j, r.Adj i j ∧ l = r.atLabel j n σ := by
  have hl := congrArg Label.charge ha
  simp [ha'] at hl
  obtain ⟨u, v, had, rfl⟩ := h'.charge_zero ha'
  obtain ⟨j, hj⟩ := h.charge_one hl
  have he := congrArg Label.tl ha
  simp [hj] at he
  obtain ⟨rfl, rfl⟩ := r.line_sub_inj had.ne (eq_sub_of_add_eq' he)
  refine ⟨_, had, ?_⟩
  rw [← r.at_sub_at _ _ n σ, add_comm] at ha
  exact add_left_cancel (ha.trans (sub_add_cancel ..).symm)

variable (r)

/-- Only the intended pairs can couple to a critical wave. -/
lemma collision {l l' : Label} (h : r.Active l) (h' : r.Active l')
    (i : r.Idx) (n σ) (ha : l + l' = r.atLabel i n σ) :
    ∃ j, r.Adj i j ∧ (l = r.atLabel j n σ ∨ l' = r.atLabel j n σ) := by
  have := congrArg Label.charge ha
  simp at this
  have hb : Label.charge l' = 0 ∨ Label.charge l = 0 := by
    have := abs_le.mp h.charge_le
    have := abs_le.mp h'.charge_le
    omega
  rcases hb with hb | hb
  · obtain ⟨j, hj, hj'⟩ := collision_aux h h' ha hb
    exact ⟨j, hj, .inl hj'⟩
  · obtain ⟨j, hj, hj'⟩ := collision_aux h' h ((add_comm ..).trans ha) hb
    exact ⟨j, hj, .inr hj'⟩

variable {r}

lemma PureWave.resonant (h : r.PureWave l) (hm : Label.m l ≠ 0) : r.Resonant l := by
  rcases h with h | ⟨s, rfl | rfl⟩
  · exact h
  · simp at hm
  · simp at hm

lemma PureWave.is_primary (h : r.PureWave l) (hm : Label.m l ≠ 0)
    (hi : Label.tl l = r.line i) : l = r.primary i := by
  obtain ⟨j, -, rfl | rfl⟩ := h.resonant hm
  · rw [r.line_injective hi]
  · simpa [r.line_ne_neg] using hi.symm

/-- In the pure construction, the second angular harmonic at
a spinning primary comes only from self-interaction. -/
lemma Spin.high {l l' : Label} {n : ℤ} (hi : r.Spin i)
    (h : r.PureWave l) (h' : r.PureWave l') (hn : 2 ≤ n)
    (ha : l + l' = n • r.primary i) :
    n = 2 ∧ l = r.primary i ∧ l' = r.primary i := by
  -- Charge: positive primary lines must be used on both inputs.
  obtain ⟨rfl, hc, hc'⟩ : n = 2 ∧ Label.charge l = 1 ∧ Label.charge l' = 1 := by
    have := congrArg Label.charge ha
    simp at this
    have := abs_le.mp h.active.charge_le
    have := abs_le.mp h'.active.charge_le
    omega
  rw [two_smul] at ha
  obtain ⟨j, hj⟩ := h.active.charge_one hc
  obtain ⟨j', hj'⟩ := h'.active.charge_one hc'
  have e := congrArg Label.tl ha
  simp [hj, hj'] at e
  -- Temporal frequencies: both on i.
  have ji : j = i := by
    by_contra hne
    exact hne (r.line_sub_inj hne (sub_eq_sub_iff_add_eq_add.mpr e)).1
  subst j
  have ji := r.line_injective (add_left_cancel e)
  subst j'
  -- Angular frequency: at least one nonaxisymmetric, hence primary.
  by_cases hm : Label.m l = 0
  · have hm' : Label.m l' ≠ 0 := by
      have := congrArg Label.m ha
      simp [hm] at this
      have := hi.m_ne
      omega
    obtain rfl := h'.is_primary hm' hj'
    exact ⟨rfl, add_right_cancel ha, rfl⟩
  · obtain rfl := h.is_primary hm hj
    exact ⟨rfl, rfl, add_left_cancel ha⟩

end

/-!
## Chords and diagonal coefficients

The leading resonance interaction matrix on one trio. Its off-diagonal
(coupling) coefficients are Hermitian; its diagonal (from linear dispersion)
is chosen compatibly so the row sums are zero. We want synchronization:
the leaf diagonals equal up to small errors, and their phase opposite
to that of the root. To control the crossover we break this symmetry by
the small real `breaker`; the two root-to-leaf chords are then independent
over the reals.
-/

/-! ### Neighborhood arithmetic -/

variable (r : FrequencyGraph)

def twin (b : r.Blk) : r.Blk := (b.1, !b.2)

@[simp] lemma fst_twin (b) : (r.twin b).1 = b.1 := rfl
@[simp] lemma snd_twin (b) : (r.twin b).2 = !b.2 := rfl
@[simp] lemma twin_twin (b) : r.twin (r.twin b) = b := by simp [twin]

lemma twin_ne (b) : r.twin b ≠ b := ne_of_apply_ne Prod.snd (by simp)

@[simp] lemma m_twin (b) : r.m (r.twin b) = -r.m b := by
  cases h : b.2 <;> simp [m, h]

variable {r} {i j : r.Idx}

/-- Which indices are endpoints of cross edges. -/
def hasCross (r : FrequencyGraph) (i : r.Idx) : Bool := if i.2 = 0 then !i.1.2 else i.1.2

lemma adj_iff (hi : r.Spin i) :
    r.Adj i j ↔ (i.2 = 0 ↔ j.2 ≠ 0) ∧
      (j.1 = i.1 ∨ j.1 = r.twin i.1 ∧ r.hasCross i) := by
  have fac (b : Bool) : b ≤ !b ↔ b = false := by cases b <;> decide
  have fac' (b : Bool) : (!b) ≤ b ↔ b = true := by cases b <;> decide
  constructor
  · intro h
    refine ⟨h.index, ?_⟩
    by_cases e : i.1.2 = j.1.2
    · exact Or.inl (Prod.ext h.group.symm e.symm)
    have f : j.1.2 = !i.1.2 := by cases ei : i.1.2 <;> simp_all
    refine Or.inr ⟨Prod.ext h.group.symm f, ?_⟩
    rcases h with h | h
    · have := h.side
      rw [f] at this
      simpa [hasCross, h.root, fac] using this
    · have := h.side
      rw [f] at this
      simpa [hasCross, h.leaf, fac'] using this
  · rintro ⟨h, e⟩
    have g : i.1.1 = j.1.1 := by rcases e with e | ⟨e, _⟩ <;> simp [e]
    by_cases h0 : i.2 = 0
    · refine Or.inl ⟨hi, g, ?_, h0, h.mp h0⟩
      rcases e with e | ⟨e, c⟩
      · simp [e]
      · simpa [e, hasCross, h0, fac] using c
    · have hj : r.Spin j := by rw [Spin, ← g]; exact hi
      refine Or.inr ⟨hj, g.symm, ?_, not_not.mp (mt h.mpr h0), h0⟩
      rcases e with e | ⟨e, c⟩
      · simp [e]
      · simpa [e, hasCross, h0, fac'] using c

section
variable {M : Type*} [AddCommMonoid M]

private lemma neighbors_sum (hi : r.Spin i) (f : r.Idx → M) :
    let s := fun b => if i.2 = 0 then f (b, 1) + f (b, 2) else f (b, 0)
    ∑ j ∈ r.neighbors i, f j = s i.1 + if r.hasCross i then s (r.twin i.1) else 0 := by
  classical
  let ns (b : r.Blk) : Finset r.Idx :=
    if i.2 = 0 then {(b, 1), (b, 2)} else {(b, 0)}
  have mem (b) (j) : j ∈ ns b ↔ (i.2 = 0 ↔ j.2 ≠ 0) ∧ j.1 = b := by
    simp only [ns]
    split
    · simp [Prod.ext_iff, ← and_or_left, ‹_›, and_comm]
      have : j.2 = 1 ∨ j.2 = 2 ↔ ¬j.2 = 0 := by omega
      tauto
    · simp [Prod.ext_iff, ‹_›, and_comm]
  intro s
  have eq (b) : ∑ j ∈ ns b, f j = s b := by
    simp only [ns, s]
    split <;> simp
  split
  · have : r.neighbors i = ns i.1 ∪ ns (r.twin i.1) := by
      ext j : 1
      simp [adj_iff hi, ‹_ = true›, mem, ← and_or_left]
    rw [this, Finset.sum_union, eq, eq]
    exact Finset.disjoint_left.mpr fun j h hj =>
      r.twin_ne _ (((mem _ _).mp hj).2.symm.trans ((mem _ _).mp h).2)
  · have : r.neighbors i = ns i.1 := by
      ext j : 1
      simp [adj_iff hi, ‹¬_›, mem]
    rw [this, eq, add_zero]

lemma neighbors_sum_root (hi : r.Spin i) (h0 : i.2 = 0) (f : r.Idx → M) :
    ∑ j ∈ r.neighbors i, f j =
      f (i.1, 1) + f (i.1, 2) +
      if i.1.2 then 0 else (f (r.twin i.1, 1) + f (r.twin i.1, 2)) := by
  cases e : i.1.2 <;> simpa [hasCross, h0, e] using neighbors_sum hi f

lemma neighbors_sum_leaf (hi : r.Spin i) (h0 : i.2 ≠ 0) (f : r.Idx → M) :
    ∑ j ∈ r.neighbors i, f j =
      f (i.1, 0) + if i.1.2 then f (r.twin i.1, 0) else 0 := by
  simpa [hasCross, h0] using neighbors_sum hi f

lemma neighbors_sum_within (hi : r.Spin i) (f : r.Idx → M)
    (h : ∀ j, i.1 ≠ j.1 → f j = 0) :
    ∑ j ∈ r.neighbors i, f j =
      if i.2 = 0 then f (i.1, 1) + f (i.1, 2) else f (i.1, 0) := by
  have this (n) := h (r.twin i.1, n) (r.twin_ne _).symm
  simpa [this] using neighbors_sum hi f

end

/-! ### Diagonal and chords -/

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

def breaker : 𝓡 := cpowN (-0.02 * Ex.x)
lemma norm_breaker : ‖breaker‖ = Real.exp (-0.02 * Ex.x) := norm_cpowN _
lemma norm_breaker_lt : ‖breaker‖ < 1 := by
  rw [norm_breaker, Real.exp_lt_one_iff]
  norm_num [Ex.x]

variable (r)

/-- Diagonal dispersion coefficient. -/
def diag (i : r.Idx) : 𝓒 :=
  if i.2 = 0 then -(2 * cI) else if i.2 = 1 then cI - breaker else cI + breaker

open Classical in
/-- Baseline off-diagonal entries (used on edges). -/
def chord (i j : r.Idx) : 𝓒 :=
  if i.1 ≠ j.1 then 0 else if i.2 = 0 then -star (r.diag j) else -r.diag i

open IsUltrametricDist in
lemma norm_diag (i) : ‖r.diag i‖ = 1 := by
  have hn (u : 𝓒) (hu : ‖u‖ < 1) : ‖cI + u‖ = 1 := by
    have h := hu.trans_eq norm_cI.symm
    rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_cI]
  have hb : ‖(breaker : 𝓒)‖ < 1 :=
    (norm_algebraMap' _ _).trans_lt norm_breaker_lt
  unfold diag
  split
  · simp
  split
  · rw [sub_eq_add_neg]
    exact hn _ (by rwa [norm_neg])
  · exact hn _ hb

lemma diag_ne (i) : r.diag i ≠ 0 :=
  norm_ne_zero_iff.mp ((r.norm_diag i).trans_ne one_ne_zero)

lemma norm_chord (i j) : ‖r.chord i j‖ ≤ 1 := by
  rw [chord]
  split
  · exact norm_zero.trans_le zero_le_one
  split
  · rw [norm_neg, norm_star, norm_diag]
  · rw [norm_neg, norm_diag]

/-- The emission kernel, expressed as row sum zero. -/
lemma sum_chord {i} (hi : r.Spin i) :
    ∑ j ∈ r.neighbors i, r.chord i j = -r.diag i := by
  rw [neighbors_sum_within hi _ (fun _ h => by rw [chord, ite_eq_left h])]
  split
  · simp [chord, diag, ‹_›]
    ring
  · simp [chord, ‹_›]

variable {r}

lemma chord_zero (h : i.1 ≠ j.1) : r.chord i j = 0 := by rw [chord, ite_eq_left h]

lemma Adj.star_chord (h : r.Adj i j) : star (r.chord i j) = r.chord j i := by
  by_cases e : i.1 = j.1
  · rw [chord, chord, ite_eq_right (not_not.mpr e), ite_eq_right (not_not.mpr e.symm)]
    rcases h with h | h
    · rw [ite_eq_left h.root, ite_eq_right h.leaf, star_neg, star_star]
    · rw [ite_eq_right h.leaf, ite_eq_left h.root, star_neg]
  · rw [chord_zero e, chord_zero (Ne.symm e), star_zero]

end HarmonicTransfer.FrequencyGraph

end

end OAI.MathematicalPhysics.NavierStokes
