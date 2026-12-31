module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public meta import Lean.LabelAttribute
public import Lean.LabelAttribute
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Parameter choice for the reflecting-boundary proof

Three transitions at which we select parameters subject to *any* finite
number of entrance conditions:

1. Request → Design: setting coarse slots
2. Design → Block: extending through fine slots; repeat to get Blocks
3. Blocks → Diag: selecting a diagonal

At (1), (2), one can send each new slot to infinity arbitrarily fast
relative to all preceding slots. More precisely, require lower bounds
depending on earlier values, enough to handle arbitrary constants
determined from earlier slots.

At (3), one can require that a list (even countable) of properties
holding eventually in the ultrafilter in each block also hold eventually
along the diagonal (test each one separately). By using an explicit map
for the diagonal, we can obtain properties of common diagonalized data
in this way.

For the purpose of assembling proofs, one can register a **gate**
(an entrance condition always satisfiable at one of these transitions).
We take the conjunction of all registered gates.

See also `Config` on how to use the diagonal in practice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public meta section
open scoped Attributes

namespace DesignGate

/-- Mark theorems of the form `∀ [..], DesignGate P`. -/
scoped register_label_attr design_gate

end DesignGate

namespace BlockGate

/-- Mark theorems of the form `∀ [..], BlockGate P`. -/
scoped register_label_attr block_gate

end BlockGate

namespace DiagGate

/-- Mark theorems of the form `∀ [..], DiagGate P`. -/
scoped register_label_attr diag_gate

end DiagGate

end

public section
noncomputable section

open Ultra

/-! ### Lower bound requests for slots -/

namespace Slot

/-- As a function of the slot index and of preceding-slot values,
a requested lower bound on the slot value. -/
abbrev Demand := ℚ → (ℚ → ℕ) → ℕ

/-- Preceding-slot values. -/
@[expose] def before (v : ℚ → ℕ) (q p : ℚ) : ℕ :=
  if Valid p ∧ p < q then v p else 0

theorem before_eq {p q : ℚ} {v : ℚ → ℕ} (hp : Valid p) (hlt : p < q) :
    before v q p = v p := ite_eq_left ⟨hp, hlt⟩

/-- Slots in scope meet a demand. -/
@[expose] def Meets (scope : ℚ → Prop) (v : ℚ → ℕ) (f : Demand) : Prop :=
  ∀ q, scope q → f q (before v q) ≤ v q

abbrev Fine (q : ℚ) : Prop := Valid q ∧ 200 < q

theorem Meets.le {scope : ℚ → Prop} {v : ℚ → ℕ} {f g : Demand} (h : Meets scope v f)
    (hle : g ≤ f) : Meets scope v g :=
  fun q hq => (hle ..).trans (h q hq)

/-! Any demand can be met in a design; likewise in a block on top
of a fixed design, requiring the bounds only for fine slots. -/

private theorem finite_valid_aux (k : ℕ) :
    {q : ℚ | 0 ≤ q ∧ q ≤ 1000 ∧ q.den.log2 ≤ k}.Finite := by
  let b : ℕ := 2^(k+1)
  let B : ℤ := 1000 * (b:ℤ)
  let f : ℤ × ℕ → ℚ := fun x => (x.1:ℚ) / x.2
  apply (((Set.finite_Icc 0 B).prod (Set.finite_Icc 0 b)).image f).subset
  rintro q ⟨hl, hu, hk⟩
  have hd : q.den ≤ b := ((Nat.log2_lt q.den_ne_zero).mp (Nat.lt_succ_of_le hk)).le
  have hu' : (q.num:ℚ) ≤ 1000 * q.den :=
    (div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)).mp ((Rat.num_div_den q).trans_le hu)
  have hu'' := hu'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by decide))
  have hn : q.num ≤ B := by exact_mod_cast hu''
  exact ⟨(q.num, q.den), ⟨⟨Rat.num_nonneg.mpr hl, hn⟩, Nat.zero_le _, hd⟩, Rat.num_div_den q⟩

theorem finite_valid : {q | Valid q}.Finite := finite_valid_aux _

private theorem solve_aux (f : Demand) (S : Finset ℚ) :
    ∃ v : ℚ → ℕ, ∀ q ∈ S, v q = f q (before v q) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨v, hv⟩ := ih
    let w := Function.update v a (f a (before v a))
    refine ⟨w, ?_⟩
    have agrees (q : ℚ) (hq : q ≤ a) : before w q = before v q := by
      funext p
      unfold before
      split
      · rename_i hp
        exact Function.update_of_ne (hp.2.trans_le hq).ne _ _
      · rfl
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · rw [agrees q le_rfl]
      exact Function.update_self ..
    · rw [agrees q (ha q h).le, ← hv q h]
      exact Function.update_of_ne (ha q h).ne _ _

private theorem solve (f : Demand) :
    ∃ v : ℚ → ℕ, ∀ q, Valid q → v q = f q (before v q) := by
  obtain ⟨v, hv⟩ := solve_aux f finite_valid.toFinset
  exact ⟨v, fun q h => hv q (finite_valid.mem_toFinset.mpr h)⟩

private theorem tiny_exists (v : ℚ → ℕ) (i : ℕ) : ∃ δ, Tiny v i δ := by
  -- A finite maximum.
  let f : ℕ → ℕ := fun n => (n + v 1000)^n
  let k := (Finset.range (i+1)).sup f + 1
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨Real.exp (-(k:ℝ)), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk), ?_⟩
  intro n hn
  rw [Real.log_exp, neg_neg]
  have h : (n + v 1000)^n ≤ k :=
    Nat.le_succ_of_le (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  exact_mod_cast h

variable [Request]

private def jumps : Demand := fun _ prev =>
  max (step Request.k) (finite_valid.toFinset.sup fun p => step (prev p))

private theorem jumps_start {v : ℚ → ℕ} {q : ℚ}
    (h : jumps q (before v q) ≤ v q) : step Request.k ≤ v q :=
  (le_max_left ..).trans h

private theorem jumps_gap {v : ℚ → ℕ} {p q : ℚ} (hp : Valid p) (hlt : p < q)
    (h : jumps q (before v q) ≤ v q) : step (v p) ≤ v q := by
  rw [← before_eq (v := v) hp hlt]
  exact (Finset.le_sup (f := fun p => step (before v q p))
    (finite_valid.mem_toFinset.mpr hp)).trans ((le_max_right ..).trans h)

theorem meets_design (f : Demand) : ∃ a : Design, Meets Coarse (@c _ a) f := by
  obtain ⟨v, hv⟩ := solve (max jumps f)
  have hm : Meets Coarse v (max jumps f) := fun q hq => (hv q hq.1).ge
  have hj := hm.le le_sup_left
  have sp : Spaced Coarse v :=
    ⟨fun hq => jumps_start (hj _ hq),
     fun hp hq hlt => jumps_gap hp.1 hlt (hj _ hq)⟩
  exact ⟨⟨v, sp⟩, hm.le le_sup_right⟩

variable [Design]

theorem meets_block (f : Demand) : ∃ b : Block, Meets Fine (@s _ _ b) f := by
  obtain ⟨v, hv⟩ := solve (fun q prev => if q ≤ 200 then c q else max jumps f q prev)
  have hc (q : ℚ) (hq : Coarse q) : v q = c q :=
    (hv q hq.1).trans (ite_eq_left hq.2)
  have hm : Meets Fine v (max jumps f) :=
    fun q hq => ((hv q hq.1).trans (ite_eq_right hq.2.not_ge)).ge
  have hj := hm.le le_sup_left
  have sp : Spaced Valid v := by
    constructor
    · intro q hq
      rcases le_or_gt q 200 with h | h
      · rw [hc q ⟨hq, h⟩]
        exact c_start ⟨hq, h⟩
      · exact jumps_start (hj _ ⟨hq, h⟩)
    · intro p q hp hq hlt
      rcases le_or_gt q 200 with h | h
      · have hp' : Coarse p := ⟨hp, hlt.le.trans h⟩
        rw [hc p hp', hc q ⟨hq, h⟩]
        exact c_step hp' ⟨hq, h⟩ hlt
      · exact jumps_gap hp hlt (hj _ ⟨hq, h⟩)
  let b : Block :=
    ⟨v, ⟨sp, fun h => hc _ h⟩,
      (tiny_exists v UIdx.index).choose,
      (tiny_exists v UIdx.index).choose_spec⟩
  exact ⟨b, hm.le le_sup_right⟩

end Slot

/-! ### Design gates -/

section
variable [Request]

/-- Simultaneously satisfiable condition on a design:
anything entailed by meeting some demand (on coarse slots). -/
@[expose] def DesignGate (P : [Design] → Prop) : Prop :=
  ∃ f : Slot.Demand, ∀ [Design], Slot.Meets Slot.Coarse c f → P

namespace DesignGate

variable {P Q : [Design] → Prop}

theorem of_forall (h : ∀ [Design], P) : DesignGate P :=
  ⟨0, fun _ => h⟩

theorem mono (hp : DesignGate P) (h : ∀ [Design], P → Q) : DesignGate Q :=
  let ⟨f, hf⟩ := hp; ⟨f, fun h' => h (hf h')⟩

theorem and (hp : DesignGate P) (hq : DesignGate Q) : DesignGate (P ∧ Q) :=
  let ⟨f, hf⟩ := hp
  let ⟨g, hg⟩ := hq
  ⟨max f g, fun h => ⟨hf (h.le le_sup_left), hg (h.le le_sup_right)⟩⟩

theorem large (n : ℕ) : DesignGate (∀ q, Slot.Coarse q → n ≤ c q) :=
  ⟨fun _ _ => n, fun h => h⟩

theorem gap {p q : ℚ} (hp : Slot.Coarse p) (hq : Slot.Coarse q) (hlt : p < q)
    (f : ℕ → ℕ) : DesignGate (f (c p) ≤ c q) := by
  refine ⟨fun _ prev => f (prev p), ?_⟩
  intro a h
  rw [← Slot.before_eq (v := c) hp.1 hlt]
  exact h q hq

theorem earlier {q : ℚ} (hq : Slot.Coarse q) (f : (ℚ → ℕ) → ℕ) :
    DesignGate (f (Slot.before c q) ≤ c q) :=
  ⟨fun _ => f, fun h => h q hq⟩

theorem exists_design (hp : DesignGate P) : ∃ a, @P a :=
  let ⟨f, hf⟩ := hp
  let ⟨a, h⟩ := Slot.meets_design f
  ⟨a, @hf a h⟩

theorem elim {R : Prop} (hp : DesignGate P) (h : ∀ [Design], P → R) : R :=
  let ⟨a, ha⟩ := hp.exists_design; @h a ha

end DesignGate
end

/-! ### Block gates -/

section
variable [Request] [Design]

/-- Simultaneously satisfiable condition on a block:
anything entailed by meeting some demand (on fine slots). -/
@[expose] def BlockGate (P : [Block] → Prop) : Prop :=
  ∃ f : Slot.Demand, ∀ [Block], Slot.Meets Slot.Fine s f → P

namespace BlockGate

variable {P Q : [Block] → Prop}

theorem of_forall (h : ∀ [Block], P) : BlockGate P :=
  ⟨0, fun _ => h⟩

theorem mono (hp : BlockGate P) (h : ∀ [Block], P → Q) : BlockGate Q :=
  let ⟨f, hf⟩ := hp; ⟨f, fun h' => h (hf h')⟩

theorem and (hp : BlockGate P) (hq : BlockGate Q) : BlockGate (P ∧ Q) :=
  let ⟨f, hf⟩ := hp
  let ⟨g, hg⟩ := hq
  ⟨max f g, fun h => ⟨hf (h.le le_sup_left), hg (h.le le_sup_right)⟩⟩

theorem large (n : ℕ) : BlockGate (∀ q, Slot.Fine q → n ≤ s q) :=
  ⟨fun _ _ => n, fun h => h⟩

theorem gap {p q : ℚ} (hp : Slot.Valid p) (hq : Slot.Fine q) (hlt : p < q)
    (f : ℕ → ℕ) : BlockGate (f (s p) ≤ s q) := by
  refine ⟨fun _ prev => f (prev p), ?_⟩
  intro a h
  rw [← Slot.before_eq (v := s) hp hlt]
  exact h q hq

theorem earlier {q : ℚ} (hq : Slot.Fine q) (f : (ℚ → ℕ) → ℕ) :
    BlockGate (f (Slot.before s q) ≤ s q) :=
  ⟨fun _ => f, fun h => h q hq⟩

theorem exists_block (hp : BlockGate P) : ∃ a, @P a :=
  let ⟨f, hf⟩ := hp
  let ⟨a, h⟩ := Slot.meets_block f
  ⟨a, @hf a h⟩

theorem exists_blocks (hp : BlockGate P) :
    ∃ b : Blocks, ∀ [Track], @P (@Blocks.block _ _ b _) := by
  let hb (i : Track) := (hp.and (large i.index)).exists_block
  let b : Blocks :=
    { block := fun [i : Track] => (hb i).choose
      growth := fun [i : Track] {_} hq hq' => (hb i).choose_spec.2 _ ⟨hq, hq'⟩ }
  exact ⟨b, fun [i : Track] => (hb i).choose_spec.1⟩

theorem elim {R : Prop} (hp : BlockGate P) (h : ∀ [Blocks], (∀ [Track], P) → R) : R :=
  let ⟨b, hb⟩ := hp.exists_blocks; @h b hb

end BlockGate
end

/-! ### Diagonal gates -/

open Filter

/-- A property on each block, i.e. a stack of properties. -/
abbrev Across := [Track] → Hy Prop

/-- Simultaneously satisfiable condition on a diagonal: require
that some property holding in every track (eventually in the
ultrafilter) also holds on the diagonal (eventually). Any countable
number of such requirements can be combined into one. -/
@[expose] def DiagGate (P : [Diag] → Prop) : Prop :=
  ∃ F : Across, (∀ [Track], Ev F) ∧ (∀ [Diag], Ev (takeDiag F) → P)

namespace DiagGate

variable {P Q : [Diag] → Prop}

theorem transfer {F : Across} (h : ∀ [Track], Ev F) : DiagGate (Ev (takeDiag F)) :=
  ⟨F, h, fun hf => hf⟩

theorem of_forall (h : ∀ [Diag], P) : DiagGate P :=
  ⟨True, Ev.of_forall trivial, fun _ => h⟩

theorem mono (hp : DiagGate P) (h : ∀ [Diag], P → Q) : DiagGate Q :=
  let ⟨F, hf, hpf⟩ := hp
  ⟨F, hf, fun h' => h (hpf h')⟩

theorem transfer_tail {F : Across} (n : ℕ) (h : ∀ [Track], n ≤ Track.index → Ev F) :
    DiagGate (Ev (takeDiag F)) := by
  refine ⟨n ≤ Track.index → F, ?_, ?_⟩
  · intro t
    exact ev_imp.mpr (fun hn => h (ev_const.mp hn))
  intro a ha
  exact (ev_index n).mp ha

theorem and (hp : DiagGate P) (hq : DiagGate Q) : DiagGate (P ∧ Q) :=
  let ⟨F, hf, hpf⟩ := hp
  let ⟨G, hg, hqg⟩ := hq
  ⟨F ∧ G, Ev.and hf hg, fun h => ⟨hpf (h.mono fun h => h.1), hqg (h.mono fun h => h.2)⟩⟩

private theorem all_nat {A : [Diag] → ℕ → Prop} (h : ∀ n, DiagGate (A n)) :
    DiagGate (∀ n, A n) := by
  let F (n : ℕ) : Across := (h n).choose
  refine ⟨∀ n ∈ Finset.range Track.index, F n, ?_, ?_⟩
  · intro t
    exact (eventually_all_finset _ (p := fun n => @F n t)).mpr fun n _ => (h n).choose_spec.1
  intro a ha n
  apply (h n).choose_spec.2
  exact (ha.and (ev_index (n+1))).mono fun h => h.1 n (Finset.mem_range.mpr h.2)

/-- Require countably many gates simultaneously. -/
theorem all {ι : Sort*} [Countable ι] {A : [Diag] → ι → Prop}
    (h : ∀ i, DiagGate (A i)) : DiagGate (∀ i, A i) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact of_forall fun i => isEmptyElim i
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine (all_nat (A := fun n => A (e n)) (fun n => h (e n))).mono ?_
    intro _ hall i
    obtain ⟨n, rfl⟩ := he i
    exact hall n

theorem exists_diag (hp : DiagGate P) : ∃ a, @P a := by
  obtain ⟨F, hf, hpf⟩ := hp
  let ex (i : UIdx) := ((@hf (@diagTrack i)).and (ev_index i.index)).exists_point
  let a : Diag := ⟨fun i => (ex i).choose, fun i => (ex i).choose_spec.2⟩
  refine ⟨a, @hpf a (Ev.of_forall ?_)⟩
  intro i
  exact (ex i).choose_spec.1

theorem elim {R : Prop} (hp : DiagGate P) (h : ∀ [Diag], P → R) : R :=
  let ⟨a, ha⟩ := hp.exists_diag; @h a ha

end DiagGate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
