module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Label.Cell

@[expose] public section
noncomputable section

open Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L]
variable {D : Degree L} {p q : Cell L} {a b x y : L}

/-- A cell splits a degree if the extended degrees of its two pieces sum
to the degree of the whole. -/
def Splits (D : Degree L) (p : Cell L) : Prop :=
  D.extd p.yes + D.extd p.no = D.extd ⊤

@[simp] lemma splits_top (D : Degree L) : D.Splits ⊤ := by simp [Splits]

@[simp] lemma splits_bot (D : Degree L) : D.Splits ⊥ := by simp [Splits]

@[simp] lemma splits_compl : D.Splits pᶜ ↔ D.Splits p := by
  unfold Splits; rw [add_comm]; rfl

lemma Splits.compl (hp : D.Splits p) : D.Splits pᶜ :=
  splits_compl.mpr hp

lemma Splits.yes (hp : D.Splits p) : D.reg p.yes := by
  by_contra h
  unfold Splits at hp
  rw [D.extd_not h, WithBot.bot_add] at hp
  exact (D.extd_ne_bot.mpr D.reg_top) hp.symm

lemma Splits.no (hp : D.Splits p) : D.reg p.no := hp.compl.yes

lemma Splits.d_add (hp : D.Splits p) : D.d p.yes + D.d p.no = D.d ⊤ := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, ← D.extd_eq hp.yes, ← D.extd_eq hp.no,
    ← D.extd_eq D.reg_top]
  exact hp

lemma splits_iff : D.Splits p ↔ D.reg p.yes ∧ D.reg p.no ∧ D.d p.yes + D.d p.no = D.d ⊤ := by
  refine ⟨fun hp => ⟨hp.yes, hp.no, hp.d_add⟩, ?_⟩
  rintro ⟨h, k, d⟩
  rw [Splits, D.extd_eq h, D.extd_eq k, ← WithBot.coe_add, d, D.extd_top]

lemma splits_of_ge (h : D.reg p.yes) (k : D.reg p.no)
    (hge : D.d ⊤ ≤ D.d p.yes + D.d p.no) : D.Splits p := by
  refine splits_iff.mpr ⟨h, k, le_antisymm ?_ hge⟩
  simpa only [p.inf_eq_bot, p.sup_eq_top, D.d_bot, zero_add] using D.supermod h k

lemma Splits.reg_image (hp : D.Splits p) (hx : D.reg x) : D.reg (p.image x) :=
  D.reg_inf (D.reg_sup hx hp.no) hp.yes

/-- Intersect with one summand, project to the other. -/
lemma Splits.d_le (hp : D.Splits p) (hx : D.reg x) :
    D.d x ≤ D.d (p.image x) + D.d (x ⊓ p.no) := by
  have h := D.supermod hx hp.no
  have k := D.supermod (D.reg_sup hx hp.no) hp.yes
  rw [sup_assoc, sup_comm p.no, p.sup_eq_top, sup_top_eq] at k
  unfold Cell.image
  linarith only [h, k, hp.d_add]

lemma Splits.d_sup (hp : D.Splits p) (hx : D.reg x) (hy : D.reg y)
    (h : x ≤ p.yes) (k : y ≤ p.no) :
    D.d (x ⊔ y) = D.d x + D.d y := by
  apply le_antisymm
  · have i := hp.d_le (D.reg_sup hx hy)
    rwa [(Cell.preserves_sup h k).image_eq, Cell.sup_inf_yes h k, Cell.sup_inf_no h k] at i
  · simpa only [Cell.disjoint_of_le h k, D.d_bot, zero_add] using D.supermod hx hy

lemma Splits.reg_iff (hp : D.Splits p) (h : p.Preserves x) :
    D.reg x ↔ D.reg (x ⊓ p.yes) ∧ D.reg (x ⊓ p.no) := by
  refine ⟨fun hx => ⟨D.reg_inf hx hp.yes, D.reg_inf hx hp.no⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  rw [← h]; exact D.reg_sup h₁ h₂

lemma Splits.d_eq (hp : D.Splits p) (hx : D.reg x) (h : p.Preserves x) :
    D.d x = D.d (x ⊓ p.yes) + D.d (x ⊓ p.no) := by
  rw [← hp.d_sup (D.reg_inf hx hp.yes) (D.reg_inf hx hp.no) inf_le_right inf_le_right, h]

lemma Splits.extd_eq (hp : D.Splits p) (h : p.Preserves x) :
    D.extd x = D.extd (x ⊓ p.yes) + D.extd (x ⊓ p.no) := by
  by_cases hx : D.reg x
  · obtain ⟨h₁, h₂⟩ := (hp.reg_iff h).mp hx
    rw [D.extd_eq hx, hp.d_eq hx h, WithBot.coe_add, D.extd_eq h₁, D.extd_eq h₂]
  · rw [D.extd_not hx]
    rcases not_and_or.mp (mt (hp.reg_iff h).mpr hx) with h'|h' <;> simp [D.extd_not h']

/-! ### Calls -/

/-- Additivity of interval calls, when endpoints respect the splitting. -/
lemma Splits.callBetween_eq (hp : D.Splits p)
    (ha : D.reg a) (hab : a ≤ b) (h : p.Preserves a) (k : p.Preserves b) (s : ℝ) :
    D.callBetween a b s =
      D.callBetween (a ⊓ p.yes) (b ⊓ p.yes) s + D.callBetween (a ⊓ p.no) (b ⊓ p.no) s := by
  apply le_antisymm
  · refine D.callBetween_le ha hab fun x hx h₁ h₂ => ?_
    have ix : a ⊓ p.yes ≤ p.image x := by rw [← h.image_eq]; exact p.image_mono h₁
    have jx : p.image x ≤ b ⊓ p.yes := by rw [← k.image_eq]; exact p.image_mono h₂
    have iy : a ⊓ p.no ≤ x ⊓ p.no := inf_le_inf h₁ le_rfl
    have jy : x ⊓ p.no ≤ b ⊓ p.no := inf_le_inf h₂ le_rfl
    refine le_trans ?_ (add_le_add (D.le_callBetween (hp.reg_image hx) ix jx s)
      (D.le_callBetween (D.reg_inf hx hp.no) iy jy s))
    rw [hp.d_eq ha h, h.len_eq, Cell.len_image]
    linarith only [hp.d_le hx]
  · rw [← le_sub_iff_add_le]
    refine D.callBetween_le (D.reg_inf ha hp.yes) (inf_le_inf hab le_rfl) fun x hx hx₁ hx₂ => ?_
    rw [le_sub_comm]
    refine D.callBetween_le (D.reg_inf ha hp.no) (inf_le_inf hab le_rfl) fun y hy hy₁ hy₂ => ?_
    rw [le_sub_iff_add_le]
    have i : a ≤ x ⊔ y := h.symm.le.trans (sup_le_sup hx₁ hy₁)
    have j : x ⊔ y ≤ b := (sup_le_sup hx₂ hy₂).trans k.le
    have hx' : x ≤ p.yes := hx₂.trans inf_le_right
    have hy' : y ≤ p.no := hy₂.trans inf_le_right
    refine le_trans ?_ (D.le_callBetween (D.reg_sup hx hy) i j s)
    rw [hp.d_sup hx hy hx' hy', hp.d_eq ha h, Cell.len_sup hx' hy', h.len_eq]
    apply le_of_eq; ring

lemma Splits.putBetween_eq (hp : D.Splits p)
    (ha : D.reg a) (hb : D.reg b) (hab : a ≤ b) (h : p.Preserves a) (k : p.Preserves b) (s : ℝ) :
    D.putBetween a b s =
      D.putBetween (a ⊓ p.yes) (b ⊓ p.yes) s + D.putBetween (a ⊓ p.no) (b ⊓ p.no) s := by
  unfold putBetween
  rw [hp.callBetween_eq ha hab h k, hp.d_eq ha h, hp.d_eq hb k, h.len_eq, k.len_eq]
  ring

lemma Splits.callOn_eq (hp : D.Splits p) (h : p.Preserves b) (s : ℝ) :
    D.callOn b s = D.callOn (b ⊓ p.yes) s + D.callOn (b ⊓ p.no) s := by
  simpa using hp.callBetween_eq D.reg_bot bot_le p.preserves_bot h s

lemma Splits.putOn_eq (hp : D.Splits p) (hb : D.reg b) (h : p.Preserves b) (s : ℝ) :
    D.putOn b s = D.putOn (b ⊓ p.yes) s + D.putOn (b ⊓ p.no) s := by
  simpa using hp.putBetween_eq D.reg_bot hb bot_le p.preserves_bot h s

lemma Splits.call_eq (hp : D.Splits p) (s : ℝ) :
    D.call s = D.callOn p.yes s + D.callOn p.no s := by
  simpa using hp.callOn_eq p.preserves_top s

lemma Splits.put_eq (hp : D.Splits p) (s : ℝ) :
    D.put s = D.putOn p.yes s + D.putOn p.no s := by
  simpa using hp.putOn_eq D.reg_top p.preserves_top s

lemma Splits.callOn_sup (hp : D.Splits p) (h : x ≤ p.yes) (k : y ≤ p.no) (s : ℝ) :
    D.callOn (x ⊔ y) s = D.callOn x s + D.callOn y s := by
  rw [hp.callOn_eq (Cell.preserves_sup h k), Cell.sup_inf_yes h k, Cell.sup_inf_no h k]

lemma Splits.putOn_sup (hp : D.Splits p) (hx : D.reg x) (hy : D.reg y)
    (h : x ≤ p.yes) (k : y ≤ p.no) (s : ℝ) :
    D.putOn (x ⊔ y) s = D.putOn x s + D.putOn y s := by
  rw [hp.putOn_eq (D.reg_sup hx hy) (Cell.preserves_sup h k),
    Cell.sup_inf_yes h k, Cell.sup_inf_no h k]

/-! ### Closure properties -/

lemma Splits.meet (hp : D.Splits p) (hq : D.Splits q) (h : p.Comm q) :
    D.Splits (p.meet q) := by
  have ra : D.reg (p.meet q).yes := by rw [h.yes_meet]; exact D.reg_inf hp.yes hq.yes
  have rb : D.reg (p.meet q).no := by rw [h.no_meet]; exact D.reg_sup hp.no hq.no
  apply splits_of_ge ra rb
  have join_le : D.d (p.join q).yes + D.d (p.join q).no ≤ D.d ⊤ := by
    have ha : D.reg (p.join q).yes := by rw [h.yes_join]; exact D.reg_sup hp.yes hq.yes
    have hb : D.reg (p.join q).no := by rw [h.no_join]; exact D.reg_inf hp.no hq.no
    simpa only [Cell.inf_eq_bot, Cell.sup_eq_top, d_bot, zero_add] using D.supermod ha hb
  rw [h.yes_join, h.no_join] at join_le
  rw [h.yes_meet, h.no_meet]
  linarith only [join_le, D.supermod hp.yes hq.yes, D.supermod hp.no hq.no,
    hp.d_add, hq.d_add]

lemma Splits.join (hp : D.Splits p) (hq : D.Splits q) (h : p.Comm q) :
    D.Splits (p.join q) :=
  (hp.compl.meet hq.compl h.compl_left.compl_right).compl

private lemma splits_iff_bounds : D.Splits p ↔ ∀ t : ℝ,
    (D.reg p.yes ∧ t ≤ D.d p.yes) ∨ (D.reg p.no ∧ D.d ⊤ - t ≤ D.d p.no) := by
  constructor
  · intro hp t
    rcases le_total t (D.d p.yes) with ht|ht
    · exact Or.inl ⟨hp.yes, ht⟩
    · exact Or.inr ⟨hp.no, by linarith only [hp.d_add, ht]⟩
  · intro h
    apply splits_of_ge
    · rcases h (D.d ⊤ - D.d p.no - 1) with ha|ha
      · exact ha.1
      · linarith only [ha.2]
    · rcases h (D.d p.yes + 1) with ha|ha
      · linarith only [ha.2]
      · exact ha.1
    · rcases h ((D.d ⊤ + D.d p.yes - D.d p.no) / 2) with ha|ha <;> linarith only [ha.2]

lemma Closed.isClosed_splits (h : D.Closed) : IsClosed {p : Cell L | D.Splits p} := by
  simp only [splits_iff_bounds, ofPred_forall]
  apply isClosed_iInter
  intro t
  exact ((h.level t).preimage Cell.continuous_yes).union
    ((h.level _).preimage Cell.continuous_no)

lemma Closed.closed_splits (h : D.Closed) : Cell.Closed D.Splits where
  top := splits_top D
  compl := Splits.compl
  meet hc hp hq := hp.meet hq hc
  isClosed := h.isClosed_splits

lemma Closed.tendsto_d_yes (h : D.Closed)
    {ι : Type*} {l : Filter ι} {f : ι → Cell L}
    (hf : ∀ᶠ i in l, D.Splits (f i)) (ht : Tendsto f l (𝓝 p)) :
    Tendsto (fun i => D.d (f i).yes) l (𝓝 (D.d p.yes)) := by
  rcases l.eq_or_neBot with rfl|hl
  · exact tendsto_bot
  have hp : D.Splits p := h.isClosed_splits.mem_of_tendsto ht hf
  apply tendsto_order.2
  constructor
  · intro a ha
    have h₀ : p.no ∈ {x | D.reg x ∧ D.d ⊤ - a ≤ D.d x}ᶜ := by
      rintro ⟨_, hi⟩
      linarith only [ha, hp.d_add, hi]
    filter_upwards [ht.no.eventually ((h.level _).isOpen_compl.mem_nhds h₀), hf] with i hi hfi
    have : D.d (f i).no < D.d ⊤ - a := lt_of_not_ge (fun hle => hi ⟨hfi.no, hle⟩)
    linarith only [this, hfi.d_add]
  · intro a ha
    have h₀ : p.yes ∈ {x | D.reg x ∧ a ≤ D.d x}ᶜ := fun hx => ha.not_ge hx.2
    filter_upwards [ht.yes.eventually ((h.level _).isOpen_compl.mem_nhds h₀), hf] with i hi hfi
    exact lt_of_not_ge (fun hle => hi ⟨hfi.yes, hle⟩)

lemma Closed.continuousOn_d_yes (h : D.Closed) :
    ContinuousOn (fun p : Cell L => D.d p.yes) {p | D.Splits p} := by
  intro p _
  exact h.tendsto_d_yes self_mem_nhdsWithin (tendsto_id'.mpr nhdsWithin_le_nhds)

end OAI.NumberTheory.BSD.Degree
