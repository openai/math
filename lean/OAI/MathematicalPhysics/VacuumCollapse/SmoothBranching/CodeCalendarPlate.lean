module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendarIndex

/-!
# Calendar plate arithmetic

Indexing the plates of Vb2.2. Plate labels of cycles, their adjacency,
and separation of successive boundaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

/-- Index of a plate. Validity is calendar-relative. -/
@[ext]
structure Plate where
  yr : ℕ
  ix : ℕ
deriving Inhabited

namespace Plate

instance : Zero Plate := ⟨⟨0, 0⟩⟩

instance : LinearOrder Plate :=
  LinearOrder.lift' (fun p => toLex (p.yr, p.ix)) fun _ _ h =>
    Plate.ext (Prod.mk.inj (toLex.injective h)).1 (Prod.mk.inj (toLex.injective h)).2

theorem lt_iff {p q : Plate} : p < q ↔ p.yr < q.yr ∨ p.yr = q.yr ∧ p.ix < q.ix :=
  Prod.Lex.toLex_lt_toLex

theorem le_iff {p q : Plate} : p ≤ q ↔ p.yr < q.yr ∨ p.yr = q.yr ∧ p.ix ≤ q.ix :=
  Prod.Lex.toLex_le_toLex

theorem pos_iff {p : Plate} : 0 < p ↔ 0 < p.yr ∨ 0 < p.ix := by
  rw [lt_iff]
  change (0 < p.yr ∨ 0 = p.yr ∧ 0 < p.ix) ↔ _
  omega

theorem zero_le (p : Plate) : 0 ≤ p := by
  rw [le_iff]
  change 0 < p.yr ∨ 0 = p.yr ∧ 0 ≤ p.ix
  omega

theorem yr_mono : Monotone yr := fun _ _ h =>
  (le_iff.mp h).elim le_of_lt fun h => h.1.le

end Plate

namespace Calendar

variable (c : Calendar)

def Valid (p : Plate) : Prop := p.ix ≤ c.finalPlate p.yr

def first (y : ℕ) : Plate := ⟨y, 0⟩

def last (y : ℕ) : Plate := ⟨y, c.finalPlate y⟩

def next (p : Plate) : Plate :=
  if p.ix < c.finalPlate p.yr then ⟨p.yr, p.ix + 1⟩ else first (p.yr + 1)

def prev (p : Plate) : Plate :=
  if 0 < p.ix then ⟨p.yr, p.ix - 1⟩
  else if 0 < p.yr then c.last (p.yr - 1)
  else 0

/-- Equal or adjacent. -/
def Adj (p q : Plate) : Prop := p = q ∨ c.next p = q ∨ c.next q = p

def labelMacro (a : ℤ) : Plate := ⟨c.yearOfMacro a, c.plateOfMacro a⟩

def labelStack (k : ℤ) : Plate := c.labelMacro (c.macroOfStack k)

/-- Plate label of cycle. -/
def label (i : ℤ) : Plate := c.labelMacro (c.macroOfCycle i)

/-- First macro of plate (nominal boundary for the zero plate). -/
def baseMacro (p : Plate) : ℤ := c.firstMacro p.yr p.ix

/-- First cycle of plate (nominal boundary for the zero plate). -/
def baseCycle (p : Plate) : ℤ := c.macroCycle (c.baseMacro p)

/-! ## Adjacency -/

lemma valid_first (y) : c.Valid (first y) := Nat.zero_le _

lemma valid_last (y) : c.Valid (c.last y) := le_refl (c.finalPlate y)

lemma valid_zero : c.Valid 0 := c.valid_first 0

lemma first_le_iff {y} {p : Plate} : first y ≤ p ↔ y ≤ p.yr :=
  ⟨fun h => Plate.yr_mono h, fun h =>
    Plate.le_iff.mpr (h.lt_or_eq.imp id fun e => ⟨e, Nat.zero_le _⟩)⟩

lemma next_last (y) : c.next (c.last y) = first (y + 1) := ite_eq_right (lt_irrefl _)

lemma first_lt_last (y) : first y < c.last y :=
  Plate.lt_iff.mpr (.inr ⟨rfl, c.finalPlate_pos y⟩)

lemma Valid.le_last_iff {c : Calendar} {p : Plate} {y} (hp : c.Valid p) :
    p ≤ c.last y ↔ p.yr ≤ y := by
  refine ⟨fun h => Plate.yr_mono h, fun h => Plate.le_iff.mpr ?_⟩
  rcases h.lt_or_eq with h | rfl
  · exact .inl h
  · exact .inr ⟨rfl, hp⟩

lemma valid_next (p) : c.Valid (c.next p) := by
  unfold next
  split
  · exact Nat.succ_le_of_lt ‹_›
  · exact c.valid_first _

lemma lt_next (p) : p < c.next p := by
  rw [Plate.lt_iff, next]
  split
  · exact .inr ⟨rfl, Nat.lt_succ_self _⟩
  · exact .inl (Nat.lt_succ_self _)

lemma next_pos (p) : 0 < c.next p := p.zero_le.trans_lt (c.lt_next _)

lemma yr_next_le (p) : (c.next p).yr ≤ p.yr + 1 := by
  unfold next
  split
  · exact Nat.le_succ _
  · exact le_refl (p.yr + 1)

lemma next_le_iff {p q} (hq : c.Valid q) : c.next p ≤ q ↔ p < q := by
  refine ⟨(c.lt_next p).trans_le, fun h => ?_⟩
  rcases Plate.lt_iff.mp h with h | ⟨e, h⟩
  · unfold next
    split
    · exact Plate.le_iff.mpr (.inl h)
    · exact first_le_iff.mpr h
  · rw [next, ite_eq_left (show p.ix < c.finalPlate p.yr by rw [e]; exact h.trans_le hq)]
    exact Plate.le_iff.mpr (.inr ⟨e, h⟩)

lemma lt_next_iff {p q} (hp : c.Valid p) : p < c.next q ↔ p ≤ q :=
  not_le.symm.trans (((c.next_le_iff hp).not).trans not_lt)

lemma prev_zero : c.prev 0 = 0 := rfl

lemma Valid.prev {c : Calendar} {p} (hp : c.Valid p) : c.Valid (c.prev p) := by
  unfold Calendar.prev
  split
  · exact Nat.le_trans (Nat.sub_le _ _) hp
  split
  · exact c.valid_last _
  · exact c.valid_zero

lemma prev_first_succ (y) : c.prev (first (y + 1)) = c.last y := by
  simp only [first, prev, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.succ_pos _), Nat.add_sub_cancel]

lemma prev_next {p} (hp : c.Valid p) : c.prev (c.next p) = p := by
  unfold next
  split
  · simp only [prev, ite_eq_left (Nat.succ_pos _), Nat.add_sub_cancel]
  · rename_i h
    exact (c.prev_first_succ _).trans (Plate.ext rfl (le_antisymm (le_of_not_gt h) hp))

lemma next_prev {p} (hp : c.Valid p) (h : 0 < p) : c.next (c.prev p) = p := by
  unfold prev
  split
  · simp only [next]
    rename_i e
    rw [ite_eq_left ((Nat.sub_lt e Nat.zero_lt_one).trans_le hp), Nat.sub_add_cancel e]
  · rename_i e
    have hy := (Plate.pos_iff.mp h).resolve_right e
    rw [ite_eq_left hy, next_last, Nat.sub_add_cancel hy]
    exact Plate.ext rfl (show 0 = p.ix by omega)

lemma adj_refl (p) : c.Adj p p := .inl rfl

lemma adj_next (p) : c.Adj p (c.next p) := .inr (.inl rfl)

lemma Adj.symm {c : Calendar} {p q} : c.Adj p q → c.Adj q p :=
  Or.imp Eq.symm Or.symm

lemma Adj.le_next {c : Calendar} {p q} (h : c.Adj p q) : p ≤ c.next q := by
  rcases h with rfl | rfl | rfl
  · exact (c.lt_next _).le
  · exact ((c.lt_next _).trans (c.lt_next _)).le
  · exact le_rfl

lemma Adj.yr_le {c : Calendar} {p q} (h : c.Adj p q) : p.yr ≤ q.yr + 1 :=
  (Plate.yr_mono h.le_next).trans (c.yr_next_le _)

lemma adj_iff {p q} (hp : c.Valid p) (hq : c.Valid q) :
    c.Adj p q ↔ p ≤ c.next q ∧ q ≤ c.next p := by
  refine ⟨fun h => ⟨h.le_next, h.symm.le_next⟩, fun h => ?_⟩
  rcases lt_trichotomy p q with h' | h' | h'
  · exact .inr (.inl (le_antisymm ((c.next_le_iff hq).mpr h') h.2))
  · exact .inl h'
  · exact .inr (.inr (le_antisymm ((c.next_le_iff hp).mpr h') h.1))

/-! ## Plate label -/

section
variable {y : ℕ} (h : c.stop = some y)
include h
lemma labelMacro_stop (a) : c.labelMacro a = ⟨y, 1⟩ := by
  rw [labelMacro, c.yearOfMacro_stop h, c.plateOfMacro_stop h]
lemma labelStack_stop (k) : c.labelStack k = ⟨y, 1⟩ := c.labelMacro_stop h _
lemma label_stop (i) : c.label i = ⟨y, 1⟩ := c.labelMacro_stop h _
end

lemma plateOfMacro_le (a) : c.plateOfMacro a ≤ c.finalPlate (c.yearOfMacro a) := by
  rcases c.mode with ⟨_, h⟩ | h
  · rw [c.plateOfMacro_stop h]; exact c.finalPlate_pos _
  rw [plateOfMacro_eq]; exact min_le_right _ _

lemma valid_labelMacro (a) : c.Valid (c.labelMacro a) := c.plateOfMacro_le _

lemma valid_labelStack (k) : c.Valid (c.labelStack k) := c.valid_labelMacro _

lemma valid_label (i) : c.Valid (c.label i) := c.valid_labelMacro _

lemma yr_labelMacro (a) : (c.labelMacro a).yr = c.yearOfMacro a := rfl

lemma yr_labelStack (k) : (c.labelStack k).yr = c.yearOfStack k := rfl

lemma yr_label (i) : (c.label i).yr = c.yearOfCycle i := rfl

lemma label_macroCycle (a) : c.label (c.macroCycle a) = c.labelMacro a := by
  rw [label, macroOfCycle_macroCycle]

lemma label_stackCycle (k) : c.label (c.stackCycle k) = c.labelStack k := by
  rw [label, macroOfCycle_stackCycle, labelStack]

lemma labelStack_macroStack (a) : c.labelStack (c.macroStack a) = c.labelMacro a := by
  rw [labelStack, macroOfStack_macroStack]

lemma labelMacro_monotone : Monotone c.labelMacro := by
  intro a b h
  rcases c.mode with ⟨_, h⟩ | _run
  · rw [c.labelMacro_stop h, c.labelMacro_stop h]
  rw [Plate.le_iff]
  rcases (c.yearOfMacro_monotone h).lt_or_eq with h' | h'
  · exact .inl h'
  · refine .inr ⟨h', ?_⟩
    simp only [labelMacro, plateOfMacro_eq, h']
    exact min_le_min (Nat.div_le_div_right (Int.toNat_le_toNat (sub_le_sub_right h _))) le_rfl

lemma labelStack_monotone : Monotone c.labelStack :=
  c.labelMacro_monotone.comp c.macroOfStack_monotone

lemma label_monotone : Monotone c.label :=
  c.labelMacro_monotone.comp c.macroOfCycle_monotone

/-! ## Base macros -/

lemma baseMacro_first (y) : c.baseMacro (first y) = c.startMacro y := by
  simp only [baseMacro, firstMacro, first, Int.natCast_zero, zero_mul, add_zero]

lemma baseMacro_zero : c.baseMacro 0 = 0 := (c.baseMacro_first 0).trans c.startMacro_zero

lemma startMacro_le_baseMacro (p) : c.startMacro p.yr ≤ c.baseMacro p :=
  le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

lemma baseMacro_lt_startMacro {p} (hp : c.Valid p) : c.baseMacro p < c.startMacro (p.yr + 1) := by
  rw [startMacro_succ, baseMacro, firstMacro, ← Int.natCast_mul]
  apply add_lt_add_right
  apply Int.ofNat_lt.mpr
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hp) (c.M_pos _)).trans_le
    (Nat.le_add_right (c.beforeSend _) _)

lemma labelMacro_baseMacro [c.Runs] {p} (hp : c.Valid p) : c.labelMacro (c.baseMacro p) = p := by
  have h := c.yearOfMacro_eq_iff.mpr ⟨fun _ => c.startMacro_le_baseMacro _,
    c.baseMacro_lt_startMacro hp⟩
  simp only [labelMacro, plateOfMacro_eq, h]
  rw [baseMacro, firstMacro, add_sub_cancel_left, ← Int.natCast_mul, Int.toNat_natCast,
    Nat.mul_div_cancel _ (c.M_pos _), min_eq_left hp]

lemma baseMacro_lt {p q} (hp : c.Valid p) (hq : c.Valid q) (h : p < q) :
    c.baseMacro p < c.baseMacro q :=
  lt_of_not_ge fun h' => h.not_ge (by
    simpa only [c.thaw.labelMacro_baseMacro hp, c.thaw.labelMacro_baseMacro hq] using
      c.thaw.labelMacro_monotone (show c.thaw.baseMacro q ≤ c.thaw.baseMacro p from h'))

lemma labelMacro_startMacro [c.Runs] (y) : c.labelMacro (c.startMacro y) = first y :=
  c.baseMacro_first y ▸ c.labelMacro_baseMacro (c.valid_first y)

lemma labelMacro_zero [c.Runs] : c.labelMacro 0 = 0 :=
  c.baseMacro_zero ▸ c.labelMacro_baseMacro c.valid_zero

lemma baseMacro_le [c.Runs] {a} (h : 0 < c.labelMacro a) : c.baseMacro (c.labelMacro a) ≤ a := by
  have hlo : c.startMacro (c.yearOfMacro a) ≤ a := by
    rcases Nat.eq_zero_or_pos (c.yearOfMacro a) with e | e
    · rw [e, startMacro_zero]
      exact le_of_not_gt fun h' => h.not_ge ((c.labelMacro_monotone h'.le).trans_eq c.labelMacro_zero)
    · exact c.startMacro_le e
  simp only [baseMacro, firstMacro, labelMacro, plateOfMacro_eq]
  rw [← le_sub_iff_add_le', ← Int.natCast_mul]
  exact (Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ (min_le_left _ _)).trans
    (Nat.div_mul_le_self _ _))).trans_eq (Int.toNat_of_nonneg (sub_nonneg.mpr hlo))

lemma le_labelMacro_iff [c.Runs] {p a} (hp : c.Valid p) (h : 0 < p) :
    p ≤ c.labelMacro a ↔ c.baseMacro p ≤ a := by
  constructor
  · intro e
    apply le_trans _ (c.baseMacro_le (h.trans_le e))
    rcases e.eq_or_lt with rfl | e
    · exact le_rfl
    · exact (c.baseMacro_lt hp (c.valid_labelMacro _) e).le
  · exact fun e => (c.labelMacro_baseMacro hp).symm.trans_le (c.labelMacro_monotone e)

lemma labelMacro_lt_iff [c.Runs] {a p} (hp : c.Valid p) (h : 0 < p) :
    c.labelMacro a < p ↔ a < c.baseMacro p :=
  lt_iff_lt_of_le_iff_le (c.le_labelMacro_iff hp h)

lemma labelMacro_le_iff [c.Runs] {a p} :
    c.labelMacro a ≤ p ↔ a < c.baseMacro (c.next p) :=
  (c.lt_next_iff (c.valid_labelMacro _)).symm.trans
    (c.labelMacro_lt_iff (c.valid_next _) (c.next_pos _))

lemma labelMacro_eq_iff [c.Runs] {a p} (hp : c.Valid p) :
    c.labelMacro a = p ↔ (0 < p → c.baseMacro p ≤ a) ∧ a < c.baseMacro (c.next p) := by
  rw [← labelMacro_le_iff, ge_antisymm_iff]
  apply and_congr_left'
  rcases p.zero_le.eq_or_lt with rfl | h
  · exact iff_of_true (Plate.zero_le _) (fun h => (lt_irrefl _ h).elim)
  · rw [c.le_labelMacro_iff hp h]
    exact (imp_iff_right h).symm

lemma lt_baseMacro_next [c.Runs] (a) : a < c.baseMacro (c.next (c.labelMacro a)) :=
  c.labelMacro_le_iff.mp le_rfl

lemma baseMacro_next (p) : c.baseMacro (c.next p) = c.lastMacro p.yr p.ix + 1 := by
  unfold next lastMacro
  split
  · rw [sub_add_cancel]
    rfl
  · rw [sub_add_cancel, baseMacro_first]

lemma baseMacro_gap {p} (hp : c.Valid p) :
    c.baseMacro p + c.M p.yr ≤ c.baseMacro (c.next p) := by
  unfold next
  split
  · simp only [baseMacro, firstMacro, Int.natCast_add, Int.natCast_one, add_one_mul, add_assoc]
    exact le_rfl
  · rw [baseMacro_first, startMacro_succ, baseMacro, firstMacro, add_assoc, ← add_one_mul,
      ← Int.natCast_add_one, ← Int.natCast_mul]
    apply add_le_add_right
    exact Int.ofNat_le.mpr ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hp)).trans
      (Nat.le_add_right (c.beforeSend p.yr) _))

/-! ## Base cycles -/

lemma baseCycle_first [c.Runs] (y) : c.baseCycle (first y) = c.start y := by
  rw [baseCycle, baseMacro_first, macroCycle_startMacro]

lemma baseCycle_zero [c.Runs] : c.baseCycle 0 = 0 := (c.baseCycle_first 0).trans c.start_zero

lemma label_baseCycle [c.Runs] {p} (hp : c.Valid p) : c.label (c.baseCycle p) = p := by
  rw [baseCycle, label_macroCycle, c.labelMacro_baseMacro hp]

lemma label_start [c.Runs] (y) : c.label (c.start y) = first y := by
  rw [← baseCycle_first, c.label_baseCycle (c.valid_first _)]

lemma le_label_iff [c.Runs] {p i} (hp : c.Valid p) (h : 0 < p) :
    p ≤ c.label i ↔ c.baseCycle p ≤ i :=
  (c.le_labelMacro_iff hp h).trans c.le_macroOfCycle_iff

lemma label_lt_iff [c.Runs] {i p} (hp : c.Valid p) (h : 0 < p) :
    c.label i < p ↔ i < c.baseCycle p :=
  lt_iff_lt_of_le_iff_le (c.le_label_iff hp h)

lemma label_le_iff [c.Runs] {i p} :
    c.label i ≤ p ↔ i < c.baseCycle (c.next p) :=
  (c.lt_next_iff (c.valid_label _)).symm.trans
    (c.label_lt_iff (c.valid_next _) (c.next_pos _))

lemma label_eq_iff [c.Runs] {i p} (hp : c.Valid p) :
    c.label i = p ↔ (0 < p → c.baseCycle p ≤ i) ∧ i < c.baseCycle (c.next p) := by
  rw [← label_le_iff, ge_antisymm_iff]
  apply and_congr_left'
  rcases p.zero_le.eq_or_lt with rfl | h
  · exact iff_of_true (Plate.zero_le _) (fun h => (lt_irrefl _ h).elim)
  · rw [c.le_label_iff hp h]
    exact (imp_iff_right h).symm

lemma lt_baseCycle_next [c.Runs] (i) : i < c.baseCycle (c.next (c.label i)) :=
  c.label_le_iff.mp le_rfl

lemma baseCycle_le [c.Runs] {i} (h : 0 < c.label i) : c.baseCycle (c.label i) ≤ i :=
  (c.le_label_iff (c.valid_label _) h).mp le_rfl

lemma baseCycle_lt {p q} (hp : c.Valid p) (hq : c.Valid q) (h : p < q) :
    c.baseCycle p < c.baseCycle q :=
  c.macroCycle_strictMono (c.baseMacro_lt hp hq h)

lemma baseCycle_gap {p} (hp : c.Valid p) :
    c.baseCycle p + c.M p.yr ≤ c.baseCycle (c.next p) :=
  le_sub_iff_add_le'.mp ((le_sub_iff_add_le'.mpr (c.baseMacro_gap hp)).trans
    (c.sub_le_macroCycle_sub (c.baseMacro_lt hp (c.valid_next _) (c.lt_next _)).le))

lemma M_monotone : Monotone c.M := by
  intro y z h
  rw [M_eq, M_eq, base_eq, base_eq, level, level]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)) _)

/-- Moving by at most `M (year-1)` cycles crosses at most one plate boundary. -/
lemma adj_label {i j : ℤ} (h : |j - i| ≤ c.M (c.yearOfCycle i - 1)) :
    c.Adj (c.label i) (c.label j) := by
  rcases c.mode with ⟨_, e⟩ | _run
  · rw [c.label_stop e, c.label_stop e]; exact c.adj_refl _
  rw [← yr_label, abs_le] at h
  apply (c.adj_iff (c.valid_label _) (c.valid_label _)).mpr
  constructor
  · rcases (c.label i).zero_le.eq_or_lt with e | e
    · exact e ▸ Plate.zero_le _
    let p := c.prev (c.label i)
    have hp : c.Valid p := (c.valid_label i).prev
    have hn : c.next p = c.label i := c.next_prev (c.valid_label _) e
    rw [← hn, c.next_le_iff (c.valid_next _), c.lt_next_iff hp]
    rcases p.zero_le.eq_or_lt with ep | ep
    · exact ep ▸ Plate.zero_le _
    have gap := c.baseCycle_gap hp
    have hy := c.yr_next_le p
    rw [hn] at gap hy
    have := c.M_monotone (Nat.sub_le_iff_le_add.mpr hy)
    have := c.baseCycle_le e
    exact (c.le_label_iff hp ep).mpr (by omega)
  · apply c.label_le_iff.mpr
    have := c.lt_baseCycle_next i
    have := c.baseCycle_gap (c.valid_next (c.label i))
    have := c.M_monotone ((Nat.sub_le _ 1).trans (Plate.yr_mono (c.lt_next (c.label i)).le))
    omega

/-! ## Swap regions -/

lemma baseCycle_last_add [c.Runs] (y) :
    c.baseCycle (c.last y) + c.M y * (c.macroCycles y : ℤ) = c.send y := by
  rw [baseCycle, c.macroCycle_on (fun _ => c.startMacro_le_baseMacro (c.last y))
    (c.baseMacro_lt_startMacro (c.valid_last y)).le]
  simp only [baseMacro, last, firstMacro, add_sub_cancel_left]
  rw [send, step, beforeSend, Int.natCast_mul, Int.natCast_add_one, add_one_mul,
    add_mul, add_assoc]

lemma baseCycle_last_gap [c.Runs] (y) : c.baseCycle (c.last y) + c.M y ≤ c.send y := by
  rw [← baseCycle_last_add]
  apply add_le_add_right
  rw [← Int.natCast_mul]
  exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ (c.macroCycles_pos y))

lemma baseCycle_last_lt_send [c.Runs] (y) : c.baseCycle (c.last y) < c.send y :=
  (lt_add_of_pos_right _ (Int.natCast_pos.mpr (c.M_pos _))).trans_le (c.baseCycle_last_gap y)

lemma label_send [c.Runs] (y) : c.label (c.send y) = c.last y :=
  (c.label_eq_iff (c.valid_last _)).mpr ⟨fun _ => (c.baseCycle_last_lt_send _).le, by
    rw [next_last, baseCycle_first]
    exact (c.send_lt_land _).trans (c.land_lt_start _)⟩

lemma label_land_succ [c.Runs] (y) : c.label (c.land (y + 1)) = c.last y :=
  (c.label_eq_iff (c.valid_last _)).mpr
    ⟨fun _ => ((c.baseCycle_last_lt_send _).trans (c.send_lt_land _)).le, by
      rw [next_last, baseCycle_first]
      exact c.land_lt_start _⟩

lemma bank_succ (y) : bank (y + 1) = !(bank y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bank, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

lemma le_of_span {p y} (h : c.Span y p.yr p.ix) : p ≤ first (y + 1) := by
  rw [Plate.le_iff]
  simp only [first]
  unfold Span at h
  omega

lemma ge_of_span {p z} (h : c.Span (z + 1) p.yr p.ix) : c.last z ≤ p := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, _⟩
  · exact Plate.le_iff.mpr (.inl (show z < p.yr by omega))
  · obtain rfl := Nat.succ.inj h
    exact Plate.le_iff.mpr (.inr ⟨rfl, h'.ge⟩)
  · exact Plate.le_iff.mpr (.inl (show z < p.yr by omega))

lemma span_succ_iff {p z} (hp : c.Valid p) :
    c.Span (z + 1) p.yr p.ix ↔ c.last z ≤ p ∧ p ≤ first (z + 1 + 1) := by
  constructor
  · exact fun h => ⟨c.ge_of_span h, c.le_of_span h⟩
  · rintro ⟨h, h'⟩
    rcases h.eq_or_lt with rfl | h
    · exact .inr (.inl ⟨rfl, rfl⟩)
    rcases h'.eq_or_lt with rfl | h'
    · exact .inr (.inr ⟨rfl, rfl⟩)
    have hlo := mt hp.le_last_iff.mpr h.not_ge
    have hhi := mt first_le_iff.mpr h'.not_ge
    exact .inl (by omega)

lemma active_succ_iff [c.Runs] {i z} :
    c.active (z + 1) i ↔ c.baseCycle (c.last z) ≤ i ∧
      i < c.baseCycle (c.next (first (z + 1 + 1))) := by
  rw [← c.le_label_iff (c.valid_last z)
    ((first z).zero_le.trans_lt (c.first_lt_last _)), ← label_le_iff,
    ← c.span_succ_iff (c.valid_label _)]
  rfl

lemma active_succ_of [c.Runs] {i z} (h : c.send z - c.M z ≤ i)
    (h' : i < c.start (z + 1 + 1) + c.M (z + 1 + 1)) :
    c.active (z + 1) i := by
  rw [active_succ_iff]
  refine ⟨(le_sub_iff_add_le.mpr (c.baseCycle_last_gap z)).trans h, h'.trans_le ?_⟩
  rw [← baseCycle_first]
  exact c.baseCycle_gap (c.valid_first _)

theorem one_lt_finalPlate (y) : 1 < c.finalPlate y :=
  lt_of_lt_of_le (show 1 < 8 from by decide) (Nat.le_mul_of_pos_right _ (c.divisions_pos y))

lemma next_first (y) : c.next (first y) = ⟨y, 1⟩ := ite_eq_left (c.finalPlate_pos y)

lemma next_first_lt_last (y) : c.next (first y) < c.last y := by
  rw [next_first]
  exact Plate.lt_iff.mpr (.inr ⟨rfl, c.one_lt_finalPlate y⟩)

lemma next_monotone : Monotone c.next :=
  fun _ _ h => (c.next_le_iff (c.valid_next _)).mpr (h.trans_lt (c.lt_next _))

lemma adj_span_bound {p q y z} (hadj : c.Adj p q)
    (h : c.Span y p.yr p.ix) (h' : c.Span z q.yr q.ix) : z ≤ y + 1 := by
  cases z with
  | zero => exact Nat.zero_le _
  | succ z =>
    have hlo := c.ge_of_span h'
    have hhi := hadj.symm.le_next.trans (c.next_monotone (c.le_of_span h))
    have e := (hlo.trans hhi).trans_lt (c.next_first_lt_last _)
    have hnot := mt (c.valid_last _).le_last_iff.mpr e.not_ge
    exact Nat.lt_of_not_ge hnot

lemma eq_of_adj_span {p q y z} (hadj : c.Adj p q)
    (h : c.Span y p.yr p.ix) (h' : c.Span z q.yr q.ix)
    (hb : bank y = bank z) : y = z := by
  have := c.adj_span_bound hadj h h'
  have := c.adj_span_bound hadj.symm h' h
  rw [bank, bank, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at hb
  omega

lemma eq_of_active {i y z} (h : c.active y i) (h' : c.active z i)
    (hb : bank y = bank z) : y = z :=
  c.eq_of_adj_span (c.adj_refl (c.label i)) h h' hb

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
