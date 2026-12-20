module
public import OAI.NumberTheory.BSD.C04.G.S.Forecast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR Round

variable {b : GRW}

structure Native (r : Round b) (L : Type*) [RankLat L] where
  /-- Rectangle after first k axes. -/
  D : r.Addr → ℕ → L
  /-- Boundary. -/
  B : r.Addr → ℕ → L
  /-- Child rectangle after adding a cell to a stock (depends only on
  the cell and label plus previous axes). -/
  piece : r.Addr → (i : Fin b.D) → r.Req i → L
  /-- Reverse step: previous suffix (before advancing). -/
  early : r.Addr → (i : Fin b.D) → r.Cell i → L

namespace Native

variable {r : Round b} {L : Type*} [RankLat L] (N : Native r L)

def width (a : r.Addr) (k : ℕ) := len (N.D a k) - len (N.B a k)

def front (a : r.Addr) (i : Fin b.D) (s : r.Stock i) :=
  N.B a i ⊔ s.sup (N.piece a i)

/-- Native representation hypotheses. The native rectangles themselves are
required even for steps with invalid prior stock (and with arbitrary dummy
choice of label for a reverse step at axis zero); this keeps history
independence straightforward. -/
structure Good : Prop where
  total : total L = 1
  mass_pos i c : 0 < r.mass i c

  cong_D {a a' : r.Addr} {k} : a.Agree a' k → N.D a k = N.D a' k
  cong_B {a a' : r.Addr} {k} : a.Agree a' k → N.B a k = N.B a' k
  cong_piece {a a' : r.Addr} {i : Fin b.D} : a.Agree a' i → N.piece a i = N.piece a' i
  cong_early {a a' : r.Addr} {i : Fin b.D} : a.Agree a' i → N.early a i = N.early a' i

  D_zero a : N.D a 0 = ⊤
  B_zero a : N.B a 0 = ⊥
  boundary a k : N.B a k ≤ N.D a k
  nested a (i : Fin b.D) : N.D a (i.val + 1) ≤ N.D a i
  width_step a (i : Fin b.D) :
    N.width a (i.val + 1) = r.mass i (a i).cell * N.width a i

  piece_le a i p : N.piece a i p ≤ N.D a i
  front_len a i {s : r.Stock i} : s.Valid →
    len (N.front a i s) = len (N.B a i) + s.mass * N.width a i
  forward (a : r.Addr) (i : Fin b.D) {s l} :
    (a i).prior = some (s, l) → N.D a (i.val + 1) = N.piece a i (l, (a i).cell)
  forward_boundary (a : r.Addr) (i : Fin b.D) {s l} :
    (a i).prior = some (s, l) → (a i).Valid → N.B a (i.val + 1) ≤ N.front a i s

  early_le a i c : N.early a i c ≤ N.D a i
  reverse_boundary (a : r.Addr) (i : Fin b.D) : i ≠ 0 → (a i).prior = none →
    N.D a (i.val + 1) ⊓ (N.B a i ⊔ N.early a i (a i).cell) = N.B a (i.val + 1)
  reverse_before (a : r.Addr) (i : Fin b.D) (c : r.Cell i) : i ≠ 0 → (a i).prior = none →
    c.age < (a i).cell.age →
      N.early a i (a i).cell ⊔ N.D a (i.val + 1) ≤ N.early a i c

def pre (a : r.Addr) (i : Fin b.D) :=
  match (a i).prior with
  | none => N.B a i ⊔ N.early a i (a i).cell
  | some (s, _) => N.front a i s

def low (a : r.Addr) : ℕ → L
  | 0 => ⊥
  | k+1 => low a k ⊔ if h : k < b.D then N.pre a ⟨k, h⟩ else ⊥

def slot (a : r.Addr) (k : ℕ) : Slot L where
  lo := N.low a k
  hi := N.low a k ⊔ N.D a k
  le := le_sup_left

def mark (a : r.Addr) (i : Fin b.D) (s : r.Stock i) :=
  N.low a i ⊔ N.front a i s

variable {a a' : r.Addr} {i : Fin b.D} {k : ℕ}

lemma low_step (a : r.Addr) (i : Fin b.D) :
    N.low a (i.val + 1) = N.low a i ⊔ N.pre a i := by
  rw [low, dite_eq_left i.isLt]

lemma low_mono (a : r.Addr) : Monotone (N.low a) :=
  monotone_nat_of_le_succ (fun _ => by rw [low]; exact le_sup_left)

lemma B_front (a : r.Addr) (i : Fin b.D) (s : r.Stock i) :
    N.B a i ≤ N.front a i s := le_sup_left

lemma front_insert (a : r.Addr) (i : Fin b.D) (s : r.Stock i) (q : r.Req i) :
    N.front a i (insert q s) = N.front a i s ⊔ N.piece a i q := by
  unfold front
  rw [Finset.sup_insert, sup_comm (N.piece ..), ← sup_assoc]

lemma front_mono (a : r.Addr) (i : Fin b.D) : Monotone (N.front a i) :=
  fun _ _ h => sup_le_sup le_rfl (Finset.sup_mono h)

lemma B_pre (a : r.Addr) (i : Fin b.D) : N.B a i ≤ N.pre a i := by
  unfold pre
  split
  · exact le_sup_left
  · exact N.B_front ..

lemma mark_mono (a : r.Addr) (i : Fin b.D) : Monotone (N.mark a i) :=
  fun _ _ h => sup_le_sup le_rfl (N.front_mono a i h)

lemma mark_union (a : r.Addr) (i : Fin b.D) (s t : r.Stock i) :
    N.mark a i (s ∪ t) = N.mark a i s ⊔ N.mark a i t := by
  unfold mark front
  rw [Finset.sup_union]
  rw [← sup_assoc, sup_sup_sup_comm]
  ac_rfl

namespace Good

variable {N} (h : N.Good)
include h

lemma front_le (a : r.Addr) (i : Fin b.D) (s : r.Stock i) :
    N.front a i s ≤ N.D a i :=
  sup_le (h.boundary ..) (Finset.sup_le fun _ _ => h.piece_le ..)

lemma pre_le (a : r.Addr) (i : Fin b.D) : N.pre a i ≤ N.D a i := by
  unfold pre
  split
  · exact sup_le (h.boundary ..) (h.early_le ..)
  · exact h.front_le ..

lemma cong_front (e : a.Agree a' i) : N.front a i = N.front a' i := by
  funext s
  rw [front, front, h.cong_B e, h.cong_piece e]

lemma cong_pre (e : a.Agree a' i) (g : a i = a' i) : N.pre a i = N.pre a' i := by
  rw [pre, pre, g, h.cong_B e, h.cong_front e, h.cong_early e]

lemma cong_low (e : a.Agree a' k) : N.low a k = N.low a' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e' : a.Agree a' k := fun j hj => e j (by omega)
    rw [low, low, ih e']
    split
    · rw [h.cong_pre (show a.Agree a' (⟨k, _⟩ : Fin b.D) from e') (e _ (by simp))]
    · rfl

lemma cong_slot (e : a.Agree a' k) : N.slot a k = N.slot a' k := by
  ext <;> simp only [slot, h.cong_low e, h.cong_D e]

lemma cong_mark (e : a.Agree a' i) : N.mark a i = N.mark a' i := by
  funext s
  rw [mark, mark, h.cong_low e, h.cong_front e]

lemma forward_high {s l} (p : (a i).prior = some (s, l)) :
    N.front a i s ⊔ N.D a (i.val + 1) = N.front a i (insert (l, (a i).cell) s) := by
  rw [N.front_insert, h.forward a i p]

lemma pre_boundary (v : (a i).Valid) :
    N.D a (i.val + 1) ⊓ N.pre a i = N.B a (i.val + 1) := by
  unfold pre
  split
  · rename_i e
    exact h.reverse_boundary a i (by simpa [Step.Valid, e] using v) e
  · rename_i s l e
    symm
    apply eq_of_len (le_inf (h.boundary ..) (h.forward_boundary a i e v))
    simp only [Step.Valid, e] at v
    have hm : Stock.mass (insert (l, (a i).cell) s) = r.mass i (a i).cell + s.mass :=
      Finset.sum_insert v.2.1
    have hw := h.width_step a i
    rw [width] at hw
    have hval := len_val (N.D a (i.val + 1)) (N.front a i s)
    rw [sup_comm, h.forward_high e, h.front_len _ _ v.2.2, h.front_len _ _ v.1, hm] at hval
    linarith only [hval, hw]

lemma pre_before (e : a.Agree a' i) (v : (a i).Valid) (hb : (a i).Before (a' i)) :
    N.pre a i ⊔ N.D a (i.val + 1) ≤ N.pre a' i := by
  unfold Step.Before at hb
  unfold pre
  split at hb
  · rename_i s l s' l' p p'
    simp only [p, p']
    rw [h.forward_high p, h.cong_front e]
    exact N.front_mono _ _ hb
  · rename_i p p'
    simp only [p, p']
    rw [sup_assoc, ← h.cong_early e, ← h.cong_B e]
    exact sup_le_sup le_rfl (h.reverse_before _ _ _ (by simpa [Step.Valid, p] using v) p hb)
  · contradiction

lemma high_step (a : r.Addr) (i : Fin b.D) :
    (N.slot a (i.val + 1)).hi ≤ (N.slot a i).hi := by
  simp only [slot, low_step]
  rw [sup_assoc]
  exact sup_le_sup le_rfl (sup_le (h.pre_le ..) (h.nested ..))

lemma high_anti (a : r.Addr) {n} (hkn : k ≤ n) (hn : n ≤ b.D) :
    (N.slot a n).hi ≤ (N.slot a k).hi := by
  induction n, hkn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (h.high_step a ⟨n, hn⟩).trans (ih (by omega))

lemma before (v : a.Valid) (hb : a.Before a') :
    (N.slot a b.D).hi ≤ (N.slot a' b.D).lo := by
  obtain ⟨i, e, hb⟩ := hb
  have hi : i.val + 1 ≤ b.D := i.isLt
  refine (h.high_anti a hi le_rfl).trans (le_trans ?_ (N.low_mono a' hi))
  simp only [slot, low_step, sup_assoc]
  exact sup_le_sup (h.cong_low e).le (h.pre_before e (v i) hb)

/-- Historical low endpoint meets the native rectangle exactly on the boundary. -/
lemma invariant (hk : k ≤ b.D) (ha : a.Sound k) :
    N.D a k ⊓ N.low a k = N.B a k := by
  induction k with
  | zero => simp [low, h.B_zero]
  | succ k ih =>
    let i : Fin b.D := ⟨k, hk⟩
    have hi : N.D a i ⊓ N.low a (i.val + 1) = N.pre a i := by
      rw [low_step, sup_comm, inf_comm, sup_inf_assoc_of_le _ (h.pre_le a i), inf_comm,
        ih (by omega) (fun j hj => ha j (by omega))]
      exact sup_eq_left.mpr (N.B_pre a i)
    rw [← h.pre_boundary (ha i (Nat.lt_succ_self _)), ← hi,
      ← inf_assoc, inf_eq_left.mpr (h.nested a i)]

lemma B_low (hk : k ≤ b.D) (ha : a.Sound k) :
    N.B a k ≤ N.low a k := by
  rw [← h.invariant hk ha]
  exact inf_le_right

lemma slot_width (hk : k ≤ b.D) (ha : a.Sound k) :
    (N.slot a k).width = N.width a k := by
  have e := len_val (N.D a k) (N.low a k)
  rw [h.invariant hk ha, sup_comm] at e
  simp only [Slot.width, slot, width]; linarith

lemma slot_zero (a : r.Addr) : N.slot a 0 = Slot.full := by
  ext <;> simp [slot, low, h.D_zero, Slot.full]

lemma width_eq (a : r.Addr) (hk : k ≤ b.D) :
    N.width a k = ∏ j : Fin b.D with j.val < k, r.mass j (a j).cell := by
  induction k with
  | zero => simp [width, h.D_zero, h.B_zero, h.total]
  | succ k ih =>
    let i : Fin b.D := ⟨k, hk⟩
    have e : ({j : Fin b.D | j.val < k + 1} : Finset _) =
        insert i ({j : Fin b.D | j.val < k} : Finset _) := by
      ext; simp [i, Fin.ext_iff]; omega
    rw [h.width_step a i, ih (by omega), e, Finset.prod_insert (by simp [i])]

lemma width_pos (a : r.Addr) (hk : k ≤ b.D) : 0 < N.width a k := by
  rw [h.width_eq a hk]
  exact Finset.prod_pos fun _ _ => h.mass_pos ..

lemma slot_vol (ha : a.Valid) : (N.slot a b.D).width = r.vol a.cells := by
  rw [h.slot_width le_rfl (fun j _ => ha j), h.width_eq a le_rfl,
    Finset.filter_true_of_mem (fun j _ => j.isLt)]
  rfl

lemma mark_len (ha : a.Sound i) {s : r.Stock i} (hs : s.Valid) :
    len (N.mark a i s) = len (N.low a i) + s.mass * N.width a i := by
  have inf : N.front a i s ⊓ N.low a i = N.B a i :=
    le_antisymm
      ((inf_le_inf (h.front_le ..) le_rfl).trans_eq (h.invariant i.isLt.le ha))
      (le_inf (N.B_front ..) (h.B_low i.isLt.le ha))
  have hv := len_val (N.front a i s) (N.low a i)
  rw [inf, sup_comm, h.front_len _ _ hs] at hv
  unfold mark; linarith

lemma mark_inf (ha : a.Sound i) {s t : r.Stock i} (hs : s.Valid) (ht : t.Valid)
    (hi : Stock.Valid (s ∩ t)) (hu : Stock.Valid (s ∪ t)) :
    N.mark a i (s ∩ t) = N.mark a i s ⊓ N.mark a i t := by
  apply eq_of_len (le_inf (N.mark_mono _ _ Finset.inter_subset_left)
    (N.mark_mono _ _ Finset.inter_subset_right))
  have hm : Stock.mass (s ∩ t) = s.mass + t.mass - Stock.mass (s ∪ t) :=
    eq_sub_of_add_eq' Finset.sum_union_inter
  have hv := len_val (N.mark a i s) (N.mark a i t)
  rw [← N.mark_union, h.mark_len ha hu, h.mark_len ha hs, h.mark_len ha ht] at hv
  rw [h.mark_len ha hi, hm]
  linarith

end Good

/-- J over a cut, on a unit-range test. -/
def J (f : F L) (x : L) := pair (indic x) f

lemma J_mono {f : F L} (hf : 0 ≤ f) : Monotone (J f) :=
  fun _ _ h => pair_mono_left (ind_mono h) hf

lemma J_super (f : F L) (x y : L) : J f x + J f y ≤ J f (x ⊓ y) + J f (x ⊔ y) := by
  have inf : indic (x ⊓ y) = indic x ⊓ indic y := ind_inf (X := F L) x y
  have sup : indic (x ⊔ y) = indic x ⊔ indic y := ind_sup (X := F L) x y
  unfold J; rw [inf, sup]
  exact pair_supermod ..

def earn (f : F L) (a : r.Addr) (k : ℕ) :=
  (N.slot a k).delta f / (N.slot a k).width

def bill (f : F L) (a : r.Addr) (i : Fin b.D) (s : r.Stock i) :=
  (J f (N.mark a i s) - J f (N.slot a i).lo) / (N.slot a i).width

lemma earn_mem {f : F L} (hf : 0 ≤ f) (hf' : f ≤ anchor 1) (a k) :
    N.earn f a k ∈ Set.Icc (0 : ℝ) 1 := by
  let s := N.slot a k
  have h₀ : 0 ≤ s.delta f := sub_nonneg.mpr (J_mono hf s.le)
  have h₁ : s.delta f ≤ s.width := by
    simpa [Slot.delta_anchor] using s.delta_mono hf'
  exact ⟨div_nonneg h₀ s.width_nonneg, div_le_one_of_le₀ h₁ s.width_nonneg⟩

namespace Good
variable {N} (h : N.Good)
include h

lemma bill_step (f : F L) {s l} (ha : a.Sound (i.val + 1)) (p : (a i).prior = some (s, l)) :
    N.bill f a i (insert (l, (a i).cell) s) - N.bill f a i s =
      r.mass i (a i).cell * N.earn f a (i.val + 1) := by
  have ha' : a.Sound i := fun j hj => ha j (by omega)
  have low : (N.slot a (i.val + 1)).lo = N.mark a i s := by
    simp only [slot, low_step, pre, p, mark]
  have high : (N.slot a (i.val + 1)).hi = N.mark a i (insert (l, (a i).cell) s) := by
    simp only [slot, low_step, pre, p, mark]
    rw [sup_assoc, h.forward_high p]
  have := (h.mass_pos i (a i).cell).ne'
  unfold bill earn Slot.delta
  rw [← sub_div, sub_sub_sub_cancel_right, low, high, h.slot_width i.isLt.le ha',
    h.slot_width i.isLt ha, h.width_step]
  rw [mul_div_assoc', mul_div_mul_left _ _ this]
  rfl

def credit (h : N.Good) (f : F L) (hf : 0 ≤ f) (hf' : f ≤ anchor 1) : r.Credit where
  root := len f
  rate := N.earn f
  bill := N.bill f
  root_mem := ⟨by simpa using len_mono hf,
    by simpa [len_anchor, rate_F, h.total] using len_mono hf'⟩
  rate_zero a := by simp [earn, h.slot_zero, Slot.full_delta, Slot.full_width, h.total]
  rate_congr e := by rw [earn, earn, h.cong_slot e]
  bill_congr e := by funext s; rw [bill, bill, h.cong_slot e, h.cong_mark e]
  rate_mem _ _ := N.earn_mem hf hf' ..
  bill_mem {a i s} _ _ := by
    have lo : (N.slot a i).lo ≤ N.mark a i s := le_sup_left
    have hi : N.mark a i s ≤ (N.slot a i).hi := sup_le_sup le_rfl (h.front_le ..)
    have hw := (N.slot a i).width_nonneg
    exact ⟨div_nonneg (sub_nonneg.mpr (J_mono hf lo)) hw,
      div_le_div_of_nonneg_right (sub_le_sub (J_mono hf hi) le_rfl) hw⟩
  bill_step ha p := h.bill_step f ha p
  bill_mono _ _ _ e := div_le_div_of_nonneg_right
    (sub_le_sub (J_mono hf (N.mark_mono _ _ e)) le_rfl) (Slot.width_nonneg _)
  bill_supermod ha hs ht hi hu := by
    unfold bill
    rw [← add_div, ← add_div, N.mark_union, h.mark_inf ha hs ht hi hu]
    apply div_le_div_of_nonneg_right _ (Slot.width_nonneg _)
    rw [sub_add_sub_comm, sub_add_sub_comm]
    exact sub_le_sub (J_super ..) le_rfl

end Good

/-- Seeing a positive sampled level on the rectangle modulo boundary. -/
structure Aligned (sample : r.J → Tag r → F L) : Prop where
  nonneg j t : 0 ≤ sample j t
  size_eq j t : size (sample j t) = r.sd j
  see {a : r.Addr} (j : r.J) (t : Tag r) :
    a.Valid → a.Tracks t.1 → 0 < r.score j t.2.1 t.2.2 a.cells →
    N.D a b.D ≤ N.B a b.D ⊔ cut (sample j t) (r.score j t.2.1 t.2.2 a.cells)

/-- Canvas built from any aligned native rectangles. -/
def canvas (h : N.Good) {sample : r.J → Tag r → F L} (hs : N.Aligned sample) :
    Canvas r L where
  slot a := N.slot a b.D
  before v _ hb := h.before v hb
  width v := h.slot_vol v
  sample := sample
  size_eq := hs.size_eq
  track j t v tracks pos := Slot.delta_ge _ (hs.nonneg j t) pos
    (sup_le le_sup_left ((hs.see j t v tracks pos).trans
      (sup_le_sup (h.B_low le_rfl (fun i _ => v i)) le_rfl)))
  credit f hf hf' := ⟨h.credit f hf hf', rfl, fun a v =>
    div_mul_cancel₀ _ (ne_of_gt ((h.width_pos a le_rfl).trans_eq
      (h.slot_width le_rfl (fun i _ => v i)).symm))⟩

end Native

end OAI.NumberTheory.BSD.C04.G.Search
