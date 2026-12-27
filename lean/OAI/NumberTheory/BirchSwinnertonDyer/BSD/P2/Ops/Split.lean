module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Board
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting of box cuts

For a board with active coordinates `D`, boxes separated by a hyperplane in
an active coordinate have disjoint cuts. It follows that adjacent boxes give
a direct sum decomposition of the larger box. Also,
`W B ⊓ ⨆ j, W (C j) = ⨆ j, W (B ∩ C j)` for finite families (interpreted as a
finite lattice operation and using only active coordinates).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open NonemptyInterval

section Intervals

/-- Clip both endpoints above at `r` (yields the part to the left of `r`, or a point). -/
def lePart (r : ℝ) (s : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(min s.fst r, min s.snd r), min_le_min_right r s.fst_le_snd⟩

def gePart (r : ℝ) (s : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(max s.fst r, max s.snd r), max_le_max_right r s.fst_le_snd⟩

def clipInto (s t : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  lePart t.snd (gePart t.fst s)

variable {r : ℝ} {s t : NonemptyInterval ℝ}

lemma lePart_snd : (lePart r s).snd ≤ r := min_le_right ..
lemma gePart_fst : r ≤ (gePart r s).fst := le_max_right ..

lemma clipInto_le : clipInto s t ≤ t :=
  ⟨le_min (le_max_right ..) t.fst_le_snd, lePart_snd⟩

lemma parts_length : (lePart r s).length + (gePart r s).length = s.length := by
  simp only [lePart, gePart, NonemptyInterval.length]
  linarith only [min_add_max s.fst r, min_add_max s.snd r]

lemma lePart_or : lePart r s ≤ s ∨ (lePart r s).length = 0 := by
  rcases le_total s.fst r with h|h
  · exact Or.inl ⟨le_min le_rfl h, min_le_left ..⟩
  · right; simp [NonemptyInterval.length, lePart, h, h.trans s.fst_le_snd]

lemma gePart_or : gePart r s ≤ s ∨ (gePart r s).length = 0 := by
  rcases le_total r s.snd with h|h
  · exact Or.inl ⟨le_max_left .., max_le le_rfl h⟩
  · right; simp [NonemptyInterval.length, gePart, h, s.fst_le_snd.trans h]

lemma clipInto_or : clipInto s t ≤ s ∨ (clipInto s t).length = 0 := by
  rcases lePart_or (r:=t.snd) (s:=gePart t.fst s) with h|h
  · rcases gePart_or (r:=t.fst) (s:=s) with h'|h'
    · exact .inl (h.trans h')
    · exact .inr (le_antisymm ((length_mono h).trans_eq h') (length_nonneg _))
  · exact .inr h

lemma clipInto_eq (h : s.fst ≤ t.snd) (h' : t.fst ≤ s.snd) :
    (clipInto s t).toProd = (max s.fst t.fst, min s.snd t.snd) := by
  simp [clipInto, lePart, gePart, h, h', t.fst_le_snd]

lemma lePart_mono : Monotone (lePart r) :=
  fun _ _ h => ⟨min_le_min_right _ h.1,min_le_min_right _ h.2⟩

lemma gePart_mono : Monotone (gePart r) :=
  fun _ _ h => ⟨max_le_max_right _ h.1, max_le_max_right _ h.2⟩

lemma lePart_self (h : s.snd ≤ r) : lePart r s = s := by
  ext <;> simp [lePart, h, s.fst_le_snd.trans h]
lemma gePart_self (h : r ≤ s.fst) : gePart r s = s := by
  ext <;> simp [gePart, h, h.trans s.fst_le_snd]

lemma clipInto_self (h : s ≤ t) : clipInto s t = s := by
  rw [clipInto, gePart_self h.1, lePart_self h.2]

lemma length_split (h : s.snd = t.fst) : (s ⊔ t).length = s.length + t.length := by
  have hf : s.fst ≤ t.fst := s.fst_le_snd.trans_eq h
  have hs : s.snd ≤ t.snd := h.trans_le t.fst_le_snd
  simp only [NonemptyInterval.length, fst_sup, snd_sup, inf_eq_left.mpr hf, sup_eq_right.mpr hs]
  rw [h]; ring

lemma seg_sup_seg {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) : seg a b ⊔ seg b c = seg a c := by
  ext <;> simp only [fst_sup, snd_sup, seg_toProd] <;> simp [h,h',h.trans h']

end Intervals

variable {d : Type} {D : Finset d}

namespace Box

/-- Clip `B` into `C`. If the two boxes overlap this gives their intersection;
else it's a volume-zero subbox of `C`. -/
def clip (B C : Box d) : Box d := fun i => clipInto (B i) (C i)

def low (B : Box d) (i : d) (r : ℝ) := B.put i (lePart r (B i))
def high (B : Box d) (i : d) (r : ℝ) := B.put i (gePart r (B i))

variable {B C : Box d} {i : d} {r : ℝ}

lemma clip_le : B.clip C ≤ C := fun _ => clipInto_le

lemma clip_self (h : B ≤ C) : B.clip C = B :=
  funext fun _ => clipInto_self (h _)

lemma low_mono (h : B ≤ C) : B.low i r ≤ C.low i r :=
  put_mono h (lePart_mono (h i))

lemma high_mono (h : B ≤ C) : B.high i r ≤ C.high i r :=
  put_mono h (gePart_mono (h i))

lemma low_self (h : (B i).snd ≤ r) : B.low i r = B := by
  rw [low, lePart_self h, put_self]
lemma high_self (h : r ≤ (B i).fst) : B.high i r = B := by
  rw [high, gePart_self h, put_self]

lemma low_high_sep : ((B.low i r) i).snd ≤ ((C.high i r) i).fst := by
  simpa [low,high] using
    ((lePart_snd (s:=B i) (r:=r)).trans (gePart_fst (s:=C i)))

lemma volOn_parts (hi : i ∈ D) :
    (B.low i r).volOn D + (B.high i r).volOn D = B.volOn D := by
  classical
  rw [low,high,volOn_put hi,volOn_put hi, ← add_mul, parts_length, ← volOn_factor hi]

lemma volOn_split_put (hi : i ∈ D) {s t : NonemptyInterval ℝ} (h : s.snd = t.fst) :
    (B.put i (s ⊔ t)).volOn D = (B.put i s).volOn D + (B.put i t).volOn D := by
  classical
  rw [volOn_put hi, volOn_put hi, volOn_put hi, length_split h, add_mul]

end Box

variable {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

namespace Gauge

variable (g : Gauge A L) {x y z t : L}

lemma size_disjoint (hx : g.fin x) (hy : g.fin y) (h : x ⊓ y = ⊥) :
    g.size (x ⊔ y) = g.size x + g.size y := by
  rw [← g.valuation hx hy, h, g.size_bot, zero_add]

/-- Modularity on the finite ideal. -/
lemma inf_sup_eq (hy : g.fin y) (hz : g.fin z) (h : x ≤ z) :
    z ⊓ (x ⊔ y) = x ⊔ (z ⊓ y) := by
  have hx := g.fin_down h hz
  symm
  refine g.eq_of_size ?_ (g.fin_down inf_le_left hz) ?_
  · exact sup_le (le_inf h le_sup_left) (le_inf inf_le_left (inf_le_right.trans le_sup_right))
  · have h₁ := g.valuation hz (g.fin_sup hx hy)
    have h₂ := g.valuation hx (g.fin_down inf_le_left hz (x := z ⊓ y))
    rw [← sup_assoc, sup_eq_left.mpr h] at h₁
    rw [← inf_assoc, inf_eq_left.mpr h] at h₂
    linarith only [h₁,h₂,g.valuation hx hy,g.valuation hz hy]

lemma inf_sup_disjoint (hx : g.fin x) (hy : g.fin y)
    (h : x ⊓ y = ⊥) (hz : z ≤ x) (ht : t ≤ x) :
    z ⊓ (t ⊔ y) = z ⊓ t := by
  conv_lhs => lhs; rw [← inf_eq_left.mpr hz]
  rw [inf_assoc, g.inf_sup_eq hy hx ht, h, sup_bot_eq]

end Gauge

namespace Board

variable (b : Board D A L) {B C : Box d} {i : d} {s t : NonemptyInterval ℝ}

lemma W_eq_bot (hi : i ∈ D) (h : (B i).length = 0) : b.W B = ⊥ :=
  b.W_eq_bot_of_volume (Box.volOn_eq_zero hi h)

lemma W_split (B : Box d) (hi : i ∈ D) (h : s.snd = t.fst) :
    b.W (B.put i (s ⊔ t)) = b.W (B.put i s) ⊔ b.W (B.put i t) := by
  symm
  refine b.eq_of_size (sup_le
    (b.W_mono (Box.put_mono le_rfl le_sup_left))
    (b.W_mono (Box.put_mono le_rfl le_sup_right))) (b.fin_W _) ?_
  rw [b.size_disjoint (b.fin_W _) (b.fin_W _) (b.W_separate hi (by simpa using h.le)),
    b.size_W, b.size_W, b.size_W, Box.volOn_split_put hi h, mul_add]

lemma W_split_seg (B : Box d) (hi : i ∈ D) {l m r : ℝ} (h : l ≤ m) (h' : m ≤ r) :
    b.W (B.put i (seg l r)) = b.W (B.put i (seg l m)) ⊔ b.W (B.put i (seg m r)) := by
  rw [← seg_sup_seg h h', b.W_split B hi (by simp [h])]

private lemma W_put_le (hi : i ∈ D) (h : s ≤ B i ∨ s.length = 0) :
    b.W (B.put i s) ≤ b.W B := by
  rcases h with h | h
  · simpa using b.W_mono (Box.put_mono (i:=i) (le_refl B) h)
  · exact (b.W_eq_bot hi (by simpa)).trans_le bot_le

lemma W_low_le (hi : i ∈ D) {r} : b.W (B.low i r) ≤ b.W B :=
  b.W_put_le hi lePart_or

lemma W_high_le (hi : i ∈ D) {r} : b.W (B.high i r) ≤ b.W B :=
  b.W_put_le hi gePart_or

lemma W_low_high (hi : i ∈ D) (B : Box d) (r : ℝ) :
    b.W (B.low i r) ⊔ b.W (B.high i r) = b.W B := by
  refine b.eq_of_size (sup_le (b.W_low_le hi) (b.W_high_le hi)) (b.fin_W _) ?_
  rw [b.size_disjoint (b.fin_W _) (b.fin_W _) (b.W_separate hi Box.low_high_sep),
    b.size_W, b.size_W, b.size_W, ← mul_add, Box.volOn_parts hi]

variable {ι : Type*} (u : Finset ι)

private lemma discard (f g : Box d → Box d)
    (hf : Monotone f) (hg : Monotone g)
    (hs : ∀ E, b.W (f E) ⊔ b.W (g E) = b.W E)
    (hd : ∀ E, b.W (f E) ⊓ b.W (g E) = ⊥)
    (hB : f B = B)
    (C : ι → Box d) :
    b.W B ⊓ u.sup (fun j => b.W (f (C j))) = b.W B ⊓ u.sup (fun j => b.W (C j)) := by
  obtain ⟨E,hE,hC⟩ : ∃ E ≥ B, ∀ j ∈ u, C j ≤ E := by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · exact ⟨B, le_rfl, by simp⟩
    · exact ⟨B ⊔ u.sup' hu C, le_sup_left,
        fun _ hj => (Finset.le_sup' C hj).trans le_sup_right⟩
  apply le_antisymm
  · refine inf_le_inf le_rfl (Finset.sup_mono_fun fun j _ => ?_)
    exact le_sup_left.trans_eq (hs _)
  · rw [← b.inf_sup_disjoint (b.fin_W _) (b.fin_W _) (hd E)
      (b.W_mono (hB ▸ hf hE))
      (show u.sup (fun j => b.W (f (C j))) ≤ _ from
        Finset.sup_le fun j hj => b.W_mono (hf (hC j hj)))]
    refine inf_le_inf le_rfl (Finset.sup_le fun j hj => ?_)
    rw [← hs (C j)]
    exact sup_le_sup (Finset.le_sup (f := fun j => b.W (f (C j))) hj)
      (b.W_mono (hg (hC j hj)))

lemma W_inf_sup_low (hi : i ∈ D) {r : ℝ} (hB : (B i).snd ≤ r) (C : ι → Box d) :
    b.W B ⊓ u.sup (fun j => b.W ((C j).low i r)) = b.W B ⊓ u.sup (fun j => b.W (C j)) :=
  discard b u (·.low i r) (·.high i r) (fun _ _ => Box.low_mono) (fun _ _ => Box.high_mono)
    (fun _ => b.W_low_high hi ..)
    (fun _ => b.W_separate hi Box.low_high_sep)
    (Box.low_self hB) C

lemma W_inf_sup_high (hi : i ∈ D) {r : ℝ} (hB : r ≤ (B i).fst) (C : ι → Box d) :
    b.W B ⊓ u.sup (fun j => b.W ((C j).high i r)) = b.W B ⊓ u.sup (fun j => b.W (C j)) :=
  discard b u (·.high i r) (·.low i r) (fun _ _ => Box.high_mono) (fun _ _ => Box.low_mono)
    (fun _ => (sup_comm ..).trans (b.W_low_high hi ..))
    (fun _ => (inf_comm ..).trans (b.W_separate hi Box.low_high_sep))
    (Box.high_self hB) C

lemma W_inf_sup (B : Box d) (C : ι → Box d) :
    b.W B ⊓ u.sup (fun j => b.W (C j)) = u.sup (fun j => b.W ((C j).clip B)) := by
  classical
  let F (T : Finset d) (j : ι) := Box.mix T ((C j).clip B) (C j)
  have aux (T) (h : T ⊆ D) :
      b.W B ⊓ u.sup (fun j => b.W (F T j)) = b.W B ⊓ u.sup (fun j => b.W (C j)) := by
    induction T using Finset.induction_on with
    | empty =>
      have : F ∅ = C := by funext j i; simp [F]
      rw [this]
    | @insert i T hi ih =>
      obtain ⟨hD,hT⟩ := Finset.insert_subset_iff.mp h
      let C' j := (F T j).high i (B i).fst
      have he : F (insert i T) = fun j => (C' j).low i (B i).snd := by
        funext j k
        by_cases e : k = i
        · subst k
          simp [F,C',Box.low,Box.high,Box.clip,clipInto,hi]
        · simp [F,C',Box.low,Box.high,Box.mix,e]
      rw [he, b.W_inf_sup_low u hD le_rfl C']
      exact (b.W_inf_sup_high u hD le_rfl _).trans (ih hT)
  have he : (fun j => b.W (F D j)) = (fun j => b.W ((C j).clip B)) :=
    funext fun _ => b.W_congr (fun _ => Box.mix_mem)
  rw [← aux D le_rfl, he]
  exact inf_eq_right.mpr (Finset.sup_le fun _ _ => b.W_mono Box.clip_le)

lemma W_inf (B C) : b.W B ⊓ b.W C = b.W (C.clip B) := by
  simpa using b.W_inf_sup {()} B (fun _ => C)

lemma W_inf_sup_distrib (B : Box d) (C : ι → Box d) :
    b.W B ⊓ u.sup (fun j => b.W (C j)) = u.sup (fun j => b.W B ⊓ b.W (C j)) := by
  rw [b.W_inf_sup]; simp only [b.W_inf]

lemma W_partition (B : Box d) (C : ι → Box d)
    (h : b.W B ≤ u.sup (fun j => b.W (C j))) :
    b.W B = u.sup (fun j => b.W (B.clip (C j))) := by
  conv_lhs => rw [← inf_eq_left.mpr h, b.W_inf_sup_distrib]
  exact Finset.sup_congr rfl fun _ _ => (inf_comm ..).trans (b.W_inf ..)

lemma W_disjoint_sup {C : ι → Box d}
    (h : ∀ j ∈ u, b.W B ⊓ b.W (C j) = ⊥) :
    b.W B ⊓ u.sup (fun j => b.W (C j)) = ⊥ := by
  rw [b.W_inf_sup_distrib]
  exact le_bot_iff.mp (Finset.sup_le fun _ hj => (h _ hj).le)

lemma size_sup_W (C : ι → Box d)
    (h : (u : Set ι).Pairwise fun i j => b.W (C i) ⊓ b.W (C j) = ⊥) :
    b.size (u.sup (fun i => b.W (C i))) = b.density * ∑ i ∈ u, (C i).volOn D := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have hd : b.W (C i) ⊓ u.sup (fun j => b.W (C j)) = ⊥ :=
      b.W_disjoint_sup u fun _ hj => h (Finset.mem_insert_self ..)
        (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sup_insert, b.size_disjoint (b.fin_W _) (b.fin_sup₀ fun _ _ => b.fin_W _) hd,
      ih (h.mono (by simp)), b.size_W, Finset.sum_insert hi, mul_add]

lemma W_cover_volume (C : ι → Box d)
    (h : ∀ i ∈ u, b.W (C i) ≤ b.W B)
    (hd : (u : Set ι).Pairwise fun i j => b.W (C i) ⊓ b.W (C j) = ⊥)
    (hv : B.volOn D ≤ ∑ i ∈ u, (C i).volOn D) :
    b.W B = u.sup (fun i => b.W (C i)) := by
  symm
  refine b.eq_of_size (Finset.sup_le h) (b.fin_W _) ?_
  rw [b.size_W, b.size_sup_W u C hd]
  exact mul_le_mul_of_nonneg_left hv b.density_nonneg

end Board



/-! ## Translation-invariant box mass -/

private lemma mul_of_nat_bounds (a b c : ℝ) (h : ∀ n : ℕ, (n:ℝ) * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hba
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (a-b))
  linarith only [h n, (div_lt_iff₀ (sub_pos.mpr hba)).mp hn]

lemma mass_linear (g : ℝ → ℝ) (hn : ∀ x, 0 ≤ g x)
    (ha : ∀ (x y), 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y)
    {x} (hx : 0 ≤ x) : g x = x * g 1 := by
  have h0 : g 0 = 0 := by
    have := ha 0 0 le_rfl le_rfl
    rw [add_zero] at this
    linarith only [this]
  have hm (n : ℕ) (y) (hy : 0 ≤ y) : g (n * y) = n * g y := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        ha _ _ (mul_nonneg (Nat.cast_nonneg n) hy) hy, ih, add_mul, one_mul]
  have hc (n : ℕ) : g n = n * g 1 := by simpa using hm n 1 zero_le_one
  have mono (a b) (h : 0 ≤ a) (h' : a ≤ b) : g a ≤ g b := by
    simpa [← ha _ _ h (sub_nonneg.mpr h')] using
      le_add_of_nonneg_right (a:=g a) (hn (b-a))
  have hboth (n : ℕ) :
      (n:ℝ) * g x ≤ n * (x * g 1) + g 1 ∧ n * (x * g 1) ≤ n * g x + g 1 := by
    let m := ⌊(n:ℝ)*x⌋₊
    have hx' := mul_nonneg (Nat.cast_nonneg n) hx
    have hle : (m:ℝ) ≤ n*x := Nat.floor_le hx'
    have hge : (n:ℝ)*x ≤ ((m+1:ℕ):ℝ) := by
      simpa [m] using (Nat.lt_floor_add_one ((n:ℝ)*x)).le
    have hlo := mono _ _ (Nat.cast_nonneg m) hle
    have hup := mono _ _ hx' hge
    rw [hc, hm n x hx] at hlo
    rw [hc, hm n x hx] at hup
    push_cast at hge hup
    constructor
    · linarith only [hup, mul_le_mul_of_nonneg_right hle (hn 1)]
    · linarith only [hlo, mul_le_mul_of_nonneg_right hge (hn 1)]
  exact le_antisymm (mul_of_nat_bounds _ _ _ fun n => (hboth n).1)
    (mul_of_nat_bounds _ _ _ fun n => (hboth n).2)

lemma mass_interval (f : NonemptyInterval ℝ → ℝ)
    (hn : ∀ s, 0 ≤ f s)
    (ht : ∀ s a, f (s + NonemptyInterval.pure a) = f s)
    (ha : ∀ s t : NonemptyInterval ℝ, s.snd = t.fst → f (s ⊔ t) = f s + f t)
    (s : NonemptyInterval ℝ) :
    f s = s.length * f (seg 0 1) := by
  have step (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      f (seg 0 (x+y)) = f (seg 0 x) + f (seg 0 y) := by
    have hxy : x ≤ x+y := le_add_of_nonneg_right hy
    have he : seg x (x+y) = seg 0 y + NonemptyInterval.pure x := by
      ext <;> simp [hy,hxy,add_comm y x]
    rw [← seg_sup_seg hx hxy, ha (seg 0 x) (seg x (x+y)) (seg_snd hx), he, ht]
  have he : seg 0 s.length + NonemptyInterval.pure s.fst = s := by
    ext
    · simp
    · simp [NonemptyInterval.length,s.fst_le_snd]
  conv_lhs => rw [← he, ht]
  exact mass_linear (fun x => f (seg 0 x)) (fun _ => hn _) step s.length_nonneg

namespace Box

def cube (x : ℝ) : Box d := fun _ => seg 0 x

@[simp] lemma cube_apply (x : ℝ) (i : d) : cube x i = seg 0 x := rfl
lemma cube_volOn (x : ℝ) : volOn D (cube x) = max x 0 ^ D.card := by
  simp [volOn]

/-- Uniqueness of nonnegative translation-invariant additive box mass in any
set of coordinates `D`. On the right, other coordinates stay at `B`. -/
lemma mass_mix (D : Finset d) (f : Box d → ℝ)
    (hn : ∀ B, 0 ≤ f B)
    (ht : ∀ B i, i ∈ D → ∀ a, f (B + only i (NonemptyInterval.pure a)) = f B)
    (ha : ∀ (B : Box d) i, i ∈ D → ∀ s t : NonemptyInterval ℝ, s.snd = t.fst →
      f (B.put i (s ⊔ t)) = f (B.put i s) + f (B.put i t))
    (B : Box d) : f B = f (mix D (cube 1) B) * B.volOn D := by
  classical
  induction D using Finset.induction_on generalizing B with
  | empty =>
    have : mix ∅ (cube 1) B = B := by funext i; simp
    simp [this]
  | @insert i D hi ih =>
    let B' := B.put i (seg 0 1)
    have hi' := Finset.mem_insert_self i D
    have step : f B = (B i).length * f B' := by
      simpa using mass_interval (fun s => f (B.put i s)) (fun _ => hn _)
        (fun s a => by simpa [add_only] using ht (B.put i s) i hi' a)
        (ha B i hi') (B i)
    have he : mix D (cube 1) B' = mix (insert i D) (cube 1) B := by
      funext j; by_cases e : j = i
      · subst j; simp [B',hi]
      · simp [mix,B',e]
    have hv : B'.volOn D = B.volOn D := volOn_put_notMem hi
    rw [step, ih (fun _ _ h => ht _ _ (Finset.mem_insert_of_mem h))
      (fun _ _ h => ha _ _ (Finset.mem_insert_of_mem h)) B', he, hv]
    simp [volOn, Finset.prod_insert hi]; ring

lemma mass_eq (D : Finset d) (f : Box d → ℝ)
    (congr : ∀ B C : Box d, (∀ i ∈ D, B i = C i) → f B = f C)
    (hn : ∀ B, 0 ≤ f B)
    (ht : ∀ B i, i ∈ D → ∀ a, f (B + only i (NonemptyInterval.pure a)) = f B)
    (ha : ∀ (B : Box d) i, i ∈ D → ∀ s t : NonemptyInterval ℝ, s.snd = t.fst →
      f (B.put i (s ⊔ t)) = f (B.put i s) + f (B.put i t))
    (B : Box d) : f B = f (cube 1) * B.volOn D := by
  rw [mass_mix D f hn ht ha B,
    congr (mix D (cube 1) B) (cube 1) (fun _ => mix_mem)]

end Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
