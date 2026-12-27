module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Shop

@[expose] public section
noncomputable section

/-!
# Finite bins in transverse slopes

Given monotone knots g : ℤ→ℝ and n>0, split x at g(i) for −n<i<n.
This file handles the algebraic projections and characteristics of
the resulting spectral piece sequences.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

def bins (n : ℕ) : Finset ℤ := Finset.Ico (-n) n

@[simp] lemma mem_bins {n : ℕ} {i : ℤ} :
    i ∈ bins n ↔ -(n : ℤ) ≤ i ∧ i < n := Finset.mem_Ico

@[simp] lemma card_bins (n : ℕ) : (bins n).card = 2*n := by
  rw [bins, Int.card_Ico]
  omega

def clip {R : Type*} [Zero R] (n : ℕ) (a : R) (i : ℤ) (v : R) : R :=
  if i ≤ -(n : ℤ) then a else if i < n then v else 0

lemma telescope {R : Type*} [AddCommGroup R] (y : ℤ → R) {m n : ℤ} (h : m ≤ n) :
    ∑ i ∈ Finset.Ico m n, (y i - y (i+1)) = y m - y n := by
  induction n, h using Int.leInduction with
  | base => simp
  | succ n h ih =>
    have : Finset.Ico m (n+1) = insert n (Finset.Ico m n) := by
      ext i
      simp
      omega
    rw [this, Finset.sum_insert (by simp), ih]
    abel

/-! Projection -/
open Spectral

variable {R : Type} [CommRing R] [Spectra R]

/-- Upper-tail projector starting at knot. -/
def tail (l : Line) (g : ℤ → ℝ) (n : ℕ) (δ : ℝ) (i : ℤ) : R →+ R :=
  clip n (.id R) i (up l (g i) δ)

/-- Piece projector by subtraction. -/
def piece (l : Line) (g : ℤ → ℝ) (n : ℕ) (δ : ℝ) (i : ℤ) : R →+ R :=
  tail l g n δ i - tail l g n δ (i+1)

variable {l : Line} {g : ℤ → ℝ} {n : ℕ}

lemma sum_piece (hn : 0 < n) (l g δ) (x : R) :
    ∑ i ∈ bins n, piece l g n δ i x = x := by
  simp only [bins, piece, AddMonoidHom.sub_apply]
  rw [telescope (fun i => tail l g n δ i x) (by omega)]
  simp [tail,clip,show ¬(n:ℤ) ≤ -(n:ℤ) by omega]

variable [Spectral R]

private lemma live_jump {L} {x : R} {y : ℤ → R} {z i}
    (hl : Monotone g) {d : ℝ} (hd : 0 ≤ d)
    (hi : i ∈ bins n)
    (v : Live L (y i - y (i+1)) z)
    (lower : ∀ j : ℤ, -(n:ℤ) < j → Live L (y j) z →
      ((g j * z.r : ℝ) : EReal) ≤ z.s l)
    (upper : ∀ j : ℤ, j < n → Live L (x - y j) z →
      z.s l ≤ ((g j * z.r + d : ℝ) : EReal))
    (overall₁ : ((g (-n) * z.r : ℝ) : EReal) ≤ z.s l)
    (overall₂ : z.s l ≤ ((g n * z.r : ℝ) : EReal)) :
    ((g i * z.r : ℝ) : EReal) ≤ z.s l ∧
    z.s l ≤ ((g (i+1) * z.r + d : ℝ) : EReal) := by
  obtain ⟨hi,hj⟩ := mem_bins.mp hi
  have hm := mul_le_mul_of_nonneg_right (hl (show i ≤ i+1 by omega)) (live_nonneg v)
  constructor
  · rcases hi.eq_or_lt with rfl|hi
    · exact overall₁
    · rcases live_sub v with u|u
      · exact lower _ hi u
      · exact (EReal.coe_le_coe_iff.mpr hm).trans (lower _ (by omega) u)
  · rcases (show i+1≤(n:ℤ) by omega).eq_or_lt with he | he
    · rw [he]; exact overall₂.trans (EReal.coe_le_coe_iff.mpr (by linarith))
    · rw [show y i - y (i+1) = (x - y (i+1)) - (x - y i) by abel] at v
      rcases live_sub v with u|u
      · exact upper _ he u
      · exact (upper _ hj u).trans (EReal.coe_le_coe_iff.mpr (by gcongr))

lemma live_piece {L} (hl : Compat (insert l L)) {δ i} {x : R} {z}
    (h : Live L (piece l g n δ i x) z) : Live L x z := by
  have aux (j) (v : Live L (tail l g n δ j x) z) : Live L x z := by
    rw [tail,clip] at v
    split_ifs at v
    · exact v
    · exact live_of_up v hl
    · exact (live_zero v).elim
  rw [piece, AddMonoidHom.sub_apply] at h
  exact (live_sub h).elim (aux i) (aux (i+1))

lemma piece_bounds (hg : Monotone g) {δ : ℝ} (hd : 0 < δ)
    {i} (hi : i ∈ bins n) {x : R} {z}
    (v : Live {l} (piece l g n δ i x) z)
    (overall₁ : ((g (-n) * z.r : ℝ) : EReal) ≤ z.s l)
    (overall₂ : z.s l ≤ ((g n * z.r : ℝ) : EReal)) :
    ((g i * z.r : ℝ) : EReal) ≤ z.s l ∧
    z.s l ≤ ((g (i+1) * z.r + δ : ℝ) : EReal) := by
  refine live_jump (x := x) (y := fun j => tail l g n δ j x)
    hg hd.le hi v ?_ ?_ overall₁ overall₂
  · intro j hj w
    rw [tail,clip,_root_.ite_eq_right (by omega)] at w
    split at w
    · exact le_trans (EReal.coe_le_coe_iff.mpr (le_add_of_nonneg_right hd.le)) (live_up_bound w hd)
    · exact (live_zero w).elim
  · intro j hj w
    rw [tail,clip,_root_.ite_eq_left hj] at w
    split at w
    · simp [live_zero] at w
    · rw [← down_apply] at w; exact live_down_bound w hd

/-! Finite realization -/

structure SplitGrid {R} [CommRing R] [Spectra R] (l : Line) (g : ℤ → ℝ)
    (n : ℕ) (T : ℝ) (x : R) (y : ℤ → R) : Prop where
  van_left : ∀ i : ℤ, i ≤ -(n:ℤ) → y i = x
  van_right : ∀ i : ℤ, (n:ℤ) ≤ i → y i = 0
  cut : ∀ i : ℤ, -(n:ℤ) < i → i < n → CutPair l (g i) T x (y i) (x-y i)

/-- Algebraic/spectral execution of binning. `F i` are pieces, extended by
zero outside the finite range. -/
def Sliced {R} [CommRing R] [Spectra R] (l : Line) (g : ℤ → ℝ)
    (n : ℕ) (T : ℝ) (x : R) (F : ℤ → R) : Prop :=
  ∃ y, SplitGrid l g n T x y ∧ ∀ i, F i = y i - y (i+1)

variable {T : ℝ} {x : R} {y F : ℤ → R}

namespace SplitGrid

lemma short (h : SplitGrid l g n T x y) (hn : 0 < n) : Short x T :=
  (h.cut 0 (by omega) (by omega)).short

lemma short_piece (h : SplitGrid l g n T x y) (hn : 0 < n) (i) : Short (y i) T := by
  rcases le_or_gt i (-(n:ℤ)) with a|a
  · rw [h.van_left i a]; exact h.short hn
  rcases le_or_gt (n:ℤ) i with b|b
  · rw [h.van_right i b]; exact .zero _
  exact (h.cut i a b).short_y

lemma zone (h : SplitGrid l g n T x y) {k} (hk : Compat {l,k})
    {a b} (hx : Zone k x a b) (i) : Zone k (y i) a b := by
  rcases le_or_gt i (-(n:ℤ)) with a|a
  · rw [h.van_left i a]; exact hx
  rcases le_or_gt (n:ℤ) i with b|b
  · rw [h.van_right i b]; exact .zero _ _ _
  exact ((h.cut i a b).zone hk hx).1

lemma expand (h : SplitGrid l g n T x y) (hn : 0 < n) (hg : Monotone g)
    (hx : Zone l x (g (-n) + 1/T) (g n - 1/T))
    {m} (hm : n ≤ m) : SplitGrid l g m T x y := by
  have hp := (h.cut 0 (by omega) (by omega)).pos
  refine ⟨fun i a => h.van_left i (by omega), fun i b => h.van_right i (by omega),
    fun i _ _ => ?_⟩
  rcases le_or_gt i (-(n:ℤ)) with a|a
  · rw [h.van_left i a, sub_self]
    exact ⟨(add_zero _).symm, hp, hx.1.mono (by gcongr; exact hg a), fun _ v => (live_zero v).elim,
      h.short hn, .zero _⟩
  rcases le_or_gt (n:ℤ) i with b|b
  · rw [h.van_right i b, sub_zero]
    exact ⟨(zero_add _).symm, hp, fun _ v => (live_zero v).elim, hx.2.mono (by gcongr; exact hg b),
      .zero _, h.short hn⟩
  exact h.cut i a b

open Filter Topology

lemma proj (h : SplitGrid l g n T x y) (I : Band) (i) :
    ∀ᶠ δ in 𝓝[>] 0, listen I (y i) = tail l g n δ i (listen I x) := by
  simp only [tail,clip]
  rcases le_or_gt i (-(n:ℤ)) with a|a
  · simp [h.van_left i a,a]
  rcases le_or_gt (n:ℤ) i with b|b
  · simp [h.van_right i b,not_le.mpr a,not_lt.mpr b]
  simp only [_root_.ite_eq_right (not_le.mpr a),_root_.ite_eq_left b]
  filter_upwards [(h.cut i a b).eventually_listen I] with _ e using e.1.symm

end SplitGrid

namespace Sliced

variable (h : Sliced l g n T x F)
include h

omit [Spectral R] in
lemma zero {i} (hi : i ∉ bins n) : F i = 0 := by
  obtain ⟨y,c,e⟩ := h
  rw [mem_bins] at hi
  rw [e]
  by_cases b : i < n
  · rw [c.van_left i (by omega), c.van_left (i+1) (by omega), sub_self]
  · rw [c.van_right i (by omega), c.van_right (i+1) (by omega), sub_self]

omit [Spectral R] in
lemma sum : ∑ i ∈ bins n, F i = x := by
  obtain ⟨y,c,e⟩ := h
  simp only [bins,e]
  rw [telescope y (by omega), c.van_left _ le_rfl, c.van_right _ le_rfl, sub_zero]

lemma short (hn : 0 < n) (i) : Short (F i) T := by
  obtain ⟨y,c,e⟩ := h
  rw [e]; exact (c.short_piece hn _).sub (c.short_piece hn _)

lemma zone {k} (hk : Compat {l,k}) {a b} (hx : Zone k x a b) (i) :
    Zone k (F i) a b := by
  obtain ⟨y,c,e⟩ := h
  rw [e]; exact (c.zone hk hx _).sub (c.zone hk hx _)

lemma cell (hg : Monotone g)
    (hx : Zone l x (g (-n)) (g n)) (i) :
    Zone l (F i) (g i) (g (i+1)) := by
  by_cases hi : i ∈ bins n
  swap
  · rw [h.zero hi]
    exact .zero _ _ _
  have base := h.zone (by simp) hx i
  obtain ⟨y,c,e⟩ := h
  have aux (z) (v : Live {l} (F i) z) :
      ((g i * z.r : ℝ) : EReal) ≤ z.s l ∧
      z.s l ≤ ((g (i+1) * z.r + 0 : ℝ) : EReal) := by
    refine live_jump (x := x) (y := y) hg le_rfl hi (e i ▸ v) ?_ ?_ (base.1 z v) (base.2 z v)
    · intro j a w
      rcases le_or_gt (n:ℤ) j with b|b
      · rw [c.van_right _ b] at w; exact (live_zero w).elim
      have cp := c.cut j a b
      exact cp.high.mono (le_add_of_nonneg_right (one_div_pos.mpr cp.pos).le) z w
    · intro j b w
      rcases le_or_gt j (-(n:ℤ)) with a|a
      · rw [c.van_left _ a,sub_self] at w; exact (live_zero w).elim
      have cp := c.cut j a b
      rw [add_zero]
      exact cp.low.mono (sub_le_self _ (one_div_pos.mpr cp.pos).le) z w
  exact ⟨fun z v => (aux z v).1, fun z v => by simpa using (aux z v).2⟩

lemma expand (hn : 0 < n) (hg : Monotone g)
    (hx : Zone l x (g (-n) + 1/T) (g n - 1/T))
    {m} (hm : n ≤ m) : Sliced l g m T x F := by
  obtain ⟨y,c,e⟩ := h
  exact ⟨_, c.expand hn hg hx hm, e⟩

open Filter Topology

lemma proj (I : Band) (i) :
    ∀ᶠ δ in 𝓝[>] 0, listen I (F i) = piece l g n δ i (listen I x) := by
  obtain ⟨y,c,e⟩ := h
  filter_upwards [c.proj I i, c.proj I (i+1)] with δ e₁ e₂
  rw [e, map_sub, e₁, e₂]
  rfl

end Sliced

/-! Cost -/

lemma buySlice {W : Type} [CommRing W] [Shop W] (l g) (n : ℕ) (hn : 0 < n)
    {x : W} {B N} (hx : Small x B) (hB : 1 ≤ B)
    (hN : base W ≤ N) (hb : Real.log B ≤ N) :
    tickets.Buys (2*n*(1/N)) (fun u =>
      ∃ F : ℤ → W, (∀ i, Small (F i) (2 * (B*N^8))) ∧
        ∀ e ∈ u, Sliced l g n (N^8) (e x) (fun i => e (F i))) := by
  have h := Ticket.Buys.finset (bins n) fun i _ => buyHigh l (g i) hx hB hN hb
  simp only [Finset.sum_const,card_bins,nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at h
  refine h.map ?_
  intro u hu
  have hNB : B ≤ B*N^8 :=
    le_mul_of_one_le_right (le_trans zero_le_one hB)
      (one_le_pow₀ ((show (1:ℝ) ≤ 1000 by norm_num).trans ((Shop.base_ge (W := W)).trans hN)))
  have ex (i : ℤ) : ∃ y, Small y (B*N^8) ∧
      (i ≤ -(n:ℤ) → y = x) ∧ ((n:ℤ) ≤ i → y = 0) ∧
      (-(n:ℤ) < i → i < n → ∀ e ∈ u, CutPair l (g i) (N^8) (e x) (e y) (e x - e y)) := by
    rcases le_or_gt i (-(n:ℤ)) with a | a
    · exact ⟨x, hx.mono hNB, fun _ => rfl, by omega, by omega⟩
    rcases le_or_gt (n:ℤ) i with b|b
    · exact ⟨0, Shop.zero.mono ((le_trans zero_le_one hB).trans hNB),
        by omega,fun _ => rfl, by omega⟩
    obtain ⟨v,hv,y,hy,c⟩ := hu i (mem_bins.mpr ⟨a.le,b⟩)
    exact ⟨y,hy,by omega, by omega, fun _ _ e he => c e (hv he)⟩
  choose y hy a b c using ex
  rw [two_mul]
  refine ⟨fun i => y i - y (i+1), fun i => (hy _).sub (hy _), fun e he =>
    ⟨fun i => e (y i), ⟨?_,?_, fun i aa bb => c i aa bb e he⟩, fun i => map_sub _ _ _⟩⟩
  · intro i ai; rw [a _ ai]
  · intro i bi; rw [b _ bi, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
