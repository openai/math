module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Strong

/-!
# Bounded slopes and bins

Discretize Harder–Narasimhan filtration if slopes are bounded.
Convolution lower bound from any chain with decreasing degree increments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree

open BSD.SharedCat Filter Topology Set MeasureTheory

variable {X Y : Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
  {D : Degree X} {E : Degree Y} {a b s t : ℝ}

section Bounds

/-- All slopes supported in a closed interval, i.e. respective put and call vanish. -/
structure Supported (D : Degree X) (a b : ℝ) : Prop where
  put : D.put a = 0
  call : D.call b = 0

theorem wins_bot : D.Wins s ⊥ ↔ D.call s = 0 := by simp [Wins,eq_comm]

theorem wins_top : D.Wins s ⊤ ↔ D.put s = 0 := by rw [Wins, and_iff_right (rat_top _),put,sub_eq_zero,eq_comm]

theorem supported_iff_ae [CompleteSpace X] :
    D.Supported a b ↔ ∀ᵐ t ∂D.law, t ∈ Icc a b := by
  simp only [mem_Icc, eventually_and, ← put_zero_iff, ← call_zero_iff]
  exact ⟨fun h ↦ ⟨h.put,h.call⟩, fun h ↦ ⟨h.1,h.2⟩⟩


variable (h : D.Supported a b)
include h

theorem Supported.mono (hs : s ≤ a) (ht : b ≤ t) : D.Supported s t where
  put := ((D.put_mono hs).trans h.put.le).antisymm (D.put_nonneg _)
  call := ((D.call_anti ht).trans h.call.le).antisymm (D.call_nonneg _)

theorem Supported.lower : a * size (⊤ : X) ≤ D.val ⊤ := by
  rw [← sub_nonneg, (wins_top.mpr h.put).2]
  exact D.call_nonneg _

theorem Supported.upper : D.val ⊤ ≤ b * size (⊤ : X) :=
  sub_nonpos.mp <| (le_call D.rat_top b).trans h.call.le

theorem Supported.tilt (p : Tilt X) :
    (D.tilt p).Supported a (b+p.weight) where
  put := by
    apply wins_top.mp
    apply wins_of_ge (rat_top _)
    rw [tilt_val _ _ (rat_top _)]
    apply call_le
    intro x hx
    rw [tilt_rat] at hx
    rw [tilt_val _ _ hx]
    linarith only [p.score_mono (le_top : x ≤ ⊤), le_call hx a, (wins_top.mpr h.put).2]
  call := by
    apply le_antisymm _ (call_nonneg _ _)
    apply call_le
    intro x hx
    rw [tilt_rat] at hx
    rw [tilt_val _ _ hx]
    have g := p.score_sub_le x ⊥
    simp [dirDist] at g
    linarith only [g,(le_call hx b).trans h.call.le]

end Bounds


section Interval

variable {x y : X} [Fact (x ≤ y)]

theorem supported_interval (hx : D.Wins b x) (hy : D.Wins a y) :
    (D.interval hx.rat hy.rat).Supported a b where
  call := by
    apply le_antisymm _ (call_nonneg _ _)
    apply interval_call_le
    intro z h k hz
    linarith only [le_call hz b,hx.2]
  put := by
    apply wins_top.mp (wins_of_ge (rat_top _) _)
    rw [interval_top, size_Icc, Icc.coe_top]
    apply interval_call_le
    intro z h k hz
    linarith only [le_call hz a,hy.2]

variable [CompleteSpace X] [CompleteSpace Y]

/-- Spectator lemma. Transfer slope support on an interval
from control of all tilted calls and endpoint values. -/
theorem Supported.via (f : X → Y) {r : ℝ} [Fact (f x ≤ f y)] {hx : D.Rat x} {hy : D.Rat y}
    (h : (D.interval hx hy).Supported a b)
    (fx : E.Rat (f x)) (fy : E.Rat (f y))
    (dx : E.val (f x) = r * D.val x) (dy : E.val (f y) = r * D.val y)
    (sx : size (f x) = r * size x) (sy : size (f y) = r * size y)
    (upper : ∀ p s, (E.tilt (Tilt.via p f)).call s ≤ r * (D.tilt p).call s) :
    (E.interval fx fy).Supported a b := by
  have c (s : ℝ) : (E.interval fx fy).call s ≤ r * (D.interval hx hy).call s := by
    have k := le_of_tendsto_of_tendsto' (gate_limit fx fy s)
      ((gate_limit hx hy s).const_mul r) (fun n ↦ by
        have H := upper (gate x y n) (s+n)
        rw [show (gate x y n).via f = gate (f x) (f y) n from rfl] at H
        rw [sx]
        linarith only [H])
    rw [sx,dx] at k
    linarith only [k]
  constructor
  · apply le_antisymm _ (put_nonneg _ _)
    rw [Degree.put,interval_top,size_Icc,Icc.coe_top,sx,sy,dx,dy]
    have k := c a
    rw [← (wins_top.mpr h.put).2,interval_top,size_Icc,Icc.coe_top] at k
    linarith only [k]
  · apply le_antisymm _ (call_nonneg _ _)
    simpa [h.call] using c b

end Interval

section Conv

variable {X' Y' : Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
  [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
  [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y']
  {D' : Degree X'} {E' : Degree Y'} {δ η : ℝ}

theorem conv_le_add_ae (s : ℝ)
    (h : ∀ᵐ t ∂E.law, D.call (s-t) ≤ D'.call (s-t) + δ) :
    D.conv E s ≤ D'.conv E s + δ * size (⊤ : Y) := by
  have k := integral_mono_ae (D.conv_integrable E s)
    ((D'.conv_integrable E s).add (integrable_const δ)) h
  rw [integral_add' (D'.conv_integrable E s) (integrable_const δ), integral_const, law_univ,
    smul_eq_mul, mul_comm _ δ] at k
  exact k

theorem Supported.conv_le_add (he : E.Supported a b)
    (h : ∀ t ∈ Icc (s-b) (s-a), D.call t ≤ D'.call t + δ) :
    D.conv E s ≤ D'.conv E s + δ * size (⊤ : Y) :=
  conv_le_add_ae _ ((supported_iff_ae.mp he).mono fun _ ht ↦
    h _ ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩)

theorem conv_le_add (h : ∀ t, D.call t ≤ D'.call t + δ)
    (k : ∀ t, E.call t ≤ E'.call t + η) (s : ℝ) :
    D.conv E s ≤ D'.conv E' s + δ * size (⊤ : Y) + η * size (⊤ : X') := by
  apply (conv_le_add_ae _ (.of_forall fun _ ↦ h _)).trans
  rw [D'.conv_comm E, D'.conv_comm E', add_right_comm _ _ (η*_)]
  exact add_le_add_left (conv_le_add_ae _ (.of_forall fun _ ↦ k _)) _

end Conv

section Bins

def slope (D : Degree X) (x y : X) := (D.val y - D.val x)/(size y - size x)

/-- Binning by a rational chain with decreasing degree slopes. -/
structure Bins (D : Degree X) where
  n : ℕ
  p : ℕ → X
  bot : p 0 = ⊥
  top : p n = ⊤
  lt {i : ℕ} : i < n → p i < p (i+1)
  rat (i : ℕ) : D.Rat (p i)
  dec {i j} : i < j → j < n → D.slope (p j) (p (j+1)) < D.slope (p i) (p (i+1))

namespace Bins
variable (B : D.Bins) {i j : ℕ}

def len (i : ℕ) := size (B.p (i+1)) - size (B.p i)
def mid (i : ℕ) := D.slope (B.p i) (B.p (i+1))

theorem mid_dec (h : i < j) (k : j < B.n) : B.mid j < B.mid i := B.dec h k
theorem mid_anti (h : i ≤ j) (k : j < B.n) : B.mid j ≤ B.mid i := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact (B.mid_dec h k).le

theorem mono (h : i ≤ j) (k : j ≤ B.n) : B.p i ≤ B.p j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (B.lt k).le

theorem len_pos (h : i < B.n) : 0 < B.len i :=
  sub_pos.mpr (size_strictMono (B.lt h))

theorem len_mid (h : i < B.n) :
    B.len i * B.mid i = D.val (B.p (i+1)) - D.val (B.p i) :=
  mul_div_cancel₀ _ (B.len_pos h).ne'

theorem sum_len (j : ℕ) : ∑ i ∈ Finset.range j, B.len i = size (B.p j) := by
  simp [len, Finset.sum_range_sub (fun i ↦ size (B.p i)), B.bot]

theorem sum_len_mid (h : j ≤ B.n) :
    ∑ i ∈ Finset.range j, B.len i * B.mid i = D.val (B.p j) := by
  rw [Finset.sum_congr rfl (fun i hi ↦ B.len_mid ((Finset.mem_range.mp hi).trans_le h)),
    Finset.sum_range_sub (fun i ↦ D.val (B.p i)), B.bot]
  simp

theorem call_le (s : ℝ) (k : j ≤ B.n) :
    ∑ i ∈ Finset.range j, B.len i * max (B.mid i - s) 0 ≤ D.call s := by
  induction j with
  | zero => simpa using D.call_nonneg s
  | succ j ih =>
    rcases le_total (B.mid j) s with h | h
    · rw [Finset.sum_range_succ, max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
      exact ih (by omega)
    have w (i : ℕ) (hi : i ∈ Finset.range (j+1)) :
        B.len i * max (B.mid i - s) 0 = B.len i * B.mid i - s * B.len i := by
      rw [max_eq_left (sub_nonneg.mpr <| h.trans (B.mid_anti (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hi)) k))]
      ring
    rw [Finset.sum_congr rfl w, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_len_mid _ k, sum_len]
    exact le_call (B.rat _) s


theorem le_conv [CompleteSpace X] [CompleteSpace Y] (E : Degree Y) (s : ℝ) :
    ∑ i ∈ Finset.range B.n, B.len i * E.call (s-B.mid i) ≤ D.conv E s := by
  let f (i : ℕ) (t : ℝ) := B.len i * max (t - (s-B.mid i)) 0
  have fi : ∀ i ∈ Finset.range B.n, Integrable (f i) E.law :=
    fun i _ ↦ (E.integrable_call _).const_mul _
  have eq (i : ℕ) : B.len i * E.call (s-B.mid i) = ∫ t, f i t ∂E.law := by
    rw [← E.integral_call, ← integral_const_mul]
  rw [Finset.sum_congr rfl (fun i _ ↦ eq i), ← integral_finsetSum _ fi]
  apply integral_mono (integrable_finsetSum _ fi) (D.conv_integrable E s)
  intro t
  simp only [f, show ∀ u : ℝ, t - (s-u) = u-(s-t) from fun u ↦ by ring]
  exact B.call_le _ le_rfl

structure Fine (a b ε : ℝ) : Prop where
  lower {i : ℕ} : i < B.n → a ≤ B.mid i
  upper {i : ℕ} : i < B.n → B.mid i ≤ b
  supported {i : ℕ} [Fact (B.p i ≤ B.p (i+1))] : i < B.n →
    (D.interval (B.rat i) (B.rat (i+1))).Supported (B.mid i - ε) (B.mid i + ε)

end Bins

namespace BinConstruction


structure Cell (D : Degree X) (b ε : ℝ) (x y : X) : Prop where
  lt : x < y
  upper : D.slope x y ≤ b
  supported [Fact (x ≤ y)] (hx : D.Rat x) (hy : D.Rat y) :
    (D.interval hx hy).Supported (D.slope x y - ε) (D.slope x y + ε)

structure Path (D : Degree X) (b ε : ℝ) where
  n : ℕ
  p : ℕ → X
  bot : p 0 = ⊥
  rat (i : ℕ) : D.Rat (p i)
  cell {i : ℕ} : i < n → Cell D b ε (p i) (p (i+1))
  dec {i j} : i < j → j < n → D.slope (p j) (p (j+1)) < D.slope (p i) (p (i+1))

variable {ε : ℝ} (P : Path D b ε)

private def low (s : ℝ) :=
  ∀ i, i < P.n → s ≤ D.slope (P.p i) (P.p (i+1))

private def here (s : ℝ) :=
  P.p P.n = D.level s ∧ low P s

private def range : Set X := {x | ∃ i ≤ P.n, P.p i = x}

variable [CompleteSpace X]

private theorem step (hs : s ≤ b) (hp : D.Wins s (P.p P.n)) (hl : low P s)
    (heq : 0 < P.n → P.p P.n = D.level s)
    (ht : t ≤ s) (he : s - t ≤ ε) :
    ∃ Q : Path D b ε, here Q t ∧ range P ⊆ range Q := by
  let x := P.p P.n
  let y := D.level t
  have xy : x ≤ y := hp.le_level.trans (D.level_anti ht)
  rcases xy.eq_or_lt with eq | lt
  · exact ⟨P,⟨eq,fun i hi ↦ ht.trans (hl i hi)⟩,Subset.rfl⟩
  change D.Wins s x at hp
  have hy : D.Wins t y := D.wins_level t
  have pos := sub_pos.mpr (size_strictMono lt)
  have lo : t ≤ D.slope x y := by
    apply (le_div_iff₀ pos).mpr
    linarith only [hy.2, le_call hp.rat t]
  have up : D.slope x y ≤ s := by
    apply (div_le_iff₀ pos).mpr
    linarith only [hp.2, le_call hy.rat s]
  have dec (i : ℕ) (hi : i < P.n) :
      D.slope x y < D.slope (P.p i) (P.p (i+1)) := by
    apply lt_of_lt_of_le _ (hl i hi)
    by_contra! h
    apply lt.not_ge
    rw [show x = D.level s from heq (by omega)]
    apply Wins.le_level
    apply wins_of_ge hy.rat
    linarith only [hp.2,(le_div_iff₀ pos).mp h]

  let p (i : ℕ) := if i ≤ P.n then P.p i else y
  have old (i : ℕ) (hi : i ≤ P.n) : p i = P.p i := _root_.ite_eq_left hi
  have endp : p (P.n+1) = y := _root_.ite_eq_right (by omega)
  refine ⟨⟨P.n+1,p,(old 0 (Nat.zero_le _)).trans P.bot,?_,?_,?_⟩,⟨endp,?_⟩,?_⟩
  · intro i
    unfold p
    split
    · exact P.rat i
    · exact hy.rat
  · intro i hi
    rw [old i (by omega)]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · rw [endp]
      exact ⟨lt,up.trans hs,fun _ _ ↦ (supported_interval hp hy).mono
        (by linarith only [up,he]) (by linarith only [lo,he])⟩
    · rw [old _ h]; exact P.cell h
  · intro i j hij hj
    rw [old i (by omega), old (i+1) (by omega), old j (by omega)]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
    · rw [endp]; exact dec _ hij
    · rw [old _ h]; exact P.dec hij h
  · intro i hi
    change i < P.n+1 at hi
    change t ≤ D.slope (p i) (p (i+1))
    rw [old i (by omega)]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · rw [endp]; exact lo
    · rw [old _ h]; exact ht.trans (hl i h)
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi.trans (Nat.le_succ _), old i hi⟩

private theorem lower (he : 0 < ε) (hs : s ≤ b) (hp : here P s) (ht : t ≤ s) :
    ∃ Q : Path D b ε, here Q t ∧ range P ⊆ range Q := by
  obtain ⟨n,hn⟩ := Archimedean.arch (s-t) he
  induction n generalizing t with
  | zero =>
    rw [zero_smul,sub_nonpos] at hn
    exact ⟨P,ht.antisymm hn ▸ hp, Subset.rfl⟩
  | succ n ih =>
    rw [succ_nsmul] at hn
    obtain ⟨Q,hq,k⟩ := ih (t := min s (t+ε)) (min_le_left ..) (by
      rcases min_choice s (t+ε) with h|h <;> rw [h]
      · rw [sub_self]; exact nsmul_nonneg he.le n
      · linarith)
    obtain ⟨R,hr,l⟩ := step Q ((min_le_left s (t+ε)).trans hs)
      (by rw [hq.1]; exact D.wins_level _) hq.2 (fun _ ↦ hq.1)
      (le_min ht (by linarith)) (by linarith only [min_le_right s (t+ε)])
    exact ⟨R,hr,k.trans l⟩

end BinConstruction
open BinConstruction

/-- Bins with slopes localized to ε, capturing a prescribed filtration cut. -/
theorem Supported.bins [CompleteSpace X] (h : D.Supported a b) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ B : D.Bins, B.Fine a b ε ∧ ∃ j ≤ B.n, B.p j = D.level t := by
  have l : D.level a = ⊤ := top_unique (wins_top.mpr h.put).le_level
  have r (s : ℝ) (hs : b < s) : D.level s = ⊥ :=
    bot_unique ((D.level_le_strict hs).trans (wins_bot.mpr h.call).strict_le)
  rcases lt_or_ge b a with hab|hab
  · have e : (⊥ : X) = ⊤ := (r a hab).symm.trans l
    let B : D.Bins := ⟨0,fun _ ↦ ⊥,rfl,e,by omega,fun _ ↦ D.rat_bot,by omega⟩
    exact ⟨B, ⟨by simp [B],by simp [B],by simp [B]⟩,0,Nat.zero_le _,
      bot_unique (le_top.trans e.ge) |>.symm⟩
  let O : BinConstruction.Path D b ε :=
    ⟨0,fun _ ↦ ⊥,rfl,fun _ ↦ D.rat_bot,by omega,by omega⟩
  obtain ⟨P,hp,-⟩ := step O le_rfl (wins_bot.mpr h.call) (by simp [low,O])
    (by simp [O]) le_rfl (by linarith)
  have k := min_le_left b (max a t)
  obtain ⟨Q,hq,-⟩ := BinConstruction.lower P he le_rfl hp k
  obtain ⟨R,hr,incl⟩ := BinConstruction.lower Q he k hq (le_min hab (le_max_left ..))
  let B : D.Bins := ⟨R.n,R.p,R.bot,hr.1.trans l,fun h ↦ (R.cell h).lt,R.rat,R.dec⟩
  refine ⟨B, ⟨fun h ↦ hr.2 _ h, fun h ↦ (R.cell h).upper,
    fun h ↦ (R.cell h).supported _ _⟩, ?_⟩
  rcases lt_or_ge b t with h | h
  · exact ⟨0,Nat.zero_le _,B.bot.trans (r t h).symm⟩
  rcases le_total t a with g | g
  · exact ⟨B.n,le_rfl,B.top.trans (top_unique (l.ge.trans (D.level_anti g))).symm⟩
  rw [max_eq_right g, min_eq_right h] at hq
  exact incl ⟨Q.n,le_rfl,hq.1⟩

end Bins

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Degree
