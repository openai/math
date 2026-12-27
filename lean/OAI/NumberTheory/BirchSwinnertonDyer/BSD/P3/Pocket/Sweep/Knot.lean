module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

/-!
Common pattern of a round of state changes at fixed stagger width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Sweep
open Stars Finset
open scoped Classical

/-- A synchronous round: move one state at a time from p to q,
e.g. to enlarge collars or budgets. Any initial segment gives an
admissible choice of parameters. -/
structure Round {Y : Yard} (f : ℝ) (m : Finset ℝ) (p q : Dial Y) : Prop where
  le : p ≤ q
  ok (d : Pack Y → Prop) [DecidablePred d] (h : ∀ ⦃A B⦄, B < A → d A → d B) :
      Dial.OK (fun A => if d A then q A else p A) f m

/-- Parameters at a round boundary. -/
structure Knot (Y : Yard) where
  l : ℝ
  h : ℝ
  B : ℝ
  T : ℝ → ℝ
  Z : WithTop ℝ

namespace Knot
variable {Y : Yard} {f : ℝ} {m : Finset ℝ} {p q : Knot Y}

def step (A : Pack Y) := 100 * ((A.q : ℝ) + 1) * Y.η

def dial (p : Knot Y) : Dial Y :=
  fun A => ⟨p.l, step A + p.h, p.B, p.T, p.Z⟩

/-- Check a single round. -/
structure Link (m : Finset ℝ) (p q : Knot Y) : Prop where
  l : 0 ≤ p.l ∧ p.l ≤ q.l ∧ q.l ≤ Y.ρ / 2
  h : -p.l ≤ q.h ∧ q.h ≤ p.h ∧ p.h ≤ 0
  B : 10 * Y.n ≤ p.B ∧ p.B ≤ q.B ∧ q.B ≤ p.B + Y.η
  T (i : ℝ) : p.T i ≤ q.T i ∧ q.T i ≤ p.T i + Y.η
  carries (i : ℝ) : i ∉ m → Y.T + 1 ≤ p.T i

theorem sizes (A : Pack Y) :
    10 * Y.η < step A ∧ step A ≤ Y.ρ / 16 := by
  have q : (A.q : ℝ) ≤ (Y.n : ℝ)^2 := by exact_mod_cast A.q_le
  unfold step
  constructor
  · exact mul_lt_mul_of_pos_right (by linarith only [Nat.cast_nonneg (α:=ℝ) A.q]) Y.η_pos
  · linarith only [Y.gaps, Y.threshold_cap, mul_le_mul_of_nonneg_right q Y.η_pos.le]

theorem step_gap {A C : Pack Y} (h : C.q < A.q) :
    step C + 10 * Y.η < step A := by
  have q : (C.q : ℝ) + 1 ≤ A.q := by exact_mod_cast h
  unfold step
  linarith only [mul_le_mul_of_nonneg_right q Y.η_pos.le, Y.η_pos]

theorem Link.round (b : Link m p q) (fee : 1 ≤ f) (mV : m ⊆ Y.V)
    (mode : (p.Z = ⊤ ∧ q.Z = ⊤) ∨
      ((∃ x y : ℝ, p.Z = x ∧ q.Z = y ∧ Y.start f ≤ x ∧ x ≤ y ∧ y ≤ x+1) ∧
        q.B = 10 * Y.n ∧ ∀ i, q.T i ≤ Y.T + 1)) :
    Round f m p.dial q.dial := by
  have le : p.dial ≤ q.dial := by
    have zz : p.Z ≤ q.Z := by
      rcases mode with hh | ⟨⟨_,_,px,qy,_,h,_⟩,_⟩
      · exact le_top.trans_eq hh.2.symm
      · rwa [px, qy, WithTop.coe_le_coe]
    intro A
    exact ⟨b.l.2.1, add_le_add le_rfl b.h.2.1, b.B.2.1, fun i => (b.T i).1, zz⟩
  refine ⟨le, fun d _ down => ?_⟩
  let v : Dial Y := fun A => if d A then q.dial A else p.dial A
  have pv (A) : (p.dial A).Wider (v A) := by
    change p.dial A ≤ v A
    dsimp [v]; split
    · exact le A
    · exact le_rfl
  have vq (A) : (v A).Wider (q.dial A) := by
    change v A ≤ q.dial A
    dsimp [v]; split
    · exact le_rfl
    · exact le A
  show v.OK _ _
  have below (A) : 10 * Y.n ≤ (v A).B := b.B.1.trans (pv A).B
  refine {
    fee := fee
    l := fun A => ⟨b.l.1.trans (pv A).l,(vq A).l.trans b.l.2.2⟩
    h := ?_
    clears := ?_
    stagger := ?_
    B := below
    Bclose := fun A C =>
      (vq A).B.trans (b.B.2.2.trans (add_le_add (pv C).B le_rfl))
    Tclose := fun A C i _ =>
      ((vq A).T i).trans ((b.T i).2.trans (add_le_add ((pv C).T i) le_rfl))
    mode := ?_
    sub := mV
    carries := fun A i _ hi => (b.carries i hi).trans ((pv A).T i) }
  · intro A
    refine (pv A).h.trans ?_
    change step A + p.h ≤ _
    linarith only [sizes A, b.h, Y.ρ_pos]
  · intro A C
    refine lt_of_lt_of_le ?_ (vq A).h
    change _ < step A + q.h
    have h : p.l ≤ (v C).l := (pv C).l
    linarith only [sizes A,h,b.h]
  · intro A C h
    have g := step_gap h
    by_cases hA : d A
    · have hC := down (Pack.q_mono.reflect_lt h) hA
      rw [show v A = _ from _root_.ite_eq_left hA, show v C = _ from _root_.ite_eq_left hC]
      change step C + q.h + _ < step A + q.h
      linarith only [g]
    rw [show v A = _ from _root_.ite_eq_right hA]
    refine lt_of_le_of_lt (add_le_add (pv C).h le_rfl) ?_
    change step C + p.h + _ < step A + p.h
    linarith only [g]
  · rcases mode with hh | ⟨⟨x,y,px,qy,start,xy,one⟩,B,T⟩
    · exact Or.inl fun A => top_unique (hh.1.ge.trans (pv A).Z)
    let z (A) := if d A then y else x
    have pair (A) : (v A).Z = z A ∧ x ≤ z A ∧ z A ≤ y := by
      dsimp [v,z]
      split
      · exact ⟨qy,xy,le_rfl⟩
      · exact ⟨px,le_rfl,xy⟩
    exact .inr ⟨z, {
      finite := fun A => (pair A).1
      large := fun A => start.trans (pair A).2.1
      close := fun A C => (pair A).2.2.trans (one.trans (add_le_add (pair C).2.1 le_rfl))
      tight := fun A => ⟨le_antisymm ((vq A).B.trans B.le) (below A),
        fun i _ => ((vq A).T i).trans (T i)⟩ }⟩

end Knot

namespace Round

variable {Y : Yard} {f : ℝ} {m : Finset ℝ} {p q : Dial Y}

theorem left (r : Round f m p q) : p.OK f m := by
  simpa only [_root_.ite_false] using r.ok (fun _ => False) (by simp)

theorem right (r : Round f m p q) : q.OK f m := by
  simpa only [_root_.ite_true] using r.ok (fun _ => True) (by simp)

end Round


namespace Knot
variable (Y : Yard)

/-- Measured rounds, starting at Z and increasing depth. -/
def meter (z : ℝ) : Knot Y where
  l := 0
  h := 0
  B := 10 * Y.n
  T := fun _ => Y.T + 1
  Z := z

theorem meter_round {z f : ℝ} (fee : 1 ≤ f) (start : Y.start f ≤ z) :
    Round f ∅ (meter Y z).dial (meter Y (z+1)).dial := by
  refine Link.round ?_ fee (empty_subset _) (.inr ⟨⟨_,_,rfl,rfl,start,
    le_add_of_nonneg_right zero_le_one,le_rfl⟩,rfl,fun _ => le_rfl⟩)
  have he := le_add_of_nonneg_right (a := (10 * Y.n : ℝ)) Y.η_pos.le
  exact {
    l := ⟨le_rfl,le_rfl,div_nonneg Y.ρ_pos.le (by norm_num)⟩
    h := ⟨(neg_zero).le,le_rfl,le_rfl⟩
    B := ⟨le_rfl,le_rfl,he⟩
    T := fun _ => ⟨le_rfl,le_add_of_nonneg_right Y.η_pos.le⟩
    carries := fun _ _ => le_rfl }

/-- Full-depth rounds: expand budget and horizon at each stage.
We do this at each of the two collar widths, and also compare
between widths by two rounds (via Mid). -/
def room (k : ℕ) (l h : ℝ) : Knot Y where
  l := l
  h := h
  B := 10 * Y.n + k * Y.η
  T := fun _ => Y.T + 1 + k * Y.η
  Z := ⊤

abbrev narrow (k : ℕ) := room Y k 0 0
abbrev mid (k : ℕ) := room Y k (Y.ρ/2) 0
abbrev wide (k : ℕ) := room Y k (Y.ρ/2) (-Y.ρ/3)

theorem room_round {k j : ℕ} {l l' h h' f : ℝ} (fee : 1 ≤ f)
    (kj : k ≤ j) (jk : j ≤ k+1)
    (hl : 0 ≤ l ∧ l ≤ l' ∧ l' ≤ Y.ρ / 2)
    (hh : -l ≤ h' ∧ h' ≤ h ∧ h ≤ 0) :
    Round f ∅ (room Y k l h).dial (room Y j l' h').dial := by
  refine Link.round ?_ fee (empty_subset _) (.inl ⟨rfl,rfl⟩)
  have adv (a : ℝ) :
      a ≤ a + k * Y.η ∧ a + k * Y.η ≤ a + j * Y.η ∧
      a + j * Y.η ≤ a + k * Y.η + Y.η := by
    have e := Y.η_pos.le
    refine ⟨le_add_of_nonneg_right (by positivity), by gcongr, ?_⟩
    rw [add_assoc, ← add_one_mul]
    gcongr
    exact_mod_cast jk
  exact ⟨hl,hh,adv _,fun _ => (adv _).2,fun _ _ => (adv _).1⟩

variable {f : ℝ}

theorem narrow_round (fee : 1 ≤ f) (k : ℕ) :
    Round f ∅ (narrow Y k).dial (narrow Y (k+1)).dial :=
  room_round Y fee (Nat.le_succ _) le_rfl
    ⟨le_rfl,le_rfl,by linarith only [Y.ρ_pos]⟩ ⟨neg_zero.le,le_rfl,le_rfl⟩

theorem wide_round (fee : 1 ≤ f) (k : ℕ) :
    Round f ∅ (wide Y k).dial (wide Y (k+1)).dial :=
  room_round Y fee (Nat.le_succ _) le_rfl
    ⟨by linarith only [Y.ρ_pos],le_rfl,le_rfl⟩
    ⟨by linarith only [Y.ρ_pos],le_rfl,by linarith only [Y.ρ_pos]⟩

theorem collar_round (fee : 1 ≤ f) (k : ℕ) :
    Round f ∅ (narrow Y k).dial (mid Y k).dial :=
  room_round Y fee le_rfl (Nat.le_succ _)
    ⟨le_rfl,by linarith only [Y.ρ_pos],le_rfl⟩ ⟨neg_zero.le,le_rfl,le_rfl⟩

theorem lower_round (fee : 1 ≤ f) (k : ℕ) :
    Round f ∅ (mid Y k).dial (wide Y k).dial :=
  room_round Y fee le_rfl (Nat.le_succ _)
    ⟨by linarith only [Y.ρ_pos],le_rfl,le_rfl⟩
    ⟨by linarith only [Y.ρ_pos],by linarith only [Y.ρ_pos],le_rfl⟩

theorem room_grows (b H : ℝ) :
    ∃ k, ∀ l h (C : Pack Y),
      b ≤ ((room Y k l h).dial C).B ∧ ∀ i, H ≤ ((room Y k l h).dial C).T i := by
  obtain ⟨k,hk⟩ := exists_nat_ge
    (max (b - 10 * Y.n) (H - (Y.T + 1)) / Y.η)
  rw [div_le_iff₀ Y.η_pos,max_le_iff,sub_le_iff_le_add',sub_le_iff_le_add'] at hk
  exact ⟨k,fun _ _ _ => ⟨hk.1,fun _ => hk.2⟩⟩

def depth (f : ℝ) (k : ℕ) : Dial Y := (meter Y (Y.start f + k)).dial

theorem depth_round (fee : 1 ≤ f) (k : ℕ) :
    Round f ∅ (depth Y f k) (depth Y f (k+1)) := by
  unfold depth
  rw [Nat.cast_add,Nat.cast_one, ← add_assoc]
  exact meter_round Y fee (le_add_of_nonneg_right (by positivity))

theorem depth_same (f : ℝ) (k : ℕ) (A : Pack Y) :
    (depth Y f k A).Same ((narrow Y 0).dial A) :=
  ⟨rfl, by simp [depth,meter,narrow,room,dial], by simp [depth,meter,narrow,room,dial]⟩

theorem depth_le (f : ℝ) (k : ℕ) :
    depth Y f k ≤ (narrow Y 0).dial := by
  intro A
  have e := depth_same Y f k A
  exact ⟨e.l.le,le_rfl,e.B.le,le_of_eq e.T,le_top⟩

theorem depth_grows (f : ℝ) (A : Pack Y) (c : ℕ) (d : ℝ) :
    ∃ k, (d : WithTop ℝ) ≤ (depth Y f k A).pay f A c := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((d + Y.chip f * c) / Real.exp (-A.d) - Y.start f)
  refine ⟨k, ?_⟩
  rw [Knob.pay_coe (z := Y.start f + k) rfl, WithTop.coe_le_coe, Knob.base,
    le_sub_iff_add_le, ← div_le_iff₀ (Real.exp_pos _), add_comm (Y.start f)]
  exact sub_le_iff_le_add.mp hk

/-- Marked deletion, round k: marked horizon drops by η until −1.
The same construction works even for a set of marks on faces
containing them all. -/
def mark (z : ℝ) (m : Finset ℝ) (k : ℕ) : Knot Y :=
  { meter Y z with
    T := fun i => if i ∈ m then max (-1) (Y.T + 1 - k * Y.η) else Y.T + 1 }

def rounds := ⌈(Y.T + 2) / Y.η⌉₊

theorem mark_zero (z : ℝ) (m : Finset ℝ) : mark Y z m 0 = meter Y z := by
  have : (-1 : ℝ) ≤ Y.T + 1 := by linarith only [Y.T_ge]
  simp [mark,meter,max_eq_right this]

theorem mark_end (z : ℝ) {m : Finset ℝ} {i : ℝ} (hi : i ∈ m) :
    (mark Y z m (rounds Y)).T i = -1 := by
  have enough : Y.T + 2 ≤ rounds Y * Y.η :=
    (div_le_iff₀ Y.η_pos).mp (Nat.le_ceil _)
  dsimp [mark]
  rw [_root_.ite_eq_left hi]
  exact max_eq_left (by linarith only [enough])

theorem mark_round {z : ℝ} {m : Finset ℝ} (fee : 1 ≤ f)
    (start : Y.start f ≤ z) (mV : m ⊆ Y.V) (k : ℕ) :
    Round f m (mark Y z m (k+1)).dial (mark Y z m k).dial := by
  have cap (i) : (mark Y z m k).T i ≤ Y.T + 1 := by
    dsimp [mark]
    split
    · exact max_le (by linarith only [Y.T_ge])
        (sub_le_self _ (mul_nonneg (by positivity) Y.η_pos.le))
    · exact le_rfl
  refine Link.round ?_ fee mV (.inr ⟨⟨_,_,rfl,rfl,start,le_rfl,
    le_add_of_nonneg_right zero_le_one⟩,rfl,cap⟩)
  refine {
    l := ⟨le_rfl,le_rfl,div_nonneg Y.ρ_pos.le (by norm_num)⟩
    h := ⟨neg_zero.le,le_rfl,le_rfl⟩
    B := ⟨le_rfl,le_rfl,le_add_of_nonneg_right Y.η_pos.le⟩
    T := ?_
    carries := fun i h => (show (mark Y z m (k+1)).T i = _ from _root_.ite_eq_right h).ge }
  intro i
  dsimp [mark]
  split
  · rw [Nat.cast_add, Nat.cast_one, ← max_add_add_right]
    exact ⟨max_le_max le_rfl (by linarith only [Y.η_pos]),
      max_le_max (le_add_of_nonneg_right Y.η_pos.le) (by linarith only)⟩
  exact ⟨le_rfl,le_add_of_nonneg_right Y.η_pos.le⟩

end Knot
namespace Round

variable {Y : Yard} {f : ℝ} {m : Finset ℝ} {p q : Dial Y}

def before (p q : Dial Y) (A : Pack Y) : Dial Y := fun B =>
  if B < A then q B else p B

def after (p q : Dial Y) (A : Pack Y) : Dial Y := fun B =>
  if B ≤ A then q B else p B

@[simp] theorem before_self (p q : Dial Y) (A : Pack Y) :
    before p q A A = p A := _root_.ite_eq_right (lt_irrefl A)

@[simp] theorem after_self (p q : Dial Y) (A : Pack Y) :
    after p q A A = q A := _root_.ite_eq_left le_rfl

theorem fixed (p q : Dial Y) (A B : Pack Y) (h : B ≠ A) :
    before p q A B = after p q A B := by
  unfold before after; simp [le_iff_lt_or_eq,h]

theorem easy (h : ∀ A, (p A).h = (q A).h) (A : Pack Y) :
    (before p q A).Easy (after p q A) A :=
  ⟨fixed p q A,by simpa only [before_self,after_self] using h A⟩

theorem hard (same : ∀ A, (p A).Same (q A)) (z : ∀ A, (p A).Z = (q A).Z)
    (A : Pack Y) : (before p q A).Hard (after p q A) A :=
  ⟨fixed p q A,by simpa only [before_self,after_self] using same A,
    by simpa only [before_self,after_self] using z A⟩

variable (r : Round f m p q)
include r

theorem shift (A : Pack Y) : before p q A ≤ after p q A := by
  intro B
  obtain rfl|ne := eq_or_ne B A
  · simpa only [before_self,after_self] using r.le B
  · exact (fixed p q A B ne).le

theorem before_ok (A : Pack Y) : (before p q A).OK f m := by
  exact r.ok (· < A) (fun _ _ h lt => h.trans lt)

theorem after_ok (A : Pack Y) : (after p q A).OK f m := by
  exact r.ok (· ≤ A) (fun _ _ h lt => h.le.trans lt)

omit r in
/-- Sweep through one round (also for other predicates than OK). -/
theorem sweep (p q : Dial Y)
    (P : Finset (Pack Y) → Dial Y → Prop) (start : P ∅ p)
    (next : ∀ A s, A ∉ s → P s (before p q A) → P (insert A s) (after p q A)) :
    P univ q := by
  have aux (s : Finset (Pack Y)) (h : ∀ A ∈ s, ∀ B, B < A → B ∈ s) :
      P s (fun A => if A ∈ s then q A else p A) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      obtain rfl|ne := eq_empty_or_nonempty s
      · simpa using start
      let A := s.max' ne
      have mem : A ∈ s := max'_mem s ne
      have le (B) : B ∈ s ↔ B ≤ A :=
        ⟨fun h => le_max' s B h,fun hB => hB.lt_or_eq.elim
          (fun l => h A mem B l) (fun e => e ▸ mem)⟩
      have era (B) : B ∈ s.erase A ↔ B < A := by
        rw [mem_erase,le,lt_iff_le_and_ne,and_comm]
      have old := ih (s.erase A) (erase_ssubset mem) (fun C hC B lt =>
        (era B).mpr (lt.trans ((era C).mp hC)))
      rw [show (fun B => if B ∈ s.erase A then q B else p B) = before p q A by
        funext B; simp [before,era]] at old
      have new := next A _ (notMem_erase _ _) old
      rw [insert_erase mem] at new
      rw [show (fun B => if B ∈ s then q B else p B) = after p q A by
        funext B; simp [after,le]]
      exact new
  simpa using aux univ (by simp)

end Round

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

theorem rounds_uniform (p : Profile) :
    ∃ g : Growth, ∀ Y : Yard, Y.toProfile = p → (Knot.rounds Y : ℝ) ≤ g Y.n := by
  refine ⟨Growth.const (p.T + 2) * Growth.id ^ 12 + 1, ?_⟩
  rintro Y rfl
  have : 0 ≤ Y.T + 2 := by linarith only [Y.T_ge]
  simp [abs_of_nonneg this, Knot.rounds, Yard.η]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem start_uniform (p : Profile) (fee : Growth) :
    ∃ g : Growth, ∀ Y : Yard, Y.toProfile = p → ∀ f ≤ fee Y.n, Y.start f ≤ g Y.n := by
  obtain ⟨toll,ht⟩ := Yard.toll_uniform p
  let b := Growth.id * toll
  refine ⟨100 * (b * (b * fee + 1)) * Growth.id ^ 5, fun Y h f hf => ?_⟩
  have size0 : 0 ≤ Y.size := by linarith only [Y.toll_le_size,Y.toll_one]
  have size : Y.size ≤ b Y.n := by
    simp [b,Yard.size]
    exact mul_le_mul_of_nonneg_left (ht Y h) (by positivity)
  simp [Yard.start,Yard.pad,Yard.chip,Yard.δ]
  gcongr
  · exact (Growth.ofNat_apply _ 100).ge
  have : ⌈Y.size * f⌉₊ ≤ ⌈b Y.n * fee Y.n⌉₊ := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg size hf size0 (by positivity)
  exact le_trans (Nat.cast_le.mpr this) (Nat.ceil_lt_add_one (by positivity)).le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Sweep
