module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Pay

/-!
# Discrete stabilization stairs

For any scale move, maximize balance of the new board at discrete
translation heights. The maximizers can be nested, giving a stair
flag with maximization certificates at each jump. Its levels are
cheap on the *padded* board by one-sided comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

variable {s : Setup} {p : s.Path} {c : ℝ}

namespace Board

/-- Maximization at translation z. -/
def MaxAt (B : s.Board) (z : ℝ) (x : B.amb.L) : Prop :=
  ∀ y, (B.shift z).F y ≤ (B.shift z).F x

variable {B : s.Board}

/-- Choose nested maximizers. -/
lemma nested {z : ℕ → ℝ} (hz : Antitone z) (N : ℕ) (hN : N ≠ 0)
    (h0 : B.MaxAt (z 0) ⊤) (h1 : B.MaxAt (z N) ⊥) :
    ∃ X : ℕ → B.amb.L, Antitone X ∧ X 0 = ⊤ ∧ X N = ⊥ ∧ ∀ k, B.MaxAt (z k) (X k) := by
  have ht (k) : ∃ y, B.MaxAt (z k) y ∧ (k = 0 → y = ⊤) ∧ (k = N → y = ⊥) := by
    by_cases hk : k = 0
    · subst k
      exact ⟨⊤, h0, fun _ => rfl, fun e => (hN e.symm).elim⟩
    by_cases h : k = N
    · subst k
      exact ⟨⊥, h1, fun e => (hk e).elim, fun _ => rfl⟩
    obtain ⟨y, hy⟩ := (B.shift (z k)).F_max
    exact ⟨y, hy, fun e => (hk e).elim, fun e => (h e).elim⟩
  choose Y hY hY0 hY1 using ht
  let X (k : ℕ) := (Finset.range (k+1)).inf Y
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i j h
    unfold X
    exact Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ h))
  · unfold X
    rw [Finset.range_one, Finset.inf_singleton]
    exact hY0 _ rfl
  · exact bot_unique ((Finset.inf_le (f := Y)
      (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans (hY1 _ rfl).le)
  intro k
  induction k with
  | zero => simpa [X] using hY 0
  | succ k ih =>
    have hx : X (k+1) = Y (k+1) ⊓ X k := by unfold X; rw [Finset.range_add_one, Finset.inf_insert]
    have hinc := (B.shift (z (k+1))).F_le_of_le
      (X := fun l => (B.X l).shift (z k)) (b := B.b)
      (fun l => shift_mono le_rfl (hz (Nat.le_succ k)))
      (le_sup_right : X k ≤ Y (k+1) ⊔ X k)
    rw [hx]
    intro y
    apply (hY (k+1) y).trans
    have h := (B.shift (z (k+1))).F_super (Y (k+1)) (X k)
    exact le_of_add_le_add_right (h.trans (add_le_add le_rfl
      (sub_nonpos.mp (hinc.trans (sub_nonpos.mpr (ih _))))))

end Board

private lemma stair_flag {L : Type*} [Lattice L] [BoundedOrder L]
    {x : ℕ → L} {w : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hx : Antitone x) (hx0 : x 0 = ⊤) (hx1 : x N = ⊥)
    (hw : StrictMono w) (hw0 : 0 ≤ w 0) :
    ∃ S : SimpleScore L, 0 ≤ S ∧ S ≤ const (w N) ∧
      ∀ z ∈ S.jumps, ∃ k, z = w (k+1) ∧ S.strict z = x (k+1) ∧ S.level z = x k := by
  have h0 := Finset.mem_range.mpr hN
  have ht : (Finset.range N).sup x = ⊤ := top_unique (hx0.ge.trans (Finset.le_sup h0))
  refine ⟨atoms _ (fun k => w (k+1)) x ht, ?_, ?_, ?_⟩
  · rw [zero_eq, const_le_iff]
    apply top_unique
    exact hx0.ge.trans (le_level_atoms h0 (hw0.trans (hw.monotone (Nat.zero_le _))))
  · refine atoms_le_iff.mpr fun i hi => ?_
    rw [level_const, _root_.ite_eq_left (hw.monotone (Finset.mem_range.mp hi))]
    exact le_top
  intro z hz
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ((grid_iff _).mp (grid_atoms ..) hz)
  refine ⟨k, rfl, ?_, le_antisymm (level_atoms_le_iff.mpr fun i _ h => ?_) (le_level_atoms hk le_rfl)⟩
  · rw [strict_atoms]
    refine le_antisymm (Finset.sup_le fun i hi => ?_) ?_
    · have hi' := hw.lt_iff_lt.mp (Finset.mem_filter.mp hi).2
      apply hx
      omega
    · by_cases h : k + 1 < N
      · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hw (Nat.lt_succ_self _)⟩)
      · exact (hx (not_lt.mp h)).trans (hx1.le.trans bot_le)
  · exact hx (Nat.le_of_succ_le_succ (hw.le_iff_le.mp h))

namespace Trial

open Board
variable (e : Trial p)

/-- On the new board: top maximizes at translation 0, bottom at
sufficiently far negative translations. -/
lemma ends (hc : s.Scale c) {n H} (h : s.Move (p.u c n) H) :
    (e.arm c n H).MaxAt 0 ⊤ ∧
    ∀ z, s.M ≤ z → (e.arm c n H).MaxAt (-(p.u c n*z)) ⊥ := by
  have hu := p.up hc.pos n
  have hstep : s.κ*p.t n ≤ p.u c n := by
    rw [Path.u, mul_comm s.κ]
    exact mul_le_mul_of_nonneg_left hc.κ_le (p.tp n).le
  have hs := (e.q.best n).stable
  constructor
  · intro x
    rw [F_shift_zero, F_shift_zero]
    apply sub_nonneg.mp
    refine (sub_nonneg.mpr (hs.tip x)).trans
      (((e.q.B n).shift (s.κ*p.t n)).F_le_of_le
        (X := fun l => e.boost l c n (H l)) (b := (e.arm c n H).b) ?_ le_top)
    intro l
    change ((e.q.B n).X l).shift _ ≤ _
    refine (shift_mono le_rfl hstep).trans ?_
    have hw := (e.R n).sum_mono (le_refl ((p.B n).X l))
      (scale_mono (p.u c n) (h.lo l))
    rw [scale_const hu.le, mul_one, Rect.sum, pushL_const, add_const] at hw
    exact hw
  · intro z hz x
    have hx : (e.q.B n).F x - (e.q.B n).F ⊥ ≤ 0 := by
      rw [F_bot, sub_zero]
      exact hs.base x
    apply sub_nonpos.mp
    refine le_trans ?_ hx
    refine ((e.arm c n H).shift _).F_le_of_le
      (X := fun l => ((p.B n).X l).pushL (e.R n).left) (b := (p.B n).b) ?_ bot_le
    intro l
    have hg := ((h.hi l).trans (s.G_hi l)).trans (const_mono hz)
    have hw : (e.arm c n H).X l ≤ ((e.q.B n).X l).shift (p.u c n*z) := by
      have hd := (e.R n).sum_mono (le_refl ((p.B n).X l)) (scale_mono (p.u c n) hg)
      simpa only [scale_const hu.le, Rect.sum, pushL_const, add_const] using hd
    rw [X_shift]
    intro a
    rw [level_shift]
    apply (hw _).trans
    rw [level_shift, sub_neg_eq_add, add_sub_cancel_right]

lemma nonneg_boost {n H} (h : s.Move (p.u c n) H) {z x} (hz : z ≤ 0)
    (hx : (e.arm c n H).MaxAt z x) :
    0 ≤ (e.arm c n s.G).F x := by
  have h1 := sub_nonneg.mpr (hx ⊥)
  rw [← sub_zero ((e.arm c n s.G).F x)]
  -- replace zero by F bot on RHS of ≤
  suffices 0 ≤ (e.arm c n s.G).F x - (e.arm c n s.G).F ⊥ by rwa [F_bot] at this
  refine h1.trans (((e.arm c n H).shift z).F_le_of_le
    (X := fun l => e.boost l c n (s.G l)) (b := (e.arm c n s.G).b) ?_ bot_le)
  intro l
  rw [X_shift]
  refine (shift_mono le_rfl hz).trans ?_
  rw [shift_zero]
  exact (e.R n).sum_mono le_rfl (scale_mono _ (h.hi l))

private lemma heights (hc : s.Scale c) :
    ∃ (N : ℕ) (w : ℕ → ℝ), 0 < N ∧ StrictMono w ∧ w 0 = 0 ∧
      s.M ≤ w N ∧ w N ≤ 2*s.M ∧
      ∀ n k, -(p.u c n*w (k+1)) + s.κ*p.t n = -(p.u c n*w k) := by
  let d := s.κ / c
  have hd : 0 < d := div_pos s.κ_pos hc.pos
  have hm := div_pos s.M_pos hd
  refine ⟨⌈s.M/d⌉₊, fun k => k*d, Nat.ceil_pos.mpr hm,
    fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hd, by simp,
    (div_le_iff₀ hd).mp (Nat.le_ceil _), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hm.le).le hd.le).trans ?_
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul, two_mul]
    exact add_le_add le_rfl (((div_le_one hc.pos).mpr hc.κ_le).trans s.M_one)
  · intro n k
    simp only [Path.u, Nat.cast_add, Nat.cast_one]
    linear_combination - p.t n * div_mul_cancel₀ s.κ hc.pos.ne'

/-- Maximization certificates for a shadow stair flag. -/
lemma stair (hc : s.Scale c) :
    ∃ S : SimpleScore e.q.Shadow,
      0 ≤ S ∧ S ≤ const (2*s.M) ∧
      ∀ n, ∃ H, s.Move (p.u c n) H ∧ (e.arm c n H).Valid (p.t n) ∧
        ∀ z ∈ S.jumps,
          (e.arm c n H).MaxAt (-(p.u c n*z)) (e.q.eval n (S.strict z)) ∧
          (e.arm c n H).MaxAt (-(p.u c n*z) + s.κ*p.t n) (e.q.eval n (S.level z)) := by
  obtain ⟨N, w, hN, hw, h0, hM, h2M, hstep⟩ := heights (p := p) hc
  choose H hm hv using (fun n => e.move n c hc)
  let z (n k) := -(p.u c n*w k)
  have hz (n) : Antitone (z n) := fun _ _ h => neg_le_neg
    (mul_le_mul_of_nonneg_left (hw.monotone h) (p.up hc.pos n).le)
  have hz0 (n) : z n 0 = 0 := by simp [z, h0]
  choose X hX hX0 hXN hXm using (fun n => nested (B := e.arm c n (H n)) (hz n) N hN.ne'
    (by rw [hz0]; exact (e.ends hc (hm n)).1)
    ((e.ends hc (hm n)).2 _ hM))
  let x (k) : e.q.Shadow :=
    ⟨fun n => X n k, e.cheap_of_arm hc.pos s.G _ (fun n =>
      e.nonneg_boost (hm n) ((hz n (Nat.zero_le k)).trans (hz0 n).le) (hXm n k))⟩
  have hx : Antitone x := fun _ _ h n => hX n h
  obtain ⟨S, hS0, hSw, hS⟩ :=
    stair_flag hN hx (e.q.ext fun n => hX0 n) (e.q.ext fun n => hXN n) hw h0.ge
  refine ⟨S, hS0, hSw.trans (const_mono h2M), fun n => ⟨H n, hm n, hv n, ?_⟩⟩
  intro a ha
  obtain ⟨k, rfl, hk, hk'⟩ := hS a ha
  rw [hk, hk', hstep]
  exact ⟨hXm n (k+1), hXm n k⟩

end Trial
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
