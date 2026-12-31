module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens
import OAI.NumberTheory.Langlands.CAT0FourPointComparison

/-!
# Square inequalities
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

namespace Lens

open NumberTheory.Langlands

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} (l : Lens f)

theorem d_zero : l.d 0 = 0 := le_antisymm
  (by simpa [energy] using l.lip 0) (l.nn _)

theorem idle_first (m t : Profile E) (h : energy m = 0) : l.d (m+t) = l.d t := by
  rw [add_comm, l.idle _ _ h]

theorem quad (m t : Profile E) :
    l.d (m+t)^2 + l.d (m+turn t)^2 ≤ 2*l.d m^2 + 2*l.d t^2 := by
  let M := (m.map fun a (i : Bool × Bool) => if i.1 then a.2 else a.1) +
    (t.map fun a i => if i.2 then a.2 else a.1)
  obtain ⟨X, _, _, _, p, hp⟩ := l.cloud M
  have h := CAT0.squared_diagonals (p (false,false)) (p (false,true)) (p (true,true)) (p (true,false))
  rw [dist_comm (p (true,true)) (p (true,false)),
      dist_comm (p (true,false)) (p (false,false))] at h
  simp only [hp, M, Multiset.map_add, Multiset.map_map,
    Bool.false_eq_true, ↓reduceIte, Function.comp_def, Prod.mk.eta,
    Multiset.map_id', l.idle, l.idle_first, energy_diagonal] at h
  exact le_trans h (by linarith)

theorem exchange_sq (a b : E) : l.d (exchange a b)^2 = 2 * f (b-a) := by
  simpa using l.swap a b 0

include l in
theorem positive (v : E) : 0 ≤ f v := by
  have h := l.exchange_sq 0 v
  rw [sub_zero] at h
  linarith [sq_nonneg (l.d (exchange 0 v))]

include l in
theorem symm (a b : E) : f (a-b) = f (b-a) := by
  have e : exchange a b = exchange b a := add_comm ..
  have h := l.exchange_sq a b
  rw [e, l.exchange_sq] at h
  linarith

theorem mirrored (m : Profile E) : l.d (m+turn m)^2 ≤ 2 * mass f m := by
  induction m using Multiset.induction with
  | empty => simp [turn, l.d_zero]
  | cons p m ih =>
    obtain ⟨a,b⟩ := p
    rw [← Multiset.singleton_add]
    change l.d (stroke a b + m + turn (stroke a b + m))^2 ≤ 2 * mass f (stroke a b + m)
    rw [mass_add, mass_stroke, turn_add, add_add_add_comm, turn_stroke, add_comm _ (m + _)]
    change l.d (_ + exchange a b)^2 ≤ _
    have h := l.quad (m+turn m) (exchange a b)
    rw [turn_exchange, l.exchange_sq] at h
    linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem turn_mul (m : Profile E) (n : ℕ) : turn (n • m) = n • turn m := by
  induction n with
  | zero => simp [turn]
  | succ n ih => rw [succ_nsmul, turn_add, ih, succ_nsmul]

-- Lower bound by deficit doubling twice.
private theorem double_exchange (a b : E) (n : ℕ) :
    4^n * 2 * (2 * f (b-a)) ≤ l.d ((4^n*2 : ℕ) • exchange a b)^2 := by
  let m := (4^n*2 : ℕ) • exchange a b
  have h := l.quad m m
  have e : m + m = (4^(n+1) : ℕ) • exchange a b := by
    dsimp [m]
    rw [← add_nsmul, pow_succ]
    congr 1
    omega
  have t : turn m = m := by unfold m; rw [turn_mul, turn_exchange]
  rw [t, e, l.swap, pow_succ] at h
  change _ ≤ l.d m ^ 2
  linarith

theorem lower (a b : E) : f (b-a) ≤ l.d (stroke a b)^2 := by
  let F (n : ℕ) := (n:ℝ) * f (b-a) - l.d (n • stroke a b)^2
  have step (n : ℕ) (h : (n:ℝ)*(2*f (b-a)) ≤ l.d (n • exchange a b)^2) :
      4 * F n ≤ F (n*2) := by
    have q := l.quad (n • stroke a b) (n • stroke a b)
    rw [turn_mul, turn_stroke, ← add_nsmul, ← smul_add, ← mul_two, ← exchange] at q
    dsimp only [F]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have grow (i : ℕ) : (4^i : ℝ) * (4^i * F 1) ≤ F (4^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := step (4^i) (by rw [l.swap]; push_cast; exact le_rfl)
      have h' := step (4^i*2) (by push_cast; exact l.double_exchange ..)
      rw [Nat.mul_assoc] at h'
      rw [pow_succ, pow_succ]
      linarith
  suffices F 1 ≤ 0 by simpa [F] using this
  by_contra! pos
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (f (b-a) / F 1) (show (1:ℝ) < 4 by norm_num)
  exact lt_irrefl _ <| calc
    (4^i : ℝ) * f (b-a) < _ :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).mp hi) (by positivity)
    _ ≤ _ := grow i
    _ ≤ (4^i : ℝ) * f (b-a) := by
      dsimp only [F]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact sub_le_self _ (sq_nonneg _)

end Lens
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
