module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile
import Mathlib.Tactic.Linarith

/-!
# Raising evaluations along a frequency walk

We work with scalar operators (`ρ`) and markers commuting with them.
One stick uses one marker. Its readings address global centers;
given evaluations x_i and probe centers b_i, the goal here is to find
operators via which all readings at b_i multiply by any given power
of x_i (on low frequencies, on a given scalar mask).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

variable {A S D : Type} [Zero A] [One A] [CommRing S] [Ring D]

/-- Markers in an operator ring, commuting with scalars. -/
structure Stick (A : Type) [Zero A] [One A] (ρ : S →+* D) (T : Tile) where
  pen : ℕ → Nib A → D
  laws : PenRel pen
  comm (s n) : Commute (pen T.x n) (ρ s)

namespace Stick

variable {ρ : S →+* D} {T : Tile} (p : Stick A ρ T)

def read (b : A) : D := p.pen T.x (.read b T.w)

abbrev low : D := p.read 0

def clip (l t : ℝ) : D :=
  p.pen T.x (.read 0 (l+t)) - p.pen T.x (.read 0 l)

lemma read_comm (b : A) (s : S) : Commute (p.read b) (ρ s) := p.comm _ _

lemma read_low (b : A) : p.read b * p.low = p.low :=
  p.laws.cross ..

/-- Commutes with anything commuting with the scalars and these operations. -/
def Internal (a : D) : Prop :=
  ∀ z, (∀ s, Commute z (ρ s)) → (∀ n, Commute z (p.pen T.x n)) → Commute z a

variable {I : Type}

/-- Ability to represent powers on initial frequency on a scalar mask. -/
def Raises (m : S) (b : I → A) (x : I → S) (k : ℕ) : Prop :=
  ∀ j ≤ k, ∃ a, p.Internal a ∧ ρ m * a = a ∧
    ∀ i, p.read (b i) * a = ρ (x i ^ j * m) * p.low

theorem Raises.sum {p : Stick A ρ T}
    {m : S} {b : I → A} {x : I → S} {k : ℕ} {J : Type*} [Fintype J] (ms : J → S)
    (hsum : ∑ j, ms j = m) (hsub : ∀ j, m * ms j = ms j)
    (h : ∀ j, p.Raises (ms j) b x k) : p.Raises m b x k := by
  intro n hn
  choose a ha hs hx using fun j => h j n hn
  refine ⟨∑ j, a j, ?_, ?_, ?_⟩
  · intro z sz nz
    exact Commute.sum_right _ _ _ fun j _ => ha j z sz nz
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← hs j, ← mul_assoc, ← map_mul, hsub]
  · intro i
    simp only [Finset.mul_sum, hx, ← Finset.sum_mul, ← map_sum]
    rw [← Finset.mul_sum, hsum]

theorem Raises.pow {p : Stick A ρ T}
    {m : S} {b : I → A} {x : I → S} {k : ℕ} (h : p.Raises m b x k)
    (y : I → S) {e n : ℕ} (he : e*n ≤ k)
    (hxy : ∀ i, ρ (x i ^ e * m) = ρ (y i * m)) :
    p.Raises m b y n := by
  intro j hj
  obtain ⟨a, ha, hs, hx⟩ := h (e*j) ((Nat.mul_le_mul_left _ hj).trans he)
  refine ⟨a,ha,hs,fun i => ?_⟩
  suffices ∀ l, ρ ((x i ^ e)^l * m) = ρ (y i ^ l * m) by
    rw [hx, pow_mul, this]
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, map_mul, hxy, ← map_mul, mul_left_comm ((x i ^ e)^l),
      map_mul, ih, ← map_mul, ← mul_assoc, ← pow_succ']

/-- Jump along a prescribed path. -/
private theorem raises_of_path
    {m : S} (hid : m*m = m) (b : I → A) (x : I → S)
    (k : ℕ) (l t : ℕ → ℝ) (hl : l 0 = 0) (ht : t 0 = T.w)
    (fits : ∀ j ≤ k, FitsMark T.x (l j) (t j))
    (jump : ∀ i j, j < k →
      p.read (b i) * p.pen T.x (.put (l (j+1)) (t (j+1))) *
        p.clip (l j) (t j) * ρ m =
      ρ (x i) * p.read (b i) * p.clip (l j) (t j) * ρ m) :
    p.Raises m b x k := by
  suffices ∀ j ≤ k, ∃ a, p.Internal a ∧ ρ m * a = a ∧ p.clip (l j) (t j) * a = a ∧
      ∀ i, p.read (b i) * a = ρ (x i ^ j * m) * p.low by
    intro j hj
    obtain ⟨a,ha,hs,-,hx⟩ := this j hj
    exact ⟨a,ha,hs,hx⟩
  intro j hj
  induction j with
  | zero =>
    refine ⟨ρ m * p.low, fun _ sz nz => .mul_right (sz _) (nz _), ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← map_mul, hid]
    · have hc : p.clip (l 0) (t 0) = p.low := by
        rw [clip, hl, ht, p.laws.bot _ _ le_rfl, zero_add, sub_zero]
        rfl
      rw [hc, (p.read_comm 0 m).left_comm, read_low]
    · intro i
      rw [(p.read_comm _ _).left_comm, read_low, pow_zero, one_mul]
  | succ j ih =>
    obtain ⟨a,ha,hs,hc,hx⟩ := ih (Nat.le_of_succ_le hj)
    refine ⟨p.pen T.x (.put (l (j+1)) (t (j+1))) * a,
      fun z sz nz => .mul_right (nz _) (ha z sz nz), ?_, ?_, ?_⟩
    · rw [(p.comm _ _).symm.left_comm, hs]
    · rw [← mul_assoc, clip, p.laws.clip_put (fits _ hj)]
    · intro i
      have h := congrArg (· * a) (jump i j hj)
      simp only [mul_assoc, hs, hc] at h
      rw [h, hx, ← mul_assoc, ← map_mul, ← mul_assoc, pow_succ']

/-- Jump on a narrow phase band (frequency shifts in [L,H], with any needed
slack already included). -/
theorem raises_of_jump
    {m : S} (hid : m*m = m) (b : I → A) (x : I → S)
    (k : ℕ) {L H : ℝ}
    (hL : 0 ≤ L) (hLH : L ≤ H)
    (hn : (k : ℝ) * (H - L) ≤ T.w/2)
    (ht : T.w + k*H ≤ aperture T.x)
    (jump : ∀ i l t l' t', FitsMark T.x l t → FitsMark T.x l' t' →
      l' ≤ l+L → l+t+H ≤ l'+t' → t' ≤ 3*T.w/2 →
      p.read (b i) * p.pen T.x (.put l' t') * p.clip l t * ρ m =
      ρ (x i) * p.read (b i) * p.clip l t * ρ m) :
    p.Raises m b x k := by
  let l (j : ℕ) : ℝ := j * L
  let t (j : ℕ) : ℝ := T.w + j * (H - L)
  have fit (j : ℕ) (hj : j ≤ k) : FitsMark T.x (l j) (t j) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hL, add_nonneg T.pos.le
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hLH)), ?_⟩
    unfold l t
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (hL.trans hLH)]
  apply p.raises_of_path hid b x k l t (by simp [l]) (by simp [t]) fit
  intro i j hj
  apply jump _ _ _ _ _ (fit _ hj.le) (fit _ hj)
  · simp [l, add_mul]
  · unfold l t; rw [Nat.cast_add_one]; linarith
  · unfold t
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hj))
      (sub_nonneg.mpr hLH)]

end Stick

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
