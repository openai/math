module

public import Mathlib.Basic.Real.Basic
import OAI.NumberTheory.BSD.C13.CashRat

noncomputable section
namespace OAI.NumberTheory.BSD.C15.Propagation
open scoped BSD.CashRat

/-! The subdivision argument for put increments. Cf. also
`increments_le_via_variation` in `OAI.NumberTheory.BSD.C03.Tiles.Laminate`. -/

private theorem diff_le {F : ℝ → ℝ} (C : ℝ) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ a b, x ≤ a → a ≤ b → b ≤ y → F b - F a ≤ C * (b - a)^2) :
    F y ≤ F x := by
  have hn (n : ℕ) : ∀ a b, x ≤ a → a ≤ b → b ≤ y →
      2^n * (F b - F a) ≤ C * (b - a)^2 := by
    induction n with
    | zero =>
      intro a b l m u
      rw [pow_zero, one_mul]
      exact h a b l m u
    | succ n ih =>
      intro a b l m u
      rw [pow_succ]
      cash only [ih a ((a+b)/2) l (by cash) (by cash),
        ih ((a+b)/2) b (by cash) (by cash) u]
  by_contra! fail
  obtain ⟨n, ng⟩ := pow_unbounded_of_one_lt (C * (y-x)^2 / (F y - F x)) one_lt_two
  exact (hn n x y le_rfl hxy le_rfl).not_gt ((div_lt_iff₀ (sub_pos.mpr fail)).mp ng)

private theorem integrate_upper (P : ℝ → ℝ) (R k : ℝ) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ a b, x ≤ a → a ≤ b → b ≤ y → P b - P a ≤ R * (b-a) * (b+k)) :
    P y - P x ≤ R * ((y^2 - x^2)/2 + k * (y-x)) := by
  let F t := P t - R * (t^2/2 + k * t)
  have hf : F y ≤ F x := diff_le (R/2) hxy (by
    unfold F
    intro a b l m u
    cash only [h a b l m u])
  unfold F at hf
  cash only [hf]

@[expose] public section

def ε : ℝ := 1e-300
def β : ℝ := 1e-40
def δ : ℚ := 1e-100

/-- Alignment-test depth in propagation. -/
def depth (W : ℚ) : ℚ := δ * W

/-- Width decrement in propagation. -/
def step (W : ℚ) : ℚ := (1+5*δ) * depth W

end

variable {W : ℚ}

public theorem depth_pos (h : 0 < W) : 0 < depth W := by cash unfold [depth, δ]

public theorem step_bounds (h : 0 < W) : 0 < step W ∧ step W < W :=
  ⟨by cash unfold [step, depth, δ], by cash unfold [step, depth, δ]⟩

public theorem decrement_ok (h : 0 < W) :
    depth W / step W + depth W / (W/2) < 1 := by
  cash unfold [step, depth, δ]

public theorem drop_amount (h : 0 < W) {d : ℝ} (hd : d ≤ δ) :
    (1-10*(δ:ℝ)) * step W ≤ (1-d) * depth W - 4*ε*W := by
  cash unfold [step, depth, δ, ε]

@[expose] public section

/-- Abstract inputs to propagation.

`hit w s r` means a **nonzero** kernel intersection at these (width,
threshold, pencil depth); no good-cut hypothesis intrinsic.
`L w s` is the length of H(s), `P w s` the put at R·s.
-/
structure Input (W : ℚ) (R : ℝ)
    (hit : ℚ → ℝ → ℚ → Prop)
    (L P : ℚ → ℝ → ℝ) : Prop where
  W_pos : 0 < W
  R_pos : 0 < R
  bound {w : ℚ} {s : ℝ} : 0 < w → L w s ≤ w
  floor {w : ℚ} {s : ℝ} {r : ℚ} : 0 < w → 0 < r → hit w s r → 0 ≤ s
  dense {w : ℚ} {s : ℝ} {r : ℚ} :
    0 < r → 2*r < w → (w : ℝ) < L w s + 2*r → hit w s r
  down {w : ℚ} {s : ℝ} {r : ℚ} :
    0 < r → 2*r+W < w → hit w s r →
    hit (w-step W) (s-(1-10*(δ:ℝ))*step W) r
  mean {w : ℚ} : 0 < w → R * (w:ℝ)^2 / 2 ≤ P w w
  initial {w : ℚ} : 0 < w → P w 0 ≤ 0
  subgrad {w : ℚ} : 0 < w → ∀ a b, P w b - P w a ≤ R * (b-a) * L w b

end

namespace Input

variable {R : ℝ} {hit : ℚ → ℝ → ℚ → Prop} {L P : ℚ → ℝ → ℝ}
variable (h : Input W R hit L P)
include h

public theorem lower {w : ℚ} (hw : 0 < w) {s : ℝ} {r : ℚ} (hr : 0 < r)
    (hk : hit w s r) :
    (1-10*(δ:ℝ)) * ((w:ℝ)-2*r-W) ≤ s := by
  obtain ⟨b,c⟩ := step_bounds h.W_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (w / step W)
  rw [div_lt_iff₀ b] at hn
  induction n generalizing w s with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact (hw.not_gt hn).elim
  | succ n ih =>
    by_cases hs : 2*r+W < w
    · have hi := ih (w := w-step W) (by cash only [c, hs, hr]) (h.down hr hs hk)
        (by cash only [hn])
      cash only [hi]
    · cash only [hs, h.floor hw hr hk] unfold [δ]

public theorem upper {w : ℚ} (hw : 0 < w) (hbig : W ≤ δ*w)
    {s : ℝ} (hs : 0 ≤ s) :
    L w s ≤ s + (12*(δ:ℝ))*w := by
  by_contra! bad
  have bound : L w s ≤ w := h.bound hw
  obtain ⟨r, rl, ru⟩ := exists_rat_btwn
    (show ((w:ℝ) - L w s)/2 < ((w:ℝ) - L w s + δ*w)/2 by cash only [hw] unfold [δ])
  have rp : 0 < r := by cash only [rl, bound] over ℝ
  have km : 2*r < w := by cash only [bad, hs, hw, ru] unfold [δ] over ℝ
  have lower := h.lower hw rp (h.dense (s := s) rp km (by cash only [rl]))
  cash only [bad, bound, hw, hbig, ru, lower] unfold [δ] over ℝ

/-- Quantitative propagation to any sufficiently large width. -/
public theorem fraction {w : ℚ} (hw : 0 < w) (hbig : W ≤ δ*w) :
    1e-41*(w:ℝ) ≤ L w (β*w) := by
  have bx0 : 0 ≤ β*w := by cash only [hw] unfold [β]
  have bxy : β*w ≤ (w:ℝ) := by cash only [hw] unfold [β]
  have hq := integrate_upper (P w) R (12*(δ:ℝ)*w) bxy (by
    intro a b al ab bu
    exact (h.subgrad hw a b).trans <| mul_le_mul_of_nonneg_left
      (h.upper hw hbig ((bx0.trans al).trans ab))
      (mul_nonneg h.R_pos.le (sub_nonneg.mpr ab)))
  apply le_of_mul_le_mul_left _ (mul_pos h.R_pos (Rat.cast_pos (K := ℝ) |>.mpr hw))
  cash only [h.mean hw, h.initial hw, h.subgrad hw 0 (β*w), hq,
    show 0 ≤ R * (w:ℝ)^2 from mul_nonneg h.R_pos.le (sq_nonneg _)] unfold [δ, β]

end Input

/-! ### The least-width choice in beam selection -/

@[expose] public section

/-- Linearly sloping price threshold. -/
def bar (N : ℕ) (w : ℝ) : ℝ := β * (2*N) - 0.01 * (2*N - w)

theorem bar_le (N : ℕ) {w : ℝ} (h : w ≤ 2*N) : bar N w ≤ β*w := by
  cash unfold [bar, β]

theorem bar_sub (N : ℕ) (w d : ℝ) :
    bar N (w-d) = bar N w - 0.01*d := by
  cash unfold [bar]

theorem pick (H : ℚ → ℝ → Prop) (floor : ∀ w s, 0 < w → H w s → 0 ≤ s)
    (N : ℕ) (Np : 0 < N) (ok : H ((2*N:ℕ):ℚ) (β*((2*N:ℕ):ℚ))) :
    ∃ m : ℕ, N < m ∧ m ≤ 2*N ∧ H m (bar N (m:ℚ)) ∧
      ∀ d : ℕ, 0 < d → d < m → ¬ H (m-d : ℚ) (bar N (m:ℚ) - 0.01*(d:ℚ)) := by
  classical
  have last : H ((2*N:ℕ):ℚ) (bar N (((2*N:ℕ):ℚ):ℝ)) := by
    rw [show bar N (((2*N:ℕ):ℚ):ℝ) = β*((2*N:ℕ):ℚ) by cash unfold [bar]]
    exact ok
  have ex : ∃ m : ℕ, 0 < m ∧ m ≤ 2*N ∧ H m (bar N (m:ℚ)) :=
    ⟨2*N, by omega, le_rfl, last⟩
  let m := Nat.find ex
  obtain ⟨mp, hi, hm⟩ : 0 < m ∧ m ≤ 2*N ∧ H m (bar N (m:ℚ)) := Nat.find_spec ex
  have lo : N < m := by
    have z := floor _ _ (Nat.cast_pos.mpr mp) hm
    cash only [Np, z] unfold [bar, β] over ℝ
  refine ⟨m, lo, hi, hm, fun d dp dm hd => ?_⟩
  have lt : m - d < m := by omega
  apply Nat.find_min ex lt
  refine ⟨by omega, le_trans lt.le hi, ?_⟩
  rw [Nat.cast_sub dm.le, Rat.cast_sub, bar_sub]
  exact hd

end

end OAI.NumberTheory.BSD.C15.Propagation
