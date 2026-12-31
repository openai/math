module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Data
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Vanish
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.RankBand
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# The shine lemma

Use the vanishing lemma along a sweep through price centers, increasing
the phase reached in a tail bound by one at each step.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open ArithmeticGeometry.Langlands

open CategoryTheory CategoryTheory.Limits UpperHalfPlane
open scoped Ac

variable {C D E : TriCat.{0}}

namespace Projector.Ready

variable {P : Price C} {a : Bow C} {H : Projector C} {d K : ℕ}
  {b : Slot.Rates} {w δ : ℝ} (h : H.Ready P a d K b w δ) {j : ℕ} {x p : ℝ} {X : C}

private lemma middle {M} (hm : 0 ≤ M) (Q : Price D) (F : C ⥤ D)
    (cost : ∀ I, Q.mass (F.obj I) ≤ M * P.mass I)
    (q : ℝ) {Y : C} (f : X ⟶ Y)
    (hx : P.Ge (p+1/16) X) (hy : P.Low (p+1-1/16) Y) :
    Q.rk q (F.map f) ≤ M * (16 * P.rk p f) := by
  obtain ⟨_,I,_,_,_,_,_,rfl,_,_,_,_,e,v⟩ := P.factor_band f hx hy
    (by linarith : _ ≤ p+1) (by linarith)
  rw [← e, F.map_comp]
  exact le_trans (Q.rk_mass_middle ..)
    ((cost I).trans (mul_le_mul_of_nonneg_left (P.mass_le_r16 v) hm))

include h

lemma slides (j : ℕ) : P.Sends P (a^j).T (δ*j) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact (Price.Display.refl P).sends
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.trans h.slide

lemma sources (j : ℕ) : P.Sends P (a^j).A 0 := by
  induction j with
  | zero => rw [pow_zero]; exact (Price.Display.refl P).sends
  | succ j ih =>
    rw [pow_succ, ← add_zero (0 : ℝ)]
    exact ih.trans h.active

private lemma eval_mass (x : ℝ) (t : ℚ) {r} (hr : |(t:ℝ)| ≤ r) (Y) :
    H.s.Q.mass ((H.eval t).obj Y) ≤ b.eval (center x) r * (H.R x).mass Y := by
  rw [← (h.display x).mass]
  exact h.budget.eval _ hr _

private lemma catch_high {t : ℚ} (hd : δ ≤ 1/128) (ht : x + K < t)
    (ang : d * Slot.angle (center x) t < 1/16) :
    Bridge.Catches (H.R x) H.s.Q H.J H.F (H.s.Γ t)
      ((a^j).β.app X) (-1/3 + δ*j) := by
  have ex : TriCat.Exact (H.eval t) := (h.display x).exact.comp (h.budget.exact t)
  refine h.bridge.some.vanish (Good := H.Good t) h.exact (h.display x)
    (h.budget.exact t) h.integral (fun _ _ => h.passive t) ?_ (h.shadow x) h.loss j
  intro Y hy
  obtain ⟨M,m,mb⟩ := h.upper x
  refine (h.fresh t ex).high h.integral (h.gen x t ht) ?_
    (mul_pos (b.eval_pos (center x) |(t:ℝ)|) m) ?_ hy
  · intro Z hz
    have hi := (h.shadow x).ge ((H.R x).high_ge hz)
    exact h.budget.eval_ge t ((h.display x).ge_iff.mpr hi) (by linarith only [ang,hd])
  · intro Z
    rw [mul_assoc]
    exact (h.eval_mass x t le_rfl _).trans
      (mul_le_mul_of_nonneg_left (mb _) (b.eval_pos ..).le)

lemma δ_le (hj : 1 ≤ j) (hd : δ*j ≤ 1/128) : δ ≤ 1/128 := by
  simpa using le_trans
    (mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by exact_mod_cast hj) h.loss) hd

/-- At a suitable box to the right of x, lower recovery datum. -/
private lemma test {t : ℚ} {r} (hr : |(t:ℝ)| ≤ r) (ht : x + K < t)
    (ang : d * Slot.angle (center x) t < 1/16)
    (hj : 1 ≤ j) (hd : δ*j ≤ 1/128) (hx : P.Icc (p+1/4) (p+1-1/4) X) :
    let Y := H.J.obj ((a^j).T.obj X)
    H.s.Q.mass (H.s.Q.lower (7/8) ((H.eval t).obj Y)) ≤
      b.eval (center 0) r * K * (16 * P.rk p ((a^j).β.app X)) +
      b.eval (center x) r * (H.R x).mass ((H.R x).lower (-1/4) Y) := by
  intro Y
  rw [h.integral.mass_lower_eq_J 0 (by norm_num) (by norm_num), Price.J,
    Int.cast_zero, neg_zero]
  apply le_trans ((h.catch_high (X := X) (j := j) (h.δ_le hj hd) ht ang).tail h.exact
    (h.display x).exact (h.budget.exact t) h.integral ?_)
  · apply add_le_add
    · refine middle (mul_nonneg (b.eval_pos ..).le (Nat.cast_nonneg _))
        _ (H.J ⋙ H.eval t) ?_ _ _ ?_ ?_
      · intro I
        rw [mul_assoc]
        exact (h.eval_mass 0 t hr _).trans
          (mul_le_mul_of_nonneg_left (h.mass I) (b.eval_pos ..).le)
      · exact ((h.sources j).ge hx.1).weaken (by linarith)
      · exact P.low_mono ((h.slides j).low hx.2) (by linarith)
    · exact (h.eval_mass x t hr _).trans (mul_le_mul_of_nonneg_left
        ((H.R x).monotone_mass_lower Y (by linarith)) (b.eval_pos ..).le)
  · intro Z hz
    exact h.budget.eval_ge t ((h.display x).ge_iff.mpr ((H.R x).high_ge hz))
      (by linarith only [ang, mul_nonneg h.loss (Nat.cast_nonneg j)])

omit h

lemma step (d K : ℕ) (b : Slot.Rates) (y : ℝ) :
    ∃ x M N : ℝ, 0 ≤ M ∧ 0 < N ∧
      ∀ {C : TriCat.{0}} {P : Price C} {a : Bow C} {H : Projector C} {w δ},
        H.Ready P a d K b w δ →
      ∀ {j : ℕ}, 1 ≤ j → δ * j ≤ 1/128 →
      ∀ {p X}, P.Icc (p + 1/4) (p+1 - 1/4) X →
        let Y := H.J.obj ((a^j).T.obj X)
        (H.R y).mass ((H.R y).lower (3/4) Y) ≤
          M * P.rk p ((a^j).β.app X) + N * (H.R x).mass ((H.R x).lower (-1/4) Y) := by
  have hp : (0:ℝ) < 1/16 := by norm_num
  have hr := Slot.reach_pos d hp
  let s := y - Slot.reach d (1/16)
  have left : d * (1 - Slot.angle (center y) s) < 1/16 := by
    apply Slot.complement_small hp
    change _ * 1 ≤ -(s + -y)
    unfold s
    linarith
  let x := s - Slot.reach d (1/16) - K - 1
  let r := |s| + 1
  have recp := b.recover_pos (center y) s 1 (1/16)
  have evalp := mul_nonneg (b.eval_pos (center 0) r).le (Nat.cast_nonneg (α := ℝ) K)
  refine ⟨x, _, _, mul_nonneg recp.le (mul_nonneg evalp (show (0:ℝ) ≤ 16 by norm_num)),
    mul_pos recp (b.eval_pos (center x) r), ?_⟩
  intro C P a H w δ h j hj hd p X hx Y
  obtain ⟨S,hS,box⟩ := h.budget.recover_lower (center y) s zero_lt_one hp
  rw [← (h.display y).mass, ← (H.s.P _).mass_iso ((h.display y).lower _ _).some,
    mul_assoc, mul_assoc _ 16,
    mul_assoc _ _ ((H.R x).mass _), ← mul_add]
  apply le_trans _ (box (H.F.obj Y) (7/8) ?_ ?_)
  · apply (H.s.P _).monotone_mass_lower
    linarith only [left]
  · exact add_nonneg (mul_nonneg evalp
      (mul_nonneg (by norm_num) (P.rk_nonneg ..)))
      (mul_nonneg (b.eval_pos ..).le ((H.R x).mass_nonneg _))
  · intro t ht
    have dist := abs_lt.mp (hS t ht)
    refine h.test ?_ ?_ ?_ hj hd hx
    · unfold r
      exact abs_le.mpr ⟨by linarith only [dist.1, neg_le_abs s],
        by linarith only [dist.2, le_abs_self s]⟩
    · unfold x
      linarith only [dist.1,hr]
    · apply Slot.angle_small hp
      change _ * 1 ≤ _ + -x
      unfold x
      linarith only [dist.1, (Nat.cast_nonneg (α := ℝ) K)]

end Projector.Ready

namespace Projector.Ready

variable {P : Price C} {a : Bow C} {H : Projector C} {d K : ℕ}
  {b : Slot.Rates} {w δ : ℝ} (h : H.Ready P a d K b w δ) {j : ℕ} {x p : ℝ} {X : C}

private lemma susp_iff {Y} (s : C.susp X Y) :
    P.Icc (p+1 + 1/4) (p+1+1 - 1/4) Y ↔ P.Icc (p + 1/4) (p+1 - 1/4) X := by
  unfold Cuts.Icc
  rw [show p+1+1-1/4=p+1-1/4+1 by ring, P.low_susp s]
  refine and_congr ?_ .rfl
  constructor
  · exact fun g _ h => (P.high_susp s).mp (g (by linarith))
  · intro g q h
    rw [← sub_add_cancel q 1, P.high_susp s]
    exact g (by linarith)

private lemma sweep (d K : ℕ) (b : Slot.Rates) (n : ℕ) (x : ℝ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {C : TriCat.{0}} {P : Price C} {a : Bow C} {H : Projector C} {w δ},
        H.Ready P a d K b w δ →
      ∀ {j : ℕ}, 1 ≤ j → δ * j ≤ 1/128 →
      ∀ {p : ℝ} {X}, K - (n:ℝ) ≤ p → P.Icc (p + 1/4) (p+1 - 1/4) X →
        (H.R x).mass ((H.R x).lower (-1/4) (H.J.obj ((a^j).T.obj X))) ≤
          M * P.rk p ((a^j).β.app X) := by
  induction n generalizing x with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro C P a H w δ h j _ hd p X hp hx
    push_cast at hp
    have ge := (h.sends x).ge ((h.slides j).ge hx.1)
    have high := ge (show -1/4 < _ from by linarith)
    rw [(H.R x).mass_of_isZero ((H.R x).lower_zero high), one_mul]
    exact P.rk_nonneg ..
  | succ n ih =>
    obtain ⟨w', A, B, hA, hB, recur⟩ := step d K b x
    obtain ⟨M, hM, prev⟩ := ih w'
    refine ⟨A+B*M, add_pos_of_nonneg_of_pos hA (mul_pos hB hM), ?_⟩
    intro C P a H w δ h j hj hd p X hp hx
    push_cast at hp
    obtain ⟨Y,s⟩ := C.exists_susp X
    have hy := (susp_iff s).mpr hx
    have sy := (s.map (a^j).exactT).map h.exact
    rw [← (H.R x).mass_susp ((H.R x).lower_susp sy (-1/4)),
      show (-1/4:ℝ)+1=3/4 by norm_num, ← h.susp j p s, add_mul, mul_assoc B M]
    exact (recur h hj hd hy).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (prev h hj hd (by linarith) hy) hB.le))

include h

private lemma reverse_step (X) :
    (1 - δ) * (H.R 0).mass (H.J.obj X) ≤
      w * (H.R 0).mass (H.J.obj (a.T.obj X)) := by
  have iso : H.F.obj (H.b.T.obj (H.J.obj X)) ≅ H.F.obj (H.J.obj (a.T.obj X)) :=
    h.bridge.some.T.app X
  rw [← (h.display 0).mass (H.J.obj (a.T.obj X)),
    ← (H.s.P _).mass_iso iso, (h.display 0).mass]
  exact h.lower _

private lemma reverse (hj : 1 ≤ j) (hd : δ * j ≤ 1/128) (X) :
    (H.R 0).mass (H.J.obj X) ≤ 2 * (w ^ j * (H.R 0).mass (H.J.obj ((a^j).T.obj X))) := by
  have hd' := h.δ_le hj hd
  have go (n : ℕ) : (1-δ)^n * (H.R 0).mass (H.J.obj X) ≤
      w ^ n * (H.R 0).mass (H.J.obj ((a^n).T.obj X)) := by
    induction n with
    | zero => rw [pow_zero, one_mul, pow_zero, one_mul, pow_zero]; exact le_rfl
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ, pow_succ]
      apply (mul_le_mul_of_nonneg_left ih (by linarith)).trans
      rw [mul_left_comm (1-δ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.reverse_step _) (pow_nonneg h.weight.le _)
  have bern : 1/2 ≤ (1-δ)^j := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by linarith) _)
  have low := (mul_le_mul_of_nonneg_right bern ((H.R 0).mass_nonneg _)).trans (go j)
  linarith only [low]

private lemma reduce (j : ℕ) (c M : ℝ)
    (h₀ : ∀ p ∈ Set.Ico c (c+1), ∀ X, P.Icc (p+1/4) (p+1-1/4) X →
      (H.R 0).mass (H.J.obj X) ≤ M * P.rk p ((a^j).β.app X)) (p : ℝ) :
    ∀ X, P.Icc (p+1/4) (p+1-1/4) X →
      (H.R 0).mass (H.J.obj X) ≤ M * P.rk p ((a^j).β.app X) := by
  let L t := ∀ X, P.Icc (t+1/4) (t+1-1/4) X →
      (H.R 0).mass (H.J.obj X) ≤ M * P.rk t ((a^j).β.app X)
  have per : Function.Periodic L 1 := by
    intro t
    apply propext
    constructor
    · intro hl X hx
      obtain ⟨Y,s⟩ := C.exists_susp X
      rw [← (H.R _).mass_susp (s.map h.exact), ← h.susp j t s]
      exact hl Y ((susp_iff s).mpr hx)
    · intro hl Y hy
      obtain ⟨X,s⟩ := C.exists_loop Y
      rw [(H.R _).mass_susp (s.map h.exact), h.susp j t s]
      exact hl X ((susp_iff s).mp hy)
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico zero_lt_one p c).exists
  exact (per.zsmul m p).mp (h₀ _ hm)

end Projector.Ready

public theorem shine : Shine := by
  intro d K b
  obtain ⟨M,hM,tail⟩ := Projector.Ready.sweep d K b (2*K+3) 0
  refine ⟨2*M, by positivity, ?_⟩
  intro C P a H w δ h j hj hd
  apply h.reduce j (-(K:ℝ) - 3)
  intro p hp X hx
  apply (h.reverse hj hd X).trans
  rw [show ∀ r : ℝ, 2*M*w^j*r = 2*(w^j*(M*r)) from by intro; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.weight.le _)
  have lo := (h.sends 0).low ((h.slides j).low hx.2)
  have low := (H.R 0).low_mono lo (show _ ≤ -1/4 by linarith only [hd,hp.2])
  rw [← (H.R 0).mass_lower_low low]
  exact tail h hj hd (by push_cast; linarith only [hp.1]) hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
