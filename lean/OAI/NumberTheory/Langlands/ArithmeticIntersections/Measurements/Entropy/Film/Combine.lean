module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Code
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.TestBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payloads from prefix and tokens

The sum of lifted tokens is a high-tag lift of the literal bit box modulo quiet.
We need absolute bounds on lifted tokens, not their closeness to the bits.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

namespace Combine

open Filter
open Real (exp)

variable {O : Type} [CommRing O] {P : Params O} {Ω : Type} {t : ℕ}

private theorem binary {x y : Fin t → ℤ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1)
    (h : ∑ i, 2^i.val * x i = ∑ i, 2^i.val * y i) (i : Fin t) : x i = y i := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum] at h
    have eq : x 0 = y 0 := by rcases hx 0 with a|a <;> rcases hy 0 with b|b <;> omega
    refine Fin.cases eq (fun i => ?_) i
    rw [eq, add_right_inj, mul_right_inj' (by decide : (2:ℤ) ≠ 0)] at h
    exact ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun _ => hx _) (fun _ => hy _) h i

private def wt (i : Columns P t) : Ω → O :=
  fun _ => (2:O)^i.2.val * P.box.unit i.1

private def word (n : ℕ) (x : Columns P t → Ω → O) : Ω → O :=
  2^n * ∑ i, wt i * x i

private lemma word_sub (n k : ℕ) (x y : Columns P t → Ω → O) :
    word n x - word (n+k) y = word n (fun i => x i - 2^k * y i) := by
  simp only [word, pow_add, mul_sub, mul_left_comm _ ((2:Ω → O)^k),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma coord_two_pow (b : Frame O) (n : ℕ) (x) (i) :
    b.coord ((2:O)^n * x) i = 2^n * b.coord x i := by
  simpa using congrFun (map_nsmul b.coord (2^n) x) i

private lemma decode (s : Test P Ω) (n : ℕ) (x : Columns P t → Ω → O)
    (hx : ∀ i, IsBit (x i)) (hq : s.Quiet (word n x)) (i) : s.Quiet (x i) := by
  classical
  have : ∃ z : Columns P t → Ω → ℤ, ∀ i w,
      (x i w = 0 ∧ z i w = 0) ∨ (x i w = 1 ∧ z i w = 1) := by
    refine ⟨fun i w => if x i w = 0 then 0 else 1, fun i w => ?_⟩
    dsimp only
    split
    · exact Or.inl ⟨by assumption,rfl⟩
    · exact Or.inr ⟨(hx i w).resolve_left (by assumption), rfl⟩

  obtain ⟨z,hz⟩ := this
  have hz' (j w) : z j w = 0 ∨ z j w = 1 := (hz j w).imp And.right And.right
  have cast (w) : x i w = ↑(z i w) := by
    rcases hz i w with h|h <;> simp [h.1,h.2]
  have term (a k w) :
      P.box.coord ((wt (P := P) (Ω := Ω) (a,k) * x (a,k)) w) i.1 =
        if a = i.1 then 2^k.val * z (a,k) w else 0 := by
    simp only [wt, Pi.mul_apply]
    rcases hz (a,k) w with h|h <;> simp [h.1,h.2,coord_two_pow, Frame.coord_unit]
  have formula (w) :
      P.box.coord (word n x w) i.1 = 2^n * ∑ k : Fin t, 2^k.val * z (i.1,k) w := by
    rw [word, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply, coord_two_pow]
    rw [Fintype.sum_prod_type_right]
    simp only [Finset.sum_apply, map_sum, term]
    simp
  have det (w v) (h : word n x w = word n x v) : x i w = x i v := by
    rw [cast w, cast v]
    have eq := congrArg (fun u => P.box.coord u i.1) h
    rw [formula, formula, mul_right_inj' (by positivity)] at eq
    exact congrArg _ (binary (x := fun k => z (i.1,k) w) (y := fun k => z (i.1,k) v)
      (fun _ => hz' _ _) (fun _ => hz' _ _) eq i.2)
  have h : ∃ f : O → O, x i = fun w => f (word n x w) := by
    refine ⟨fun u => if h : ∃ w, word n x w = u then x i h.choose else 0, ?_⟩
    funext w
    have h : ∃ v, word n x v = word n x w := ⟨_,rfl⟩
    dsimp only
    rw [dite_eq_left h]
    exact det _ _ h.choose_spec.symm
  obtain ⟨f,h⟩ := h
  rw [h]; exact hq.recode f

variable {s : Test P Ω}

private lemma word_quiet (N : ℕ) {x : Columns P t → Ω → O}
    (hx : ∀ i, s.Quiet (x i)) : s.Quiet (word N x) := by
  refine Test.Quiet.mul ?_ (.sum (fun i _ => Test.Quiet.mul (.const _) (hx i)))
  exact pow_mem (ofNat_mem s.hushed 2) _

private lemma word_good (N : ℕ) {x : Columns P t → Ω → O}
    (hx : ∀ i, s.Good (x i)) : s.Good (word N x) := by
  refine Test.Good.mul ?_ (.sum (fun i _ => Test.Good.mul (.const _) (hx i)))
  exact pow_mem (ofNat_mem s.sectorial 2) _

private lemma word_tag (N : ℕ) {x : Columns P t → Ω → O} {a b : ℝ} {m : ℕ}
    (hx : ∀ i, s.Tagged a b m (x i)) : s.Tagged a b m (word N x) := by
  rw [word, show (2^N : Ω → O) = fun _ => 2^N by ext; simp]
  exact .const_mul (.sum (fun i _ => (hx i).const_mul _)) _

private lemma word_deep (hp : P.p = 2) (N : ℕ) (x : Columns P t → Ω → O) :
    s.Deep N (word N x) := by
  apply Tape.At.of_mem
  rw [word, map_mul, map_pow, map_ofNat]
  apply Tape.mul_right
  induction N with
  | zero => rw [mul_zero]; exact s.level.init _
  | succ N ih =>
    rw [pow_succ, Nat.mul_succ]
    exact Tape.mul ih (by simpa [hp] using s.prime_level)

private lemma bound_two {x : Ω → O} {F} (hx : P.box.Bound x F) (k : ℕ) :
    P.box.Bound (2^k * x) (2^k * F) := by
  simpa using hx.nat_mul (2^k)

private lemma sum_two (P : Params O) (t : ℕ) :
    ∑ i : Columns P t, (2:ℝ)^i.2.val ≤ 2^t * Fintype.card P.box.Index := by
  have h (j) : ∑ i : Fin j, (2:ℝ)^i.val = 2^j-1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
      ring
  rw [Fintype.sum_prod_type]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

private lemma bound_word {D : ℝ} (hD : 1 ≤ D) (N k : ℕ) (x : Columns P t → Ω → O)
    (hx : ∀ i, P.box.Bound (x i) (D*2^k)) :
    P.box.Bound (word N x) (2^(N+k+t) * (D*P.box.factor^2)) := by
  have term (i : Columns P t) : P.box.Bound (wt i * x i)
      (2^i.2.val * (D*2^k*P.box.factor)) := by
    rw [show wt i * x i = 2^i.2.val * ((fun _ : Ω => P.box.unit i.1) * x i)
      by ext; simp [wt, mul_assoc]]
    apply bound_two (P := P)
    simpa only [one_mul] using (Frame.Bound.const (Frame.Small.unit _ _)).mul (hx i)

  have F : 0 ≤ P.box.factor := by linarith [P.box.one_le_factor]
  have : 0 ≤ D := by linarith
  refine (bound_two (P := P) (Frame.Bound.sum (s := Finset.univ) (fun i _ => term i)) N).mono ?_
  rw [← Finset.sum_mul]
  have h := (sum_two P t).trans (mul_le_mul_of_nonneg_left P.box.card_le_factor (by positivity))
  calc
    _ ≤ 2^N * (2^t * P.box.factor * (D*2^k*P.box.factor)) := by gcongr
    _ = _ := by rw [pow_add, pow_add]; ring

private theorem setup {C d g L : ℝ} (hC : 1 ≤ C) (hd : 1 ≤ d) (hg : 100 ≤ g) (hL : 1 ≤ L) :
    ∃ t : ℕ, L*g ≤ (t : ℝ) ∧ (t:ℝ) ≤ 3*C*L*g ∧ exp (C*L*g) ≤ 2^t ∧
      d*t*exp (-((1+6*C*d)*g)) ≤ L*exp (-g)/2 := by
  let x := C*L*g
  have g0 : 1 ≤ g := by linarith
  have x1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hL) g0
  let t := ⌈2*x⌉₊
  have lo : 2*x ≤ t := Nat.le_ceil _
  have hi : (t:ℝ) ≤ 3*x := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*x by linarith)]
  have lg : 0 ≤ L*g := by positivity
  refine ⟨t, le_trans (by dsimp [x]; nlinarith) lo, by dsimp [x] at hi; linarith, ?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    have h2 : 1/2 ≤ Real.log 2 := by linarith
    nth_rw 1 [← Real.exp_log (by positivity : 0 < (2:ℝ)^t)]
    rw [Real.log_pow, Real.exp_le_exp]
    change x ≤ _
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t)]
  · have h1 : d*t ≤ L * exp (6*C*d*g)/2 := by
      calc
        _ ≤ d*(3*x) := mul_le_mul_of_nonneg_left hi (by linarith)
        _ = L*(6*C*d*g)/2 := by dsimp [x]; ring
        _ ≤ _ := by
          have : 0 ≤ L := by linarith
          gcongr
          linarith [Real.add_one_le_exp (6*C*d*g)]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add,
      show 6*C*d*g + -((1+6*C*d)*g) = -g by ring]

private lemma quiet_deep {x : Ω → O} (hx : s.Quiet x) (n : ℕ) : s.Deep n x :=
  hx _

private lemma split_quiet {x : Ω → O} {bit lift : Columns P t → Ω → O}
    {N k : ℕ} (hp : P.p = 2)
    (he : ∀ i, s.Quiet (lift i - 2^k * bit i))
    (hq : s.Quiet (x + word N lift)) :
    s.Quiet (x + word (N+k) bit) ∧ s.Deep (N+k) x := by
  have h : s.Quiet (word N lift - word (N+k) bit) := by
    rw [word_sub]
    exact word_quiet N he
  have h' : s.Quiet (x + word (N+k) bit) := by
    convert hq.sub h using 1; ring
  refine ⟨h', ?_⟩
  have both := Tape.At.sub (quiet_deep h' (N+k)) (word_deep (s := s) hp (N+k) bit)
  rw [map_add, add_sub_cancel_right] at both
  exact both

theorem payloads (pre : Prefix) (tok : Token) : Payloads := by
  intro O _ P
  obtain ⟨C,hC,pp⟩ := pre P
  obtain ⟨W,hW,pt⟩ := tok P
  let d := (Fintype.card P.box.Index : ℝ)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let R := 1+6*C*d
  have hR : 1 ≤ R := by
    have : 0 ≤ C*d := mul_nonneg (by linarith) (by linarith)
    unfold R; linarith
  let K := max (3*C) (max (W*R) (W*P.box.factor^2))
  have hK₁ : _ ≤ K := le_max_left _ _
  have hK₂ : W*R ≤ K := le_trans (le_max_left ..) (le_max_right ..)
  have hK₃ : 1 + W*P.box.factor^2 ≤ exp K := by
    have : W*P.box.factor^2 ≤ K := le_trans (le_max_right ..) (le_max_right ..)
    linarith [Real.add_one_le_exp K]
  refine ⟨K, by linarith, ?_⟩
  intro g hg j hj L
  have g0 : 0 ≤ g := by linarith
  constructor
  · intro r n hr a b ha hab _ Ω B low u hx
    refine (pp hg j hr ha (ha.trans hab) n B low hx).map ?_ ?_
    · exact half_le_self (by positivity)
    intro x bx
    refine ⟨x, bx.mono ?_, ?_⟩
    · change (P.p:ℝ)^(L*n) * exp (C*L*g) ≤ _
      rw [add_zero]
      have : C ≤ K := by linarith
      gcongr
    intro s Q post lowOk _
    obtain ⟨good,tag,q₁,q₂⟩ := post lowOk
    have q (h : s.Quiet x) := q₁ (quiet_deep h _)
    exact ⟨good,tag, ⟨fun h => ⟨q h,fun i => Fin.elim0 i.2⟩, fun h => (q₂ h.1).1⟩,
      fun h => (q₂ (q h)).2⟩
  · intro hp
    have hL : 0 < L := by dsimp [L]; rw [hp]; positivity
    obtain ⟨t,tlo,ht,width,cost⟩ := setup hC hd hg (show 1 ≤ (L:ℝ) by exact_mod_cast hL)
    refine ⟨t, tlo, ht.trans (by gcongr), ?_⟩
    intro D hD

    have hr : g ≤ R*g := le_mul_of_one_le_left g0 hR
    have : W*(R*g) ≤ D := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hK₂ g0).trans hD
    obtain ⟨k,job⟩ := pt (hg.trans hr) this (show 0 < L*1 by simpa)
    filter_upwards [eventually_ge_atTop k] with n hn
    intro a b ha hab hΩ Ω B low u hx
    refine (pp hg j (show 0 < (1:ℕ) by decide) ha (ha.trans hab) n B low hx).cut ?_
    intro x bx
    refine (Build.parallel (fun i => job ha hab hΩ B (u i))).map ?_ ?_
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      refine cost.trans ?_
      change _ ≤ _ - L * exp (-g) / 2
      linarith
    intro y by'
    let N := L*n-k
    have e : N+k=L*n := Nat.sub_add_cancel (hn.trans (Nat.le_mul_of_pos_left _ hL))
    refine ⟨x + word N y, (bx.add (bound_word hW N k y by')).mono ?_, ?_⟩
    · change (P.p:ℝ)^(L*n) * exp (C*L*g) + _ ≤ _
      rw [e, hp, Nat.cast_ofNat]
      refine (add_le_add (mul_le_mul_of_nonneg_left width (by positivity)) le_rfl).trans ?_

      rw [← pow_add]
      simpa [mul_add] using mul_le_mul_of_nonneg_left hK₃
        (show 0 ≤ (2:ℝ)^(L*n+t) by positivity)
    rintro s Q ⟨q,hq,fin⟩ A post lowOk ready
    obtain ⟨xg,xt,xd,xq⟩ := post lowOk
    have Y (i) := hq i (ready i)
    have error (i) := (Y i).2.2.1
    refine ⟨xg.add (word_good _ (fun i => (Y i).1)),
      xt.add (word_tag _ (fun i => (Y i).2.1)), ?_⟩
    have forward (h : s.Quiet (x + word N y)) :
        (∀ i, s.Quiet (low i)) ∧ ∀ i, s.Quiet (u i).bit := by
      have step := split_quiet hp error h
      rw [e] at step
      have hl := xd step.2
      have bit := step.1.sub (xq hl).1
      rw [add_sub_cancel_left] at bit
      exact And.intro hl (decode s _ _ (fun i => (u i).bit_is) bit)
    refine ⟨⟨forward, ?_⟩, ?_⟩
    · rintro ⟨l,bits⟩
      refine (xq l).1.add (word_quiet _ (fun i => ?_))
      simpa using ((error i).add
        (Test.Quiet.mul (show s.Quiet (2^k) from pow_mem (ofNat_mem s.hushed 2) _) (bits i)))
    · intro h
      obtain ⟨l,bits⟩ := forward h
      exact ⟨(xq l).2, fin (fun i => (Y i).2.2.2 (bits i))⟩

end Combine

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
