module

public import OAI.NumberTheory.BSD.C04.RF.Cutting
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.C04.RF.Products

public section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

namespace BDiag

private theorem linear (g : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x)
    (ha : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → g (a + b) = g a + g b)
    (x : ℝ) (hx : 0 ≤ x) :
    g x = g 1 * x := by
  have h0 : g 0 = 0 := by simpa using ha 0 0 le_rfl le_rfl
  have mono {a b : ℝ} (h : 0 ≤ a) (e : a ≤ b) : g a ≤ g b := by
    simpa [add_sub_cancel] using
      (ha a (b-a) h (sub_nonneg.mpr e)).ge.trans' (le_add_of_nonneg_right (hg (b-a)))
  have nsmul (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : g (n * y) = n * g y := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (by positivity) hy, ih, add_mul, one_mul]
  have nat (n : ℕ) : g n = n * g 1 := by simpa using nsmul n 1 zero_le_one
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g x - g 1 * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))] at hn
  apply hn.not_ge
  let m := ⌊(n:ℝ) * x⌋₊
  have hlo : (m : ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hhi : (n : ℝ) * x ≤ m + 1 := (Nat.lt_floor_add_one _).le
  rw [← abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity), ← abs_mul, abs_le]
  constructor
  · have e := mono (by positivity) hlo
    rw [nat, nsmul n x hx] at e
    linarith only [e, mul_le_mul_of_nonneg_right hhi (hg 1)]
  · have e := mono (by positivity) hhi
    rw [nsmul n x hx, ha _ _ (by positivity) zero_le_one, nat] at e
    linarith only [e, mul_le_mul_of_nonneg_right hlo (hg 1)]

private theorem rk_sq {C : Stage} {W X Y Z : C.Obj}
    {s : W ⟶ₒ X} {t : Y ⟶ₒ Z} {f : W ⟶ₒ Y} {g : X ⟶ₒ Z}
    (h : g ∘ₒ s = t ∘ₒ f) (hs : Bijective s) (ht : Bijective t) :
    g.rk = f.rk := by
  rw [← Obj.Hom.rk_comp_of_surjective g hs.surjective, h,
    Obj.Hom.rk_comp_of_injective ht.injective]

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}
variable {X Y : RDiag A pr}

namespace Hom

variable (f : X ⟶ᴰ Y)

theorem rk_tape (hx : X.Pre V) (hy : Y.Pre V) (w : ℝ) :
    (f.tape w).fiber.rk = (f.tape 1).fiber.rk * max w 0 := by
  rcases le_total w 0 with h | h
  · rw [max_eq_right h, mul_zero]
    have hz : (X.tape w).rank = 0 := by rw [hx.tape_rank, max_eq_right h, mul_zero]
    exact le_antisymm ((f.tape w).fiber.rk_le_src.trans_eq hz) (f.tape w).fiber.rk_nonneg
  rw [max_eq_left h]
  obtain ⟨q⟩ := V.exists_prime
  obtain ⟨p, hp⟩ := V.exists_ne q
  refine linear (fun w => (f.tape w).fiber.rk) (fun _ => Obj.Hom.rk_nonneg _) ?_ w h
  intro a b ha hb
  rw [← Obj.Hom.rk_prodMap]
  exact rk_sq (f.natural_trad_desc_fiber p q _ _)
    (hx.tape_ok.split_fiber_bijective hp ha hb rfl)
    (hy.tape_ok.split_fiber_bijective hp ha hb rfl)

variable [SlotAPI]

theorem rk_app (hx : X.Pre V) (hy : Y.Pre V) (i : RV) :
    (f.app i).fiber.rk = (f.tape 1).fiber.rk * i.mass := by
  rcases i with ⟨_ | B,w⟩
  · exact f.rk_tape hx hy w
  change (f.slot B w).fiber.rk = _ * B.m
  obtain ⟨p⟩ := V.exists_prime
  have step {a b : ℝ} (h : a ≤ b) : (f.slot B b).fiber.rk = (f.slot B a).fiber.rk :=
    rk_sq (f.natural_srad_fiber B p h) (hx.sharp B p h).bijective (hy.sharp B p h).bijective
  have em : (f.slot B w).fiber.rk = (f.slot B B.m).fiber.rk :=
    (le_total w B.m).elim (fun h => (step h).symm) step
  rw [em, rk_sq (f.natural_eval_fiber B B.m)
    ⟨hx.eval_fiber_injective le_rfl, hx.eval_fiber_surjective le_rfl⟩
    ⟨hy.eval_fiber_injective le_rfl, hy.eval_fiber_surjective le_rfl⟩,
    f.rk_tape hx hy, max_eq_left B.m_pos.le]

theorem balanced_rangePiece (hx : X.Pre V) (hy : Y.Pre V) :
    f.rangePiece.Balanced where
  length i := by
    have e : f.rangePiece.sub.rho = (f.tape 1).fiber.rk := f.rangePiece.rank_sub (.tape 1)
    rw [e]
    exact f.rk_app hx hy i
  clear w := (f.tape w).clear_range (hx.tape_neutral w) (hy.tape_neutral w)

theorem balanced_kerPiece (hx : X.Pre V) (hy : Y.Pre V) :
    f.kerPiece.Balanced where
  length i := by
    have e : f.kerPiece.sub.rho = X.rho - (f.tape 1).fiber.rk :=
      (f.kerPiece.rank_sub (.tape 1)).trans (f.tape 1).fiber.len_ker_eq_sub
    rw [kerPiece_cut, Obj.Hom.len_ker_eq_sub, f.rk_app hx hy, e, sub_mul]
    exact congrArg (· - _) (hx.rank i)
  clear w := (f.tape w).clear_ker (hx.tape_neutral w) (hy.tape_neutral w)

variable [SharpAPI] [RFUnique] [A.Ambient]

theorem strict_app (hx : X.Full V) (hy : Y.Full V) (i : RV) : (f.app i).IsStrict := by
  have hk := (f.balanced_kerPiece hx.toPre hy.toPre).full_sub hx
  have hr := (f.balanced_rangePiece hx.toPre hy.toPre).full_sub hy
  have e : f.rangePiece.sub.rho + f.kerPiece.sub.rho = X.rho :=
    (congrArg₂ (· + ·) (f.rangePiece.rank_sub (.tape 1)) (f.kerPiece.rank_sub (.tape 1))).trans
      (f.tape 1).fiber.rk_add_len_ker
  rw [(f.app i).isStrict_iff, ← kerPiece_cut, ← rangePiece_cut,
    ← f.kerPiece.mass_sub, ← f.rangePiece.mass_sub,
    hx.mass_tariff, hk.mass_tariff, hr.mass_tariff,
    ← e, mul_add, add_comm]

end Hom

variable [SlotAPI] [SharpAPI] [RFUnique] [A.Ambient]

theorem kernelClosed_full : KernelClosed (fun X => X.Full V) where
  kernel hx hy f :=
    ⟨_, (f.balanced_kerPiece hx.toPre hy.toPre).full_sub hx,
      f.kerPiece.incl, f.lexact_kerPiece, f.lexact_kerPiece_fiber⟩
  cokernel hx hy f :=
    ⟨_, (f.balanced_rangePiece hx.toPre hy.toPre).full_quot hy,
      f.rangePiece.proj, fun i => f.rexact_rangePiece i (f.strict_app hx hy i),
      f.rexact_rangePiece_fiber⟩

end BDiag

theorem rfClosed [SlotAPI] [SharpAPI] [RFUnique] : RFClosed where
  rfExact _ _ _ := {
    closed V := {
      ker := BDiag.kernelClosed_full
      detect := V.detect _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      prod := BDiag.full_prod
      pi := BDiag.full_pi
    }
  }

end OAI.NumberTheory.BSD
