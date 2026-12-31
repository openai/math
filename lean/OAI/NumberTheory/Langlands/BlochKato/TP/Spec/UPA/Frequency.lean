module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Reduced
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Gaps, quadratic silence and bounded frequency
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

variable {X : Type} [CommRing X] {B : Spectrum X} {x y : X} {a : ℝ}

theorem zero_low (B : Spectrum X) (a) : B.Below a 0 := map_zero _

theorem add_low (hx : B.Below a x) (hy : B.Below a y) : B.Below a (x+y) := by
  rw [Spectrum.Below,map_add,hx.eq,hy.eq]

theorem sub_low (hx : B.Below a x) (hy : B.Below a y) : B.Below a (x-y) := by
  rw [Spectrum.Below,map_sub,hx.eq,hy.eq]

/-- Bounded frequency. -/
@[expose] def Bounded (B : Spectrum X) (x : X) : Prop :=
  ∃ a, 0 < a ∧ B.Below a x

theorem Bounded.sub (hx : Bounded B x) (hy : Bounded B y) : Bounded B (x-y) := by
  obtain ⟨a,pos,hx⟩ := hx
  obtain ⟨b,_,hy⟩ := hy
  exact ⟨max a b,pos.trans_le (le_max_left _ _),
    sub_low (hx.mono (le_max_left ..)) (hy.mono (le_max_right ..))⟩

private theorem outrun (red : ∀ x : X, x*x=0 → x=0)
    (hx : Bounded B x) {h l : X} {c : ℝ} (hc : c < a)
    (fast : B.Above a h) (slow : B.Below c l) (e : h*x = l*x) : h*x=0 := by
  obtain ⟨R,_,hx⟩ := hx
  have hi (n : ℕ) : B.Above (n*a) (h^n*x) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using B.above_zero _
    | succ n ih =>
      rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact fast.mul ih
  have lo (n : ℕ) : B.Below (R+n*c) (h^n*x) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ,mul_assoc,e,mul_left_comm,Nat.cast_succ,
        add_mul,one_mul,← add_assoc,add_comm]
      exact slow.mul ih
  obtain ⟨n,hn⟩ := exists_nat_gt (R/(a-c))
  rw [div_lt_iff₀ (sub_pos.mpr hc),mul_sub] at hn
  exact reduced_cancel red (((lo n).mono (by linarith only [hn])).eq.symm.trans (hi n).eq)

/-- Gap radius u around b. -/
@[expose] def EmptyGap (B : Spectrum X) (b u : ℝ) (x : X) : Prop :=
  B.cut (b+u) x = B.cut (b-u) x

variable {b u : ℝ}

theorem EmptyGap.eq (hx : EmptyGap B b u x) (hu : 0 < u) :
    B.cut b x = B.cut (b+u) x := by
  rw [← B.cut_cut_left (show b ≤ b+u by linarith),hx,
    B.cut_cut_right (show b-u ≤ b by linarith)]

theorem EmptyGap.low (hx : EmptyGap B b u x) (hu : 0 < u) :
    B.Below (b-u) (B.cut b x) := by
  rw [hx.eq hu, hx]; exact B.below_cut ..

theorem EmptyGap.clear (hx : EmptyGap B b u x) (hu : 0 < u) (hy : B.Below u y) :
    B.cut b (y*x) = y*B.cut b x := by
  rw [← B.cut_mul_cut]
  exact ((hy.mul (hx.low hu)).mono (by linarith)).eq

theorem EmptyGap.silent (red : ∀ x : X, x*x=0 → x=0)
    (hx : EmptyGap B b u x) (hu : 0 < u)
    (bound : Bounded B x) (hy : B.Below (b-u) y) (e : x*x=y*x) :
    B.cut b x = x := by
  let h := x-B.cut b x
  have lo := hx.low hu
  have hi : B.Above b h := B.above_sub_cut ..
  have zero : h*x=0 :=
    outrun red bound (sub_lt_self _ hu) hi (sub_low hy lo)
      (by rw [sub_mul,e,sub_mul])
  have bh : Bounded B h := by
    have p := zero_lt_one (α := ℝ)
    exact bound.sub ⟨max 1 _,p.trans_le (le_max_left _ _),lo.mono (le_max_right ..)⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  apply red h
  apply outrun red bh (sub_lt_self _ hu) hi (sub_low (zero_low _ _) lo)
  unfold h at *
  rw [sub_mul,mul_comm x,zero,sub_mul,zero_mul]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
