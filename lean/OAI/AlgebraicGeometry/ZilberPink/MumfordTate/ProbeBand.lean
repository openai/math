module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.DyadicStep

/-!
# The palette-probe band
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

open Nonstandard Availability

open Grid

variable [M : World] [Arith M] [BandRules M]

structure ProbeInterval (k : ★ℝ) (r : ★ℕ) (c T L : ℕ) where
  J : Band
  K : Band
  H : Band
  shift : ★ℤ
  eq : shift = ((c : ★ℤ) - (T : ★ℤ)) * (r : ★ℤ)
  len : J.len = (T : ★ℕ) * r + r
  lenK : K.len = r
  lenH : H.len = r
  low : K ≤ J
  high : H ≤ J
  lo : J.lo = K.lo
  hi : H.hi = J.hi
  valid : Valid k J
  lim : Limited (level (sLog k) shift)
  width : K.left (sLog k) < K.right (sLog k)
  catch_bound : K.right (sLog k) ≤ -(L : ★ℝ)
  send_bound : (L : ★ℝ) ≤ (H.shift shift).left (sLog k)

def apart (D L : ℕ) := D * (L+1+L)

lemma pane {D : ℕ} {r : ★ℕ} {k} (p : DyadicStep D r k) (T L : ℕ) :
    Nonempty (ProbeInterval k r (apart D L) T L) := by
  let x := (r : ★ℤ)
  let a : ★ℤ := -(((L+1 : ℕ) : ★ℤ)*((D : ★ℤ)*x))
  let b := a + (T : ★ℤ)*x
  let c := apart D L
  have px : 0 ≤ x := by
    simpa only [x, coeNZ, _root_.map_zero] using NumFacts.monoNZ.monotone (show 0 ≤ r from zero_le)
  have ab : a ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) px)
  obtain ⟨J,s,t⟩ := Band.exists_mk (ab.trans (show b ≤ b + x from le_add_of_nonneg_right px))
  obtain ⟨K,u,v⟩ := Band.exists_mk (le_add_of_nonneg_right (a:=a) px)
  obtain ⟨H,g,h⟩ := Band.exists_mk (le_add_of_nonneg_right (a:=b) px)
  let F := level (sLog k)
  have step (n : ℕ) (z) : F (n * z) = n * F z := by
    simp only [← nsmul_eq_mul, map_nsmul]
  have sa : F a = -(L+1 : ★ℝ) := by
    unfold a
    rw [_root_.map_neg,step,p.beat,mul_one,Nat.cast_add,Nat.cast_one]
  refine ⟨J,K,H,_, rfl, ?_,?_,?_, Band.le_iff.mpr ?_, Band.le_iff.mpr ?_,
    s.trans u.symm, h.trans t.symm, ?_, ?_, ?_, ?_, ?_⟩
  · apply NumFacts.monoNZ.injective
    rw [Band.len_int,s,t,coeNZ,_root_.map_add,_root_.map_mul,map_natCast]
    change a + (T : ★ℤ) * x + x - a = (T : ★ℤ)*x + x
    abel
  · apply NumFacts.monoNZ.injective
    change (K.len : ★ℤ) = x
    rw [K.len_int,u,v]; abel
  · apply NumFacts.monoNZ.injective
    change (H.len : ★ℤ) = x
    rw [H.len_int,g,h]; abel
  · rw [s,u,v,t]; exact ⟨le_rfl,by gcongr⟩
  · rw [s,g,h,t]; exact ⟨ab,le_rfl⟩
  · have la : Limited (F a) := sa.symm ▸ ((Limited.natCast _).add Limited.one).neg
    change Limited (F J.lo) ∧ Limited (F J.hi)
    rw [s,t]; unfold b
    rw [_root_.map_add,_root_.map_add,step]
    exact ⟨la,(la.add ((Limited.natCast _).mul p.limited)).add p.limited⟩
  · simpa using p.ticks ((c:ℤ)-T)
  · rw [Band.left,Band.right,u,v,_root_.map_add]
    exact lt_add_of_pos_right _ p.tick_pos
  · rw [Band.right,v,_root_.map_add,sa]; linarith [show F x ≤ 1 from p.tick_le]
  · rw [Band.left_shift, Band.left,g]
    unfold b; rw [sub_mul,_root_.map_sub,_root_.map_add, sa]
    have e : F ((apart D L : ★ℤ) * x) = (L:★ℝ)+1+L := by
      rw [apart, mul_comm D, Nat.cast_mul, mul_assoc, step, p.beat,mul_one]
      simp
    rw [e]; linarith

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
