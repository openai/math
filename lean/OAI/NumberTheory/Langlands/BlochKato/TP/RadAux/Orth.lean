module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import Mathlib.RingTheory.Nilpotent.Defs
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy
import Mathlib.Tactic.Linarith

/-!
# Packet orthogonality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace RadAux

variable {R : Type} [CommRing R] {P : Spectrum R} {x y : R} {r t : ℝ}

theorem above_pow (hx : P.Above t x) {n : ℕ} (hn : 0 < n) : P.Above (n*t) (x^n) := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem below_pow (hx : P.Below t x) {n : ℕ} (hn : 0 < n) : P.Below (n*t) (x^n) := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

variable [IsReduced R]

theorem orth_mem (hy : P.Below r y) (h : x*y = 0)
    {u : ℝ} (ht : t ≤ u) (hne : t < u) (gap : P.cut u x = P.cut t x) :
    P.cut t x * y = 0 := by
  let c := P.cut t x
  have low : P.Below t c := P.below_cut ..
  have high : P.Above u (c-x) := by
    rw [Spectrum.Above, map_sub, gap, (low.mono ht).eq, sub_eq_zero]
  have ee : c*y = (c-x)*y := by rw [sub_mul,h,sub_zero]
  have eq (n : ℕ) : c^n*y = (c-x)^n*y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_assoc, ih, mul_left_comm c, ee, ← mul_assoc]
  obtain ⟨n,hn⟩ := exists_nat_gt (r/(u-t))
  have m := Nat.succ_pos n
  have hl := (below_pow low m).mul hy
  have hb := (above_pow high m).mul_right y
  rw [← eq] at hb
  have f : c^(n+1)*y = 0 := by
    have k : (↑(n+1 : ℕ) : ℝ)*t + r ≤ (↑(n+1 : ℕ) : ℝ)*u := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith [(div_lt_iff₀ (sub_pos.mpr hne)).mp hn]
    exact (hl.mono k).eq.symm.trans hb.eq
  exact (pow_eq_zero_iff m.ne').mp (by rw [mul_pow, pow_succ' y, ← mul_assoc,f,zero_mul])

variable {U : Type} [AddCommGroup U] [Lattice U]
variable {B : Budget R U} {E : Point} [Module E.R R] [B.toSpectrum.Resonates E]
variable {p : U} (hx : x ∈ B.box p) (hy : B.Below r y) (h : x*y = 0)

include hx hy h

private theorem cost (J : Band) (g : J.lo < J.hi) :
    E.h ({B.cut J.lo x * y} : Set R) {0} ≤ E.size (B.wire J p) := by
  apply E.h_le.mpr
  rintro z rfl
  refine le_trans ?_ (E.le_h (A := (B.wire J p : Set R)) (B.slice_mem_wire J hx) _)
  refine E.valid.anti fun m hm => ?_
  change m • B.slice J x = 0 at hm
  rw [← B.equiv_slice, Spectrum.slice_apply, sub_eq_zero] at hm
  change m • (B.cut J.lo x * y) = 0
  rw [B.smul_mul, ← B.equiv_cut]
  exact orth_mem (r := r) (by rw [Spectrum.Below,B.equiv_cut,hy.eq])
    (by rw [← B.smul_mul,h,smul_zero]) g.le g hm

theorem orth [Module ℝ U] [B.FiniteLength E] (hr : B.Radial E) (t : ℝ) :
    B.cut t x * y = 0 := by
  rcases le_or_gt t 0 with ht|ht
  · rw [B.cut_nonpos ht, zero_mul]
  let I : Band := ⟨t,t+1,ht.le,by linarith,by linarith⟩
  obtain ⟨c,hc,hI⟩ := hr.shrink (I := I) ht p
  refine (B.stone E).reflect (A := {B.cut t x * y})
    (Point.compact_singleton (fun m => smul_zero m)) ?_ rfl
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add ?_) bot_le
  intro ε hε _
  let d := min ((ε:ℝ)/c) 1
  have hd : 0 < d := by unfold d; positivity
  let J : Band := ⟨t,t+d,ht.le,by linarith,by linarith⟩
  refine (cost hx hy h J (show t < t+d by linarith)).trans ?_
  have hj : J ≤ I := ⟨le_rfl,add_le_add le_rfl (min_le_right ..)⟩
  have span : J.span = d := by simp [Band.span,J]
  rw [(B.wire_tidy E (show J.Pos from ht) p).size_ofReal, zero_add,
    ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((hI J hj).trans ?_)
  rw [span,mul_comm]
  exact (le_div_iff₀ hc).mp (min_le_left ..)

end RadAux
end OAI.NumberTheory.Langlands.BlochKato.TP
