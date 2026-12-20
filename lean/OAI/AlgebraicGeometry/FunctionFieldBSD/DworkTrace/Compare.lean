module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Window

/-!
# Ghost propagation across windows

The scaled trace congruence implies approximate polynomial
cross-multiplication between determinant ratio and L-function.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

def Match (L : PolyFrac ℚ_[p]) (V : Coefs p I) (M n : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → Prec n
    (((p:ℚ_[p])^d-1) * ((winMat V M ^ d).trace : ℚ_[p]) - (p:ℚ_[p])^d * L.ghost d)

variable {V : Coefs p I} {L : PolyFrac ℚ_[p]} {M N n : ℕ}

private def ratio (L : PolyFrac ℚ_[p]) (V : Coefs p I) (M N : ℕ) :=
  PolyFrac.det (fro V M (p:ℚ_[p])⁻¹) * (PolyFrac.det (fro V N 1))⁻¹ * L⁻¹

private lemma trace (V : Coefs p I) (M d : ℕ) (u : ℚ_[p]) :
    (fro V M u ^ d).trace = u^d * ((winMat V M ^ d).trace : ℚ_[p]) := by
  rw [fro, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, ← RingHom.mapMatrix_apply, ← map_pow]
  exact congrArg (fun a : ℚ_[p] => u ^ d * a)
    (map_sum PadicInt.Coe.ringHom (fun i => (winMat V M ^ d) i i) Finset.univ).symm

private lemma ghost (h : Match L V M n) (k : Match L V N n) (d : ℕ) :
    Prec ((n:ℤ)-d) ((ratio L V M N).ghost d) := by
  rcases d.eq_zero_or_pos with rfl|pos
  · rw [PolyFrac.ghost_zero]; exact Prec.zero
  have q := Prec.prime.pow (p:=p) d
  have nz : (p:ℚ_[p])^d ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have v : Prec (d*1) (((p:ℚ_[p])^d-1) - (-1)) := by simpa using q
  obtain ⟨nz',v'⟩ := v.unchanged (neg_ne_zero.mpr one_ne_zero)
    (by rw [Prec.val_neg,Padic.valuation_one]; omega)
  refine Prec.cancel (n:=(n:ℤ)) ?_ (mul_ne_zero nz nz') ?_
  · rw [ratio,PolyFrac.ghost_mul,PolyFrac.ghost_mul,PolyFrac.ghost_inv,PolyFrac.ghost_inv,
        PolyFrac.ghost_det _ pos,PolyFrac.ghost_det _ pos,trace,trace,one_pow,inv_pow]
    convert (q.mul (k d pos)).weaken (show (n:ℤ) ≤ _ by omega) |>.sub (h d pos) using 1
    field_simp; ring
  · rw [Padic.valuation_mul nz nz', v', Prec.val_neg,Padic.valuation_one,
        Padic.valuation_pow,Padic.valuation_p]; omega

lemma inv_prime : Prec (-1) (p:ℚ_[p])⁻¹ :=
  fun _ => by rw [Padic.valuation_inv,Padic.valuation_p]

lemma cross (h : Match L V M n) (k : Match L V N n)
    {c : ℕ} (hd : Dagger V c)
    {e : ℤ} (num : Bound e L.num) (den : Bound e L.den) {x : ℚ_[p]} (hx : Prec 0 x) :
    Prec (floorCost I (c+1) + e + ((n/3 : ℕ):ℤ))
      ((fred V M (p:ℚ_[p])⁻¹).eval x * L.den.eval x -
       (fred V N 1).eval x * L.num.eval x) := by
  have a : (ratio L V M N).num = fred V M (p:ℚ_[p])⁻¹ * L.den := by
    simp [ratio,PolyFrac.det,PolyFrac.ofPoly,fred]
  have b : (ratio L V M N).den = fred V N 1 * L.num := by
    simp [ratio,PolyFrac.det,PolyFrac.ofPoly,fred]
  rw [← eval_mul, ← eval_mul, ← a, ← b]
  refine integrate _ _ _ ?_ ?_ (fun j => (ghost h k j).weaken (by omega)) hx
  · rw [a]; exact (fred_bound hd inv_prime M).mul den
  · rw [b]; exact (fred_bound hd (Prec.one.weaken (by decide)) N).mul num

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
