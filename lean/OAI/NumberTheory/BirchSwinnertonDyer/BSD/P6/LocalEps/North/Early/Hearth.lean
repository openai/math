module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Money
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ZLattice.Transport

/-!
# Calibration on the positive progression
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Module _root_.CategoryTheory CategoryTheory Common Common.Hodge Brand
open scoped BSD.ModuleTop

variable {p : Nat.Primes} {V : Hue p}

private lemma mates_unique
    (L M : V.V.ZLattice p) (hL : V.c.Mates L) (hM : V.c.Mates M) (x : V.Frame) :
    M.tau x = L.tau x := by
  let e := hL.chart.trans hM.chart.symm
  have eq (v) : M.inc (e v) = L.inc v := by
    apply V.c.b.equivFun.injective
    ext i
    rw [← hM.chart_apply, ← hL.chart_apply]
    unfold e
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  let d : L.T ≅ M.T := CRep.isoOfRepEquiv (.ofLinearEquiv e (by
    intro g v
    apply M.injective
    rw [eq, L.inc.comm, M.inc.comm, eq]))
  rw [← L.tau_isomorphic M (Iso.refl _) d eq x]
  congr 1
  ext i
  rw [Basis.map_apply, CRep.h1Congr_apply, Iso.refl_hom, CRep.Hom.H1_id]
  rfl

/-- Formula for the local-index correction at a target. -/
private def cash (V : Hue p)
    (L : V.V.ZLattice p) (x : V.Frame) (n f : ℤ) : ℤ :=
  L.tau x - delta V.V 1 + Padic.valuation (step p n) + n*f

private lemma toll_step (n : ℤ) (hn : 0 ≤ n) (t : ℕ) :
    toll p t (wt n) =
      Padic.valuation (step p (n+t)) - Padic.valuation (step p n) := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [← Nat.cast_add, step_pos, step_pos]
  have nz (j : ℕ) : (j.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [fact, fact, Padic.valuation_mul (nz _) (nz _), Padic.valuation_mul (nz _) (nz _),
    show wt ↑n = fun i => ((n+i.val : ℕ) : ℤ) by ext; simp [wt, add_comm],
    toll_nat, Fin.sum_univ_two]
  simp [add_right_comm n 1 t]
  ring

private lemma string (S : Slope p) (W : Hue p)
    (n m f : ℤ) (hn : 0 ≤ n) (t : ℕ) (ht : 1 ≤ t) (hm : n + t = m)
    (e : V.atT t = W)
    (L : V.V.ZLattice p) (hL : V.c.Mates L) (x : V.Frame) (hx : V.BK n x)
    (M : W.V.ZLattice p) (hM : W.c.Mates M) (y : W.Frame) (hy : W.BK m y)
    (hv : IsDR (base p) V.V) (hr : Regular V.V 1) (hr' : Regular W.V 1)
    (hf : S.s W.V = f) :
    cash V L x n f = cash W M y m f := by
  subst W m
  unfold cash
  rw [mates_unique (V:=V.atT t) (L.tateTwist t) M hL hM]
  rw [Hue.BK, show wt (n+t) = fun i => wt n i + t by ext; simp [wt, add_assoc]] at hy
  have e := S.tone V.V t L _ _ _ _ hv hx hy (fun _ => by unfold wt; omega) ht hr hr'
  erw [hf, toll_step n hn] at e
  apply Int.cast_injective (α:=ℝ)
  push_cast at *
  linear_combination -e

variable (A : Accounts V) (x : V.Frames) (f : ℤ)
    (L : V.V.ZLattice p) (hL : V.c.Mates L)
    (h : V.Nice)
include hL h

private lemma get {b : Branch p} (n : Target b)
    (ne : (A.wire b).origin n n.property.1 (x.x n n.property.2) ≠ 0) :
    Padic.valuation ((A.wire b).y x f n) =
      cash (V.atT n) (L.tateTwist n) (x.x n n.property.2) n f := by
  have reg := h.reg n n.property.2
  have nz := ratio_ne _ reg
  have e := A.calibrate L hL b n n.property.1 (x.x n n.property.2)
  rw [pitch_padic] at e
  rw [Wire.y, Padic.valuation_mul
      (mul_ne_zero (mul_ne_zero ne nz) (step_ne _ _))
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero)),
    Padic.valuation_mul (mul_ne_zero ne nz) (step_ne _ _), Padic.valuation_mul ne nz,
    Int.cast_injective e, Padic.valuation_zpow, Padic.valuation_p, ratio,
    div_eq_mul_inv, Padic.valuation_mul reg.2 (inv_ne_zero reg.1), Padic.valuation_inv, cash, delta]
  ring

variable (S : Slope p) (hf : ∀ n : ℤ, 2 ≤ n → S.s (V.atT n).V = f)
    (d : Branch p → (Λ p)ˣ) (pair : Kiss A.wire x d)
include pair

private lemma get_pos {b : Branch p} (n : Target b) (hn : 2 ≤ n.val) :
    Padic.valuation ((A.wire b).y x f n) =
      cash (V.atT n) (L.tateTwist n) (x.x n n.property.2) n f := by
  refine get _ _ _ _ hL h _ ?_
  intro hz
  simpa [Wire.y, hz] using pair b n hn

include hf

lemma calibrated : Steps A.wire x f := by
  intro b c _
  obtain ⟨n,_,hn,_⟩ := Target.two b
  obtain ⟨j,hj,ht⟩ := exists_on c n
  let m : Target c := ⟨j,hj,.inl (by omega)⟩
  have ht : n.val < m.val := ht
  have hm : 2 ≤ m.val := by omega
  refine ⟨n,m,hn,ht,?_⟩
  rw [get_pos A x f L hL h d pair n hn, get_pos A x f L hL h d pair m hm]
  have e : n.val + (m.val-n.val).toNat = m.val := by omega
  exact string (V := V.atT n) S (V.atT m) _ _ _ (by omega) _ (by omega) e (by rw [Hue.atT_atT, e])
    (L.tateTwist n) hL _ (x.bk n n.property.2)
    (L.tateTwist m) hL _ (x.bk m m.property.2) (h.dr_atT n)
    (h.reg _ n.property.2) (h.reg _ m.property.2) (hf _ hm)

omit hf

/-- Vanishing correction, given the integral frames and pairing input. -/
theorem accurate (u : Branch p → (Λ p)ˣ)
    (matchY : ∀ b n, (A.wire b).y x f n = ev p n (u b))
    (n : ℤ) (hn : 2 ≤ n) :
    (L.tateTwist n).tau (x.x n (.inl hn)) - delta (V.atT n).V 1 +
      Padic.valuation (step p n) + n*f = 0 := by
  let b : Branch p := n
  let j : Target b := ⟨n,rfl,.inl hn⟩
  refine (get_pos A x f L hL h d pair j hn).symm.trans ?_
  rw [matchY]
  apply Int.cast_injective (α := ℝ)
  rw [← pitch_padic, pitch, norm_ev _ _ (u b).isUnit]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Early
