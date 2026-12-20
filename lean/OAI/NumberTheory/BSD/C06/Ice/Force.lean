module

public import OAI.NumberTheory.BSD.C06.Ice.BarForce
import OAI.NumberTheory.BSD.C06.Poly.Nonneg
import OAI.NumberTheory.BSD.C06.Poly.Calc
import OAI.NumberTheory.BSD.C13.CashRat

/-!
Quadratic coefficient lower bound from one large-width value estimate.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Ice.Test
open Pair EP
open scoped ComplexOrder BSD.CashRat

variable {ι : Type} [Fintype ι] (T : Test ι)

@[expose] public def diff (P : Poly) := (u T.v * u T.w) • P

omit [Fintype ι] in
private lemma interp (P : Poly) :
    P (T.path N) = (N : ℝ) * P (T.path 1) - (N-1 : ℝ) * P (T.path 0) +
      (N : ℝ) * (N-1 : ℝ) * (T.t : ℝ)^2 * T.diff P (T.path 0) := by
  rw [T.path_eq, T.path_eq 1, diff, mul_smul (u T.v)]
  simp only [Poly.add_smul_outer _ T.w_sq, Poly.add_smul_outer _ T.v_sq,
    Rat.cast_natCast, Rat.cast_one]
  cash only

variable [DecidableEq ι]

private lemma signal_le :
    (1 + 4 * (T.δ : ℝ)) ^ T.f.pair.card *
      signal T.δ T.f.pair (T.aa 20) (T.bb 160) ≤ T.scale * (20*160)^2 := by
  have eq : idle T.δ (T.f.pairᶜ) (T.aa 20) (T.bb 160) = T.free := by
    unfold free idle
    rw [show T.f.pairᶜ = T.f.rest from T.f.rest_eq.symm]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [aa, bb, T.f.edit_off (T.f.mem_rest.mp hi), T.f.edit_off (T.f.mem_rest.mp hi)]
  have co : (1 + 4 * (T.δ : ℝ))^2 ≤ 4 := by cash [T.small.1, T.small.2]
  rw [T.f.card_pair, signal, eq, busy, T.f.prod_pair, aa, bb]
  simp only [Focus.edit_i, Focus.edit_j]
  cash only [co, T.t_pos, T.free_pos] unfold [scale]

variable {P Q : Poly}

private lemma one (hP : DiagLaw T.S T.δ T.f.pair P) :
    P (T.path 1) ≤ T.scale * (20*160)^2 :=
  ((hP.nonneg T.ready_base).le (T.base_le_path (by norm_num))
    (T.path_le_diag (by norm_num) le_rfl)).trans <|
      (hP.high (T.ready (by norm_num) (by norm_num))).trans T.signal_le

public lemma pos_path (hP : DiagLaw T.S T.δ T.f.pair P) :
    0 ≤ P (T.path N) :=
  (hP.nonneg T.ready_base).eval (T.base_le_path (Nat.cast_nonneg _))

public lemma derivative (hP : DiagLaw T.S T.δ T.f.pair P)
    (hQ : DiagLaw T.S T.δ T.f.pair Q)
    (hl : T.scale * (10^9 * N / 16) ≤ P (T.path N) + Q (T.path N)) :
    T.free / 10^12 ≤ T.diff (P + Q) T.target := by
  have nn := (hP.nonneg T.ready_base).add (hQ.nonneg T.ready_base)
  have hb := T.base_le_path (le_refl 0)
  have hd : (T.diff (P + Q)).Nonneg (T.S.diag (T.aa 16) (T.bb 16)) := by
    rw [diff, mul_smul]
    exact (nn.u _).u _
  refine le_trans ?_ (hd.le hb T.path_le_target)
  refine T.force (nn.eval hb) ?_ ?_ (T.interp _)
  · rw [Poly.add_apply]
    exact add_le_add (T.one hP) (T.one hQ)
  · rw [Poly.add_apply]; exact hl

end OAI.NumberTheory.BSD.C06.Ice.Test
