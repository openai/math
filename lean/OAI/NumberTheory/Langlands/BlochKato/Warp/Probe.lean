module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Bell
public import OAI.NumberTheory.Langlands.BlochKato.Warp.Scale
public import OAI.NumberTheory.Langlands.Degree.EnergyGuard
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# One pair of grids under scrutiny
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open Probability.Langlands

open _root_.MeasureTheory

variable {n m : ℕ} {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
  (D : Degree M) (A : FlagChain M n) (B : FlagChain M m)

abbrev marginal (i) := (D.slice' (A.le i)).hn.law

abbrev product (k : Fin n × Fin m) :=
  convolve (marginal D A k.1) (marginal D B k.2)

/-- Probe both grids with antitone nonpositive prices and a global cut.
The test of the degree plus both pairing bonuses fits under
calls of cellwise convolution, price-adjusted. -/
def Probe : Prop :=
  ∀ ⦃s t⦄, Antitone s → Antitone t → s ≤ 0 → t ≤ 0 →
    ∀ {x}, D x ≠ ⊥ → ∀ z,
      D.netR z x + (Score.ind x).pair (A.point s) + (Score.ind x).pair (B.point t)
      ≤ ∑ k, callPayoff (product D A B k) (z-s k.1-t k.2)

private theorem scale (s) (x : M) {L : ℝ} (h : 0 ≤ L) :
    (Score.ind x).pair (A.point fun i => L * s i) = L * (Score.ind x).pair (A.point s) := by
  erw [← Score.pair_scale _ _ h, Score.scale, A.map_point, max_eq_left h]
  rfl

variable {D A B}

/-- Multiply prices by a factor L and use strike Lw+z. Compare leading
coefficients; if equality, also compare residuals. -/
theorem Probe.separate (h : Probe D A B)
    {s t} (hs : Antitone s) (ht : Antitone t) (h₁ : s ≤ 0) (h₂ : t ≤ 0)
    {x} (hx : D x ≠ ⊥) (w z) :
    let a := (Score.ind x).pair (A.point s) + (Score.ind x).pair (B.point t) - w * rk x
    let v := product D A B
    let g (k : Fin n × Fin m) := s k.1 + t k.2 - w
    let c := ∑ k, max (g k) 0 * (v k).real Set.univ
    a ≤ c ∧ (a = c → D.netR z x ≤ ∑ k, residual (v k) z (g k)) := by
  intro a v g c
  refine expand (v := product D A B)
    (fun _ => first (Degree.hn_l1 _) (Degree.hn_l1 _)) ?_
  intro L hL
  have k := h (s := fun i => L * s i) (t := fun i => L * t i)
    (fun _ _ p => mul_le_mul_of_nonneg_left (hs p) hL.le)
    (fun _ _ p => mul_le_mul_of_nonneg_left (ht p) hL.le)
    (fun _ => mul_nonpos_of_nonneg_of_nonpos hL.le (h₁ _))
    (fun _ => mul_nonpos_of_nonneg_of_nonpos hL.le (h₂ _))
    hx (z+L*w)
  rw [scale _ _ _ hL.le, scale _ _ _ hL.le] at k
  refine Eq.trans_le ?_ (k.trans_eq ?_)
  · dsimp [a, Degree.netR]
    ring
  · refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    dsimp [g]; ring

theorem Probe.rank {x y}
    (h : Probe D (.two x) (.two y)) (hx : D (x ⊓ y) ≠ ⊥) :
    rk (x ⊓ y) ≤ rk x * rk y := by
  let s : Fin 2 → ℝ := fun i => if i = 0 then 0 else -1
  have hs : Antitone s := by
    intro i j le
    fin_cases i <;> fin_cases j <;> norm_num [s] at *
  have neg : s ≤ 0 := by intro i; fin_cases i <;> norm_num [s]
  have e (z : M) (hz : x ⊓ y ≤ z) : (Score.ind (x ⊓ y)).pair ((FlagChain.two z).point s) = 0 := by
    let Z := FlagChain.two z
    rw [pair_test Z (Z.slice_point hs) (k := 0) bot_le hz]
    simp [s, Fin.sum_univ_two, Z.rk_cut_cell, Z, hz]
  have k := (h.separate hs hs neg neg hx (-1) 0).1
  rw [e x inf_le_left, e y inf_le_right] at k
  norm_num [s, product, marginal, Fintype.sum_prod_type, Fin.sum_univ_two,
    FlagChain.rk_top_cell, FlagChain.mass] at k
  exact k

end OAI.NumberTheory.Langlands.BlochKato.Warp
