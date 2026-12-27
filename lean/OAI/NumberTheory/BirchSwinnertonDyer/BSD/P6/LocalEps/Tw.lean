module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cyclo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
public import Mathlib.NumberTheory.Padics.MahlerBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common

variable (p : Nat.Primes)

lemma powerLog_exists : Nonempty (PowerLog p) := by
  exact powerLog_exists_impl p

private def powerLog := Classical.choice (powerLog_exists p)

@[no_expose] def cycExp : Gp p → ℤ_[p] := (powerLog p).exp

@[fun_prop]
lemma continuous_cycExp : Continuous (cycExp p) := (powerLog p).cont

lemma cycExp_mul (g h) : cycExp p (g*h) = cycExp p g + cycExp p h :=
  (powerLog p).mul ..

lemma cycExp_gamma : cycExp p (gamma p) = 1 := (powerLog p).gamma_eq

lemma cycExp_zero_iff (g) : cycExp p g = 0 ↔ g ∈ H' p := (powerLog p).zero_iff ..

lemma cycExp_one : cycExp p 1 = 0 := (cycExp_zero_iff ..).mpr (H' p).one_mem

lemma cycExp_gamma_pow (n : ℕ) : cycExp p (gamma p ^ n) = n := by
  induction n with
  | zero => simp [cycExp_one]
  | succ n ih => rw [pow_succ, cycExp_mul, ih, cycExp_gamma, Nat.cast_succ]

lemma cycExp_surjective : Function.Surjective (cycExp p) := by
  intro z
  change z ∈ Set.range (cycExp p)
  exact PadicInt.denseRange_natCast.induction_on z (isCompact_range (continuous_cycExp p)).isClosed
    (fun n => ⟨_, cycExp_gamma_pow p n⟩)

lemma cyc_dense : Dense {g | ∃ (n : ℕ), ∃ h ∈ H' p, g = gamma p ^ n * h} := by
  let f : Gp p →* Multiplicative ℤ_[p] :=
    ⟨⟨cycExp p, cycExp_one p⟩, cycExp_mul p⟩
  refine (g_dense p f (continuous_cycExp p) (cycExp_surjective p)
    (U := (Set.range (Nat.cast : ℕ → ℤ_[p]))) PadicInt.denseRange_natCast).mono ?_
  rintro g ⟨n,hn⟩
  refine ⟨n,(gamma p ^ n)⁻¹ * g,?_,by group⟩
  rw [← cycExp_zero_iff, ← add_right_inj (n:ℤ_[p]), add_zero, ← cycExp_gamma_pow,
    ← cycExp_mul, mul_inv_cancel_left, cycExp_gamma_pow]
  exact hn.symm

variable {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]

def binPow (w : R) (a : ℤ_[p]) : R :=
  ∑' k : ℕ, (mahler k a : ℚ_[p]) • w^k

omit [IsUltrametricDist R] [CompleteSpace R] in
lemma binPow_nat (w : R) (n : ℕ) : binPow p w n = (1+w)^n := by
  rw [binPow, tsum_eq_sum (s:= Finset.range (n+1)), add_comm _ w, add_pow]
  · simp [mahler_natCast_eq, Algebra.smul_def, mul_comm]
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [mahler_natCast_eq, Nat.choose_eq_zero_of_lt (show n < k by omega)]

omit [IsUltrametricDist R] in
lemma continuous_binPow {w : R} (hw : ‖w‖ < 1) : Continuous (binPow p w) := by
  apply continuous_tsum (fun k => by fun_prop)
    (summable_norm_geometric_of_norm_lt_one hw)
  intro k a
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mahler k a).property

def tw (w : R) (g : Gp p) := binPow p w (cycExp p g)

section
omit [IsUltrametricDist R] [IsUltrametricDist S]
variable {w : R}

lemma tw_mul (hw : ‖w‖ < 1) (g h : Gp p) : tw p w (g*h) = tw p w g * tw p w h := by
  unfold tw
  rw [cycExp_mul]
  generalize cycExp p g = x, cycExp p h = y
  have := continuous_binPow p hw
  refine PadicInt.denseRange_natCast.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro m
  refine PadicInt.denseRange_natCast.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro n
  rw [← Nat.cast_add, binPow_nat, binPow_nat, binPow_nat, pow_add]

omit [CompleteSpace R] in
lemma tw_gamma (w : R) : tw p w (gamma p) = 1+w := by
  rw [tw, cycExp_gamma, ← Nat.cast_one, binPow_nat, pow_one]

omit [CompleteSpace R] in
lemma tw_H' (w : R) {g : Gp p} (hg : g ∈ H' p) : tw p w g = 1 := by
  rw [tw, (cycExp_zero_iff p g).mpr hg, ← Nat.cast_zero, binPow_nat, pow_zero]

lemma continuous_tw (hw : ‖w‖ < 1) : Continuous (tw p w) :=
  (continuous_binPow p hw).comp (continuous_cycExp p)

lemma tw_zero (g : Gp p) : tw p (0:R) g = 1 := by
  unfold tw
  refine PadicInt.denseRange_natCast.induction_on (cycExp p g)
    (isClosed_eq (continuous_binPow p (w:=(0:R)) (by simp)) continuous_const) ?_
  simp [binPow_nat]

lemma tw_map (hw : ‖w‖ < 1) (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    (h : ‖σ w‖ < 1) (g) : σ (tw p w g) = tw p (σ w) g := by
  unfold tw
  refine PadicInt.denseRange_natCast.induction_on (cycExp p g)
    (isClosed_eq (hσ.comp (continuous_binPow p hw)) (continuous_binPow p h)) ?_
  simp [binPow_nat]

end

lemma norm_tw_mul (w : R) (hw : ‖w‖ < 1) (g) (z : R) :
    ‖tw p w g * z‖ = ‖z‖ := by
  unfold tw
  refine PadicInt.denseRange_natCast.induction_on (cycExp p g)
    (isClosed_eq ((continuous_binPow p hw).mul continuous_const).norm continuous_const) ?_
  intro n
  rw [binPow_nat]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← ih]
    generalize (1+w)^n*z = y
    by_cases hy : y = 0
    · simp [hy]
    rw [add_mul, one_mul]
    have h : ‖w*y‖ < ‖y‖ := (norm_mul_le ..).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy) hw)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

namespace Coord

variable {p} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

omit [CompleteSpace R] [IsModuleTopology ℚ_[p] V] [IsUltrametricDist R] in
lemma etAct_smul (c : Coord V) (g) (a : R) (x : c.ι → R) :
    c.etAct g (a • x) = a • c.etAct g x := by
  ext
  simp only [etAct_apply, Pi.smul_apply, Finset.smul_sum]
  simp only [smul_comm a]

/-- Étale family on coefficient coordinates. -/
abbrev et (c : Coord V) (w : R) (hw : ‖w‖ < 1) : CRep R (Gp p) where
  V := c.ι → R
  ρ := {
    toFun := fun g => {
      toFun := fun x => tw p w g • c.etAct g x
      map_add' := by intros; rw [map_add, smul_add]
      map_smul' := by intros; rw [etAct_smul, smul_comm]; rfl
    }
    map_one' := by
      ext x
      simp [tw_H' _ _ ((H' p).one_mem), etAct_one]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      change tw p w _ • c.etAct _ x = tw p w g • c.etAct _ (tw p w h • c.etAct _ x)
      rw [tw_mul p hw, etAct_mul, etAct_smul, mul_smul]
  }
  cont := ((continuous_tw p hw).comp continuous_fst).smul (c.continuous_etAct')

lemma et_ρ (c : Coord V) (w : R) (hw : ‖w‖ < 1) (g) (x : c.ι → R) :
    (c.et w hw).ρ g x = tw p w g • c.etAct g x := rfl

lemma norm_et_ρ (c : Coord V) (hc : c.Integral) (w : R) (hw : ‖w‖ < 1) (g)
    (x : c.ι → R) : ‖((c.et w hw).ρ g x : c.ι → R)‖ = ‖x‖ := by
  rw [et_ρ]
  refine Eq.trans ?_ (norm_etAct c hc g x)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_tw_mul p w hw]
    exact norm_le_pi_norm _ i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [← norm_tw_mul p w hw g]
    exact norm_le_pi_norm (tw p w g • c.etAct g x) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
