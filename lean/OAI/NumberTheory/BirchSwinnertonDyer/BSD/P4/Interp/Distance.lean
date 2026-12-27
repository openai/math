module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation

/-!
Readings agreeing in norm with radical jet expansion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2

open Real (exp)
variable {T : Tower} {U S : DivTable T} {n : ℕ+} {w : ℚ} {k M : ℕ} {r L : ℝ}

namespace DivTable

abbrev reach (U : DivTable T) (w : ℚ) (k : ℕ) (r : ℝ) (a : U.Index n) : ℕ :=
  ⌊k * (U.depth w a * r)⌋₊

lemma reach_le (hw : 0 < w) (hr : 1 ≤ r) (a : U.Index n) :
    (U.reach w k r a : ℝ) ≤ k * (U.depth w a * r) :=
  Nat.floor_le (mul_nonneg (by positivity) (mul_nonneg (U.depth_pos hw _).le
    (one_pos.trans_le hr).le))

end DivTable

namespace Propagation.Reading

variable {σ : Emb} {R : Reading S U} {K : ℝ}

def Agrees (R : Reading S U) (σ : Emb) : Prop :=
  ∀ {n : ℕ+} {w : ℚ} {k : ℕ} (a : U.Index n) (z : S.Col n w k → ℂ) (j : ℕ),
    ‖(R.read a z).coeff j‖ = ‖(a.read S σ z).coeff j‖

open DivTable

lemma Agrees.norm (h : R.Agrees σ) (a : U.Index n) (r : ℝ) (z : S.Col n w k → ℂ) :
    ‖R.coeffs a r z‖ = ‖a.coeffs S σ (U.reach w k r a) z‖ := by
  have e (i) : ‖R.coeffs a r z i‖ = ‖a.coeffs S σ (U.reach w k r a) z i‖ := h a z _
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => (e i).le.trans (norm_le_pi_norm _ i)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => (e i).ge.trans (norm_le_pi_norm _ i)))

end Propagation.Reading

namespace DivTable

open Masks

variable {σ : Propagation.Emb} {F K : ℝ}

/-- Correction through scaled depths. -/
def Flex (U S : DivTable T) (n : ℕ+) (σ : Propagation.Emb) (F K : ℝ) : Prop :=
  ∃ C, ∀ᶠ d : ℕ in atTop, ∀ l : U.Index n → ℕ, (∀ a, l a ≤ F * a.mult * d) →
    ∃ P : Submodule ℂ (S.Mon n d → ℂ), loss P ≤ C ∧ ∀ z ∈ P, ∀ a : U.Index n, ∃ y,
      ‖y‖ ≤ exp (K*d)*‖a.coeffs S σ (l a) z‖ ∧
      a.coeffs S σ (l a) (z-y) = 0

lemma SetUp.flex (h : U.SetUp S n σ M L) (hs : S.Branch) (hu : U.Paired) :
    U.Flex S n σ 2 (500*rate M L) := by
  obtain ⟨C,hC⟩ := h.correct hs hu 0
  refine ⟨C, ?_⟩
  filter_upwards [hC] with d hd l hl
  apply hd
  intro a
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  exact (hl a).trans (le_of_eq (by ring))

lemma Flex.scale (h : U.Flex S n σ F K)
    (hw : 0 < w) (hr : 1 ≤ r) (hr' : r ≤ F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      let k := Nat.factorial m
      ∃ P : Submodule ℂ (S.Col n w k → ℂ), DimGE P (1-ε) ∧
      ∀ z ∈ P, ∀ a : U.Index n, ∃ y,
        ‖y‖ ≤ exp (k*(K*w))*‖a.coeffs S σ (U.reach w k r a) z‖ ∧
        JetZero _ _ σ k ((U.table S n w).pt a) (U.depth w a * r) (z-y) := by
  obtain ⟨C,hC⟩ := h
  filter_upwards [(S.degAt_top n hw).eventually hC, S.slack n hw hε C,
    S.eventually_degAt n hw.le] with m hf hs he
  let k := m.factorial
  let d := S.degAt n w k
  change (d:ℝ) = k*(w:ℝ) at he
  have hrch (a : U.Index n) : U.reach w k r a ≤ F*a.mult*d := by
    refine (reach_le hw hr a).trans ?_
    calc
      _ ≤ k * (U.depth w a * F) := by
        have := U.depth_pos hw a
        gcongr
      _ = _ := by rw [depth,he]; ring
  obtain ⟨P,hp,hq⟩ := hf (U.reach w k r) hrch
  refine ⟨P, (dimGE_loss ..).mpr (by rw [sub_sub_cancel]; exact hp.trans hs), fun z hz a => ?_⟩
  obtain ⟨y,hy,heq⟩ := hq z hz a
  refine ⟨y, ?_, (a.jetZero_iff ..).mpr heq⟩
  rwa [mul_left_comm, ← he]

end DivTable
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
