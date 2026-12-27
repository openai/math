module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalProbe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SupportFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.PPSystem.Sandwich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankMod

/-!
# Ordinary palette measurement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory
open SharedCat Log
open scoped ERankMetric

variable (R : Realization) {m n : ℕ}

lemma erk_red_le (h : m ∣ n) (x : End (R.Wmod n)) :
    erk (R.red h x).coeHom ≤ erk x.coeHom := by
  rw [← erk_epi_comp (R.trans h), R.trans_red]
  exact erk_comp_le_left _ _

lemma lipschitz_red (h : m ∣ n) : LipschitzWith 1 (R.red h) := by
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_end_eq_erk, edist_end_eq_erk]
  exact (map_sub (R.red h) x y ▸ R.erk_red_le h (x - y))

lemma continuous_red (h : m ∣ n) : Continuous (R.red h) :=
  (R.lipschitz_red h).continuous

variable (m : ℕ) [NeZero m] (s : Set ℝ)

theorem paletteMod_matrixClosed : MatrixClosed (R.paletteMod m s) :=
  fun _ _ _ _ f g _ =>
    P3.Support.PPSystem.matrix_quasiInv (P := R.relations m s) f g

instance : (R.read m (R.paletteMod m s)).ReflectsIsomorphisms :=
  R.read_reflects (R.paletteMod_matrixClosed m s)

/-- Ordinary palette measurement is faithful on represented objects
with closed range in rank distance. -/
theorem probe_paletteMod : PMatProbe (R.apply m (R.paletteMod m s)) :=
  R.probe_apply (R.paletteMod_closed m s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
