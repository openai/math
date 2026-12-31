module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit

/-!
# Height budgets on the wind
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Scale Studio Filter

variable {ι : Type}

/-- Height budget outside S. -/
def Breeze (S : Finset (Place ℚ)) (w : Wind ι) : Prop :=
  ∀ q, (FinPlace.ratEquiv.symm q).toPlace ∉ S → w.Fair q

variable {I : Batch} {q : RowSeq I Nat.Primes} {j : RowSeq I ℕ}
variable {S : Finset (Place ℚ)} {w : Wind ι}

namespace Breeze

theorem fair (h : Breeze S w) (t : Tick S q) :
    ∀ᶠ n in uf.f, ∀ i, w.Fair (q n i) :=
  t.outside.mono fun _ hq i => h _ (hq i)


theorem coef (h : Breeze S w) (t : Tick S q) (i : Fin w.n) :
    Batch.QEntries (Roll.coefRow w q i) := by
  change RowQP (fun n b => (w.coef (q n b) i : ℝ))
  apply (t.qp.pow w.C).of_abs_le
  filter_upwards [h.fair t] with n hn b
  exact_mod_cast (hn b).coef i

theorem denom (_h : Breeze S w) (t : Tick S q) :
    Batch.QEntries (Roll.denomRow w q) := by
  change RowQP (fun n b => (((q n b).val : ℤ) ^ w.k : ℤ) : RowSeq I ℝ)
  simp only [Int.cast_pow, Int.cast_natCast]
  exact t.qp.pow w.k

variable {K : Type} [Group K] [TopologicalSpace K] {E F : HS I K}

theorem trace (h : Breeze S w) (t : Tick S q) (f : Follows E F q j) (l k : ι) :
    Batch.QEntries (Roll.traceRow w q j l k) := by
  change RowQP (fun n b => (w.trace (q n b) (j n b) l k : ℝ))
  apply ((f.qp.mul t.qp).pow w.C).of_abs_le
  filter_upwards [h.fair t] with n hn b
  rw [← pow_succ, ← pow_mul, mul_comm _ w.C]
  exact_mod_cast (hn b).trace _ _ _

end Breeze
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
