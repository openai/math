module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationDuality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Countability

/-!
# Scope of geometric coefficients

Coefficients coming from 1-motives on split semiabelian varieties are
closed up to isomorphism under finite sums and Cartier dual, and include
trivial coefficients. A countable set of coefficients suffices up to isomorphism.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.OneMotive

open P4

variable {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
variable {a b : Shape} (M : OneMotive Y a) (N : OneMotive Z b)

theorem cof_triv (a : Shape) :
    ∃ (Y : GS ℚ) (M : OneMotive Y a),
      Y.IsSplitSemiAV ∧ Nonempty (Coeff.triv a ≅ M.cof) := by
  exact ImageImpl.cof_triv a

theorem cof_sum :
    ∃ (W : GS ℚ) (c : Shape) (P : OneMotive W c),
      W.IsSplitSemiAV ∧ Nonempty (M.cof.sum N.cof ≅ P.cof) := by
  exact ImageImpl.cof_sum M N

theorem cof_cartier :
    ∃ (Z : GS ℚ) (b : Shape) (N : OneMotive Z b),
      Z.IsSplitSemiAV ∧ Nonempty (M.cof.cartier ≅ N.cof) := by
  exact ImageImpl.cof_cartier M

theorem cof_countable :
    ∃ S : Set Coeff, S.Countable ∧
      ∀ (Y : GS ℚ) (a : Shape) (M : OneMotive Y a),
        Y.IsSplitSemiAV → ∃ A ∈ S, Nonempty (M.cof ≅ A) := by
  exact ImageImpl.cof_countable

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
