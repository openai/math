module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff

/-!
# Markings of Bloch extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open _root_.Matrix Matrix

variable (A : AV ℚ) [A.BlochSetup]

theorem mark_invariant (i : A.MarkIdx) :
    (A.mark i).cof.conj * (A.mark i).splitting.s = (A.mark i).splitting.s := by
  rw [OneMotive.splitting_s]
  ext j k
  cases k
  change ((A.mark i).cof.conj *ᵥ ((A.mark i).projMat ℤ).row ()) j = _
  change _ = ((A.mark i).projMat ℤ).row () j
  rw [OneMotive.projMat_row]
  exact congrFun (A.mark_conj i) j

/-- The marking of the Bloch coefficient in this column.
Hence `(A.marking i).E` is `(A.mark i).primary`, the arrows
`(A.marking i).ι` and `.π` are the canonical ones for the point
motive, and `(A.marking i).splitting` is the canonical matrix-splitting. -/
@[instance_reducible]
def marking (i : A.MarkIdx) : P4.Marking A.G.primary where
  E := (A.mark i).primary
  ι := (A.mark i).primaryι
  π := (A.mark i).primaryπ
  splitting := (A.mark i).splitting
  invariant := A.mark_invariant i
  designated := (A.mark i).designated
  input p := P4.Fax.Input.low (A.mark i) p (A.mark_bounded p i ())

theorem marking_lift (i : A.MarkIdx) :
    (A.marking i).lift = Pi.single (A.markIdx i) 1 := by
  change ((A.mark i).splitting.s).col () = _
  rw [OneMotive.splitting_s]
  exact OneMotive.projMat_row ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
