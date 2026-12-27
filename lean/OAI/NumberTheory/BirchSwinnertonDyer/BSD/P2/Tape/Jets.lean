module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape

/-!
# The section laws on an arithmetic tape
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open H

variable {ι : Type} {P : ι → Pencil}
variable {A : Arith} {T : Tape A}

structure Tape.Jets (T : Tape A) (P : ι → Pencil) where
  jet : ∀ w i, (P i).Point → ℝ → Cut (T.obj w)

namespace Tape.Jets

def table (J : T.Jets P) (w : ℝ) : Table P (Cut (T.obj w)) where
  cut := T.cut w
  jet := J.jet w

structure Models (J : T.Jets P) (r : ℝ → Term (Marker P) → ℝ → ℝ) : Prop where
  tables (w) : (J.table w).Models r w
  clear (w i x a) : Clear (J.jet w i x a)
  push {w v : ℝ} {Q : Pole}
      (hw : 0 ≤ w) (hq : 0 ≤ Q) (hp : Q.IsPin) (hv : v = w + Q.width) (i x a) :
    pushCut (T.incl w v Q) (J.jet w i x a) = J.jet v i x a ⊓ T.cut v Q

end Tape.Jets

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
