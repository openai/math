module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Actions

/-!
# Installing in literal contexts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

variable [Finite L] [Finite M]
variable {c : LocalScene p N} {P : Page c.s p N M}
variable {U : Stamp c.s p N M}

variable [Process] [Helpers]

/-- Install any sale into an existing context (after the label
map `g`). Here `U` includes *all* previous sleeve factors. Thus
the passive price effect tested in `compares_iff` with probe
`landed c S` is the actual context price after appending the
independent fresh data, plus normalization. -/
theorem install (S : Sale o c.s p N L) (g : M → L) (e : Equiv.Perm Var)
    (hp : P.Good) (hu : Extra o P.osc U)
    (hf : P.Fresh ((S.pull g).rename e).page) :
    let T := (S.pull g).rename e
    let Q := P.append T.page
    Q.Good ∧ Extra o Q.osc (U.pair T.pin) ∧
    ∀ b, total c b (P.kit c.frame) U * (landed c S).pull g =
      (total c b (Q.kit c.frame) (U.pair T.pin)).shift S.norm := by
  intro T
  let X : Sale o c.s p N M := ⟨P,hp,U,hu,0⟩
  let Y := X.append T hf
  refine ⟨Y.good, Y.extra, fun b => ?_⟩
  rw [Page.kit_append, ← landed_pull, ← landed_rename _ _ e]
  change b * bill c _ U * (bill c (T.kit _) T.pin).shift T.norm =
      (b * bill c _ _).shift T.norm
  rw [Probe.mul_shift, mul_assoc,
    bill_union (hp.kit _) (T.kit_good _) hf hu.legal (T.legal _)]

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
