module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Compact

/-! Output of a guess-and-check with tag sockets. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats.Speed

@[oom_inline] abbrev Query (n w : ℕ) := Option (Call n w)

variable {n w : ℕ}

@[wire_rule] def called (q : Query n w) : Call n w :=
  q.getD (Call.idle ..)

/-- Tag validity on a possible call, crediting disabled calls. -/
def valid (q : Query n w) : ℚ := (called q).eval

@[simp] lemma valid_none : valid (n := n) (w := w) none = 1 :=
  Call.eval_idle

@[simp] lemma valid_some (c : Call n w) : valid (some c) = c.eval := rfl

@[oom_inline] abbrev Finish (n w : ℕ) (I : Type) := SignType × (I → Query n w)

def weight {I : Type} [Fintype I] (x : Finish n w I) : ℚ :=
  x.1 * ∏ i, valid (x.2 i)

def visits {I : Type} (x : Finish n w I) :=
  pop (fun i => (x.2 i).isSome)

end OAI.NumberTheory.HeckeWeil.Flats.Speed
