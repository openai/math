module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Output

/-! Full joint packages satisfy the laws for **all** factorial ultrafilters. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {u : Factorial}

/-- The same flags meet the requirements for any other choice.
Restricts the *displays* predicate to geometric inputs. -/
def Joint.across (J : Joint u) (hf : J.Full) (v : Factorial) : Joint v :=
  { J with
    admits := Pencil.IsGeom
    displays := by
      intro ι _ s hs p e t
      rw [reference_independent v u hs (a := fun i => (s i).a) (fun i => (s i).pos)]
      exact J.displays s (fun i => hf.geom _ (hs i)) p e t }

theorem Joint.Full.across {J : Joint u} (hf : J.Full) (v : Factorial) :
    (J.across hf v).Full :=
  ⟨fun _ hg => hg, hf.sharp, hf.dummy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
