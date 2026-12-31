module

public import OAI.NumberTheory.Langlands.Cube.Geometry
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Koszul differential matrices in Ac

No square-commutation assumed here: available to write estimates before forming a diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

variable {C : Ac} {n : ℕ}
variable (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))

def diff (k : ℕ) :
    Mor (bipro (fun s : Layer n k => X s)) (bipro (fun t : Layer n (k+1) => X t)) :=
  bipro.matrix fun t s => inc s.val t.val (e s t)

@[simp] theorem entry_diff (k : ℕ) (t : Layer n (k+1)) (s : Layer n k) :
    bipro.entry (diff X e k) t s = inc s.val t.val (e s t) :=
  bipro.entry_matrix ..

end OAI.NumberTheory.Langlands.Cube
