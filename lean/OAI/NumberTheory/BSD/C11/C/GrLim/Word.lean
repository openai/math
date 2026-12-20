module

public import OAI.NumberTheory.BSD.C11.C.GrLim.OfMuralDefs
public import OAI.NumberTheory.BSD.C11.H.W.Print
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-! # Grading-plus-transport on W, including canonical powers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.RawW.Print

open ShaFiniteness Stage Obj

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]
variable {R : RawW C} {tr : Transport C B} [tr.Exact] (p : R.Print tr)

/-- Letter graded limit. -/
def grLim : GrLim (fun n => (R.P n).X) p.Y :=
  GrLim.ofMural (fun n => (R.P n).mural) p.link

variable [tr.Monoidal] (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]

/-- Word graded limit. We use canonical powers, as for gauges. -/
def grLimWord : GrLim (fun n => tensor fun _ : J => (R.P n).X) (tensor fun _ : J => p.Y) :=
  GrLim.ofMural (fun n => (p.gr.book n).mur (.of _ _ (Fin 2) J))
    (Transport.Link.tensor fun _ : J => p.link)

end OAI.NumberTheory.BSD.C11.RawW.Print
