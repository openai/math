module

public import OAI.NumberTheory.BSD.C10.Stage.Template
public import OAI.NumberTheory.BSD.C10.Outer.Base
public import OAI.NumberTheory.BSD.C10.Outer.Grow

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {Ω : Sample} {M : Stage} [M.Tensor]

/-- Outer realization. -/
structure Outer (X : XSystem e Ω) (P : Carrier e.L M) where
  embed (s : X.Sel) {I : Idx} {E : e.P.External} : X.Tpl s I E → (P.base I E).Cut

/-- Starting from a formula at a stage embedded into a selection. -/
def XSystem.startTpl (X : XSystem e Ω) {s : X.Sel} {r : XStage .unit Ω}
    (j : r.Emb (X.stage s)) {I : Idx} {E : e.P.External}
    (t : Formula e (r.pow I).cfg E) : X.Tpl s I E :=
  (t.tr (j.pow I).hom).grow (.right (X.ampPow s I) E)

namespace Outer
variable {X : XSystem e Ω} {P : Carrier e.L M} (O : Outer X P)

/-- Realize via an embedding to some selection. -/
def start {s : X.Sel} {r : XStage .unit Ω}
    (j : r.Emb (X.stage s)) {I : Idx} {E : e.P.External}
    (t : Formula e (r.pow I).cfg E) : (P.base I E).Cut :=
  O.embed s (X.startTpl j t)

/-- Image of all selections. -/
def image (I : Idx) (E : e.P.External) : Set (P.base I E).Cut :=
  ⋃ s : X.Sel, Set.range (O.embed s (I := I) (E := E))

variable [M.Full]

/-- Visible, using a specific external representative. -/
def Vis (I : Idx) (E : e.P.External) (u : (P.base I E).Cut) : Prop :=
  u ∈ closure (O.image I E)

/-- Visible. -/
def Visible (I : Idx) (E : e.L.Obj) (u : (P.cube I E).Cut) : Prop :=
  ∀ a (l : e.P.Link a E), O.Vis I ⟨a, E, l⟩ u

end Outer
end OAI.NumberTheory.BSD.C10
