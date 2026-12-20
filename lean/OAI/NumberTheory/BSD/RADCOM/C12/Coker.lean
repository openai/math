module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

/-!
# Curve-change cokernel witness criterion

We need the cokernel pencil to be given literally, or up to
specified arrows, on the old domain. This is the part of curve
change relevant for preserving diagrams.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet}

/-- X agrees on Y.dom with cokernel of Y → Y.shift d via s. -/
structure CokerOf (X Y : Pen T C) (d : HMat ℕ) (s : T.A) : Prop where
  supp : X.supp = Y.supp
  mem : s ∈ T.H d
  dom : Y.dom ⊆ X.dom
  shift {u} : u ∈ Y.dom → u + d ∈ Y.dom
  sequence : ∃ p, (Y.shift d).HomOn X p Y.dom ∧
    ∀ u ∈ Y.dom, ShortExact (Y.map u (u+d) s) (p u)

end OAI.NumberTheory.BSD.RADCOM.Pen
