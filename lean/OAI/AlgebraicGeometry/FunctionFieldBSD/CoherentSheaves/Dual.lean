module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IHom

/-!
# Module dual

* `h.fdual` explicit dual (internal Hom into 𝒪) for `h : M.FP`
  with the expected stalks by definition.
* `M.dual` for convenience, defaulting to 𝒪 outside the FP setting.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod}

/-- Dual. -/
abbrev FP.fdual (h : M.FP) : X.Mod := h.ihom X.𝒪.self

open Classical in
/-- Dual (junk if not finitely presented). -/
def dual (M : X.Mod) : X.Mod :=
  if h : M.FP then h.fdual else X.𝒪.self

lemma dual_eq (h : M.FP) : M.dual = h.fdual := dite_eq_left h

end OAI.NumberTheory.Transcendence.ModSh
