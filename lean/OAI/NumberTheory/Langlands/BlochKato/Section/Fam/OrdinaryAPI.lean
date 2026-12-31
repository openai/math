module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Ordinary
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.Degree.Potential

/-!
# Ordinary windows API

S4 local contribution of a change in model to an axis degree.
The changes add exactly for disjoint windows. Lengths here
normalized to unit scalar speed; note the mass factor `D.deg d i`
in the formula. We use no χ-finiteness hypothesis in this part.
Whether changes in a profile are admissible for χ or not, they
admit exact reading against the axis degree **as a Lovász
potential**, and an apex can be updated by several disjoint
changes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} {F : Fam D}

/-- Potential of an axis degree. -/
abbrev Model.pot (M : F.Model) (i) := (M.axis i).potential

variable (F)

/-- Section geometry needed for ordinary observations. -/
structure OrdinaryFacts : Prop where
  spec_twist (M N : F.Model) (x d) :
    twist d (M.spec N x) = (twist d M).spec (twist d N) x
  spec_top {M N : F.Model} (h : M ≤ N) : M.spec N ⊤ = N
  spec_le {M N : F.Model} (h : M ≤ N) {x y} (hxy : x ≤ y) :
    M.spec N x ≤ M.spec N y
  spec_charges {x} (hx : F.Actual x) (M : F.Model) {d} (hd : 0 ≤ d) (i) :
    (M.spec (twist d M) x).charges i = M.charges i + D.deg d i * rk x
  valid {d o H} (h : F.IsHeight d o H) : (F.ordinary d o H).Valid
  valid_total {d o H} (h : F.IsGlobalHeight d o H) : (F.totalScope d o H).Valid
  isHeight {d} (hd : 0 ≤ d) (o) {i} (h : 0 < D.deg d i) :
    F.IsHeight d o (F.axisHeight d o i)
  pot_dom (M N : F.Model) (i) : (M.pot i).dom = (N.pot i).dom
  pot_J {d} (hd : 0 ≤ d) {o M : F.Model} (h : Near d o M) {i X}
      (hx : X ∈ (o.pot i).dom) :
    M.pot i X = o.pot i X + D.deg d i * (F.axisScope d o i).J X ((F.axisScope d o i).pt M)
  axis_J {d} (hd : 0 ≤ d) {o M : F.Model} (h : Near d o M) (i x) :
    M.axis i x = o.axis i x +
      ↑(D.deg d i * (F.axisScope d o i).J (.ind x) ((F.axisScope d o i).pt M))
  pot_glue {d e} (hde : d ⊓ e = 0) {M N P Q : F.Model}
      (hmn : Near d M N) (hmp : Near e M P) (hg : Glue d e N P Q)
      {i X} (hx : X ∈ (M.pot i).dom) :
    Q.pot i X + M.pot i X = N.pot i X + P.pot i X
  charges_glue {d e} (hde : d ⊓ e = 0) {M N P Q : F.Model}
      (hmn : Near d M N) (hmp : Near e M P) (hg : Glue d e N P Q) :
    Q.charges + M.charges = N.charges + P.charges
  concave {d} (hd : 0 ≤ d) (o i) (p : (F.axisScope d o i).Room) :
    GeoConcaveOn (o.pot i).dom (fun X => o.pot i X + D.deg d i * (F.axisScope d o i).J X p)

class OrdinaryAPI : Prop where
  ord {D : DivSys} (F : Fam D) [F.Sound] : F.OrdinaryFacts

export OrdinaryAPI (ord)

variable [F.Sound] [OrdinaryAPI]

theorem valid_axisScope {d} (hd : 0 ≤ d) (o) {i} (h : 0 < D.deg d i) :
    (F.axisScope d o i).Valid :=
  F.ord.valid (F.ord.isHeight hd o h)

variable {F}

theorem IsHeight.valid {d o H} (h : F.IsHeight d o H) :
    (F.ordinary d o H).Valid := F.ord.valid h

theorem IsGlobalHeight.valid {d o H} (h : F.IsGlobalHeight d o H) :
    (F.totalScope d o H).Valid := F.ord.valid_total h

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
