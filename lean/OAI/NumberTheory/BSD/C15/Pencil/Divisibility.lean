module

public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.PK.Sections
public import OAI.NumberTheory.BSD.AG.PMark.Defs

/-!
# Divisibility of coordinate pencil expressions

The residual is also a section, usable in PK. We use the statements generically (and hence
locally at almost all q, after fixing all parameters).
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C15.PK.Weier

open RankCircuits.EC

class Divisibility : Prop where
  /-- The bracket vanishes on the diagonal. -/
  bracket_div (c : Weier) (E : Geo) {J : Scope} {i j : Axis}
      (hi : i ∈ J) (hj : j ∈ J) (hie : i.color = .E) (hje : j.color = .E) :
      ∃ g, (sectionsPK E J none).Sec
          (c.weight i + c.weight j - FMat.outer (i.row - j.row)) g ∧
        bracket (c.pencil E i) (c.pencil E j) = rowZ E .E (i.row - j.row) * g
  /-- Vanishing at a torsion site. -/
  pmark_div (c : Weier) (E : Geo) {J : Scope} {i : Axis}
      (hi : i ∈ J) (he : i.color = .E)
      (P : ShaFiniteness.Algebraic E) {n : ℕ} (hn : pmarkPeriod P ∣ n) :
      ∃ g, (sectionsPK E J none).Sec (n • c.weight i - n • i.sq) g ∧
        c.testAt E i P ^ n = pmark E .E i.row P n * g

export Divisibility (bracket_div pmark_div)

end OAI.NumberTheory.BSD.C15.PK.Weier
