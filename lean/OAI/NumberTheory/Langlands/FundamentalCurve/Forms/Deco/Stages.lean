module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

/-!
# Deletion stages for a decoration

To compare pooling over finite deletions. Hypothesis: mutual cofinality
with principal opens on the denominator set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open CategoryTheory Sites Filter

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}

structure Stages (d : Deco R) where
  S : Type
  [order : Preorder S]
  [inh : Nonempty S]
  [dir : IsDirectedOrder S]
  patch : S → SpecOpen R
  anti : Antitone patch
  small (s) : ∃ g ∈ d.denom, PrimeSpectrum.basicOpen g ≤ patch s
  large (g) : g ∈ d.denom → ∃ s, patch s ≤ PrimeSpectrum.basicOpen g

attribute [instance] Stages.order Stages.inh Stages.dir

namespace Stages

open HeckeLFunctions

variable (U : Stages d) {s t : U.S}

abbrev O (s : U.S) := Reg.O (U.patch s)
abbrev inc (s : U.S) := Reg.inc (U.patch s)
abbrev res (h : s ≤ t) := Reg.resO (U.anti h)

lemma inc_res (h : s ≤ t) : U.inc s ≫ U.res h = U.inc t := Reg.inc_resO _

lemma lands (s) : Reg.Lands d.mer (U.patch s) := by
  obtain ⟨g,h,h'⟩ := U.small s
  exact (Orders.lands_basic d.mer (d.mer_unit h)).trans (preim_mono _ h')

abbrev toMer (s) := Reg.evalO d.mer (U.lands s)

lemma inc_toMer (s) : U.inc s ≫ U.toMer s = d.mer := Reg.inc_evalO ..

lemma res_toMer (h : s ≤ t) : U.res h ≫ U.toMer t = U.toMer s := Reg.resO_evalO ..

end Stages
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
