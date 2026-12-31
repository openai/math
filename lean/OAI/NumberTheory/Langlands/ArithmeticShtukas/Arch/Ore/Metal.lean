module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ore.EraOre
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Poise
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Harbor
public import OAI.NumberTheory.Langlands.BaseDual
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ReversalNeutral
import OAI.CategoryTheory.Langlands.ContraOp
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Yearly quarry

Via arithmetic duality got a length-exact scale-1 functor of
a separating neutral system into passive K. Send that ore through
the year's wire action using poise. Gives the supply of genuine
small masses and separating recording widths for the pin-color
variation argument.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open ArithmeticIntersections FundamentalCurve

namespace Ore

open LatticeModifications

lemma neutral [Base.HaveDual] (B : Base) [B.Valid] [Abel B.R.N.op] :
    Ore B.R.N.op := by
  obtain ⟨E,v,r,_⟩ := B.exists_dual
  obtain ⟨_,h⟩ := Base.Valid.exists_good (B := E)
  let := h.separatesAbove.complete
  let e := r.symm.nAnti.toOp
  exact (reaches h.separatesAbove.separating).send (AF.scales_one_iff.mpr
    ⟨e.isEquiv.exact,r.symm.len_nAnti⟩)

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] {I : Type} {U : UFrame I}
  {Ω : Store.{0}} {D : ChartBook Ω} {k : PackOn D K} {S : WireSys K}
  (d : Couture.RankDress S k) [Serre.Available.{0}]

lemma sleeve (h : Ore K) (p : Poise S) (t : Trip d U) : Quarry (harbor d t) :=
  era _ h fun _ => ⟨_, (p.model d.m).seq_one d.console.scales⟩

section
variable {B : Base} [B.R.NeutralTensor] (T : Tower B)
  {k' : PackOn D B.R.N.op}

/-- Quarry for G slots at any Hanger stage. -/
theorem product_quarry [Base.HaveDual] [B.Valid] (J : Type) [Finite J] (l : T.Lock)
    (d : Couture.RankDress (l.prod J).op k') (t : Trip d U) :
    Quarry (harbor d t) := by
  let : Abel B.R.N.op := Abel.op
  exact sleeve d (neutral B) (Poise.level T J l) t

end

end Ore

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
