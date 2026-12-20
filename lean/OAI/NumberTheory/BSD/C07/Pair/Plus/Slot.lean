module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Vertical
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C12.BLex.Linear
import OAI.NumberTheory.BSD.C06.Lex.Push
import OAI.NumberTheory.BSD.C06.Lex.Scalars

/-!
# Vertical slots

Apply the score of the vertical system to a slot.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)


namespace Marks

variable {pkt : PacketSys S G κ}
variable (M : Marks pkt E cv) (B : Box) (w : ℝ) (v : View κ Y)

@[expose] def slotMap (a : κ → ℚ) :
    (M.slot B w v).eval (v.wt a) ⟶ᵦ pkt.slot (Herm.diag a) B w :=
  (M.vertMap v a).rf.slot B w

variable {M v} {a b : κ → ℚ}

namespace Scored

variable (h : M.Scored v)

@[expose] def slotIso (h : M.Scored v) (B : Box) (w : ℝ) (ha : v.Fit a) :
    (M.slot B w v).eval (v.wt a) ≅ᵦ pkt.slot (Herm.diag a) B w :=
  (h.iso ha).rf.slot B w

theorem slotIso_hom (ha : v.Fit a) :
    (h.slotIso B w ha).hom = M.slotMap B w v a :=
  rfl

include h
theorem slotMap_act (ha : v.Fit a) (hb : v.Fit b) {y : Y}
    (step : AxisStep (v.e y) a b)
    {s} (hs : s ∈ marks E (y.val.w (b (v.e y) - a (v.e y)))) :
    M.slotMap B w v b ∘ᵦ (M.slot B w v).act _ _ s =
      (M.arrow y (v.e y) a b s).rf.slot B w ∘ᵦ M.slotMap B w v a := by
  have e := congrArg Hom.rf (h.act ha hb step hs)
  rw [Hom.rf_comp, Hom.rf_comp] at e
  exact congrArg (fun f => f.slot B w) e

theorem slot_linear : (M.slot B w v).IsLinear S.k :=
  h.linear.push (S.k.linear_rfC _ _)

theorem slot_goodPD : (M.slot B w v).GoodPD := by
  intro W hW hpd
  exact ⟨hW,fun hu => ((h.goodPD W hW hpd).acyclic_add hu).push _⟩

theorem slot_good (hv : v.Valid cv) (ha : v.Fit a) :
    (M.slot B w v).Good (v.wt a) :=
  h.slot_goodPD B w _ hv.good_wt ha.pd

end Scored
end Marks

namespace Coupled.Valid

variable [VerticalAPI] {C}

theorem linear_V (h : C.Valid) : C.V.IsLinear S.k :=
  h.scored.slot_linear ..

theorem goodPD_V (h : C.Valid) : C.V.GoodPD :=
  h.scored.slot_goodPD C.B C.w

theorem good_V (h : C.Valid) {a} (ha : C.view.Fit a) : C.V.Good (C.view.wt a) :=
  h.scored.slot_good C.B C.w h.view ha

end Coupled.Valid
end OAI.NumberTheory.BSD.C07
