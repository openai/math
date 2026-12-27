module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

variable (W : WX C)

structure Invoice (ps : List (Cut W.T)) (V : Primary) (x y : W.I) (c d : ℝ) where
  fromTag : W.Tagged ps x c
  toTag : W.Tagged ps y d
  distinct : x ≠ y
  E : Cut Seam
  compact : E.val.Compact
  P : Pole
  pays : P4.Pays V E.val true P
  top : ℝ
  le_top : d ≤ top
  forward : Forward E.val top c
  binds : ∃ (a b : ℝ) (ac : a ≤ c) (bd : b ≤ d) (m n : ℕ),
    (∃ q ∈ ps, q ≤ m • W.bandCut fromTag.light x ac) ∧
    (∃ q ∈ ps, q ≤ n • W.bandCut fromTag.light y bd) ∧
    Leg.Thick E.val b d a c n m

namespace Invoice
variable {W} {ps : List (Cut W.T)} {V : Primary} {x y : W.I} {c d : ℝ}
variable (j : W.Invoice ps V x y c d)

abbrev seam : Cut W.S := ⟨Ctrl.const W.b.u j.E.val,fun _ => j.E.prop⟩

abbrev gate : Gate W.b W.I := .edge y x j.seam
abbrev cuts := j.gate.cuts W.dial
lemma wf : j.gate.WF := ⟨j.distinct.symm,.const _ j.compact⟩

abbrev fee : W.T := LegTwist.unary y (Ctrl.const W.b.u j.P)
lemma nonneg : 0 ≤ j.fee := map_nonneg _ (show 0 ≤ Ctrl.const W.b.u j.P from fun _ => j.pays.nonneg)


variable (r : W.Rear)

abbrev op (i : W.α) :=
  (WOp.tranSign (.plus V) y x j.top c j.E true j.P).onRight (r.bg i)

abbrev raise (i : W.α) :=
  (WOp.cutoff (.plus V) y d j.top).onRight (r.bg i)

abbrev charge : Sat (W.stage (.rat _) j.cuts (r.voice V x c))
    (W.stage (.rat _) j.cuts (r.voice V y j.top)) j.fee :=
  W.evalG (.rat _) j.cuts j.fee (j.op r)

abbrev finish : Sat (W.stage (.rat _) j.cuts (r.voice V y d))
    (W.stage (.rat _) j.cuts (r.voice V y j.top)) j.fee :=
  (W.evalG (.rat _) j.cuts 0 (j.raise r)).relax j.nonneg

abbrev Bound :=
  ∀ ⦃w⦄, W.Valid w → QSlot.Restr (W.XG (.rat _) w) j.cuts ps

abbrev total (h : j.Bound) :=
  (j.finish r).descend (h (r.voice_ok _ _ _ j.fromTag.light)) (h (r.voice_ok _ _ _ j.fromTag.light))

abbrev transfer (h : j.Bound) :=
  (j.charge r).descend (h (r.voice_ok _ _ _ j.fromTag.light)) (h (r.voice_ok _ _ _ j.fromTag.light))

end Invoice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
