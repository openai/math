module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Mooring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.Harbor

/-!
# Through a choke with optical receipt

ADS dann; Geons F D9. One positive step.

* Given stored control `bank`, and the *launches* in fresh
  slots in specified condition (mark A), we can plan a
  transaction and leave two dials F and G for optical
  programming: an adjustment, and (if applicable) a mark
  to carry forward.
* The program may cross a day boundary: we can use the next
  cohort as well.
* Conditional on the full edit being this one and meeting the
  step specifications, the new record will have stored
  control or meet the exit specification.
* Moreover: on the optical jet, a near-identity bid (on A+F
  and, if applicable, G) predicts the payment from baseline up
  to error at price m+.318 — even for programs somewhat
  enlarged (cf. `HotBid`).

This separates auditing (analyzing the payments and
propagation; see `Ledger`) from steering (adjusting F,G for
use in solving, not just approximately paying).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Microwave

variable [Request] [Design] [Forecast] [E.Size] [Socket]

structure Vaulted [Zoom] {b : Book} (o : Office b) (s : Flame o.a)
    (z : Slip) (Y₀ : Page b) (bank : Date b.page → Page b → Prop) : Prop where
  init {d : Date b.page} {Y} : d.val = 1 → Valid o z Y₀ (Age.dawn 1) Y →
    OnBeat b Y → Whole b Y → Price (b.f * b.page.v 233.51) (Y - Y₀) →
    bank d Y
  step {d : Date b.page} {Y} {A : AXJet b.page} :
    0 < d.val → Valid o z Y₀ (Age.dawn d.val) Y →
    OnBeat b Y → Whole b Y →
    Within {x | Age.Admit b d.val x} (Y - Y₀) →
    bank d Y →
    A.Ready o.a d d.val → Price (b.pay d.val (Rung.order + 0.293)) A →
    Fresh o s d Y A →
    ∃ X B, Token o d X ∧ Fair o.a d B ∧
      ∀ F G, HotBid o.a d d F → (∀ d', later d = some d' → HotBid o.a d d' G) →
        let X' := X + (0, candles o s d F G)
        let Y' := update o .wall Y X'
        Token o d X' → Valid o z Y₀ (wage d) Y' → OnBeat b Y' → Whole b Y' →
          (∀ d', later d = some d' → bank d' Y' ∧ Fresh o s d' Y' G) ∧
          (later d = none → Ark.Porch z o (total Y')) ∧
          ∀ v p, draw o.a d p →
            Price (b.pay d.val (Rung.order + 0.318))
              ((beam o .full Y' - beam o .full Y₀) v p -
               (B d (A + F) + withNext d (fun d' => B d' G)) v p)

class ReceiptTheory [Charter] : Prop where
  supply [Zoom] {i z o s bat k} : Mooring i z o s bat k →
    ∃ bank, Vaulted o s z (plate o k) bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
