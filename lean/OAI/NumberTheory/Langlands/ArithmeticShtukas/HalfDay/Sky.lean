module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Readback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Lit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Signal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alidade.Morning.Clear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Jet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.Evening
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.SubscribeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ExchangeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Close
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch

/-!
# Absolute cap firm at each spiral
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter Alidade
open scoped AG.Concrete Concrete

variable [Zenith]
set_option maxHeartbeats 400000

open scoped Staff
attribute [local instance]
  themeGrow Author.cisternLaw Morning.clear

private theorem ready : ∀ᶠ t in season,
    ∀ (p : Townhall t.W.toAgora t.c)
      (b : Basic t.F t.g.n t.g.b) (e : Spiral t.g t.W.P t.W.T b)
      (d : Donor t.W.T.K) (hd : d.p ∉ t.g.S₀),
    Alidade.Ready hd (fun y : CapPrint t.W.street.D t.W.street.R (e.estate t.W p).galaxy =>
      (t.W.street.Q d hd).CapRefund d (t.W.street.r d hd)
          ((e.estate t.W p).a d hd) y ∧
      Alidade.ExactFor y (t.W.street.r d hd) hd (Returns (e.run d hd))
        (fun v => (p.sash d hd).honor v .direct (p.slot d hd))) := by
  filter_upwards [executed,enamel,serves,hired,mailbox] with t x e' serve hire mail p b e d hd
  obtain ⟨B,en⟩ := e' p d hd
  have tick : Paygrade.Voucher (e.run d hd)
      (t.g.grant (t.W.scope d hd) (b.weight (t.W.scope d hd))) :=
    ⟨_,(t.g.grant_successful _ _ (e.success d hd)).symm⟩
  have horizon : Horizon ((t.W.scope d hd).twilight ((t.W.scope d hd).moon t.c.min)) := by
    rintro l r h (i|i)
    · exact (t.W.scope d hd).twilight_hue _ (some (l.turn i)) (by simpa using h i)
    · exact Fin.elim0 i
  have h := signal (d := d) (t.W.scope d hd) (M := (t.W.Q d hd).film)
    (t.W.Q d hd).dials (Ξ := (e.estate t.W p).galaxy) hd
    (t.W.street.r d hd) (e.run d hd) LinearMap.id (fun _ => rfl) tick
    (primed x.sunny hd (x.standing d hd).toFunded) (hours x.sunny)
    (x.sunny.theta d hd) en.ready (Closure.subscribe t.r en) horizon
    ((hire p d hd).sells en (serve p d hd) _) (Author.CisternLaw.annual _ (mail p d hd) _)
  exact h

public theorem skylight : ∀ᶠ t in season,
    ∀ (p : Townhall t.W.toAgora t.c)
      (b : Basic t.F t.g.n t.g.b) (e : Spiral t.g t.W.P t.W.T b),
    ∃ y : CapPrint t.W.street.D t.W.street.R (e.estate t.W p).galaxy, y.Firm ∧
      (∀ d hd, (t.W.street.Q d hd).CapRefund d (t.W.street.r d hd)
        ((e.estate t.W p).a d hd) y) ∧
      ∀ d hd, Alidade.ExactFor y (t.W.street.r d hd) hd (Returns (e.run d hd))
        (fun v => (p.sash d hd).honor v .direct (p.slot d hd)) := by
  filter_upwards [ready,executed] with t ok x p b e
  obtain ⟨lamp,l,h⟩ := lantern (ok p b e)
  exact ⟨lamp.cap,(hours x.sunny).firm l,(fun d hd => (h d hd).1),fun d hd => (h d hd).2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
