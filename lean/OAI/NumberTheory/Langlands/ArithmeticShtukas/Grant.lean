module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.MotionLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.Velocity
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.Cab
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay.Disburse

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open CapPay
open scoped MotionKit

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable {R : RGov g K L}

private lemma tip [MotionKit] {fuel : Fuel} (h : RUp R fuel)
    {p q : AbsPlan g K} {n x i} (hi : R.Salaried p n x i)
    (move : p.Tip q) (ok : q.OK)
    (hq : (County.absolute q).district.Pal n x) :
    R.Salaried q n x i := by
  have e₁ := hi.pal.eligible
  have e₂ := hq.eligible
  have p₁ := h.noon (c := .absolute p) (U := mainU) hi.ok
  have p₂ := h.noon (c := .absolute q) (U := mainU) ok
  have op := h.charter.tip move ⟨e₁, hi.ok⟩ ⟨e₂, ok⟩
  have grow := p₁.permits p₂ op e₁ e₂ e₁.nonempty (by rfl)
  exact ⟨⟨hq, grow.fits hi.apt⟩, ok, hi.tempo⟩

variable [Serre.Available.{0}] {D : Depot L} {w : Street g K L}

private def stairs [MotionKit] {fuel : Fuel} (h : R.Drive D fuel) : Stairs D R where
  seat ok hx := h.salary_exists ok hx
  down e := h.plain e
  trim e mem := h.salary_drop
    (.ab (by rfl) (by exact List.singleton_sublist.mpr mem)) e
  tip := tip h.toRUp
  ride {v n x i y j} _ _ := R.absThrough D v.plain n x y i j
  refl e := (h.central e.ok).through_id e.toAt
  comp e f g := (h.central e.ok).through_comp e.toAt f.toAt g.toAt (e.sync f).le (f.sync g).le
  inc e f le := by
    rw [← h.through_plain e f]
    exact (h.central e.ok).through_inc e.toAt f.toAt le (e.sync f).le

/-- Disburse, retaining agreement on the full state space
at stamps' single-visit appointments. -/
public theorem Estate.start [MotionKit] (b : Estate w) {t : b.Print}
    (ok : w.Sunny) (firm : t.Firm) (r : b.Refunds t) :
    ∃ o, b.NearAccounts o ∧
      ∀ {p n x i}, w.R.Salaried p n x i →
        ∀ {d f}, Visit.one d f ∈ p.visits → p.vista.Safe d f →
        ∀ c hd A, o.pay p.vista c x i d hd A = t.stamp p.vista d hd f c x i A := by
  obtain ⟨o, fair, filled, pay⟩ := disburse (stairs ok.drive) firm
  refine ⟨o, ⟨fair, filled, ?_⟩, pay⟩
  intro d hd p k n x i showK paid c good Y unfoldY range
  rw [pay paid showK.mem showK.safe]
  exact r d hd showK paid c good unfoldY range

/-- Formal disbursement law. Given a Sunny estate and the appropriate
local compatibility inputs the fees can be assembled; also recovers
horizontal compatibility and velocity when given the corresponding
local compatibility inputs. -/
public theorem Estate.payrollLaw [MotionKit] (b : Estate w) :
    b.PayrollLaw where
  stitch ok firm r := by
    obtain ⟨o, acc, _⟩ := b.start ok firm r
    exact ⟨o, acc⟩
  horizontal ok acc := (stairs ok.drive).horizontal acc.fair acc.filled acc.coincides
  velocity ok comfort acc d hd :=
    (ok.rOvation d hd).velocity (ok.theta d hd) (comfort d hd)
      ok.law ok.drive (acc.cash d hd) acc.fair hd

end OAI.NumberTheory.Langlands.ArithmeticShtukas
