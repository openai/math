module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Auditor
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.CarryLaw.Carry

/-! # Audit and validity inputs for budgets -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open DG _root_.CategoryTheory LatticeModifications Lab Teller Wall PIT Collapse Peak Test Chord

set_option backward.isDefEq.lazyProjDelta false

namespace Audit

variable {σ : Type} {P : Desk}
  (L : Lab σ) (o : Route σ P.ι) (T : Test P.ι)
  (m : ∀ (C : DGCat.{0}), P.E → Mark (T.Rep C))
  (K : Lab P.ι)

/-- Allow restating a criterion at an equal cone. -/
abbrev dir : Direction L := ⟨P,K,o⟩

abbrev till (M : Metal) (f : T.Feasible M.C) : Till (dir L o K) where
  home := {
    C := T.Rep M.C
    P := ⟨(T.venue M.price f).P.price,(T.venue M.price f).P.χ⟩ }
  mark := m M.C

abbrev leaf (s : P.Script) : Branch T L where
  route := o
  pay M f := (till L o T m K M f).register.pay s

variable [Finite σ] [BookLaw] [Price.InitialAPI] [BUP.Law] [CoeffLaw] [TariffLaw]

lemma sound {d}
    (cone : T.cone = K) (rich : T.Rich d)
    (route : (dir L o K).Valid)
    (valid : ∀ M : Metal, M.price.Complete → ∀ f, (till L o T m K M f).Valid d)
    (back : ∀ {C E : DGCat.{0}} (F : C ⟶ E) (e : P.E),
      (m C e).BacksMap (m E e) (F.diag T.T.bar))
    {s : P.Script} (p : (dir L o K).Eligible s) :
    (leaf L o T m K s).Audit d := by
  subst K
  let one : Invoice (Auditor.dir L o T) := ⟨Unit,{()},fun _ => s,fun _ => 1⟩
  have checks : Auditor.Checks L o T m d :=
    ⟨inferInstance,rich,route,valid _,back⟩
  have e : leaf L o T m T.cone s = Auditor.line L o T m one := by
    unfold leaf Auditor.line
    congr 1
    funext M f X
    change _ = ∑ _ ∈ ({()} : Finset Unit), 1 * _
    rw [Finset.sum_singleton, one_mul]
    rfl
  rw [e]
  exact Auditor.audit checks (fun _ _ => p)

end Audit

variable [ReliefAPI] [SquareAPI] [CureAPI]
variable [PushLaw] [TariffLaw] [SlabLaw] [Price.InitialAPI] [TillLaw]

namespace Booth.Valid

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ] {Q : Counter S σ}
  {n : ℕ} {X : Booth Q} (h : X.Valid n)

include h

lemma validCash (M : Metal) (c : M.price.Complete) (e) :
    (X.cash M e).Valid n :=
  (Counter.FullBond.covenant h.paid h.on_.polished.rich).valid e c

end Booth.Valid

variable [BookLaw] [BUP.Law] [CoeffLaw] [CarryLaw]

public theorem ledgerLaw : LedgerLaw where
  valid h := h.validCash
  audit := by
    intro R S σ _ Q n X h s w
    refine Audit.sound (P := Q.desk) (orthant σ) Q.dir.old X.tester
      (fun C d => (X.desk.relief d).mark C) Q.dir.cone h.on_.cone
      h.on_.polished.rich h.on_.bond.healthy.valid h.validCash ?_ w
    intro C E F e
    exact (Mark.backsMap_mk _ _ (F.rep.post X.tester.T.bar)).mpr (CarryLaw.post _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
