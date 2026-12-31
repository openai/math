module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary
import OAI.NumberTheory.Langlands.LMS.Disintegration.JointIntegrate

/-! # Ordinary jointness by averaging the finite test -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Mixed Arith _root_.MeasureTheory

/-- Blade jointness also for families pieced from other families.
At each evaluation each generator should agree (simultaneously at all
sites) with a generator of the already evaluated-joint collection.
For instance use with physical paths pieced on a finite sector partition. -/
public lemma joint_pieced {R : Arith} [HaveSys] {v : R.Place}
    {p : Nat.Primes} {a : Params p} [IsAlgClosed (C p)] {D : Chamber a}
    {g g' : Rack.Gens v.system D.Site}
    (j : ∀ e : v.Eval, Rack.Joint D.test e.system (fun A =>
      (fun x i => v.sections.rep (x i) e) '' g A))
    (h : ∀ {A x}, x ∈ g' A → ∀ e : v.Eval, ∃ y ∈ g A,
      ∀ i, v.sections.rep (x i) e = v.sections.rep (y i) e) :
    Rack.Joint D.test v.system g' ∧ ∀ e : v.Eval, Rack.Joint D.test e.system (fun A =>
      (fun x i => v.sections.rep (x i) e) '' g' A) := by
  refine (fun hj => ⟨v.sections.integrate_joint_rep hj, hj⟩) ?_
  intro e
  apply (j e).mono
  rintro A _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, he⟩ := h hx e
  exact ⟨y, hy, (funext he).symm⟩

variable {B : Base} {p : Nat.Primes} {a : Params p} [IsAlgClosed (C p)]
  [HaveSys] [B.R.SystemGrouping] [B.R.GroupingEval]
  [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
  {s : Spindle B.R} {m : Marking B} {v : B.R.Place}

public lemma RampWorks.joint_ordinary {T : PlaceTower} {d : Flow B s}
    (w : RampWorks d T p) (j : Marking.JointAt (d.marking T ⊔ m) p)
    (D : Chamber a) (hv : v.SectorOf (B.prime p)) :
    Rack.Joint D.test v.system (ordinary s m D v) :=
  v.sections.integrate_joint_rep (w.joint_rep_ordinary j D hv)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
