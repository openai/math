module

public import OAI.NumberTheory.Langlands.ED.Physical.Tunnel
public import OAI.NumberTheory.Langlands.ED.Physical.Tangent
import OAI.NumberTheory.Langlands.ED.ExtensionBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

variable (v : s.Valid)
include v

lemma view_tangent {p u : Tests R} (g : ∀ q, View s (p q) (u q)) :
    Tangent s p ↔ Tangent s u := by
  refine forall_congr' fun q => ?_
  rw [(g q).rank v,((g ilabel).jointly v (g q)).rank v]

/-- For probes with general domains, after completion (`Raw.lift`), read
cycles and contraction formulas in the upper convention.
Use together with `View.jointly` on any products. -/
theorem surface (p : Tests R) (h : ∀ q, Plumb s (p q)) :
    ∃ u : Tests R, (∀ q, View s (u q) (p q)) ∧
      (Cycles s (bank p) ↔ Armada s u) ∧ (Tangent s p ↔ Tangent s u) := by
  have g q := (h q).deep.main
  refine ⟨_,g, ?_,(view_tangent v g).symm⟩
  rw [← view_cycles v g]
  exact ⟨fun k => ⟨fun q => (h q).true,k⟩,Armada.cycles⟩

variable {Y : Cargo R d} {A : Diagram d R.B}

omit v [Division.Laws] [PencilExtension.{0}] in
lemma horiz_deep (h : s.Horizontal A) : Deep s ⟨Set.univ,A⟩ :=
  ⟨h.pencil,completed_univ⟩

omit v [Division.Laws] [PencilExtension.{0}] in
lemma vert_deep (h : s.Vertical Y.D Y.A) : Deep s Y :=
  ⟨h.pencil,h.upper.completed_eq⟩

omit [Division.Laws] in
lemma same_lift {D : Set (Width d)} (hd : IsDomain D)
    {B} (ha : IsPencil s.target (completed D) A) (hb : IsPencil s.target (completed D) B)
    (e : A.IsoOn B D) :
    View s ⟨completed D,A⟩ ⟨completed D,B⟩ :=
  ⟨⟨ha,completed_completed⟩,⟨hb,completed_completed⟩,Set.Subset.rfl,
    isoOn_completed v.effective hd ha hb e⟩

end OAI.NumberTheory.Langlands.ED.Physical
