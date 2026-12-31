module

public import OAI.NumberTheory.Langlands.ED.Physical.Descent
public import OAI.NumberTheory.Langlands.ED.Section.Lift
public import OAI.NumberTheory.Langlands.ED.Section.Completion
import OAI.NumberTheory.Langlands.ED.Section.High
import OAI.NumberTheory.Langlands.ED.Section.PencilTransfer
import OAI.NumberTheory.Langlands.ED.ExtensionBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open scoped ComplexConjugate

open Section
open scoped Ac

universe u
variable {d : Type} [Fintype d] {D : Set (Width d)}

lemma layer_done (hd : IsDomain D) : Layered (completed D) :=
  ⟨_,Upper.strictUpper hd.nonempty, fun _ => Or.inr⟩

variable [Division] [Division.Laws] {C : Ac} [Abel C] {J : Deck d C}
variable {R : Ac.{u}} {T : Target R}

lemma crew (J : Deck d C) (ht : T.Effective) {A} (ha : IsPencil T D A) :
    ∃ F : Frag (J.Pos D) R, LinearSection T F ∧ A.IsoOn (J.restrict F) D :=
  lift_section J (front ha.domain) ht (isPencil_iff_isCore.mp ha).2

variable {F : Frag (J.Pos D) R}

private lemma enlarged (ht : T.Effective) (hd : IsDomain D) (h : LinearSection T F) :
    IsPencil T {W | J.Pos D (J.line W)} (J.restrict F) := by
  let S : Set (Width d) := {W | J.Pos D (J.line W)}
  have hs : IsDomain S := by
    refine ⟨hd.nonempty.mono (fun _ hw => Deck.Pos.line hw), ?_⟩
    intro W hw x hx
    change J.Pos D (J.line W) at hw
    rw [add_comm]
    exact (hw.twist (fun V hv => add_comm V (Width.diag x) ▸ hd.add_diag hv x hx)).iso (J.mul _ _)
  have p {X} (hx : J.Pos S X) : J.Pos D X :=
    hx.subset (J.closed_pos D) (fun _ hw => hw)
  let G : Frag (J.Pos S) R := F.restrict (fun _ => p)
  have hg : LinearSection T G := by
    refine ⟨⟨?_⟩,fun a _ hx => h.scalar a (p hx)⟩
    intro _ _ _ hx hz
    exact h.short (p hx) (p hz)
  exact isPencil_iff_isCore.mpr ⟨hs,hg.restrict (front hs) ht⟩

variable [PencilExtension.{u}]

/-- Literal Euler polynomial on any positive lines, whenever
`A` lifts a pencil on D to its completion and `F` extends
the same pencil to positive bundles. -/
theorem canon (sp : SplitSquares d)
    (ht : T.Effective) (hd : IsDomain D)
    (h : LinearSection T F)
    {A} (ha : IsPencil T (completed D) A)
    (e : A.IsoOn (J.restrict F) D)
    {f} (hf : AdditiveFor T f) :
    IsEuler f {W | J.Pos D (J.line W)} (J.restrict F) (euler f (completed D) A) := by
  have p := enlarged ht hd h
  have i := isoOn_completed ht hd ha (p.mono hd.completed (fun _ hw =>
    completed_pos J sp hd hw)) e
  have l := layer_done hd
  have g := l.euler ht hf ha
  obtain ⟨E,u,s⟩ := l
  apply layer_prop ht hf p u
  refine ⟨g.toRect,fun W hw => ?_⟩
  rw [g.agrees W (s hw),hf.iso ht (i.app (s hw)).some]

end OAI.NumberTheory.Langlands.ED.Physical
