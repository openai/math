module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.EquivBasic
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.AF.DensityFull
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Recognition principle at a single coefficient station

Suppose the cut measurements are given prior to *any*
ambient abelian category of viewer coefficients. Slots may not admit
a common finite atlas of positions for all diagrams. Still this
presentation specifies the entire normalized measured abelian
category of viewer coefficients, up to equivalence preserving all
those measurements/presentations (and wires and whiskerings). Any
two equivalences witnessing that preservation are isomorphic over
the measurements by a unique iso. No station movements here.

Criterion: every object is a subquotient of a wire (as in
`Backlit`); wire-cut measurements have all the given slot
presentations and no more. In particular no need to adjudicate
semantics on auxiliary coefficient subquotients outside the wire
image merely to identify a viewer heart.

A precise uniqueness statement behind "these are *the* viewer
coefficients". No uniqueness hypotheses or choice commitments are
used as workarounds to pass between possible realizations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac

variable {K C D : Ac.{0}} [Tensor K] [Abel C] [Abel D] [Measured C] [Measured D]
  {F : AF K C} {G : AF K D} {p : Porthole F} {q : Porthole G}

structure Recognition (e : p.Emb q) where
  functor : AF C D
  atWires : AI (F.seq functor) G
  equiv : functor.IsEquiv
  measured : functor.Scales 1
  agrees {X} (x : Sb (F X)) :
    (atWires.app X).hom.push (functor.sub x) = e.sb x

namespace Recognition

variable {e : p.Emb q} {X Y : K}

def Relates (r s : Recognition e) (i : AI r.functor s.functor) : Prop :=
  ∀ X, i.app (F X) = (r.atWires.app X).trans (s.atWires.app X).symm

theorem uniqueness (r s : Recognition e) (d : F.SubquotDense) :
    ∃! i, r.Relates s i := by
  obtain ⟨i,hi⟩ := d.exists_ai r.measured.exact s.measured.exact
    (r.atWires.trans s.atWires.symm) (by
      intro X x
      change ((r.atWires.app X).hom ≫ₐ (s.atWires.app X).inv).push _ = _
      rw [Mor.seq_push, r.agrees, ← s.agrees, ← Mor.seq_push]
      simp)
  refine ⟨i,hi,fun j hj => d.ai_ext r.measured.exact s.measured.exact ?_⟩
  intro X
  exact (hj X).trans (hi X).symm

theorem map (r : Recognition e) (f : Mor (F X) (F Y)) :
    r.functor.map f ≫ₐ (r.atWires.app Y).hom =
      (r.atWires.app X).hom ≫ₐ e.map f := by
  apply r.atWires.hom.natural_of_graph
  have h : (F.seq r.functor).graphSb (r.functor.map f) =
      r.functor.sub (F.graphSb f) := by
    rw [AF.graphSb_as_ker, AF.graphSb_as_ker, r.measured.exact.sub_ker, AF.map_sub, AF.map_seq]
    rfl
  rw [h]
  exact ((r.agrees _).trans (e.graph f)).le

variable [HasDenseExtensions.{0}]

theorem exists_of_surj (he : ∀ {X} (z : q.sys.pred X), ∃ x, e x = z)
    (d : F.SubquotDense) (d' : G.SubquotDense) (w : p.W = q.W) :
    Nonempty (Recognition e) := by
  obtain ⟨H,h,i,hi⟩ := d.exists_extension e.hom
  change ∀ {X} (x : Sb (F X)), (i.app X).hom.push (H.sub x) = e.sb x at hi
  refine ⟨H,i,d.isEquiv h ?_ (d'.of_iso i.symm),AF.scales_one_iff.mpr ⟨h,?_⟩,hi⟩
  · intro X
    constructor
    · intro x y eq
      exact e.injective (show e.sb x = e.sb y by rw [← hi, ← hi, eq])
    · intro y
      obtain ⟨x,hx⟩ := he ((i.app X).hom.push y)
      exact ⟨_, (i.app X).hom_monic.push_injective ((hi x).trans hx)⟩
  · suffices (len D).precomp h = len C from fun Z => congrArg (fun l : Length C ℝ => l Z) this
    refine d.length_ext ?_
    intro X x
    have r : (len D).sb (e.sb x) / q.W = (len C).sb x / p.W := e.rk_app x
    rw [Length.precomp_sb, ← (len D).sb_push_monic (i.app X).hom_monic, hi]
    rwa [w, div_left_inj' q.pos.ne'] at r

variable {S : Store.{0}} {b : ChartBook S} {M : PackOn b K}
  {W : WireSys K} {P : W.Amplifier M p.sys} {Q : W.Amplifier M q.sys}

/-- Slot recognition. The equivalence respects `h.lift Q` on the nose
in wire coordinates, i.e. **all** slots (`Full.lift_close`).
The Emb also respects whiskerings (`Porthole.Emb.map_wr`).
Conversely exact respect on all slots forces exact respect for
the whole Emb (fullness). -/
theorem of_slots (h : P.Full) (k : Q.Full)
    (d : F.SubquotDense) (d' : G.SubquotDense) (w : p.W = q.W) :
    Nonempty (Recognition (p := p) (q := q) (h.lift Q)) := by
  refine exists_of_surj ?_ d d' w
  intro Z z
  obtain ⟨i,x,rfl⟩ := k z
  exact ⟨_, h.lift_close Q i x⟩

end Recognition

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
