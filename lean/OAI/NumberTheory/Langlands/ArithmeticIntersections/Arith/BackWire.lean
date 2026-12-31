module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Fixing wire parameters after a roundtrip return
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Filter

variable {R S : Arith} {m : Map R S}

namespace ReturnFilter
variable {θ} (b : ReturnFilter m θ)


theorem round_square (A : R.Bundle) :
    ∀ᶠ r in b.l, ((m.seq r.toMap).bundle A).map A (r.backC A.obj) = r.backG A.gen := by
  filter_upwards [b.bundle_square A] with r h
  rw [← h]
  unfold Bundle.map
  change (((m.toAddMap.seq _).bundle A).iso.inv ≫ₐ _) = _
  rw [m.seq_bundle_iso]

theorem round_cut {G : R.G} (x : Sb G) :
    ∀ᶠ r in b.l, (r.backG G).push ((m.seq r.toMap).g.sub x) = x := by
  filter_upwards [b.naturalG x.incl, b.isoG x.obj] with r h e
  change (r.backG G).push (r.g.map (m.g.map x.incl)).range = x
  rw [← Mor.range_seq, h, e.epic.range_seq, x.range_incl]

end ReturnFilter

variable [R.NeutralTensor]

namespace Return
variable (r : Return m) (h : m.Strong)

abbrev roundN (r : Return m) (h : m.Strong) : TFun R.N R.N :=
  (h.seq r.strong).neutral

def backN (X : R.N) : Mor (r.roundN h X) X :=
  r.backC (R.ofN X).obj

end Return


namespace ReturnFilter
variable {θ} (b : ReturnFilter m θ) (h : m.Strong)

theorem isoN (X : R.N) :
    ∀ᶠ r in b.l, (r.backN h X).IsIso :=
  b.isoC _

theorem naturalN {X Y : R.N} (f : Mor X Y) :
    ∀ᶠ r in b.l, (r.roundN h).map f ≫ₐ r.backN h Y = r.backN h X ≫ₐ f :=
  b.naturalC _

theorem mulN (X Y : R.N) :
    ∀ᶠ r in b.l, ((r.roundN h).mul X Y).hom ≫ₐ r.backN h _ = r.backN h X ⊗ₐ r.backN h Y := by
  filter_upwards [b.mulC (R.nObj X) (R.nObj Y)] with r e
  rw [← Mor.seq_assoc] at e
  exact e

theorem unitN :
    ∀ᶠ r in b.l, (r.roundN h).unit.hom ≫ₐ r.backN h _ = aid _ := by
  filter_upwards [b.unitC] with r e
  rw [← Mor.seq_assoc] at e
  exact e

theorem wire_map {X : R.N} (x : R.wires.pred X) :
    ∀ᶠ r in b.l, R.wires.map (r.backN h X) ((m.seq r.toMap).g.sub x) = x := by
  filter_upwards [b.round_cut x, b.round_square (R.ofN X)] with r e s
  change (((m.seq r.toMap).bundle (R.ofN X)).map (R.ofN X) (r.backC _)).push _ = _
  rwa [s]

end ReturnFilter
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
