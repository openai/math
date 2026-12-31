module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.Row.GateVia
import OAI.CategoryTheory.Langlands.PiQLinear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-!
Bridging repeated rows, compatibly with the rational gates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}

def track (p : Passage U R S) (i : I) : AF (UISeq p.closed) (R i).B where
  obj W := W.1 i
  map f := ULift.down f i
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

section
variable {A C : ∀ i, (R i).Bundle} {B D : S.Bundle}

/-- Joint representation of two endpoints by a middle UI bundle. -/
structure Cue (p : Passage U R S) (A : ∀ i, (R i).Bundle) (B : S.Bundle) where
  w : UISeq p.closed
  left (i : I) : IsoA (track p i w) (A i).inB
  right : IsoA (p.bundleT w) B.inB

namespace Cue

variable (a : Cue p A B) (b : Cue p C D)

include a in
theorem ui : UI U A := by
  have : ∀ i, Coherent (R i) := fun i => (p.reg_src i).coherent
  exact (UISeq.ui a.w).of_iso (.of_forall fun i => ⟨(R i).obj.iso (a.left i)⟩)

def down : IsoA a.w (UISeq.of p.closed a.ui) where
  hom := UISeq.mor _ _ fun i => (a.left i).hom
  inv := UISeq.mor _ _ fun i => (a.left i).inv
  hom_inv := ULift.down_injective (funext fun i => (a.left i).hom_inv)
  inv_hom := ULift.down_injective (funext fun i => (a.left i).inv_hom)

def bridge : Bridge p A B where
  ui := a.ui
  iso := S.obj.iso ((p.bundleT.iso a.down).symm.trans a.right)

theorem transfer (f : ∀ i, Mor (A i).inB (C i).inB) (g : Mor B.inB D.inB)
    (r : Mor a.w b.w)
    (hf : ∀ i, (a.left i).hom ≫ₐ f i = (track p i).map r ≫ₐ (b.left i).hom)
    (hg : a.right.hom ≫ₐ g = p.bundleT.map r ≫ₐ b.right.hom) :
    a.bridge.mor b.bridge f = g := by
  let d := UISeq.mor a.bridge.source b.bridge.source f
  have l : a.down.hom ≫ₐ d = r ≫ₐ b.down.hom := ULift.down_injective (funext hf)
  have k := congrArg (p.bundleT.map) l
  rw [AF.map_seq, AF.map_seq] at k
  change (a.right.inv ≫ₐ p.bundleT.map a.down.hom) ≫ₐ p.bundleT.map d ≫ₐ
    (p.bundleT.iso b.down).inv ≫ₐ b.right.hom = g
  rw [Mor.seq_assoc, ← Mor.seq_assoc (p.bundleT.map _), k, Mor.seq_assoc,
    show p.bundleT.map b.down.hom = (p.bundleT.iso b.down).hom from rfl, IsoA.hom_inv_seq,
    ← hg, IsoA.inv_hom_seq]

end Cue
end

variable {A : ∀ i, Row (R i).B} {B : Row S.B}
  (q : Bridge p (fun i => (A i).bdl) B.bdl) (J : Type*) [Finite J] [Nonempty J]

def repsCue :
    Cue p (fun i => ((A i).reps J).bdl) (B.reps J).bdl where
  w := bipro (fun _ : J => q.source)
  left i := (A i).repsVia (track p i) (.refl _) J
  right := B.repsVia p.bundleT.toAF q.frame J

/-- Bridge on the repeated row, via repetitions of a joint representative. -/
def reps : Bridge p (fun i => ((A i).reps J).bdl) (B.reps J).bdl :=
  (q.repsCue J).bridge

variable {J}

theorem mor_gate {K : Type*} [Finite K] [Nonempty K] (g : MatIso J K) :
    (q.reps J).mor (q.reps K) (fun i => ((A i).gate g).hom) = (B.gate g).hom :=
  (q.repsCue J).transfer (q.repsCue K) _ _
    (bipro.scalar q.source g.mat)
    (fun i => (A i).repsVia_gate (track p i) (W := q.source) (.refl _) g)
    (B.repsVia_gate p.bundleT.toAF q.frame g)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
