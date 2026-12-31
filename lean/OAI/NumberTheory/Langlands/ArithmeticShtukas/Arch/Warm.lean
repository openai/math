module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Rezone

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open DG LatticeModifications Emission PIT Supply Filter
open scoped Ac

/-! Warm seed at a bare year-slot, and its active unit speech. -/

open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}

abbrev one (I : Type) (K : Ac.{0}) [Tensor K] : Grain (fun _ : I => K) :=
  ⟨fun _ => ∅, 0, fun _ => tUnit K⟩

theorem warm (l : Lot K I) : l.hedge.Grown (l.grain (one I K)) where
  usage := Usage.empty
  width := by
    change Approaches _ _ (fun _ => Tokens.width ∅) 0
    simp only [Tokens.width_empty]
    exact ⟨fun _ _ => rfl, .of_forall fun _ _ _ => rfl,
      .of_forall fun _ => le_rfl, tendsto_const_nhds⟩
  bound := by
    refine ⟨1, .of_forall fun i => ?_⟩
    exact (((l.M.bench i).iso_iff _ _).mp
      ⟨(l.M.bench i).F.iso (l.wires i).unit.symm⟩).le.trans
      (l.M.bench i).rank_unit.le

variable (x : Years K S) (U : UFrame I)

abbrev Voice := ∀ i, (x i).bench.Arr ((x i).wires (tUnit K)) ((x i).wires (tUnit K))

@[expose] def Close (f : Voice x) :=
  ∀ᶠ i in U.f, (x i).bench.s.Supports (x i).regionSeed (f i)

variable [Serre.Available.{0}] (c : Seal.Mode) (F : Face) (m : S.Records)

abbrev point : ((x.lot U F m).core.seeds F.plainHead.eff).Obj :=
  (⟨one I K, warm _⟩, 0)

abbrev vertex : (x.scene U F m).seed.Obj :=
  ((x.lot U F m).take F.plainHead.eff).obj (point x U F m)

abbrev W : (x.venue U c F m).C.Obj :=
  ((x.scene U F m).gen c).obj (vertex x U F m)

theorem legal_stroke (f : Voice x) (hf : Close x U f) :
    (x.lot U F m).hedge.Legal (Shoot.fromWire _
      ((x.lot U F m).grain (one I K)) ((x.lot U F m).grain (one I K)) rfl f) where
  width := .of_forall fun _ => le_rfl
  supports := by
    apply Eventually.mono hf
    intro i h
    let a := ((x.lot U F m).grain (one I K)).atom i
    exact (Bench.Zone.placed _ (x i).regionSeed).ofEq (R := (x.lot U F m).M.R i)
        (a := a) (b := a) (t := 0) rfl (f := f i) h
  accepts := .of_forall fun _ => trivial

@[expose] def stroke (f : Voice x) (hf : Close x U f) : (x.lot U F m).Arrow (one I K) (one I K) where
  shoot := Shoot.fromWire _ _ _ rfl f
  legal := legal_stroke x U F m f hf

@[expose] def strokeEdge (f : Voice x) (hf : Close x U f) :
    ((x.lot U F m).core.seeds F.plainHead.eff).edge (point x U F m) (point x U F m) :=
  @Graph.BoxEdge.horizontal (x.lot U F m).core.graph (relief F.plainHead.eff)
    (point x U F m).1 (point x U F m).1 (stroke x U F m f hf) 0

@[expose] def speak (f : Voice x) (hf : Close x U f) : W x U c F m ⟶ W x U c F m :=
  ((x.scene U F m).gen c).map
    (((x.lot U F m).take F.plainHead.eff).map (strokeEdge x U F m f hf))

structure Note (x : Years K S) where
  voice : Voice x
  supported (i) : (x i).bench.s.Supports (x i).regionSeed (voice i)

omit [Serre.Available] in
theorem Note.close {x : Years K S} (U : UFrame I) (n : Note x) : Close x U n.voice :=
  .of_forall n.supported

abbrev chant (n : Note x) := speak x U c F m n.voice (n.close U)

@[instance_reducible, expose]
def Note.pull {x : Years K S} (n : Note x) {J} (f : J → I) : Note (x.pull f) where
  voice i := n.voice (f i)
  supported i := n.supported (f i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
