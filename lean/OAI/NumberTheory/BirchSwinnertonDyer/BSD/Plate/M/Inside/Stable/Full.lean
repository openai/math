module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.TensorLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.EdgeLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQCup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Exchange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.ReadLaws

/-!
# Full model for M

Simultaneously meeting the API constraints.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

public structure Full where
  core : Core
  tensor : TensorLaws core
  edge : EdgeLaws core
  beta {X Y} (f : core.hom X Y) (Z) (y z) :
    core.pull (core.right Z f) (Y.bqCross Z y z) = X.bqCross Z (core.pull f y) z

private def coreS : Core where
  toCell := cell
  pull := pull
  pull_lift := pull_carry
  pull_comp := pull_seq
  degree := pull_grade
  right := right
  iso := isoS
  pad := padS
  gap := gapS
  gm := gmS
  descend := descendS
  epi {_ _ _ s} h _ _ k z := by
    refine eff_epi (split_strong h) k ?_
    rw [← carry_eff]; exact z
  epi_right {_ _ _ Z _} h _ _ k z := by
    refine eff_epi ((split_strong h).right Z) k ?_
    rw [eff_right,← carry_eff]; exact z

private def edgeS : EdgeLaws coreS where
  equivariant := equivariant
  read := readout
  detect := detectS
  part := partS
  left := leftS
  right := rightS
  cone := read_cone

private lemma assocS {X Y} (x : X ⟶ˢ Y) (Z W : Obj) :
    right W (right Z x) ≫ˢ carry (Dia.associator Y Z W).hom =
      carry (Dia.associator X Z W).hom ≫ˢ right (Z.tensor W) x := by
  rw [carry_eff,carry_eff]; exact alpha_natural ..

private lemma braidS {X Y} (x : X ⟶ˢ Y) (Z : Obj) :
    right Z x ≫ˢ carry (Dia.braiding Y Z).hom =
      carry (Dia.braiding X Z).hom ≫ˢ left Z x := by
  rw [carry_braid]
  erw [carry_braid]
  exact beta_natural ..

private def tensorS : TensorLaws coreS where
  left := left
  pure_r Z h := pure_r Z h
  pure_l Z h := pure_l Z h
  comp_r := seq_right
  comp_l := seq_left
  lift_r := carry_right
  lift_l := carry_left
  exchange h k := by rw [Dia.sg_smul_eq_tw]; exact interchange h k
  braid := braidS
  assoc := assocS
  pr := pr_natural

public noncomputable opaque full : Full := ⟨coreS,tensorS,edgeS,beta⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
