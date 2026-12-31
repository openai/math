module

public import OAI.NumberTheory.Langlands.Recording.Desk
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersScore
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Reference flags after recording

The flags live after applying an exact rank realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C D : Ac} {S : Type} [Finite S]

/-- Map of cuts in sector coordinates. -/
def AF.biproCut [Abel C] [Abel D] (f : AF C D) {X : S → C} (U : Sb (bipro X)) :
    Sb (bipro fun s => f (X s)) :=
  (f.biproIso X).sub (f.sub U)

lemma STFun.sub_cyl [SemTensor C] [SemTensor D] [Abel C] [Abel D]
    [TensorExact C] [TensorExact D] (f : STFun C D) (hf : f.Exact)
    {X : C} (U : Sb X) (Y : C) :
    (f.mul X Y).sub ((tRight (f Y)).sub (f.sub U)) = f.sub ((tRight Y).sub U) := by
  rw [← U.range_incl, hf.sub_range, (tRight_exact _).sub_range, (tRight_exact _).sub_range,
    hf.sub_range]
  change (f.mul X Y).hom.push (f.map U.incl ▷ₐ f Y).range = (f.map (U.incl ▷ₐ Y)).range
  rw [← Mor.range_seq, ← (f.mul _ _).hom_epic.range_seq (f.map (U.incl ▷ₐ Y)),
    ← f.mul_nat, AF.map_aid]

namespace Recording.Desk

open Equiv

variable [Tensor C] [Tensor D]
  [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
variable {I L : Type} [Finite I] (R : Desk C I L)
variable (f : TFun C D) {X : S → C} (p : S → Perm I)
  (F : Score (Sb (bipro fun s => f (X s))))

def start : Score (Sb (f (bipro X ⊗ₒ R.slot))) :=
  (f.mul _ _).score
    ((tRight_scales (f R.slot)).score ((f.biproIso X).symm.score F))

variable [LinearOrder I] [Finite L] [LinearOrder L]

abbrev sectorsAfter (X : S → C) (l : I → L) (s : S) :=
  f (R.pieces X l s)

/-- Reference flag in each answer's sector coordinates. -/
def run (l : I → L) : Score (Sb (bipro (R.sectorsAfter f X l))) :=
  (f.biproIso (R.pieces X l)).score
    (((R.layers X p).map f.toAF).score (toLex l) (R.start f F))

lemma run_lift [Abel C] [TensorExact C] (hf : f.Exact) (hr : R.Ready)
    (t : ℝ) (U : Sb (bipro X)) (hU : f.biproCut U = F.ge t) (l : I → L) :
    f.biproCut (R.cut p l U) = (R.run f p F l).ge t := by
  erw [run, IsoA.ge_score, ((R.valid_layers p hr).map hf).ge_score, start, IsoA.ge_score,
    AF.Scales.ge_score, IsoA.ge_score, ← hU, AF.biproCut, AF.biproCut]
  have cancel (e : IsoA (f (bipro X)) (bipro fun s => f (X s))) (V) :
      e.symm.sub (e.sub V) = V := by
    change e.inv.push (e.hom.push V) = V
    rw [← Mor.seq_push, e.hom_inv, Mor.aid_push]
  rw [cancel, f.sub_cyl hf, Layers.cut_map _ hf]
  rfl

end Recording.Desk
end OAI.NumberTheory.Langlands
