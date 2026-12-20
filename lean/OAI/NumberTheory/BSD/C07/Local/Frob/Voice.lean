module
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
import OAI.NumberTheory.BSD.C07.Spin.Push
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.Mat.Scalars

/-!
# Copies of Voices
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Voice

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

variable {C : Stage} {E : Geo} {K : C.Scalars Kalg} {x : Axis} {p : Set ℚ}
variable {X : ℚ → C.Obj} (v : Voice X) (ι : Type) [Finite ι]

def copies : Voice (fun d => C.copies ι (X d)) where
  op a b s := Hom.piMap (fun _ => v.op a b s)

@[simp] lemma copies_op (a b : ℚ) (s) :
    (v.copies ι).op a b s = Hom.piMap (fun _ => v.op a b s) := rfl

variable {v}

lemma Valid.copies (hv : v.Valid E K x p) :
    (v.copies ι).Valid E K x p := by
  let F : AddFun C C :=
    { obj := C.copies ι
      map := fun f => Hom.piMap (fun _ => f)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_add := fun _ _ => rfl }
  have he {X Y Z} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Exact g) : (F.map f).Exact (F.map g) := by
    dsimp [Hom.Exact, F] at *
    rw [Cut.piMap_range, Cut.piMap_ker, h]
  have : F.Exact :=
    { map_lexact := fun h => ⟨Hom.injective_piMap (fun _ => h.1), he h.2⟩
      map_rexact := fun h => ⟨he h.1, Hom.surjective_piMap (fun _ => h.2)⟩ }
  have h : F.Linear K K := fun _ _ => (K.map_pi _ _).symm
  exact hv.push h

end OAI.NumberTheory.BSD.C07.Voice
