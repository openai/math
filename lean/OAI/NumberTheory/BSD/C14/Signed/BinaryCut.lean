module

public import OAI.NumberTheory.BSD.C14.Signed.Binary
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-! # Cylinder embeddings of binary pages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BinaryData
open ShaFiniteness Stage

variable {C : Stage} [C.Tensor] [C.Full] (b : BinaryData C)
variable {s t u : Finset ℕ}

abbrev cuts (s : Finset ℕ) := (powObj b.bit s).Cut

def leftCut (d : Disjoint s t) (h : s ∪ t = u) (U : b.cuts s) : b.cuts u :=
  (b.merge d h).hom.map (U ⊗ₛ ⊤)

def rightCut (d : Disjoint s t) (h : s ∪ t = u) (U : b.cuts t) : b.cuts u :=
  (b.merge d h).hom.map (⊤ ⊗ₛ U)

variable [C.TensorVol]

lemma vol_pow (hv : b.bit.vol = 1) (s) : (powObj b.bit s).vol = 1 := by
  simp only [powObj, Obj.vol_tensor, hv, Finset.prod_const_one]

lemma embed_left (d : Disjoint s t) (h : s ∪ t = u) :
    Embed (powObj b.bit t).vol (b.leftCut d h) := by
  unfold leftCut
  simp_rw [← Obj.tensRight_cut]
  rw [← one_mul (powObj b.bit _).vol]
  exact (b.merge d h).embed.comp (Obj.embed_tensRight ..)

lemma embed_right (d : Disjoint s t) (h : s ∪ t = u) :
    Embed (powObj b.bit s).vol (b.rightCut d h) := by
  unfold rightCut
  simp_rw [← Obj.tensLeft_cut]
  rw [← one_mul (powObj b.bit _).vol]
  exact (b.merge d h).embed.comp (Obj.embed_tensLeft ..)

end OAI.NumberTheory.BSD.BinaryData
