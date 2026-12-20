module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Draw
public import OAI.NumberTheory.BSD.C10.Scan.Tens
public import OAI.NumberTheory.BSD.C10.Mold.Direct
import OAI.NumberTheory.BSD.C06.Decor.StrictOps
import OAI.NumberTheory.BSD.C03.Form.LatTensor
import OAI.NumberTheory.BSD.C03.Form.LatProd
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.C03.Form.Tensor
public import OAI.NumberTheory.BSD.C03.Form.Prod
import OAI.NumberTheory.BSD.C03.Form.TensorMaps

/-!
# Sleeves and drawing respect tensors and finite copies
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10
variable {G : PhaseGroup} {B : Deck G}

namespace Mold.Sleeve

variable {a a' : B.A.N.Obj} {M : Mold B a} {M' : Mold B a'}
variable {S S' : B.A.Bundle} {i : S.fiber ⟶ₒ B.A.nG.obj a} {i' : S'.fiber ⟶ₒ B.A.nG.obj a'}

theorem tens (h : M.Sleeve S i) (h' : M'.Sleeve S' i') :
    (M.tens M').Sleeve (S ⊗ᵦ S') (i ⊗ₕ i') where
  range := by rw [Hom.range_tens, h.range, h'.range, tens_cut]
  embeds := by
    change AC.Form.Embeds _ (B.A.nb a ⊗ᵦ B.A.nb a').form _
    rw [AC.Bundle.tens_form, AC.Bundle.tens_form, tens_shift,
      neg_add, B.v.shift_tens_add]
    exact h.embeds.tens h'.embeds

theorem copies (h : M.Sleeve S i) (κ : Type) [Finite κ] :
    (M.copies κ).Sleeve (.pi (fun _ : κ => S)) (.piMap (fun _ => i)) where
  range := by simp only [Cut.piMap_range, h.range, copies_cut]
  embeds := by
    change AC.Form.Embeds _ (AC.Bundle.pi (fun _ : κ => B.A.nb a)).form _
    rw [AC.Bundle.pi_form, AC.Bundle.pi_form, copies_shift, B.v.shift_pi]
    exact .piMap (fun _ : κ => h.embeds)

end Mold.Sleeve

namespace Mid.Draw

variable {C : AC} [C.Tensor]
variable {I : Type} {u : Ultrafilter I}
variable {P : AC.Transport u (fun _ => B.A) C}
variable {a a' : I → B.A.N.Obj} {y y' : C.G.Obj}
variable {K : ∀ i, Mold B (a i)} {K' : ∀ i, Mold B (a' i)}
variable {h : P.G.Link (fun i => B.A.nG.obj (a i)) y}
variable {h' : P.G.Link (fun i => B.A.nG.obj (a' i)) y'}
variable {F : C.Form y} {F' : C.Form y'}

theorem tens (d : Draw P K h F) (d' : Draw P K' h' F') :
    Draw P (fun i => (K i).tens (K' i)) (h.tens h') (F.tens F') := by
  obtain ⟨S, j, l, s, r⟩ := d
  obtain ⟨S', j', l', s', r'⟩ := d'
  have e : F.tens F' = (F.bundle ⊗ᵦ F'.bundle).form := by
    rw [AC.Bundle.tens_form, F.bundle_form, F'.bundle_form]
  rw [e]
  apply of_link (fun i => (s i).tens (s' i)) (l.tens l')
  have k := r.tens r'
  rw [id_tens_id y y'] at k
  exact k

theorem copies (d : Draw P K h F) (κ : Type) [Finite κ] :
    Draw P (fun i => (K i).copies κ) (.pi (fun _ : κ => h)) (.pi (fun _ : κ => F)) := by
  obtain ⟨S, j, l, s, r⟩ := d
  have e : AC.Form.pi (fun _ : κ => F) = (AC.Bundle.pi (fun _ : κ => F.bundle)).form := by
    simp only [AC.Bundle.pi_form, F.bundle_form]
  rw [e]
  exact of_link (fun i => (s i).copies κ) (.pi (fun _ : κ => l))
    (Transport.Link.rel_piMap (fun _ : κ => r))

end Mid.Draw
end OAI.NumberTheory.BSD.C10
