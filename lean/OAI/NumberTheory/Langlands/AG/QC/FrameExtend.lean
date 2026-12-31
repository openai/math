module

public import OAI.NumberTheory.Langlands.AG.ExtensionAPI
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.QC.TensorAdjunction

/-! # Extending chart elements to homomorphisms -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.QC

open CategoryTheory Space
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k}
variable {L : Line X} {M : QC X} {A : CommAlgCat.{0} k}

lemma contract_vec (s : (M.tensor L.sheaf).Sec) {x : X A} (e : L.Frame x) (v : M.obj x)
    (h : s.eval x = v ⊗ₜ[A] e.vec) :
    ∃ f : L.dual.sheaf ⟶ M, f.app x e.dual.vec = v := by
  refine ⟨(tensorLid _).inv ≫ contraction L.bund _ M s.hom, ?_⟩
  simp
  rw [contraction_apply L.bund (M := unit X) (N := M) s.hom]
  rw [uncurry_tmul]
  simp [h]
  exact (happ_contractionIso L.bund v e.vec e.dual.vec).trans (by simp)

variable [ExtensionAPI] [QcqsScheme X]

/-- Any element on a chart defined by a section can be reached by a
hom from a power of the line. -/
lemma chart_extend (c : Chart X) (s : L.sheaf.Sec) (h : c.range = s.nonvanishing)
    (v : M.obj c.x) :
    ∃ (n : ℕ) (f : (L.pow n).dual.sheaf ⟶ M) (e : (L.pow n).dual.Frame c.x),
      f.app c.x e.vec = v := by
  let j := c.ι
  have r : Set.range (ptMap j) = s.nonvanishing := c.range_ptMap.trans h
  revert v
  rw [show c.x = j.app (𝟙 _) from (ofPoint_id _).symm]
  intro v
  let u := specSec (M := (pull j).obj M) v
  obtain ⟨n,a,t,E⟩ := ((Filter.eventually_gt_atTop 0).and
    (ExtensionAPI.extend s c.openImm r u)).exists
  obtain ⟨e,d⟩ := ((L.powSec s n).away_mem_line (j.app (𝟙 _))).mp fun p => by
    rw [L.nonvanishing_powSec s a, ← r]
    exact ⟨_,ptMap_point _ _ p⟩
  obtain ⟨f,F⟩ := contract_vec t e v (by
    rw [d]
    change (t.pull j).eval (𝟙 _) = _
    erw [E,Sec.eval_tensor]
    rw [show u.eval (𝟙 _) = v from specMap_id _]
    rfl)
  exact ⟨n,f,e.dual,F⟩

end OAI.NumberTheory.Langlands.AG.QC
