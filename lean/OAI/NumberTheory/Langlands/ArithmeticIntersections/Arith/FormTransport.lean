module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Form operations on maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith} {P Q : R.G}

namespace AddMap

variable (m : AddMap R S)

theorem integral_form_map (L : Form P) (M : Form Q) {f : Mor P Q}
    (h : L.Integral M f) : (m.form L).Integral (m.form M) (m.g.map f) :=
  (Bundle.integral_form ..).mpr (m.integral_bundle_map L.rep M.rep h)

theorem form_mono : Monotone (m.form (X := P)) := by
  intro L M h
  rw [Form.le_iff] at h ⊢
  simpa only [AF.map_aid] using m.integral_form_map L M h

theorem form_bundle (A : R.Bundle) :
    m.form A.form = (m.bundle A).form := by
  rw [form, le_antisymm_iff, Form.le_iff, Form.le_iff, Bundle.integral_form, Bundle.integral_form]
  constructor
  · simpa only [AF.map_aid] using! m.integral_bundle_map _ _ A.integral_ofRep
  · simpa only [AF.map_aid] using! m.integral_bundle_map _ _ A.integral_toRep

theorem form_reframe (L : Form P) (e : IsoA P Q) :
    m.form (L.reframe e) = (m.form L).reframe (m.g.iso e) := by
  rw [eq_comm, Form.reframe_eq_iff]
  exact ⟨m.integral_form_map _ _ (L.integral_reframe_hom e),
    m.integral_form_map _ _ (L.integral_reframe_inv e)⟩

end AddMap

namespace TMap

variable (m : TMap R S)

private theorem reframe_map_iso (A B : S.Bundle) (e : IsoA A.obj B.obj)
    (i : IsoA A.gen B.gen) (h : A.map B e.hom = i.hom) : A.form.reframe i = B.form := by
  have eq : A.mapIso B e = i := IsoA.ext h
  subst i
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem form_unit : m.form R.unit.form = S.unit.form.reframe m.tg.unit := by
  rw [AddMap.form_bundle]
  exact (reframe_map_iso _ _ m.tc.unit _ m.unit_hom).symm

theorem form_tensor (L : Form P) (M : Form Q) :
    m.form (L.tensor M) = ((m.form L).tensor (m.form M)).reframe (m.tg.mul P Q) := by
  rw [Form.tensor, AddMap.form_bundle, AddMap.form, AddMap.form, Bundle.tensor_form]
  exact (reframe_map_iso _ _ (m.tc.mul ..) _ (m.mul_hom L.rep M.rep)).symm

end TMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
