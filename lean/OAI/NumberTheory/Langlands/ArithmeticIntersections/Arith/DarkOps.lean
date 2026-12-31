module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Operations on negative twists
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {u v : R.UnitForm}

theorem Form.vadd_neg_le_self (hu : u ≤ 0) {P : R.G} (L : Form P) : u +ᵥ L ≤ L :=
  (Form.vadd_mono hu le_rfl).trans_eq (zero_vadd ..)

namespace Bundle

variable (A : R.Bundle)

theorem dark_mono (h : u ≤ v) (hv : v ≤ 0) : A.dark u ≤ A.dark v :=
  (A.shadow_le_shadow (Form.vadd_neg_le_self (h.trans hv) _) (Form.vadd_neg_le_self hv _)).mpr
    (Form.vadd_mono h le_rfl)

@[simp] theorem dark_zero : A.dark 0 = ⊤ := by simp [dark]

theorem fiber_dark (hu : u ≤ 0) : A.fiber (A.dark u) = ⊤ :=
  A.fiber_shadow (Form.vadd_neg_le_self hu _)

theorem unit_dark (u : R.UnitForm) : R.unit.dark u = R.unit.shadow u := by
  change R.unit.shadow (u + 0) = _
  rw [add_zero]

theorem dark_tensor_left (B : R.Bundle) (hu : u ≤ 0) :
    (A.tensor B).dark u = (tRight _).sub (A.dark u) := by
  rw [dark, ← tensor_form, ← Form.vadd_tensor,
    shadow_tensor _ _ (Form.vadd_neg_le_self hu _) le_rfl, shadow_self, Sb.tensor_top]
  rfl

theorem dark_tensor_right (B : R.Bundle) (hu : u ≤ 0) :
    (A.tensor B).dark u = (tLeft _).sub (B.dark u) := by
  rw [dark, ← tensor_form, ← Form.tensor_vadd,
    shadow_tensor _ _ le_rfl (Form.vadd_neg_le_self hu _), shadow_self, Sb.top_tensor]
  rfl

theorem eclipse_shadow (hu : u ≤ 0) {L : Form A.gen} (h : L ≤ A.form) :
    u.eclipse (A.shadow L) = A.shadow (u +ᵥ L) := by
  rw [Form.eclipse, ← shadow_tensor R.unit A hu h,
    push_shadow (R.unit.tensor A) _ A _ _ A.map_tLUnit_hom, Form.vadd_def]
  rw [← tensor_form]
  exact Form.tensor_mono hu h

theorem eclipse_top (hu : u ≤ 0) :
    u.eclipse ⊤ = A.dark u := by
  rw [← A.shadow_self, A.eclipse_shadow hu le_rfl]
  rfl

theorem eclipse_dark (hu : u ≤ 0) (hv : v ≤ 0) :
    u.eclipse (A.dark v) = A.dark (u + v) := by
  rw [dark, A.eclipse_shadow hu (Form.vadd_neg_le_self hv _), ← add_vadd]
  rfl

theorem eclipse_sat (hu : u ≤ 0) (S : Sb A.obj) (hs : IsBundle S.quot) :
    u.eclipse S = A.dark u ⊓ S := by
  rw [← A.eclipse_top hu, Form.eclipse,
    Sb.tensor_eq_inf_of_monic _ S ((R.exact_right _).map_monic (Sb.incl_monic _)),
    (tLUnit _).hom_monic.push_inf, ← Sb.top_tensor, Sb.lunit_push_tensor, ← Sb.tensor_top]
  rfl

end Bundle

namespace Form

open CategoryTheory.Langlands

variable {X Y : R.C}

theorem eclipse_mono (h : u ≤ v) (hv : v ≤ 0) {S T : Sb X} (hle : S ≤ T) :
    u.eclipse S ≤ v.eclipse T :=
  Mor.push_mono _ (Sb.tensor_mono
    ((R.unit.shadow_le_shadow (h.trans hv) hv).mpr h) hle)

@[simp] theorem zero_eclipse (S : Sb X) : (0 : R.UnitForm).eclipse S = S := by
  rw [eclipse, show (0 : R.UnitForm) = R.unit.form from rfl, Bundle.shadow_self,
    Sb.lunit_push_tensor]

variable (u)

theorem eclipse_monotone : Monotone (u.eclipse (X := X)) :=
  fun _ _ h => Mor.push_mono _ (Sb.tensor_mono le_rfl h)

@[simp] theorem eclipse_bot : u.eclipse (⊥ : Sb X) = ⊥ := by simp [eclipse]

theorem eclipse_le (S : Sb X) : u.eclipse S ≤ S :=
  le_trans (Mor.push_mono _ (Sb.tensor_mono le_top le_rfl)) (Sb.lunit_push_tensor _).le

theorem eclipse_sup (S T : Sb X) : u.eclipse (S ⊔ T) = u.eclipse S ⊔ u.eclipse T := by
  rw [eclipse, Sb.tensor_sup, Mor.push_sup]
  rfl

theorem eclipse_push (f : Mor X Y) (S : Sb X) :
    u.eclipse (f.push S) = f.push (u.eclipse S) := by
  rw [eclipse, eclipse, ← Mor.seq_push, ← tLUnit_nat,
    Mor.seq_push, Sb.push_tensor, Mor.aid_push]

theorem eclipse_tensor (S : Sb X) (T : Sb Y) :
    u.eclipse (S.tensor T) = (u.eclipse S).tensor T := by
  rw [eclipse, ← Sb.assoc_push_tensor, ← Mor.seq_push]
  erw [tAssoc_tLUnit,
    Sb.push_tensor, Mor.aid_push]
  rfl

theorem eclipse_tensor' (S : Sb X) (T : Sb Y) :
    u.eclipse (S.tensor T) = S.tensor (u.eclipse T) := by
  rw [← Sb.braid_push_tensor T S, eclipse_push, eclipse_tensor, Sb.braid_push_tensor]

theorem eclipse_inf [IsBundle X] (S T : Sb X) :
    u.eclipse (S ⊓ T) = u.eclipse S ⊓ u.eclipse T := by
  have h : ((R.unit.shadow u).incl ▷ₐ X).Monic :=
    (R.exact_right _).map_monic (Sb.incl_monic _)
  simp only [eclipse, Sb.tensor_eq_push_left]
  rw [(R.exact_left _).sub_inf, h.push_inf, (tLUnit _).hom_monic.push_inf]

variable {u}

theorem add_eclipse (hu : u ≤ 0) (hv : v ≤ 0) (S : Sb X) :
    (u + v).eclipse S = u.eclipse (v.eclipse S) := by
  change _ = u.eclipse ((tLUnit _).hom.push ((R.unit.shadow v).tensor S))
  rw [eclipse_push, eclipse_tensor, R.unit.eclipse_shadow hu hv]
  rfl

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
