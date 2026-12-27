module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Gate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut

/-!
# Gate lifting for charged modifications
-/

public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.P2.SimpleScore BSD.FullSha

variable {A : Arith.{u}} {V M : A.C}

namespace BSD.FullSha.Gate

variable {V' : A.C} {u v : Gate V M} {u' v' : Gate V' M}

theorem Hom.refl (f : V ⟶ V') (M : A.C) : Hom f (M := M) (.refl _) (.refl _) := by
  simp [Hom]

theorem Hom.trans {f : V ⟶ V'} (h : Hom f u u') (h' : Hom f v v') :
    Hom f (u ≪≫ v) (u' ≪≫ v') := by
  unfold Hom at *
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, h', ← Category.assoc, h, Category.assoc]

theorem Hom.unique [Bundle M] {f : V ⟶ V'} [Mono f]
    (h : Hom f u u') (h' : Hom f v u') : u = v :=
  Iso.ext ((cancel_mono (f ▷ M)).mp (Eq.trans h (Eq.symm h')))

/-- To lift through a marker monomorphism, a single containment suffices. -/
theorem exists_restrict [Bundle M] (f : V ⟶ V') [Mono f] (u' : Gate V' M)
    (h : (imageSubobject (f ▷ M)).push u'.hom ≤ imageSubobject (f ▷ M)) :
    ∃ u : Gate V M, Hom f u u' := by
  replace h := eq_of_subdeg_le h
    (eq_of_le_of_size_eq (liftCut_mono h) (by rw [liftCut_push, size_pushCut_mono]))
    (subdeg_push_mono _ _).ge
  rw [← Subobject.image_comp, imageSubobject_mono, imageSubobject_mono] at h
  exact ⟨Subobject.isoOfMkEqMk _ _ h, by simp [Hom]⟩

end BSD.FullSha.Gate

namespace BSD.P2.H.Region

variable [Bundle V] [Bundle M] {ι : Type*} [Fintype ι]
variable (R : Region A ι) (Q : ι → SimpleScore (Cut V))

theorem exists_liftGate (hr : ∀ i, (Q i).Rational) (h0 : ∀ i, Q i ≤ 0)
    (F : Gate V M) (hp : ∀ i t, F.Preserves ((Q i).level t)) :
    ∃ f : Gate (R.modify Q : A.C) M, Gate.Hom (R.modify Q).arrow f F := by
  apply Gate.exists_restrict
  have ht := R.modify_tensor hr (fun _ => rational_zero (X := M)) h0 (fun _ => le_rfl)
  rw [modify_zero, tensor_top_image] at ht
  simp_rw [tensor_zero] at ht
  rw [← ht]
  exact R.push_modify_le (fun i => (hr i).cylL _) (fun i => (hr i).cylL _)
    _ (fun i t => (hp i t).eq.le)


/-- Lift a gate from the original pair through a modification that only
charges the marker. Requires only preservation at generic cuts. -/
def liftGate (hr : ∀ i, (Q i).Rational) (h0 : ∀ i, Q i ≤ 0)
    (F : Gate V M) (hp : ∀ i t, F.Preserves ((Q i).level t)) :
    Gate (R.modify Q : A.C) M :=
  (R.exists_liftGate Q hr h0 F hp).choose

theorem hom_liftGate (hr : ∀ i, (Q i).Rational) (h0 : ∀ i, Q i ≤ 0)
    (F : Gate V M) (hp : ∀ i t, F.Preserves ((Q i).level t)) :
    Gate.Hom (R.modify Q).arrow (R.liftGate Q hr h0 F hp) F :=
  (R.exists_liftGate Q hr h0 F hp).choose_spec

end BSD.P2.H.Region

end OAI.NumberTheory.BirchSwinnertonDyer
