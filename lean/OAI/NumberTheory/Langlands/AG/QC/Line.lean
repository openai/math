module

public import OAI.NumberTheory.Langlands.AG.FrobeniusAbsolute
public import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow
public import OAI.NumberTheory.Langlands.AG.QC.LocalTest
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-!
# Absolute Frobenius raises lines to the p-th power
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y : Space k}


namespace QC.Line

open scoped TensorProduct

variable (L : QC.Line X) {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

def purePower : (n : ℕ) → L.sheaf.obj x → (L.pow n).sheaf.obj x
| 0, _ => (1 : A)
| 1, v => v
| n+2, v => purePower (n+1) v ⊗ₜ[A] v

lemma coeff_purePower (e : L.Frame x) (n : ℕ) (v : L.sheaf.obj x) :
    (e.pow n).coeff (L.purePower n v) = (e.coeff v)^n := by
  induction n with
  | zero => rw [_root_.pow_zero, purePower]; rfl
  | succ n ih =>
    cases n with
    | zero => rw [_root_.pow_one, purePower]; rfl
    | succ n =>
      rw [purePower, pow_succ, ← ih]
      rfl

lemma purePower_map (φ : A ⟶ B) (h : X.map φ x = y) (n : ℕ) (v : L.sheaf.obj x) :
    L.purePower n (L.sheaf.map φ h v) = (L.pow n).sheaf.map φ h (L.purePower n v) := by
  induction n with
  | zero => rw [purePower,purePower]; exact (map_one φ.hom).symm
  | succ n ih =>
    cases n with
    | zero => rw [purePower,purePower]; rfl
    | succ n => rw [purePower, purePower, ih]; rfl

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

def frobPower (x : X A) : L.sheaf.obj x →ₛₗ[pfrob A p] (L.pow p).sheaf.obj x where
  toFun := L.purePower p
  map_add' u v := by
    refine QC.eq_of_map_local _ _ fun B _ φ => ?_
    obtain ⟨e⟩ := Frame.nonempty L (X.map φ x)
    apply (e.pow p).coeff_injective
    rw [QC.map_add', ← purePower_map, ← purePower_map, ← purePower_map,
      Frame.coeff_add, coeff_purePower, coeff_purePower, coeff_purePower, QC.map_add', Frame.coeff_add]
    exact map_add (pfrob B p) _ _
  map_smul' a v := by
    refine QC.eq_of_map_local _ _ fun B _ φ => ?_
    obtain ⟨e⟩ := Frame.nonempty L (X.map φ x)
    change _ = (L.pow p).sheaf.map φ rfl (a^p • L.purePower p v)
    apply (e.pow p).coeff_injective
    rw [QC.map_smul', ← purePower_map, ← purePower_map, Frame.coeff_smul,
      coeff_purePower, coeff_purePower, QC.map_smul', Frame.coeff_smul, map_pow]
    exact mul_pow _ _ _

def frobPowerLift (x : X A) :
    ((QC.frobPull p X).obj L.sheaf).obj x →ₗ[A] (L.pow p).sheaf.obj x :=
  (L.sheaf.isBC_toFrobPull p x).lift (L.frobPower p x)

lemma frobPowerLift_apply (v : L.sheaf.obj x) :
    frobPowerLift L p x (L.sheaf.toFrobPull p x v) = L.purePower p v :=
  (L.sheaf.isBC_toFrobPull p x).lift_apply (L.frobPower p x) v

def frobPowerMap : (QC.frobPull p X).obj L.sheaf ⟶ (L.pow p).sheaf :=
  Hom.mk' (frobPowerLift L p) (by
    intro A B x y φ h v
    induction v using (L.sheaf.isBC_toFrobPull p x).inductionOn with
    | mem v => rw [← toFrobPull_map, frobPowerLift_apply, frobPowerLift_apply, purePower_map]
    | add _ _ ih jh => rw [QC.map_add', map_add, map_add, QC.map_add', ih, jh]
    | smul _ _ ih => rw [QC.map_smul', map_smul, map_smul, QC.map_smul', ih])

lemma frobPowerMap_apply (v : L.sheaf.obj x) :
    (L.frobPowerMap p).app x (L.sheaf.toFrobPull p x v) = L.purePower p v := frobPowerLift_apply L p v

instance : IsIso (L.frobPowerMap p) := by
  have h : ((QC.frobPull p X).obj L.sheaf).IsLine := fun _ x => L.isLine ((X.relFrob p).app x)
  apply (isIso_iff_surjective_rank _ h.isBundle (L.pow p).isLine.isBundle).mpr
  refine ⟨Surjective.of_local ?_, fun t => by rw [h.fiberRank, (L.pow p).isLine.fiberRank]⟩
  intro A _ x v
  obtain ⟨e⟩ := Frame.nonempty L x
  refine ⟨(e.pow p).coeff v • L.sheaf.toFrobPull p x e.vec, ?_⟩
  rw [Hom.app_smul, frobPowerMap_apply]
  apply (e.pow p).coeff_injective
  rw [Frame.coeff_smul, coeff_purePower, Frame.coeff_vec, one_pow]
  exact mul_one _

def frobPowerIso : (QC.frobPull p X).obj L.sheaf ≅ (L.pow p).sheaf :=
  asIso (L.frobPowerMap p)

end QC.Line
end OAI.NumberTheory.Langlands.AG
