module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Reg
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Localization.Module


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Module Function

variable {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
variable {ι κ : Type*}

lemma mem_torsion_int {x : X} : x ∈ Submodule.torsion ℤ X ↔ IsOfFinAddOrder x := by
  change x ∈ (Submodule.torsion ℤ X).toAddSubgroup ↔ _
  rw [Submodule.torsion_int]
  exact Iff.rfl

lemma modTor_eq_zero {x : X} : modTor X x = 0 ↔ IsOfFinAddOrder x :=
  Submodule.Quotient.mk_eq_zero _ |>.trans mem_torsion_int

lemma modTor_surjective (X : Type*) [AddCommGroup X] : Surjective (modTor X) :=
  Submodule.mkQ_surjective _

lemma finrank_modTor (X : Type*) [AddCommGroup X] : finrank ℤ (ModTor X) = finrank ℤ X :=
  finrank_quotient_eq_of_le_torsion le_rfl

lemma noTor_modTor (X : Type*) [AddCommGroup X] : IsAddTorsionFree (ModTor X) :=
  isTorsionFree_int_iff_isAddTorsionFree.mp
    Submodule.QuotientTorsion.instIsTorsionFree

lemma finite_modTor (X : Type*) [AddCommGroup X] [Module.Finite ℤ X] :
    Module.Finite ℤ (ModTor X) :=
  Module.Finite.quotient ℤ _

attribute [local instance] noTor_modTor finite_modTor

section
variable (X) [Module.Finite ℤ X]

lemma free_modTor : Module.Free ℤ (ModTor X) := free_of_finite_type_torsion_free'

lemma finite_torsion : _root_.Finite (Submodule.torsion ℤ X) :=
  finite_of_fg_torsion _ Submodule.torsion_isTorsion

lemma torOrd_pos : 0 < torOrd X :=
  have := finite_torsion X
  Nat.card_pos

lemma exists_basisMod : ∃ x : Fin (finrank ℤ X) → X, BasisMod x := by
  have := free_modTor X
  let b := finBasisOfFinrankEq ℤ (ModTor X) (finrank_modTor X)
  choose x hx using fun i => modTor_surjective X (b i)
  exact ⟨x,b,hx⟩

end

def ModTor.lift [IsAddTorsionFree Y] (f : X →+ Y) : ModTor X →ₗ[ℤ] Y :=
  Submodule.liftQ _ f.toIntLinearMap fun _ hx =>
    (f.isOfFinAddOrder (mem_torsion_int.mp hx)).eq_zero'

@[simp] lemma ModTor.lift_modTor [IsAddTorsionFree Y] (f : X →+ Y) (x : X) :
    ModTor.lift f (modTor X x) = f x := rfl

def ModTor.map (f : X →+ Y) : ModTor X →ₗ[ℤ] ModTor Y :=
  lift ((modTor Y).toAddMonoidHom.comp f)

@[simp] lemma ModTor.map_modTor (f : X →+ Y) (x : X) :
    ModTor.map f (modTor X x) = modTor Y (f x) := rfl

def ModTor.congr (e : X ≃+ Y) : ModTor X ≃ₗ[ℤ] ModTor Y where
  __ := ModTor.map e
  invFun := ModTor.map e.symm
  left_inv := fun z => by
    obtain ⟨x,rfl⟩ := modTor_surjective X z
    exact congrArg (modTor X) (e.left_inv x)
  right_inv := fun z => by
    obtain ⟨y,rfl⟩ := modTor_surjective Y z
    exact congrArg (modTor Y) (e.right_inv y)

@[simp] lemma ModTor.congr_modTor (e : X ≃+ Y) (x : X) :
    ModTor.congr e (modTor X x) = modTor Y (e x) := rfl

lemma torOrd_congr (e : X ≃+ Y) : torOrd X = torOrd Y :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    rw [mem_torsion_int, mem_torsion_int]
    refine ⟨fun h => (e : X →+ Y).isOfFinAddOrder h, fun h => ?_⟩
    rw [← e.left_inv x]
    exact (e.symm : Y →+ X).isOfFinAddOrder h)

namespace BasisMod

variable {x : ι → X} (hx : BasisMod x)

def basis (hx : BasisMod x) : Basis ι ℤ (ModTor X) :=
  hx.choose

@[simp] lemma basis_apply (i : ι) : hx.basis i = modTor X (x i) :=
  (hx.choose_spec i).symm

include hx

lemma finrank [Fintype ι] : Module.finrank ℤ X = Fintype.card ι :=
  (finrank_modTor X).symm.trans (finrank_eq_card_basis hx.basis)

lemma map (e : X ≃+ Y) : BasisMod (fun i => e (x i)) :=
  ⟨hx.basis.map (ModTor.congr e), by
    intro i
    rw [Basis.map_apply, basis_apply]
    exact (ModTor.congr_modTor e (x i)).symm⟩

lemma reindex (e : κ ≃ ι) : BasisMod (fun i => x (e i)) :=
  ⟨hx.basis.reindex e.symm, by simp⟩

lemma ext [IsAddTorsionFree Y] {f g : X →+ Y} (h : ∀ i, f (x i) = g (x i)) : f = g := by
  have l : ModTor.lift f = ModTor.lift g := hx.basis.ext (by simpa)
  exact AddMonoidHom.ext fun a => LinearMap.congr_fun l (modTor X a)

lemma det_change [Fintype ι] [DecidableEq ι] (h : X →+ Y →+ ℚ)
    (x' : ι → X) (y : ι → Y) :
    (Matrix.of fun i j => h (x' i) (y j)).det =
      hx.basis.det (fun i => modTor X (x' i)) *
      (Matrix.of fun i j => h (x i) (y j)).det := by
  let B := hx.basis.toMatrix (fun i => modTor X (x' i))
  let c := Int.castRingHom ℚ
  have e : (Matrix.of fun i j => h (x' i) (y j)) =
      (c.mapMatrix B).transpose * Matrix.of fun i j => h (x i) (y j) := by
    ext i j
    have t := congrArg (ModTor.lift (h.flip (y j))) (hx.basis.sum_repr (modTor X (x' i)))
    simp only [map_sum, map_smul, ModTor.lift_modTor, AddMonoidHom.flip_apply] at t
    have lift_apply (a : X) :
        ModTor.lift (h.flip (y j)) (Submodule.Quotient.mk a) = h a (y j) := rfl
    simpa [Matrix.mul_apply, B, c, Basis.toMatrix_apply, lift_apply] using t.symm
  rw [e, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det]
  rfl

lemma abs_det_eq [Fintype ι] [DecidableEq ι] (h : X →+ Y →+ ℚ)
    {x' : ι → X} (hx' : BasisMod x') (y : ι → Y) :
    |(Matrix.of fun i j => h (x' i) (y j)).det| =
      |(Matrix.of fun i j => h (x i) (y j)).det| := by
  rw [hx.det_change, abs_mul, show (fun i => modTor X (x' i)) = ⇑hx'.basis from by ext; simp]
  rcases Int.isUnit_iff.mp (hx.basis.isUnit_det hx'.basis) with e | e <;> simp [e]

end BasisMod

namespace IsRegulator

variable {h : X →+ Y →+ ℚ} {r : ℚ}

lemma flip (H : IsRegulator h r) : IsRegulator h.flip r := by
  obtain ⟨n,x,y,hx,hy,rfl⟩ := H
  refine ⟨n,y,x,hy,hx,?_⟩
  rw [← Matrix.det_transpose]
  rfl

lemma rank_eq (H : IsRegulator h r) : finrank ℤ X = finrank ℤ Y := by
  obtain ⟨_,_,_,hx,hy,_⟩ := H
  rw [hx.finrank, hy.finrank]

lemma det [Fintype ι] [DecidableEq ι] (H : IsRegulator h r)
    {x : ι → X} {y : ι → Y} (hx : BasisMod x) (hy : BasisMod y) :
    |(Matrix.of fun i j => h (x i) (y j)).det| = r := by
  obtain ⟨n,x',y',hx',hy',rfl⟩ := H
  let e := hx.basis.indexEquiv hx'.basis
  rw [← Matrix.det_submatrix_equiv_self e]
  rw [(hx'.reindex e).abs_det_eq h hx]
  rw [← Matrix.det_transpose, show
    (Matrix.of fun i j => h (x' (e i)) (y j)).transpose =
      Matrix.of (fun i j => h.flip (y i) (x' (e j))) from rfl]
  rw [(hy'.reindex e).abs_det_eq h.flip hy, ← Matrix.det_transpose]
  rfl

lemma unique (H : IsRegulator h r) {s : ℚ} (Hs : IsRegulator h s) : r = s := by
  obtain ⟨_,_,_,hx,hy,rfl⟩ := H
  exact Hs.det hx hy

lemma nonneg (H : IsRegulator h r) : 0 ≤ r := by
  obtain ⟨_,_,_,_,_,rfl⟩ := H
  exact abs_nonneg _

lemma rank_zero (H : IsRegulator h r) (hX : finrank ℤ X = 0) : r = 1 := by
  obtain ⟨n,_,_,hx,_,rfl⟩ := H
  rw [hx.finrank, Fintype.card_fin] at hX
  subst n
  rw [Matrix.det_isEmpty, abs_one]

lemma congr (H : IsRegulator h r) (e : X ≃+ Z) (f : Y ≃+ W)
    {g : Z →+ W →+ ℚ} (hg : ∀ x y, g (e x) (f y) = h x y) :
    IsRegulator g r := by
  obtain ⟨n,_,_,hx,hy,rfl⟩ := H
  exact ⟨n,_,_,hx.map e,hy.map f, by simp_rw [hg]⟩

end IsRegulator

lemma regulator_exists [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (h : X →+ Y →+ ℚ) (eq : finrank ℤ X = finrank ℤ Y) :
    ∃ r, IsRegulator h r := by
  obtain ⟨x,hx⟩ := exists_basisMod X
  obtain ⟨y,hy⟩ : ∃ y : Fin (finrank ℤ X) → Y, BasisMod y := eq.symm ▸ exists_basisMod Y
  exact ⟨_,_,x,y,hx,hy,rfl⟩

private lemma li {h : X →+ Y →+ ℚ} (hl : ∀ x, h x = 0 → IsOfFinAddOrder x)
    {x : ι → X} {y : κ → Y} (hx : BasisMod x) (hy : BasisMod y) :
    LinearIndependent ℚ (fun i j => h (x i) (y j)) := by
  let f := ModTor.lift (AddMonoidHom.pi fun j => h.flip (y j))
  have hi : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨a,rfl⟩ := modTor_surjective X z
    exact modTor_eq_zero.mpr (hl _ (hy.ext (congrFun hz)))
  have := hx.basis.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hi)
  rw [show (fun i j => h (x i) (y j)) = f ∘ hx.basis from by
    funext i; simp only [comp_apply, BasisMod.basis_apply]; rfl]
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp this

lemma rank_le_of_pairing [Module.Finite ℤ X] [Module.Finite ℤ Y]
    (h : X →+ Y →+ ℚ) (hl : ∀ x, h x = 0 → IsOfFinAddOrder x) :
    finrank ℤ X ≤ finrank ℤ Y := by
  obtain ⟨x,hx⟩ := exists_basisMod X
  obtain ⟨y,hy⟩ := exists_basisMod Y
  simpa using (li hl hx hy).fintype_card_le_finrank

lemma IsRegulator.pos {h : X →+ Y →+ ℚ} {r : ℚ}
    (H : IsRegulator h r) (hl : ∀ x, h x = 0 → IsOfFinAddOrder x) : 0 < r := by
  obtain ⟨n,x,y,hx,hy,rfl⟩ := H
  rw [abs_pos, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact li hl hx hy

end OAI.AlgebraicGeometry.FunctionFieldBSD
