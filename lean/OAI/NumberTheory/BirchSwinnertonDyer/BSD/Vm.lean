module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ExtractGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.HMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExactDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw

/-! Realization on derived morphisms and exactness. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.DG.OfDeg

open Function

variable {R : Type} [CommRing R] {A B C : DG} [Module R A] [Module R B] [Module R C]
variable [A.Linear R] [B.Linear R] [C.Linear R]
variable {u : A →ₗ[R] B} {v : B →ₗ[R] C} {k l : ℤ}

/-- Graded piece of a homogeneous map. -/
def slice (du : A.OfDeg B k u) (i j) (e : i+k = j) :
    A.slice i →ₗ[R] B.slice j :=
  u.restrict (p := A.sliceSubmodule R i) (q := B.sliceSubmodule R j)
    (by subst j; intro x h; exact du h)

@[simp] theorem coe_slice (du : A.OfDeg B k u) (i j e x) :
    (du.slice i j e x : B) = u x := rfl

theorem slice_exact (du : A.OfDeg B k u) (dv : B.OfDeg C l v) (h : Exact u v)
    (i j n e d) :
    Exact (du.slice i j e) (dv.slice j n d) := by
  intro y
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨x,hx⟩ := (h y).mp (congrArg Subtype.val t)
    refine ⟨A.sliceProj i x,Subtype.ext ?_⟩
    have p := du.part j x
    rw [show j-k = i by omega, hx] at p
    exact p.symm.trans y.prop
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((h _).mpr ⟨_,rfl⟩)

theorem slice_bijective (du : A.OfDeg B k u) (h : Bijective u) (i j e) :
    Bijective (du.slice i j e) := by
  refine ⟨fun _ _ q => Subtype.ext (h.1 (congrArg Subtype.val q)),fun y => ?_⟩
  obtain ⟨x,hx⟩ := h.2 y
  refine ⟨A.sliceProj i x,Subtype.ext ?_⟩
  have p := du.part j x
  rw [show j-k = i by omega, hx] at p
  exact p.symm.trans y.prop

end BSD.Plate.DG.OfDeg

namespace BSD.Moon.Vdg

open Plate

variable (p : Nat.Primes) {A B : DG} {k : ℤ}

theorem slice_ofHom (f : A.Hom B k) (i j e x) :
    slice p B j ((deg_map p (DG.iHom.deg_ofHom f)).slice i j e x) =
      Vrat.map p (f.sliceMap i j e) (slice p A i x) := by
  apply Vrat.map_injective p (B.slice j).subtype Subtype.val_injective
  rw [val_slice, DG.OfDeg.coe_slice, val_map, ← val_slice, Vrat.map_map, Vrat.map_map]
  rfl

end BSD.Moon.Vdg

namespace BSD.Plate.DG

variable {R : Type} [CommRing R] {S A B : DG} [Module R A] [Module R B]
variable {f : S →+ (A →ₗ[R] B)}

theorem app_part_of_deg
    (d : ∀ ⦃k z⦄, S.Deg k z → A.OfDeg B k (f z))
    {i : ℤ} {x : A} (dx : A.Deg i x) (k : ℤ) (z : S) :
    f (S.part k z) x = B.part (i+k) (f z x) := by
  induction z using DG.induction with
  | add z w hz hw => simp [hz,hw]
  | deg j z dz =>
    have h := d dz dx
    rw [← dz.eq,S.part_part,dz.eq,← h.eq,B.part_part]
    by_cases e : k = j
    · simp [e,dz.eq,h.eq]
    · simp [e]

theorem app_odd_of_deg
    (d : ∀ ⦃k z⦄, S.Deg k z → A.OfDeg B k (f z))
    (z : S) (x : A) :
    f (S.odd z) (A.odd x) = B.odd (f z x) := by
  induction z using DG.induction with
  | add z w hz hw => simp [hz,hw]
  | deg j z dz =>
    rw [dz.odd,map_tw]
    rw [(d dz).odd]
    by_cases e : Even j <;> simp [tw,e]

end BSD.Plate.DG

namespace BSD.Moon.Box

open CategoryTheory Plate

variable (p : Nat.Primes) {X Y : Land} (x : X.Pt) {A B C : Box X}
variable {f : A ⟶ B} {g : B ⟶ C} {i j : ℤ}

/-- Rational stalk realization on derived arrows (including mixed degree). -/
def vm : (A ⟶ B) →+ (V p x A →ₗ[ℚ_[p]] V p x B) :=
  (Vdg.map p).comp ((germ x).toAddMonoidHom.comp Hmap)

theorem vm_eq (f : A ⟶ B) : vm p x f = Vdg.map p (Hmap f x) := rfl

@[simp] theorem val_vm (f : A ⟶ B) (a) :
    Vdg.val p _ (vm p x f a) =
      Vrat.map p (A := (A.stalk x).H) (B := (B.stalk x).H) (Hmap f x).val (Vdg.val p (A.stalk x).H a) :=
  Vdg.val_map ..

@[simp] theorem vm_id (A : Box X) : vm p x (𝟙 A) = LinearMap.id := by
  rw [vm_eq,Hmap_id]; exact Vdg.map_id _

theorem vm_comp (f : A ⟶ B) (g : B ⟶ C) :
    vm p x (f ≫ g) = vm p x g ∘ₗ vm p x f := by
  rw [vm_eq,Hmap_comp]
  exact Vdg.map_comp _ (Hmap g x) (Hmap f x)

theorem vm_comp_apply (f : A ⟶ B) (g : B ⟶ C) (a) :
    vm p x (f ≫ g) a = vm p x g (vm p x f a) := by rw [vm_comp]; rfl

@[simp] theorem vm_inv_apply (f : A ⟶ B) [IsIso f] (a) :
    vm p x (inv f) (vm p x f a) = a := by
  rw [← vm_comp_apply, IsIso.hom_inv_id, vm_id]; rfl

@[simp] theorem vm_apply_inv (f : A ⟶ B) [IsIso f] (b) :
    vm p x f (vm p x (inv f) b) = b := by
  rw [← vm_comp_apply, IsIso.inv_hom_id, vm_id]; rfl

theorem vm_bijective (f : A ⟶ B) [IsIso f] :
    Function.Bijective (vm p x f) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,vm_inv_apply p x f,vm_apply_inv p x f⟩

theorem vm_pb (s : Y ⟶ X) (y : Y.Pt) (f : A ⟶ B) :
    vm p y (pb s f) = vm p (s y) f := by
  rw [vm_eq,Hmap_pb_apply]; rfl

theorem Deg.vm (df : Deg i f) :
    (V p x A).OfDeg (V p x B) i (Box.vm p x f) :=
  Vdg.deg_map p ((germ x).deg₀ df.deg_Hmap)

theorem Deg.vm_graded (df : Deg 0 f) :
    (V p x A).Graded (V p x B) (Box.vm p x f) := DG.ofDeg_zero.mp (df.vm ..)

theorem Exact.vm (s : Exact f g) (df : Deg i f)
    (h : Cofin p (A.stalk x).H) :
    Function.Exact (vm p x f) (vm p x g) :=
  Vdg.map_exact p h (s.hmap df x)

theorem vm_part (f : A ⟶ B) {a} (da : (V p x A).Deg i a) (j : ℤ) :
    vm p x (part j f) a = (V p x B).part (i+j) (vm p x f a) :=
  DG.app_part_of_deg (S := A.D B) (f := vm p x) (fun _ _ d => Deg.vm p x d) da j f

theorem vm_odd (f : A ⟶ B) (a) :
    vm p x (odd f) ((V p x A).odd a) = (V p x B).odd (vm p x f a) :=
  DG.app_odd_of_deg (S := A.D B) (f := vm p x) (fun _ _ d => Deg.vm p x d) f a

theorem Deg.slice_vm (df : Deg j f) (i k e a) :
    Vdg.slice p _ k ((df.vm p x).slice i k e a) =
      Vrat.map p ((df.hAt x).sliceMap i k e) (Vdg.slice p _ i a) :=
  Vdg.slice_ofHom p (df.hAt x) i k e a

theorem Deg.slice_vm₀ (df : Deg 0 f) (i a) :
    Vdg.slice p _ i ((df.vm_graded p x).slice i a) =
      Vrat.map p ((df.hAt x).slice i) (Vdg.slice p _ i a) :=
  Vdg.slice_mh p (df.hAt x) i a

theorem RawMap.Closed.vm_dcl {u : A.raw B} (h : u.Closed 0) :
    vm p x (dcl u) = Vdg.mh p (h.hom x).H := by
  rw [← h.hAt_dcl]; rfl

variable {x} {y : X.Pt}

private theorem fly_H_vm (t : Jet x y) : A.H.fly t = (A.fly t).H := by
  apply DG.Hom.ext
  intro a
  obtain ⟨a,rfl⟩ := A.epic_classMap x a
  erw [A.classMap.fly,classMap_apply,classMap_apply,DG.Hom.H_cl]
  exact DG.cl_congr (A.cycles.ι.fly t a).symm

theorem vfly_vm (t : Jet x y) (f : A ⟶ B) (a) :
    vfly p t B (vm p x f a) = vm p y f (vfly p t A a) := by
  apply Vdg.val_injective
  rw [val_vfly,val_vm,val_vm,val_vfly p t A,Vrat.map_map,Vrat.map_map,
    ← fly_H_vm, ← fly_H_vm]
  congr 2
  exact AddMonoidHom.ext ((Hmap f).fly t)

theorem vgal_vm {k : Type} [Field k] [Countable k] (s : Pin k) (σ : Gabs k)
    {A B : Box (spec k)} (f : A ⟶ B) (a) :
    vgal p s B σ (vm p s.pt f a) = vm p s.pt f (vgal p s A σ a) :=
  vfly_vm p _ f a

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
