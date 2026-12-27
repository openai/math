module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unitor
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Central p-adic scalars

A scalar acts on any primary object via its action on the tensor unit.
We include the compatibility of left unitor and associator.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
open Plate CategoryTheory Modular.Auto

variable {X Y : Land} {p : Nat.Primes} {A A' B B' : Box X}

namespace boxdot

private theorem unit_assoc_dg {M N : DG} (z : dgCot p (dgCot p (Udg p) M) N) :
    dgCot.unit p _ (dgCot.assoc p _ _ _ z) =
      dgCot.whiskerRight p N (DG.iHom.ofHom (dgCot.unit p M)) z := by
  induction z using Cot.induction3 with
  | sym n t x y ht hx hy =>
    rw [dgCot.assoc_sym,dgCot.whiskerRight_sym _ Cot.killed_sym hy,DG.iHom.ofHom_apply]
    obtain ⟨k,rfl⟩ := PMod.nsmul_gen_of_killed ht
    erw [Cot.sym_nsmul_left killed_gen,Cot.sym_nsmul_left killed_gen,map_nsmul,map_nsmul,
      dgCot.unit_gen Cot.killed_sym,dgCot.unit_gen hx,Cot.sym_nsmul_left hx]
  | add => simp [*]

theorem unit_assoc :
    (unit p (boxdot p A B)).comp (assoc p (U p X) A B) =
      whiskerRight p B (unit p A) := by
  refine raw.ext' fun x z => ?_
  simp only [raw.comp_apply, DG.iHom.comp_apply, unit_apply, assoc_apply, whiskerRight_apply]
  exact unit_assoc_dg z

end boxdot

private theorem unitor_assoc_div (a : A.IsDivisible) (b : B.IsDivisible) :
    associator p (U p X) A B ≫ leftUnitor p (A ⊙[p] B) = leftUnitor p A ▷[p] B := by
  have := isIso_fromRaw p (isDivisible_U p X) a
  have := isIso_fromRaw p ((isDivisible_U p X).boxdot p a) b
  rw [← cancel_epi (fromRaw p (U p X) A ▷[p] B), ← cancel_epi (fromRaw p _ B),
    fromRaw_associator_assoc, leftUnitor_natural, fromRaw_leftUnitor_assoc,
    ← whiskerRight_comp,fromRaw_leftUnitor,fromRaw_whiskerRight boxdot.closed_unit.cyc,
    ← boxdot.closed_unit.dcl_comp_assoc boxdot.closed_assoc,
    boxdot.unit_assoc]

private theorem square (s : A ⟶ A') (t : B ⟶ B') :
    (leftUnitor p A ▷[p] B) ≫ tensorHom p s t =
      tensorHom p (U p X ◁[p] s) t ≫ (leftUnitor p A' ▷[p] B') := by
  rw [tensorHom, exchange_left_assoc deg_leftUnitor, ← whiskerRight_comp,
    ← leftUnitor_natural, whiskerRight_comp]
  simp [tensorHom]

@[reassoc] theorem associator_leftUnitor :
    associator p (U p X) A B ≫ leftUnitor p (A ⊙[p] B) = leftUnitor p A ▷[p] B := by
  rw [← cancel_mono (tensorHom p (dcl A.infIn) (dcl B.infIn)),
    Category.assoc, ← leftUnitor_natural,
    ← id_tensorHom (tensorHom ..), ← associator_natural_assoc, id_tensorHom,
    unitor_assoc_div A.divisible_inflate B.divisible_inflate,
    square]

/-- Scalar action on a primary object, via the tensor unit. -/
def scaleRing (a : Primary p A) : ℤ_[p] →+* End A := by
  have := isIso_leftUnitor a
  exact {
    toFun := fun r =>
      inv (leftUnitor p A) ≫ dcl (uScale p X r) ▷[p] A ≫ leftUnitor p A
    map_zero' := by simp
    map_one' := by simp [End.one_def]
    map_add' := fun r s => by
      simp [uScale_add,dcl_add (closed_uScale r).cyc (closed_uScale s).cyc]
    map_mul' := fun r s => by
      simp [End.mul_def,uScale_mul,(closed_uScale r).dcl_comp (closed_uScale s)]
  }

/-- Scalar action, as additive hom into Hom. -/
def scale (a : Primary p A) : ℤ_[p] →+ (A ⟶ A) :=
  (scaleRing a).toAddMonoidHom

theorem scaleRing_apply (a : Primary p A) (r) : scaleRing a r = scale a r := by rfl

@[simp] theorem scale_one (a : Primary p A) : scale a 1 = 𝟙 A :=
  map_one (scaleRing a)

theorem scale_mul (a : Primary p A) (r s) :
    scale a (r*s) = scale a s ≫ scale a r :=
  map_mul (scaleRing a) r s

@[simp] theorem scale_natCast (a : Primary p A) (n : ℕ) : scale a n = n • 𝟙 A := by
  simpa using map_nsmul (scale a) n (1 : ℤ_[p])

@[simp] theorem scale_intCast (a : Primary p A) (n : ℤ) : scale a n = n • 𝟙 A := by
  simpa using map_zsmul (scale a) n (1 : ℤ_[p])

instance (a : Primary p A) (r : ℤ_[p]ˣ) : IsIso (scale a (r : ℤ_[p])) :=
  ⟨scale a ((r⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), by rw [← scale_mul]; simp, by rw [← scale_mul]; simp⟩

@[reassoc] theorem leftUnitor_scale (a : Primary p A) (r : ℤ_[p]) :
    leftUnitor p A ≫ scale a r =
      dcl (uScale p X r) ▷[p] A ≫ leftUnitor p A := by
  have := isIso_leftUnitor a
  exact IsIso.hom_inv_id_assoc ..

@[simp] theorem deg_scale (a : Primary p A) (r : ℤ_[p]) : Deg 0 (scale a r) := by
  have := isIso_leftUnitor a
  exact deg_leftUnitor.inv₀.compR
    (((closed_uScale r).deg_dcl.whiskerRight p A).compR deg_leftUnitor)

@[reassoc] theorem scale_natural (a : Primary p A) (b : Primary p B)
    (r : ℤ_[p]) (s : A ⟶ B) :
    scale a r ≫ s = s ≫ scale b r := by
  have := isIso_leftUnitor a
  rw [← cancel_epi (leftUnitor p A), leftUnitor_scale_assoc,
    ← leftUnitor_natural, ← leftUnitor_natural_assoc, leftUnitor_scale,
    exchange_left_assoc (closed_uScale r).deg_dcl]

@[simp] theorem pb_scale (f : Y ⟶ X) (a : Primary p A) (r : ℤ_[p]) :
    pb f (scale a r) = scale (a.pull f) r := by
  have := isIso_leftUnitor a
  erw [← cancel_epi (pb f (leftUnitor p A)), ← pb_comp,leftUnitor_scale,pb_comp,
    pb_leftUnitor,pb_whiskerRight,pb_dcl _ (closed_uScale _).cyc,rp_uScale,leftUnitor_scale]
  rfl

@[simp] theorem scale_U (r : ℤ_[p]) : scale (primary_U p X) r = dcl (uScale p X r) := by
  rw [← cancel_epi (leftUnitor p (U p X)),leftUnitor_scale,leftUnitor_U,rightUnitor_natural]

@[simp] theorem scale_whiskerRight (a : Primary p A) (r : ℤ_[p]) :
    scale a r ▷[p] B = scale (primary_tensor p A B) r := by
  have := isIso_leftUnitor a
  rw [← cancel_epi (leftUnitor p A ▷[p] B), ← whiskerRight_comp, leftUnitor_scale,
    whiskerRight_comp, ← associator_leftUnitor, associator_natural_left_assoc,
    Category.assoc,leftUnitor_scale]

@[simp] theorem scale_whiskerLeft (b : Primary p B) (r : ℤ_[p]) :
    A ◁[p] scale b r = scale (primary_tensor p A B) r := by
  rw [← cancel_mono (commutor p A B), commutor_natural_right,
    scale_whiskerRight, scale_natural _ (primary_tensor p B A)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
