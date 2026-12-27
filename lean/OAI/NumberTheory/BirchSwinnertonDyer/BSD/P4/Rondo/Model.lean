module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieElementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# The circle

Affine model `C` with points the norm-one elements; splitting and Lie basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo

open Common Common.GS CategoryTheory

variable {R S : Type} [CommRing R] [CommRing S]

/-- Gaussian coordinates. -/
abbrev Plane (R : Type) [CommRing R] := QuadraticAlgebra R (-1) 0

namespace Plane

open QuadraticAlgebra

lemma norm_formula (z : Plane R) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  simp [norm_def, sq]

/-- Apply a ring map on coefficients. -/
def push (f : R →+* S) : Plane R →+* Plane S where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

@[simp] lemma push_re (f : R →+* S) (z : Plane R) : (push f z).re = f z.re := rfl
@[simp] lemma push_im (f : R →+* S) (z : Plane R) : (push f z).im = f z.im := rfl

lemma push_norm (f : R →+* S) (z : Plane R) : (push f z).norm = f z.norm := by
  simp [norm_formula]

/-- Evaluate at i. -/
def read (i : R) (hi : i ^ 2 = -1) : Plane R →ₐ[R] R :=
  lift ⟨i, by simpa [sq] using hi⟩

lemma read_apply {i : R} (hi : i ^ 2 = -1) (z : Plane R) :
    read i hi z = z.re + i * z.im := by
  rw [read, lift_apply_apply]
  simp [mul_comm]

lemma read_pair {i : R} (hi : i ^ 2 = -1) (z : Plane R) :
    read i hi z * read i hi (star z) = z.norm := by
  rw [← map_mul, ← algebraMap_norm_eq_mul_star, AlgHom.commutes]
  rfl

lemma omega_sq : (omega : Plane R) ^ 2 = -1 := by
  rw [sq, omega_mul_omega_eq_mk]
  ext <;> simp

end Plane

/-- Points in additive notation. -/
abbrev Loop (R : Type) [CommRing R] := Additive (unitary (Plane R))

/-- Complex coordinate. -/
def z (x : Loop R) : Plane R := x.toMul.val

@[simp] lemma z_zero : z (0 : Loop R) = 1 := rfl
@[simp] lemma z_add (x y : Loop R) : z (x + y) = z x * z y := rfl
@[simp] lemma z_neg (x : Loop R) : z (-x) = star (z x) := rfl

lemma z_inj : Function.Injective (z (R := R)) := fun _ _ h =>
  Additive.toMul.injective (Subtype.ext h)

lemma norm_z (x : Loop R) : (z x).norm = 1 :=
  QuadraticAlgebra.norm_eq_one x.toMul.prop

lemma equation (x : Loop R) : (z x).re ^ 2 + (z x).im ^ 2 = 1 := by
  rw [← Plane.norm_formula, norm_z]

def loop (w : Plane R) (h : w.norm = 1) : Loop R :=
  Additive.ofMul ⟨w, QuadraticAlgebra.mem_unitary h⟩

@[simp] lemma z_loop (w : Plane R) (h) : z (loop w h) = w := rfl

def turn (f : R →+* S) : Loop R →+ Loop S where
  toFun x := loop (Plane.push f (z x)) (by rw [Plane.push_norm, norm_z, map_one])
  map_zero' := z_inj (map_one _)
  map_add' _ _ := z_inj (map_mul _ _ _)

@[simp] lemma z_turn (f : R →+* S) (x : Loop R) :
    z (turn f x) = Plane.push f (z x) := rfl

/-- Norm-one circle with strict base change. -/
@[instance_reducible]
def C (R : Type) [CommRing R] : GS R where
  pt {T} _ _ := Loop T
  group _ := inferInstance
  map i _ := turn i
  representable := by
    let sqr : (Ga R).space ⟶ (Ga R).space :=
      ⟨fun {T} _ _ x => (x : T) ^ 2, fun i _ x => (map_pow i x _).symm⟩
    let sub : (Ga R).space ⟶ (Ga R).space :=
      ⟨fun {T} _ _ x => 1 - (x : T) ^ 2, fun i _ x => by
        change 1 - i x ^ 2 = i (1 - x ^ 2)
        simp⟩
    let X := Sch.fiberProd sqr sub
    let e {T : Type} [CommRing T] (f : R →+* T) : Loop T ≃ X.pt f :=
      { toFun := fun x => ⟨((z x).re,(z x).im), eq_sub_of_add_eq (equation x)⟩
        invFun := fun y => loop ⟨y.val.1, y.val.2⟩ (by
          rw [Plane.norm_formula]; exact eq_sub_iff_add_eq.mp y.prop)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨Sch.modelVia X e (by intros; rfl)⟩

lemma z_map {T : Type} [CommRing T] {f : R →+* S} {g : R →+* T}
    (i : S →+* T) (h : i.comp f = g) (x : (C R).pt f) :
    z ((C R).map i h x) = Plane.push i (z x) := rfl

section Splitting

variable (i : R) (hi : i ^ 2 = -1)
include hi
lemma im_unit : IsUnit i :=
  .of_mul_eq_one (-i) (by rw [mul_neg, ← sq, hi, neg_neg])

lemma im_sq (f : R →+* S) : f i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma im_or_neg [IsDomain R] (j : R) (hj : j ^ 2 = -1) : j = i ∨ j = -i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hj.trans hi.symm)

/-- Split coordinate as a unit. -/
def coord : Loop R →+ Additive Rˣ where
  toFun x :=
    have h := (Plane.read_pair hi (z x)).trans (norm_z x)
    Additive.ofMul ⟨Plane.read i hi (z x), _, h, by rw [mul_comm]; exact h⟩
  map_zero' := Additive.toMul.injective (Units.ext (map_one _))
  map_add' _ _ := Additive.toMul.injective (Units.ext (map_mul _ _ _))

lemma coord_val (x : Loop R) :
    (coord i hi x).toMul.val = (z x).re + i * (z x).im :=
  Plane.read_apply hi (z x)

lemma coord_inv_val (x : Loop R) :
    (coord i hi x).toMul.inv = (z x).re - i * (z x).im := by
  simp [coord, Plane.read_apply, sub_eq_add_neg]

lemma coord_neg (x : Loop R) :
    coord (-i) ((neg_sq _).trans hi) x = -coord i hi x := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [coord_val]
  rw [neg_mul, ← sub_eq_add_neg, ← coord_inv_val i hi x]
  rfl

lemma coords (x : Loop R) :
    let u := (coord i hi x).toMul
    u.val + u.inv = 2 * (z x).re ∧ u.val - u.inv = (2*i) * (z x).im := by
  dsimp only
  rw [coord_val, coord_inv_val]
  constructor <;> ring

lemma coord_bijective (h2 : IsUnit (2 : R)) : Function.Bijective (coord i hi) := by
  constructor
  · intro x y e
    apply z_inj
    have hx := coords i hi x
    rw [e] at hx
    have hy := coords i hi y
    exact QuadraticAlgebra.ext (h2.mul_right_inj.mp (hx.1.symm.trans hy.1))
      ((h2.mul (im_unit i hi)).mul_right_inj.mp (hx.2.symm.trans hy.2))
  · intro u
    obtain ⟨a,ha⟩ := h2.dvd (a := u.toMul.val + u.toMul.inv)
    obtain ⟨b,hb⟩ := (h2.mul (im_unit i hi)).dvd (a := u.toMul.val - u.toMul.inv)
    symm at ha hb
    have hu : a + i * b = u.toMul.val := by
      apply h2.mul_right_inj.mp
      linear_combination ha + hb
    have hv : a - i * b = u.toMul.inv := by
      apply h2.mul_right_inj.mp
      linear_combination ha - hb
    have he : a ^ 2 + b ^ 2 = 1 := by
      have h := u.toMul.val_inv
      rw [← hu, ← hv] at h
      linear_combination h + b ^ 2 * hi
    refine ⟨loop ⟨a,b⟩ (by rw [Plane.norm_formula]; exact he), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    rw [coord_val]
    exact hu

omit hi in
lemma unit_two (h : IsUnit (2 : R)) (f : R →+* S) : IsUnit (2 : S) := by
  simpa only [map_ofNat] using h.map f

/-- Splitting morphism in the chosen coordinate. -/
def tune : C R ⟶ Gm R where
  app f := coord (f i) (im_sq i hi f)
  naturality {T U} _ _ {f g} k h x := by
    change (coord (g i) (im_sq i hi g) _ : Additive Uˣ) = _
    apply Additive.toMul.injective
    apply Units.ext
    change _ = k (coord (f i) (im_sq i hi f) x).toMul.val
    rw [coord_val, coord_val, z_map, map_add, map_mul, ← h]
    rfl

def tuning (h2 : IsUnit (2 : R)) : C R ≅ Gm R :=
  isoOfBijective (tune i hi) (fun f => coord_bijective (f i) (im_sq i hi f) (unit_two h2 f))

end Splitting

lemma properties [Nontrivial R] (h2 : IsUnit (2 : R)) :
    (C R).IsSmooth ∧ (C R).FiniteType ∧ (C R).Separated ∧ (C R).GeomConnected := by
  let f := algebraMap R (Plane R)
  have hf : f.FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  let D := (C R).bc f
  let e : D ≅ Gm (Plane R) := tuning _ Plane.omega_sq (unit_two h2 f)
  have : D.IsSmooth := .of_iso e
  have : D.FiniteType := .of_iso e
  have : D.Separated := .of_iso e
  have : D.GeomConnected := .of_iso e
  exact ⟨.of_bc_ff _ hf, .of_bc_ff _ hf, .of_bc_ff _ hf, .of_bc_ff _ hf⟩

instance (K : Type) [Field K] [NeZero (2 : K)] : (C K).IsTorus where
  smooth := (properties (Ne.isUnit (NeZero.ne 2))).1
  finiteType := (properties (Ne.isUnit (NeZero.ne 2))).2.1
  geomConnected := (properties (Ne.isUnit (NeZero.ne 2))).2.2.2
  geometric_split {L} _ _ f := by
    obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : L) (n := 2) (by decide)
    exact .of_iso (tuning i hi (unit_two (Ne.isUnit (NeZero.ne 2)) f))
      IsSplitTorus.split

section Lie

/-- Vector with coordinates 1, ε. -/
def axis (R : Type) [CommRing R] : (C R).Lie where
  val := loop ⟨1, ⟨0,1⟩⟩ (by rw [Plane.norm_formula]; ext <;> simp [sq])
  reduce_eq_zero := rfl

lemma tune_axis (i : R) (hi : i ^ 2 = -1) :
    Gm.dlog R ((tune i hi).lie (axis R)) = i := by
  let f := algebraMap R (DualNumber R)
  change (coord (f i) (im_sq i hi f) (axis R).val).toMul.val.snd = _
  rw [coord_val]
  let d : DualNumber R := ⟨0,1⟩
  change (1 + f i * d).snd = _
  simp [f, d]

lemma axis_baseChange (f : R →+* S) :
    (C R).lieBaseChange f (axis R) = axis S := by
  ext1
  apply z_inj
  change Plane.push (DualNum.map f) ⟨1,⟨0,1⟩⟩ = ⟨1,⟨0,1⟩⟩
  ext <;> simp

def speed (x : (C R).Lie) : R := (z x.val).im.snd

lemma speed_axis (r : R) : speed (r • axis R) = r := by
  exact mul_one _

lemma speed_smul_axis (h2 : IsUnit (2 : R)) (x : (C R).Lie) :
    speed x • axis R = x := by
  have hr : (z x.val).re.fst = 1 := congrArg (fun y => (z y).re) x.reduce_eq_zero
  have hi : (z x.val).im.fst = 0 := congrArg (fun y => (z y).im) x.reduce_eq_zero
  have hs : (z x.val).re.snd = 0 := by
    apply h2.mul_right_inj.mp
    simpa [sq, hr, hi, two_mul] using congrArg TrivSqZeroExt.snd (equation x.val)
  apply GS.Lie.ext
  apply z_inj
  change Plane.push (DualNum.scale (speed x)) ⟨1,⟨0,1⟩⟩ = _
  ext <;> simp [hr, hs, hi, speed]

def axisLine (h2 : IsUnit (2 : R)) : R ≃ₗ[R] (C R).Lie where
  toFun r := r • axis R
  map_add' _ _ := add_smul ..
  map_smul' _ _ := mul_smul ..
  invFun := speed
  left_inv := speed_axis
  right_inv := speed_smul_axis h2

/-- The axis as basis. -/
def axisBasis (h2 : IsUnit (2 : R)) : Module.Basis Unit R (C R).Lie :=
  (Module.Basis.singleton Unit R).map (axisLine h2)

lemma axisBasis_apply (h2 : IsUnit (2 : R)) (j : Unit) :
    axisBasis h2 j = axis R := by
  rw [axisBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  exact one_smul R (axis R)

end Lie

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rondo
