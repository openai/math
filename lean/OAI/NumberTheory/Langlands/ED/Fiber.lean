module

public import OAI.NumberTheory.Langlands.AG.QC.LocalTest
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.ED.Line
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameTo

/-!
# Homogeneous fibers

Packaging width + vector avoids transports in coherence calculations on the
width lines. Under `FiberLaw`, the tensor isomorphisms make these tagged
vectors into a commutative monoid. Units correspond exactly to frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData QC.Line
open scoped TensorProduct

variable [Curve] [OriginData] [LineData]
variable {d : Type} [Fintype d] {A : CommAlgCat.{0} K0}

/-- A homogeneous fiber element. -/
structure Fiber (x : TE d A) where
  width : Width d
  vec : (L width).sheaf.obj x

namespace Fiber

variable {x : TE d A}

instance : One (Fiber x) := ⟨⟨0, (unitIso d).hom.app x 1⟩⟩

instance : Mul (Fiber x) :=
  ⟨fun a b => ⟨_, (mulIso a.width b.width).hom.app x (a.vec ⊗ₜ b.vec)⟩⟩

instance : SMul A (Fiber x) := ⟨fun a b => ⟨_, a • b.vec⟩⟩

end Fiber

/-- Minimal coherence of the multiplicative tensor identifications. -/
class FiberLaw : Prop where
  assoc {d : Type} [Fintype d] {A} {x : TE d A} (a b c : Fiber x) :
    a * b * c = a * (b * c)
  comm {d : Type} [Fintype d] {A} {x : TE d A} (a b : Fiber x) :
    a * b = b * a
  one_mul {d : Type} [Fintype d] {A} {x : TE d A} (a : Fiber x) :
    1 * a = a

namespace Fiber

variable {x : TE d A}

variable {W V : Width d}

lemma mk_injective (W : Width d) : Function.Injective (mk (x := x) W) :=
  fun _ _ h => by cases h; rfl

@[simp] lemma width_one : (1 : Fiber x).width = 0 := rfl
@[simp] lemma width_mul (a b : Fiber x) : (a * b).width = a.width + b.width := rfl
@[simp] lemma width_smul (a : A) (b : Fiber x) : (a • b).width = b.width := rfl

lemma one_def : (1 : Fiber x) = mk 0 ((unitIso d).hom.app x 1) := rfl

lemma mul_def (a b : Fiber x) :
    a * b = mk _ ((mulIso a.width b.width).hom.app x (a.vec ⊗ₜ b.vec)) := rfl

lemma mul_mk_mk (m : (L W).sheaf.obj x) (n : (L V).sheaf.obj x) :
    mk _ m * mk _ n = mk _ ((mulIso W V).hom.app x (m ⊗ₜ n)) := rfl

lemma smul_mk (a : A) (m : (L W).sheaf.obj x) : a • mk W m = mk W (a • m) := rfl

instance : MulAction A (Fiber x) where
  one_smul b := congrArg (mk _) (one_smul A b.vec)
  mul_smul a b c := congrArg (mk _) (mul_smul a b c.vec)

instance : IsScalarTower A (Fiber x) (Fiber x) where
  smul_assoc a b c := congrArg (mk _) <| show
      (mulIso b.width c.width).hom.app x ((a • b.vec) ⊗ₜ c.vec) = a • _ from by
        rw [← TensorProduct.smul_tmul', QC.Hom.app_smul]
        rfl

instance [FiberLaw] : CommMonoid (Fiber x) where
  one_mul := FiberLaw.one_mul
  mul_one a := (FiberLaw.comm _ _).trans (FiberLaw.one_mul a)
  mul_assoc := FiberLaw.assoc
  mul_comm := FiberLaw.comm

@[simp] lemma width_pow [FiberLaw] (a : Fiber x) (n : ℕ) :
    (a ^ n).width = n • a.width := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, width_mul, ih, succ_nsmul]

lemma exists_mk (a : Fiber x) (h : a.width = W) : ∃ m, mk W m = a := by
  subst W
  exact ⟨a.vec, rfl⟩

lemma mk_cast (h : W = V) (m : (L W).sheaf.obj x) :
    mk V ((eqToHom (congrArg (fun w => (L w).sheaf) h)).app x m) = mk W m := by
  subst V
  rfl

def unitFrame (x : TE d A) : (L (0 : Width d)).Frame x :=
  (Frame.one x).transport (unitIso d)

lemma width_eq_zero (a : Fiber x) : a.width = 0 ↔ ∃ c : A, c • 1 = a := by
  constructor
  · intro h
    obtain ⟨m, rfl⟩ := a.exists_mk h
    exact ⟨_, congrArg (mk _) ((unitFrame x).coeff_smul_vec m)⟩
  · rintro ⟨_, rfl⟩; rfl

variable [FiberLaw]

lemma isUnit_frame (e : (L W).Frame x) : IsUnit (mk W e.vec) := by
  obtain ⟨m, hm⟩ := (1 : Fiber x).exists_mk (neg_add_cancel W).symm
  obtain ⟨a, ha⟩ := ((e.untwistL _).symm ≪≫ₗ
    QC.appEquiv (mulIso (-W) W) x).surjective m
  exact isUnit_iff_exists_inv.mpr ⟨mk _ a,
    (mul_comm ..).trans ((congrArg (mk _) ha).trans hm)⟩

lemma isUnit_iff (m : (L W).sheaf.obj x) :
    IsUnit (mk W m) ↔ (L W).IsFrame m := by
  constructor
  · intro h
    rw [isFrame_iff_smul]
    intro n
    obtain ⟨a, ha⟩ : ∃ a, a * mk W m = mk W n := by
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
      exact ⟨mk W n * b, by rw [mul_assoc, mul_comm b, hb, mul_one]⟩
    have hw : a.width = 0 := by
      have := congrArg Fiber.width ha
      simpa using this
    obtain ⟨c, rfl⟩ := (width_eq_zero a).mp hw
    rw [smul_mul_assoc, one_mul] at ha
    exact ⟨c, mk_injective _ ha⟩
  · rintro ⟨e, rfl⟩; exact isUnit_frame e

variable {B : CommAlgCat.{0} K0} {y : TE d B}

/-- Base change. -/
def map (φ : A ⟶ B) (h : (TE d).map φ x = y) : Fiber x →* Fiber y where
  toFun a := mk _ ((L _).sheaf.map φ h a.vec)
  map_one' := congrArg (mk _) (by
    change (L _).sheaf.map φ h ((unitIso d).hom.app _ _) = _
    rw [← QC.Hom.naturality]
    change (unitIso d).hom.app _ (φ 1) = _
    rw [map_one])
  map_mul' a b := congrArg (mk _) (by
    change (L _).sheaf.map φ h ((mulIso ..).hom.app _ _) = _
    rw [← QC.Hom.naturality, QC.tensor_map_tmul])

lemma ext_local {a b : Fiber x} (hw : a.width = b.width)
    (h : ∀ {B : CommAlgCat.{0} K0} [IsLocalRing B] (φ : A ⟶ B), map φ rfl a = map φ rfl b)
    : a = b := by
  obtain ⟨W, m⟩ := a
  obtain ⟨V, n⟩ := b
  obtain rfl : W = V := hw
  exact congrArg (mk _) (QC.eq_of_map_local _ _ fun _ _ φ => mk_injective _ (h φ))

end Fiber
end OAI.NumberTheory.Langlands.ED
