module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe
public import OAI.NumberTheory.BSD.RADCOM.ST.Z
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Probe translations for horizontal realizations

`Quat.translate` right-multiplies by the quaternion attached to z.
`PProbe.translate` reflects this action, right-multiplying the phase by
the unit part and scaling the real coordinates by the norm.
Note that translating the zero plane probe may give a different probe,
still of zero coordinates.

`PProbe.image` sends plane probes to full quaternionic probes using
a two-column substitution. Intertwines translations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open scoped Quaternion

variable {G : QGroup} {σ : Type}

namespace Quat

def translate (x : QCol σ) (z : Z G) : QCol σ :=
  x * QMat.scalar z.s

@[simp] theorem translate_apply (x : QCol σ) (z : Z G) (i j) :
    translate x z i j = x i () * z.s :=
  QMat.mul_scalar_apply ..

@[simp] theorem translate_one (x : QCol σ) :
    translate x (1 : Z G) = x := by
  rw [translate, Z.s_one, QMat.scalar_one, QMat.mul_one]

theorem translate_mul (x : QCol σ) (z z' : Z G) :
    translate x (z * z') = translate (translate x z) z' := by
  unfold translate
  rw [Z.s_mul, QMat.scalar_mul, QMat.mul_assoc]

@[simp] theorem zero_translate (z : Z G) : translate (0 : QCol σ) z = 0 :=
  QMat.zero_mul ..

theorem separate_translate {I : Type} [Finite σ]
    (x : QCol (I × σ)) (z : Z G) (i : I) :
    separate (translate x z) i = translate (separate x i) z :=
  QMat.ext fun k l => by simp

end Quat

namespace PProbe

def translate (p : PProbe) (z : Z G) : PProbe where
  q := p.q * QGroup.inclusion le_top z.g
  x := ‖z.s‖ • p.x

@[simp] theorem translate_q (p : PProbe) (z : Z G) :
    (p.translate z).q = p.q * QGroup.inclusion le_top z.g := rfl

@[simp] theorem translate_x (p : PProbe) (z : Z G) :
    (p.translate z).x = ‖z.s‖ • p.x := rfl

@[simp] theorem translate_one (p : PProbe) :
    p.translate (1 : Z G) = p := by
  rw [translate, Z.g_one, Z.s_one, map_one, mul_one, norm_one, one_smul]

theorem translate_mul (p : PProbe) (z z' : Z G) :
    p.translate (z * z') = (p.translate z).translate z' := by
  refine PProbe.ext ?_ ?_
  · simp [mul_assoc]
  · simp only [translate_x, Z.s_mul, norm_mul]
    rw [mul_comm, mul_smul]

theorem continuous_translate_q (p : PProbe) :
    Continuous (fun z : Z G => (p.translate z).q) :=
  continuous_const.mul ((QGroup.continuous_inclusion _).comp Z.continuous_g)

theorem continuous_translate_x (p : PProbe) :
    Continuous (fun z : Z G => (p.translate z).x) :=
  Z.continuous_s.norm.smul continuous_const

variable (A : (Fin 2 → ℝ) →ₗ[ℝ] QCol σ)

def image (p : PProbe) : QCol σ :=
  A p.x * QMat.scalar (p.q : ℍ)

theorem image_translate (p : PProbe) (z : Z G) :
    image A (p.translate z) = Quat.translate (image A p) z := by
  rw [image, translate_x, translate_q, map_smul, Z.norm_s, Quat.translate, image]
  simp [Z.s, QMat.scalar_mul, QMat.mul_assoc]

@[simp] theorem image_mk_one (x) : image A ⟨1, x⟩ = A x := by
  simp [image]

@[simp] theorem image_zero : image A 0 = 0 := by
  simp [image]

end PProbe
end OAI.NumberTheory.BSD.RADCOM.C11
