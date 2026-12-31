module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Rotation: shape and normalized tangents

Paper III §RL.b. Determinant-one flag changes give an exact action on
shape. First verify it on the Gram matrix; recovering both rows uses
the determinant. Then differentiate to get the action on shape
variations.

We also derive explicit rotation formulas for normalized rates.
In (eq:RL1) notation,

* `phi = δη / r` corresponds to the symmetric shear test,
* `rho = δ log r = −δ log c` corresponds to the difference
  of the diagonal entries.

The correspondence motivates the shape calculation; this file only
requires the planar shape coordinates, not an ambient deformation.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PlaneKinematics
open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol
open Shape

variable [Scale]

/-! ## Gram action and differentiation -/

namespace Spin

def U (g : Shape) (x : 𝓡 × 𝓡) := x.1 + x.2 * g.η
def V (g : Shape) (x : 𝓡 × 𝓡) := x.2 * g.r

variable {g : Shape} (hg : g.Pos)

include hg

lemma gram (x y) :
    g.gram x y = (U g x * U g y + V g x * V g y) / g.Q := by
  simp only [Shape.gram, bil, gram22, gram12, gram11, U, V, r]
  field_simp [hg.1.ne', hg.2.ne']
  ring

end Spin

theorem Shape.Pos.near {g : Shape} (hg : g.Pos) : ∀ᶠ h in 𝓝 g, h.Pos :=
  (continuous_fst.fst.continuousAt.eventually (lt_mem_nhds hg.1)).and
    (continuous_snd.continuousAt.eventually (lt_mem_nhds hg.2))

theorem Shape.gram_pos {g : Shape} (hg : g.Pos) {x : 𝓡 × 𝓡} (hx : x ≠ 0) : 0 < g.gram x x := by
  rw [Spin.gram hg, ← sq, ← sq]
  refine div_pos ?_ hg.1
  by_cases h : x.2 = 0
  · have h' : Spin.U g x ≠ 0 := by
      simp only [Spin.U, h, zero_mul, add_zero]
      exact fun a => hx (Prod.ext a h)
    positivity
  · have h' : Spin.V g x ≠ 0 := mul_ne_zero h (div_pos hg.1 hg.2).ne'
    positivity

namespace Flag

variable {f : Flag} {g : Shape}

theorem x_ne (hf : f.det = 1) : f.x ≠ 0 := by
  intro hx
  simp [det, hx] at hf

theorem unit_rotate (hg : g.Pos) : unit.rotate g = g := by
  simpa [rotate, Shape.gram, Shape.bil, unit, x, y] using g.pack_gram hg.1.ne'

private theorem bil_mul (f : Flag) (a b c : 𝓡) (z w : 𝓡 × 𝓡) :
    bil a b c (f.mul z) (f.mul w) =
      bil (bil a b c f.x f.x) (bil a b c f.x f.y) (bil a b c f.y f.y) z w := by
  simp [mul, bil]
  ring

private theorem bil_det (hf : f.det = 1) (a b c : 𝓡) :
    bil a b c f.x f.x * bil a b c f.y f.y - bil a b c f.x f.y ^ 2 = a * c - b ^ 2 := by
  trans (a * c - b ^ 2) * f.det ^ 2
  · unfold bil det; ring
  · rw [hf, one_pow, mul_one]

theorem det_rotate (hf : f.det = 1) (hg : g.Pos) :
    g.gram f.x f.x * g.gram f.y f.y - g.gram f.x f.y ^ 2 = (g.D⁻¹) ^ 2 :=
  (bil_det hf ..).trans (g.det_gram hg.1.ne')

theorem rotate_gram (hf : f.det = 1) (hg : g.Pos) (a b : 𝓡 × 𝓡) :
    (f.rotate g).gram a b = g.gram (f.mul a) (f.mul b) := by
  have h := (g.gram_pos hg (x_ne hf)).ne'
  rw [rotate, Shape.gram, Shape.pack_gram11, Shape.pack_gram12 h,
      Shape.pack_gram22 h (det_rotate hf hg)]
  exact (bil_mul f ..).symm

end Flag

theorem Shape.Pos.rotate {g : Shape} (hg : g.Pos) {f : Flag} (hf : f.det = 1) :
    (f.rotate g).Pos := ⟨inv_pos.mpr (Shape.gram_pos hg (Flag.x_ne hf)), hg.2⟩

lemma cd_gram {g : Shape} (hg : g.Pos) (v : Shape) (x y) :
    HasRegularDerivAlongAt g v (fun s => s.gram x y) (g.dgram v x y) := by
  have a : HasRegularDerivAlongAt g v gram11 (g.dgram11 v) :=
    (HasRegularDerivAlongAt.id.fst.fst.inv hg.1.ne').of_eq (by unfold dgram11 Q; ring)
  have b : HasRegularDerivAlongAt g v gram12 (g.dgram12 v) := a.mul HasRegularDerivAlongAt.id.fst.snd
  have c : HasRegularDerivAlongAt g v gram22 (g.dgram22 v) := by
    unfold gram22 dgram22
    refine (b.mul HasRegularDerivAlongAt.id.fst.snd).add ?_
    unfold Q D
    jets
    · exact hg.2.ne'
    · ring
  unfold gram dgram bil
  jets
  simp

lemma cd_rotate {g : Shape} (hg : g.Pos) {f : Flag} (hf : f.det = 1) (v : Shape) :
    HasRegularDerivAlongAt g v f.rotate (f.drotate g v) := by
  have q : HasRegularDerivAlongAt g v (fun s => (s.gram f.x f.x)⁻¹)
      (-((g.gram f.x f.x)⁻¹) ^ 2 * g.dgram v f.x f.x) :=
    ((cd_gram hg v _ _).inv (gram_pos hg (Flag.x_ne hf)).ne').of_eq (by ring)
  exact (q.prod (q.mul (cd_gram hg v _ _))).prod HasRegularDerivAlongAt.id.snd

namespace Flag

variable {f : Flag} {g : Shape}

theorem unit_drotate (hg : g.Pos) (v : Shape) : unit.drotate g v = v := by
  rw [← (cd_rotate hg unit_det v).eqn, dirDerivWithin_congr_near
    (show unit.rotate =ᶠ[𝓝 g] (fun x => x) from hg.near.mono fun _ => unit_rotate)]
  exact dirDerivWithin_id_univ _

theorem drotate_dgram (hf : f.det = 1) (hg : g.Pos) (v : Shape) (a b : 𝓡 × 𝓡) :
    (f.rotate g).dgram (f.drotate g v) a b = g.dgram v (f.mul a) (f.mul b) := by
  rw [← ((cd_gram (hg.rotate hf) _ a b).comp (cd_rotate hg hf v)).eqn, ← (cd_gram hg v _ _).eqn]
  exact dirDerivWithin_congr_near (hg.near.mono fun _ h => rotate_gram hf h a b) v

theorem compose_rotate (hf : f.det = 1) (hg : g.Pos) (h : Flag) :
    (f.compose h).rotate g = h.rotate (f.rotate g) := by
  symm
  rw [rotate, rotate_gram hf hg, rotate_gram hf hg]
  rfl

theorem compose_drotate (hf : f.det = 1) (hg : g.Pos) (h : Flag) (v : Shape) :
    (f.compose h).drotate g v = h.drotate (f.rotate g) (f.drotate g v) := by
  symm
  rw [drotate, rotate_gram hf hg, rotate_gram hf hg,
      drotate_dgram hf hg, drotate_dgram hf hg]
  rfl

theorem rotate_inv (hf : f.det = 1) (hg : g.Pos) :
    f.rotate (f.inv.rotate g) = g := by
  rw [← compose_rotate (f.inv_det.trans hf) hg, inv_compose hf, unit_rotate hg]

theorem inv_rotate (hf : f.det = 1) (hg : g.Pos) :
    f.inv.rotate (f.rotate g) = g := by
  rw [← compose_rotate hf hg, compose_inv hf, unit_rotate hg]

theorem drotate_inv (hf : f.det = 1) (hg : g.Pos) (v : Shape) :
    f.drotate (f.inv.rotate g) (f.inv.drotate g v) = v := by
  rw [← compose_drotate (f.inv_det.trans hf) hg, inv_compose hf, unit_drotate hg]

theorem inv_drotate (hf : f.det = 1) (hg : g.Pos) (v : Shape) :
    f.inv.drotate (f.rotate g) (f.drotate g v) = v := by
  rw [← compose_drotate hf hg, compose_inv hf, unit_drotate hg]

theorem drotate_linear (hf : f.det = 1) (hg : g.Pos) (v w : Shape) (r : 𝓡) :
    f.drotate g (r • v + w) = r • f.drotate g v + f.drotate g w := by
  rw [← (cd_rotate hg hf _).eqn, ← (cd_rotate hg hf _).eqn, ← (cd_rotate hg hf _).eqn,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir]

end Flag

/-! ## Normalized rate rotation

In the upper half plane coordinate η + i r a flag change is Möbius.
On normalized tangents this acts simply by a rotation. We verify
this on the Gram formulas. -/

namespace Spin

/-- Normalized angular rate. -/
def phi (g v : Shape) := v.η / g.r

/-- Logarithmic height rate. -/
def rho (g v : Shape) := v.Q / g.Q - v.D / g.D

def bore (g : Shape) (f : Flag) := U g f.x ^ 2 + V g f.x ^ 2

-- Cosine and sine of twice the argument of U+iV.
def cos (g : Shape) (f : Flag) := (U g f.x ^ 2 - V g f.x ^ 2) / bore g f
def sin (g : Shape) (f : Flag) := 2 * U g f.x * V g f.x / bore g f

@[scoped trop_rule] lemma bore_norm (g : Shape) (f : Flag) :
    ‖bore g f‖ = max (‖U g f.x‖ ^ 2) (‖V g f.x‖ ^ 2) := by
  unfold bore
  rw [norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _), norm_pow, norm_pow]

@[scoped trop_rule] lemma cos_le (g : Shape) (f : Flag) : ‖cos g f‖ ≤ 1 := by
  unfold cos
  trop []

@[scoped trop_rule] lemma sin_le (g : Shape) (f : Flag) : ‖sin g f‖ ≤ 1 := by
  unfold sin
  trop []

variable {g : Shape} {f : Flag} (hg : g.Pos) (hf : f.det = 1)

lemma orientation (g : Shape) (hf : f.det = 1) :
    U g f.x * V g f.y - V g f.x * U g f.y = g.r := by
  unfold U V
  unfold Flag.det at hf
  linear_combination g.r * hf

include hg

lemma diagonal (f : Flag) : g.gram f.x f.x = bore g f / g.Q := by
  rw [gram hg, bore, sq, sq]

lemma dgram (v : Shape) (x y) :
    g.dgram v x y =
      ((U g x * V g y + V g x * U g y) * phi g v + 2 * V g x * V g y * rho g v) / g.Q
      - v.Q / g.Q * g.gram x y := by
  rw [gram hg]
  simp only [Shape.dgram, bil, dgram22, dgram12, dgram11, gram12, gram11, U, V, phi, rho, r]
  field_simp [hg.1.ne', hg.2.ne']
  ring

lemma rotate_Q (f : Flag) : (f.rotate g).Q = g.Q / bore g f := by
  change (g.gram f.x f.x)⁻¹ = _
  rw [diagonal hg, inv_div]

lemma rotate_r (f : Flag) : (f.rotate g).r = g.r / bore g f := by
  rw [r, rotate_Q hg, Flag.rotate_D, r, div_right_comm]

lemma rotate_η (f : Flag) :
    (f.rotate g).η = (U g f.x * U g f.y + V g f.x * V g f.y) / bore g f := by
  change (f.rotate g).Q * g.gram _ _ = _
  rw [rotate_Q hg, gram hg]
  simp [div_eq_mul_inv]
  field_simp [hg.1.ne']

include hf

lemma bore_ne : bore g f ≠ 0 := by
  intro z
  have h := hg.rotate hf
  apply h.1.ne'
  rw [rotate_Q hg, z, div_zero]

lemma rotate_phi (v) :
    phi (f.rotate g) (f.drotate g v) = cos g f * phi g v + sin g f * rho g v := by
  change (-(f.rotate g).Q ^ 2 * g.dgram v f.x f.x * g.gram f.x f.y +
    (f.rotate g).Q * g.dgram v f.x f.y) / (f.rotate g).r = _
  rw [rotate_Q hg, rotate_r hg, dgram hg, dgram hg, diagonal hg, gram hg, cos, sin]
  have hr : g.r ≠ 0 := (div_pos hg.1 hg.2).ne'
  field_simp [hg.1.ne', bore_ne hg hf]
  rw [← orientation g hf]
  unfold bore
  ring

lemma rotate_rho (v) :
    rho (f.rotate g) (f.drotate g v) = cos g f * rho g v - sin g f * phi g v := by
  change -(f.rotate g).Q ^ 2 * g.dgram v f.x f.x / (f.rotate g).Q - v.D / g.D = _
  rw [rotate_Q hg, dgram hg, diagonal hg, cos, sin, rho]
  field_simp [hg.1.ne', hg.2.ne', bore_ne hg hf]
  unfold bore
  ring

lemma phase_near {m : ℝ} (hm : 0 ≤ m ∧ m < 1)
    (small : ‖V g f.x‖ ≤ m * ‖U g f.x‖) :
    ‖cos g f - 1‖ ≤ m ∧ ‖sin g f‖ ≤ m := by
  have e : cos g f - 1 = -(2 * V g f.x ^ 2) / bore g f := by
    rw [cos, div_sub_one (bore_ne hg hf)]
    unfold bore
    ring
  rw [e, sin]
  constructor <;> trop [norm_pos_iff.mpr (bore_ne hg hf), small, hm]

end Spin

end PressureFeedback.PlaneKinematics

end

end OAI.MathematicalPhysics.NavierStokes
