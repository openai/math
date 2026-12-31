module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fine
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Drivers

/-!
# Driver kit: projective translations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b}

/-- Projective translations on one axis, indexed by arbitrary poles and
moving by their offsets. -/
structure Carriage (D : Desk b) (i : α) where
  u : P → D.Rˣ
  zero : u 0 = 1
  off (p) : u (offset p) = u p
  neg (p) : u (-p) = (u p)⁻¹
  shift (p) : D.Shift (axial i (offset p)) (u p)
  fine (p) : D.Fine (axial i (cover (offset p))) (u p)

namespace Carriage
variable {i : α} (c : D.Carriage i)

def t (p : P) : D.R := c.u p

def correction (p q : P) : D.R := c.t (-(p+q)) * (c.t p * c.t q)

theorem t_zero : c.t 0 = 1 := by simp [t, c.zero]

theorem t_offset (p) : c.t (offset p) = c.t p := by rw [t, t, c.off]

theorem t_inv (p) : c.t p * c.t (-p) = 1 := by simp [t, c.neg]

theorem t_comp (p q) : c.t p * c.t q = c.t (p+q) * c.correction p q := by
  rw [correction, ← mul_assoc, c.t_inv, one_mul]

theorem shift_inverse (p) : D.Shift (-axial i (offset p)) ↑((c.u p)⁻¹) := by
  simpa only [c.neg, map_neg] using c.shift (-p)

theorem correction_fine [IsOrderedAddMonoid P] (p q) :
    D.Fine 0 (c.correction p q) := by
  refine Fine.of_neutral ?_
  simpa only [map_neg, map_add, neg_add_cancel, correction, t] using
    (c.shift (-(p+q))).mul ((c.shift p).mul (c.shift q))

end Carriage

theorem carriage [IsOrderedAddMonoid P] [Measured C] [Fintype α]
    [AddCommGroup V] [Module Torsion.P V]
    {h} (hb : b.Valid h) (i) : Nonempty (D.Carriage i) := by
  let half : ℝ := 1 / 2
  have hw p (hp : width p = 0) k : width (axial i (p : P) k) = 0 := by
    rcases eq_or_ne k i with rfl | hk
    · simpa
    · simp [hk]
  choose v hv hv' using fun p : P =>
    D.motion hb _ (hw (half • offset p) (by simp))
  let u (p : P) := v (offset p) * (v (-(offset p)))⁻¹
  have hu p : D.Shift (axial i (offset p)) (u p) := by
    have hs := (hv (offset p)).mul (hv' (-(offset p)))
    rw [map_neg, offset_offset, smul_neg, map_neg, neg_neg, ← map_add, ← add_smul,
      show half + half = 1 from add_halves _, one_smul] at hs
    exact hs
  refine ⟨u, by simp [u], by simp [u], by simp [u], hu, fun p => ?_⟩
  have e : axial i (cover (offset p)) = cover ∘ axial i (offset p) := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  rw [e]
  exact fine_of_width_zero hb (hu p) (hw _ (width_offset p))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
