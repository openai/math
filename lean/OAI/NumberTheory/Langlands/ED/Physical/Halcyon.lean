module

public import OAI.NumberTheory.Langlands.ED.Physical.Fork
public import OAI.NumberTheory.Langlands.ED.Physical.Glow
public import OAI.NumberTheory.Langlands.ED.Physical.Sweet

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

open scoped InnerProductSpace

def Halcyon (s : Scalar R) (p : Tests R) (t : Tint) : Prop :=
  IsPhysical s (p ∘ (raw t).symm)

namespace Halcyon

variable {p : Tests R} {t : Tint} (h : Halcyon s p t)
include h

lemma vertical (q : Labels) (Y : Cargo R d) (k : s.Vertical Y.D Y.A) (x y : d → ℂ) :
    shot x y (pair s (p q) Y).rk = (q.val * tint t (vert s Y x y)).halo := by
  have r := IsPhysical.vertical h (raw t q) Y k x y
  rw [Function.comp_apply,Equiv.symm_apply_apply] at r
  rw [halo_tint]; exact r

variable [Division.Laws] [PencilExtension.{0}] [R.Coherent]

lemma horizontalAt (v : s.Valid) (q : Labels) {A : Diagram d R.B}
    (a : s.Horizontal A) (x y : d → ℂ) (W : Matrix d d ℂ) :
    let P := pair s (p q) ⟨Set.univ,A⟩
    shotAt x y P.rk W = 0 ∧
    shotAt x y P.deg W / brank (A 0) = (q.val * tint t (horiz s A x y)).halo := by
  have r := IsPhysical.horizontalAt h v (raw t q) a x y W
  rw [Function.comp_apply,Equiv.symm_apply_apply] at r
  dsimp only
  rw [halo_tint]; exact r

lemma external (hs : s.Valid)
    {A : Diagram d R.B} (ha : s.Horizontal A)
    {H : Submodule ℂ s.H} {Q : QuatStr H} (fit : s.skew.Fits H.subtypeₗᵢ Q)
    {x y : d → ℂ} (k : Fork s A x y)
    {u v : H} (hx : s.vec A x = u) (hy : s.vec A y = v)
    (q : Labels) (W : Matrix d d ℂ) :
    shotAt x y (pair s (p q) ⟨Set.univ,A⟩).deg W / brank (A 0) =
      (-2 * (⟪v,turn (glow Q t) q.val u⟫_ℂ).re : ℝ) := by
  rw [(h.horizontalAt hs q ha x y W).2,face_fork fit k hx hy,
    ← glow_face,face_halo]

end Halcyon

omit [Division] [Fintype d] in
lemma Sunny.tinted {F : (d → ℂ) → (d → ℂ) → Label} (s : Sunny F) (t : Tint) :
    Sunny (fun x y => tint t (F x y)) where
  swap x y := by
    rw [s.swap x]
    change Label.mk _ (_ * -_) = _
    rw [mul_neg]
    rfl
  add x y z := by
    rw [s.add]
    simp [tint,mul_add]
  scale c x y := by
    rw [s.scale]
    simp [tint,mul_left_comm (conj t.val) c]
  pos x y := by
    let z := conj t.val
    have e : (F (z • x) (z • x)).z = (F x x).z := by
      rw [s.scale,s.swap (z • x),s.scale]
      change z * conj (z * (F x x).z) = _
      have r : conj (F x x).z = (F x x).z := (congrArg Label.z (s.swap x x)).symm
      rw [map_mul,r,← mul_assoc,Complex.mul_conj,← Complex.sq_norm]
      simp [z,t.property]
    have p := s.pos (z • x) y
    rw [e,s.scale] at p
    exact p

end OAI.NumberTheory.Langlands.ED.Physical
