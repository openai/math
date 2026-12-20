module
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Wind
public import OAI.NumberTheory.RankCircuits.Ramp.Geometry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Drift

open Arena.Pt
variable {A : Arena topS} {V : A.Obj} (p : ℝˢ → V.Pt)

/-- Crude chord bound on input curve across the width W. -/
def WideEnough := (p (preview * mesh)).d (p (preview * mesh + W)) ≤ topS.res (10*W)

private def lattice (z a : ℝˢ) (k : ℕˢ) :=
  bake k fun j => p (z + j*a)

variable [Oven V] (l : Legal p)
include l

private theorem lattice_succ (z a : ℝˢ) (k : ℕˢ) (hk : k + 1 ≤ full) :
    lattice p z a (k+1) =
      (lattice p z (2*a) k).seg (lattice p (z+a) (2*a) k) (1/2) := by
  unfold lattice
  rw [bake_succ hk (by legal)]
  congr 2 <;> funext <;> congr 1 <;> standardize <;> push_cast <;> ring
private theorem edge (z a : ℝˢ) (k : ℕˢ) (hk : k+1 ≤ full) :
    (lattice p z a (k+1)).d (lattice p (z+a) a (k+1)) ≤
    1/2 * (lattice p z (2*a) k).d (lattice p (z+2*a) (2*a) k) := by
  rw [lattice_succ p l _ _ _ hk, lattice_succ p l _ _ _ hk,
    show z+a+a = z+2*a by ring, seg_comm (lattice p (z+a) _ _), show (1:topS.R)-1/2=1/2 by cash]
  refine (d_seg_diag _ _ _ _ (by cash) (by cash)).trans ?_
  rw [d_self]; cash

/-- Shift one notch by swapping children, recursively through
the leftover child. -/
theorem raw_step (w : WideEnough p) :
    (wind p 0 0).d (wind p 0 mesh) ≤ topS.res (10*mesh) := by
  let z := preview * mesh
  rw [wind_start p l,wind_start p l,zero_add,add_comm mesh (preview*mesh)]
  change (lattice p z mesh bits).d (lattice p (z+mesh) mesh bits) ≤ _
  have hm : topS.Mod bits := by unfold bits; trop
  have hb : bits ≤ full := Qbits_strictMono.monotone (by decide)
  have := show Legal (lattice p) by unfold lattice; legal
  let a (i : ℕˢ) := W / (2:ℝˢ)^i
  have ha (i) : 2 * a (i+1) = a i := by
    unfold a; standardize
    rw [pow_succ _ i, ← div_div]; push_cast; ring
  have a0 : a 0 = W := by unfold a; standardize; simp
  have ab : a bits = mesh := by unfold a; rw [bits_size]; rfl
  let f (i : ℕˢ) := (lattice p z (a i) i).d (lattice p (z+a i) (a i) i)
  have wide : f 0 ≤ topS.res (10*W) := by
    simpa only [WideEnough,f,lattice,a0,bake_nil,hnatCast_zero,zero_mul,add_zero] using w

  have att : f bits ≤ topS.res ((1/2)^bits) * f 0 := by
    apply attenuation_bound (by unfold f a; legal) hm _ (by cash) (by cash) (by rtrop)
    intro i hi
    unfold f
    exact (edge p l _ _ _ (by standardize with hb hi; omega)).trans (by rw [ha, show topS.res (1/2) = 1/2 by rtrop])
  have emp : (1/2:ℝˢ)^bits = (Q 800)⁻¹ := by
    rw [← bits_size]
    standardize
    rw [one_div,inv_pow]
  rw [emp] at att
  rw [← ab] -- also RHS
  change f bits ≤ _
  rw [ab]
  refine att.trans ((mul_le_mul_of_nonneg_left wide (by rtrop)).trans ?_)
  rw [← Scale.res_mul (by trop) (by trop)]
  unfold mesh
  rw [div_eq_mul_inv, show 10 * (W * (Q 800)⁻¹) = (Q 800)⁻¹ * (10*W) by ring]
