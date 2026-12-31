module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Mechanics
public import OAI.Analysis.AsymptoticField.TaylorChangeOfVariables
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.Potential


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section

def pairAt {A : Type*} (x : Vec A) : Bool → A
  | false => x.1
  | true => x.2

def spatial : Bool → (Qpkt →L[𝓒] Qpkt) := pairAt (dz, da)

/-- Pullback by `x ↦ x + β`. -/
def pull (β : V) : Qpkt →L[𝓒] Qpkt := TaylorSubstitution.pull spatial (pairAt β)

/-- Inverse pullback. -/
def undo (β : V) : Qpkt →L[𝓒] Qpkt := TaylorSubstitution.undo spatial (pairAt β)

def Tiny (β : V) : Prop := ‖β‖ * ‖K‖ < 1

theorem spatial_mul (i : Bool) (x y : Qpkt) :
    spatial i (x * y) = spatial i x * y + x * spatial i y := by
  cases i
  · exact pd_mul _ x y
  · exact da_mul x y

theorem spatial_star (i : Bool) (x : Qpkt) :
    spatial i (star x) = star (spatial i x) := by
  cases i
  · exact pd_star _ x
  · exact da_star x

theorem spatial_comm (i j : Bool) (x : Qpkt) :
    spatial i (spatial j x) = spatial j (spatial i x) := by
  cases i <;> cases j
  · rfl
  · exact pd_da _ x
  · exact (pd_da _ x).symm
  · rfl

theorem dt_spatial (i : Bool) (x : Qpkt) :
    dt (spatial i x) = spatial i (dt x) := by
  cases i
  · exact pd_comm _ _ x
  · exact pd_da _ x

theorem norm_spatial (i : Bool) : ‖spatial i‖ ≤ ‖K‖ := by
  refine (spatial i).opNorm_le_bound (norm_nonneg _) fun f => ?_
  cases i
  · exact dz_bound f
  · exact (da_bound f).trans (le_mul_of_one_le_left (norm_nonneg _) (by tfast))

theorem norm_pairAt (x : V) (i : Bool) : ‖pairAt x i‖ ≤ ‖x‖ := by
  cases i
  · exact norm_fst_le x
  · exact norm_snd_le x

namespace Tiny
variable {β : V}

theorem small (h : Tiny β) :
    TaylorSubstitution.Small spatial (pairAt β) (‖β‖ * ‖K‖) where
  nonneg := by positivity
  lt := h
  bound i := mul_le_mul (norm_pairAt _ _) (norm_spatial _) (norm_nonneg _) (norm_nonneg _)
  norm_nat _ := norm_natCast_col (Nat.succ_ne_zero _)

variable (h : Tiny β)
include h

theorem pull_undo (x : Qpkt) : pull β (undo β x) = x := h.small.pull_undo _

theorem norm_pull (x : Qpkt) : ‖pull β x‖ = ‖x‖ := h.small.norm_pull _
theorem norm_undo (x : Qpkt) : ‖undo β x‖ = ‖x‖ := h.small.norm_undo _

theorem pull_sub (x : Qpkt) : ‖pull β x - x‖ ≤ ‖β‖ * ‖grad x‖ := by
  refine h.small.norm_sub_le _ (by positivity) fun i => ?_
  refine mul_le_mul (norm_pairAt _ _) ?_ (norm_nonneg _) (norm_nonneg _)
  cases i
  · exact norm_fst_le (grad x)
  · exact norm_snd_le (grad x)

theorem undo_sub (x : Qpkt) : ‖undo β x - x‖ ≤ ‖β‖ * ‖grad x‖ :=
  (h.small.norm_undo_sub x).trans_le (h.pull_sub x)

theorem pull_fixed {x} (hx : grad x = 0) : pull β x = x := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa [hx] using h.pull_sub x

theorem pull_mul (x y : Qpkt) :
    pull β (x * y) = pull β x * pull β y := h.small.pull_mul spatial_mul ..

theorem vt_chain (x : Qpkt) :
    dt (pull β x) = pull β (dt x) + dot (vt β) (vmap (pull β) (grad x)) := by
  refine (h.small.deriv_pull spatial_comm dt (pd_mul _) dt_spatial x).trans ?_
  refine congrArg (pull β (dt x) + ·) ?_
  rw [Fintype.sum_bool]
  exact add_comm ..

theorem grad_chain (x : Qpkt) :
    grad (pull β x) = mv (transp (Jac β)) (vmap (pull β) (grad x)) := by
  have hi := fun i => h.small.deriv_pull spatial_comm (spatial i)
    (spatial_mul i) (spatial_comm i) x
  simp only [Fintype.sum_bool] at hi
  rw [Jac, transp_add, add_mv]
  have hid : transp (idMat : M) = idMat := rfl
  rw [hid, id_mv]
  exact Prod.ext ((hi false).trans (congrArg (pull β (dz x) + ·) (add_comm ..)))
    ((hi true).trans (congrArg (pull β (da x) + ·) (add_comm ..)))

end Tiny

/-- Velocity pushed forward, still evaluated at old coordinates. -/
def push (β v : V) : V := vt β + mv (Jac β) v

/-- Pushforward of inverse metric. -/
def pushMat (β : V) (m : M) : M :=
  mm (Jac β) (mm m (transp (Jac β)))

namespace Tiny
variable {β : V} (h : Tiny β)
include h

/-- Chain rule in velocity form. -/
theorem along_pull {v u : V} (hu : push β v = vmap (pull β) u) (f : Qpkt) :
    along v (pull β f) = pull β (along u f) := by
  simp only [along_apply, h.vt_chain, h.grad_chain, dot_transp_mv, add_assoc,
    ← add_dot, ← hu, push, map_add, map_dot h.pull_mul]

end Tiny
end

/-! ## Ansatz -/

section

def free : V := axial (U • 1)

/-- Baseline data. `p` is the detuned design speed, `p⁻¹` written as `q`.
`Y`, `π` are area and reduced pressure. The baseline has momentum
`free + p • R`. `δ` is material shift: the coordinates `x + δ`
are transported. -/
structure Rock where
  p : Qpkt
  q : Qpkt
  Y : Qpkt
  π : Qpkt
  R : V
  δ : V

def Rock.k (b : Rock) : V := free + b.p • b.R
def Rock.v (b : Rock) : V := vel b.Y b.k

structure Rock.Valid (b : Rock) : Prop where
  inverse : b.p * b.q = 1
  dt : dt b.p = 0
  grad : grad b.p = 0
  near : Near b.Y
  canonical : Canonical b.Y b.π b.k
  material : Material b.v b.δ

/-- Ansatz data on the target area `Y`, at reduced pressure `π`.
We work relative to baseline. The momentum correction starts with
`gpred φ` from vacuum (and the pressure change is determined by
reduced potential `φ` and a Bernoulli term `χ`). Then add the gradient of a shift
term built from a rectifying change of coordinates `β`, and
finally the HJ correction.
-/
structure Shadow (b : Rock) where
  Y : Qpkt
  π : Qpkt
  φ : Qpkt
  χ : Qpkt
  β : V

namespace Shadow

variable {b : Rock} (s : Shadow b)

structure Valid : Prop where
  rock : b.Valid
  near : Near s.Y
  pressure : s.π = b.π - (dt s.φ + red s.χ)
  tiny : Tiny s.β

def shift := dot s.β b.R
def move := b.p * s.shift

/-- Momentum with the specific corrections. -/
def coarse : V := b.k + (gpred s.φ + grad s.move)
def v : V := vel s.Y s.coarse

/-- HJ residual, priced in units `p²`. Evaluated in original coordinates. -/
def price : Qpkt :=
  b.q * (b.q * (ham s.Y s.coarse - ham b.Y b.k - s.χ + dt s.move))

/-- Rectified source; the `p²` has been extracted before changing coordinates. -/
def rhs := -undo s.β s.price

/-- Rectified coarse velocity in units `p`, evaluated in original coordinates. -/
def transport : V := b.q • push s.β s.v
/-- Rectified coarse velocity in units `p`. -/
def drift : V := vmap (undo s.β) s.transport

/-- Contravariant matrix in rectified coordinates. -/
def metric : M := mmap (undo s.β) (pushMat s.β (mat s.Y))
def quadratic : M := halfQ • s.metric

/-- Rectified Hamilton–Jacobi equation. Aside from `dt` we only use the
scaled gradient `p ∇`, the main quantity to estimate. -/
def HJ (θ : Qpkt) : Prop :=
  dt θ + quad s.drift s.quadratic (pgrad b.p θ) = s.rhs

def momentum (θ : Qpkt) : V :=
  s.coarse + b.p • (b.p • grad (pull s.β θ))
def velocity (θ : Qpkt) : V := vel s.Y (s.momentum θ)

/-- Rectified velocity in units `p`. -/
def carried (θ : Qpkt) : V := s.drift + mv s.metric (pgrad b.p θ)

end Shadow

/-! ## Correctness of the reduction -/

theorem ham_step {Y : Qpkt} (k r : V) (p : Qpkt) :
    ham Y (k + p • r) - ham Y k =
      p * (dot (vel Y k) r + p * (halfQ * dot r (mv (mat Y) r))) := by
  simp only [ham_add, smul_dot, mv_smul, dot_smul, smul_eq_mul]
  ring

namespace Shadow

variable {b : Rock} (s : Shadow b)

theorem velocity_eq (θ : Qpkt) :
    s.velocity θ = s.v + b.p • mv (mat s.Y) (b.p • grad (pull s.β θ)) := by
  rw [Shadow.velocity, momentum, vel_add, mv_smul]
  rfl

end Shadow

namespace Rock.Valid

variable {b : Rock} (h : b.Valid)
include h

theorem vt_p (v : V) : vt (b.p • v) = b.p • vt v := by
  rw [vt_smul, h.dt, zero_smul, zero_add]

theorem pq (x : Qpkt) : b.p * (b.q * x) = x := by
  rw [← mul_assoc, h.inverse, one_mul]

theorem cancel (v : V) : b.p • b.q • v = v :=
  Prod.ext (h.pq _) (h.pq _)

end Rock.Valid

namespace Shadow.Valid

variable {b : Rock} {s : Shadow b} (h : s.Valid)
include h

theorem coarse_closed : Closed s.coarse :=
  h.rock.canonical.closed.add ((Closed.gpred _).add (.grad _))

theorem drift :
    push s.β s.v = b.p • vmap (pull s.β) s.drift := by
  rw [Shadow.drift, vmap_left h.tiny.pull_undo, transport, h.rock.cancel]

theorem vpull_p (v : V) :
    vmap (pull s.β) (b.p • v) = b.p • vmap (pull s.β) v := by
  simp only [vmap_smul h.tiny.pull_mul, h.tiny.pull_fixed h.rock.grad]

theorem advect (θ : Qpkt) :
    dt (pull s.β θ) + dot s.v (grad (pull s.β θ)) =
      pull s.β (dt θ + dot s.drift (pgrad b.p θ)) := by
  have hu : push s.β s.v = vmap (pull s.β) (b.p • s.drift) := by rw [h.vpull_p, h.drift]
  rw [← along_apply, h.tiny.along_pull hu, along_apply, pgrad_apply, smul_dot, dot_smul]

theorem carried_grad (θ : Qpkt) :
    b.p • grad (pull s.β θ) =
      mv (transp (Jac s.β)) (vmap (pull s.β) (pgrad b.p θ)) := by
  simp only [h.tiny.grad_chain, pgrad_apply, h.vpull_p, mv_smul]

theorem carried_metric (θ : Qpkt) :
    vmap (pull s.β) (mv s.metric (pgrad b.p θ)) =
      mv (Jac s.β) (mv (mat s.Y) (b.p • grad (pull s.β θ))) := by
  simp only [h.carried_grad, vmap_mv h.tiny.pull_mul, metric, mmap_left h.tiny.pull_undo,
    pushMat, mm_mv]

theorem quadratic (θ : Qpkt) :
    pull s.β (dot (pgrad b.p θ) (mv s.quadratic (pgrad b.p θ))) =
      halfQ * dot (b.p • grad (pull s.β θ)) (mv (mat s.Y) (b.p • grad (pull s.β θ))) := by
  simp only [Shadow.quadratic, smul_mv, dot_smul, smul_eq_mul, halfQ_mul]
  rw [LinearMapClass.map_smul_of_tower]
  simp only [map_dot h.tiny.pull_mul, h.carried_metric]
  rw [dot_mv _ (Jac s.β), ← h.carried_grad]

section
variable {θ : Qpkt} (hθ : s.HJ θ)
include hθ

theorem cancel :
    s.price + ((dt (pull s.β θ) + dot s.v (grad (pull s.β θ))) +
      halfQ * dot (b.p • grad (pull s.β θ)) (mv (mat s.Y) (b.p • grad (pull s.β θ)))) = 0 := by
  rw [h.advect, ← h.quadratic, ← map_add, add_assoc (dt θ)]
  change s.price + pull s.β (dt θ + quad _ _ _) = 0
  rw [hθ, rhs, map_neg, h.tiny.pull_undo, add_neg_cancel]

theorem paid :
    (b.p * (b.p * s.price) + b.p * (b.p * dt (pull s.β θ))) +
      (ham s.Y (s.momentum θ) - ham s.Y s.coarse) = 0 := by
  rw [momentum, ham_step, ← Shadow.v, dot_smul, smul_eq_mul]
  simp only [← mul_add]
  rw [add_assoc, ← add_assoc (dt _), h.cancel hθ, mul_zero, mul_zero]

theorem energy :
    ham s.Y (s.momentum θ) =
      ham b.Y b.k + s.χ - dt s.move - b.p * (b.p * dt (pull s.β θ)) := by
  have hp := h.paid hθ
  rw [price, h.rock.pq, h.rock.pq, add_eq_zero_iff_neg_eq, eq_sub_iff_add_eq] at hp
  rw [← hp]
  abel

/-- Our Ansatz solves the canonical equation. -/
theorem canonical : Canonical s.Y s.π (s.momentum θ) where
  closed := h.coarse_closed.add (((Closed.grad _).smul h.rock.grad).smul h.rock.grad)
  eqn := by
    rw [h.energy hθ, h.pressure]
    simp only [momentum, coarse, map_add, map_sub, vt_gpred, vt_grad,
      h.rock.vt_p, grad_mul_const h.rock.grad, gpred_red]
    rw [← h.rock.canonical.eqn]
    abel

end

theorem pushed (θ : Qpkt) :
    push s.β (s.velocity θ) = vmap (pull s.β) (b.p • s.carried θ) := by
  rw [h.vpull_p]
  simp only [push, s.velocity_eq, mv_add, mv_smul, ← add_assoc]
  rw [← push, h.drift]
  simp only [Shadow.carried, map_add, smul_add, h.carried_metric, mv_smul]

end Shadow.Valid

/-!
## Material coordinates

The rectified velocity may still be close to that of the bed.
We look for material coordinates by adding a shift `p ψ` to bed labels,
then pulling back.
-/

theorem push_eq (δ v : V) :
    push δ v = v + (vt δ + mv (vgrad δ) v) := by
  rw [push, Jac, add_mv, id_mv, add_left_comm]

namespace Tiny
variable {β : V} (h : Tiny β)
include h

theorem pull_material {v u : V} (hu : push β v = vmap (pull β) u)
    {γ : V} (hm : Material u γ) : Material v (β + vmap (pull β) γ) := by
  have e : valong v (vmap (pull β) γ) = vmap (pull β) (valong u γ) :=
    Prod.ext (h.along_pull hu _) (h.along_pull hu _)
  rw [Material, map_add, e, hm, map_neg, ← hu, push_eq, ← valong_eq]
  abel

theorem slope_pull (γ : V) :
    vgrad (vmap (pull β) γ) = mm (mmap (pull β) (vgrad γ)) (Jac β) :=
  Prod.ext (h.grad_chain _) (h.grad_chain _)

end Tiny

namespace Shadow

variable {b : Rock}

def anchorRHS (s : Shadow b) (θ : Qpkt) : V :=
  - mv (Jac b.δ) (s.carried θ - b.q • b.v)

/-- Rectified label equation. -/
def Anchor (s : Shadow b) (θ : Qpkt) (ψ : V) : Prop :=
  vt ψ + mv (b.p • vgrad ψ) (s.carried θ) = s.anchorRHS θ

def labelShift (s : Shadow b) (ψ : V) : V :=
  s.β + vmap (pull s.β) (b.δ + b.p • ψ)

namespace Valid

variable {s : Shadow b} (h : s.Valid)
include h

/-- Our Ansatz yields material labels. -/
theorem material {θ : Qpkt} {ψ : V} (hψ : s.Anchor θ ψ) :
    Material (s.velocity θ) (s.labelShift ψ) := by
  apply h.tiny.pull_material (h.pushed θ)
  rw [h.rock.material.change, valong_eq, h.rock.vt_p, vgrad_const h.rock.grad,
    mv_smul, ← smul_add, hψ]
  rw [anchorRHS, smul_neg, ← mv_smul, smul_sub, h.rock.cancel, mv_sub, neg_sub, mv_sub]

end Valid
end Shadow
end

end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes
