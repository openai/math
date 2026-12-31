module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DetunedLane.Shadow

/-!
# Slow lanes: the source and drift in rectified coordinates

Estimates for our reduction of a slow lane to a Hamilton–Jacobi
equation in rectified coordinates.

The source there need not be small outright. Thanks to the specific
correction `move` using the rectifier β, its possibly large part has
very small spatial derivatives after multiplication by p (see
`Shadow.Bounds.cross`, `.slow` and `.rhs`). Similarly, the transport
coefficient (`drift`) has controlled leading behavior.

Here `k` adds just the vacuum potential to `free`, and `cost` is the
tiny energy defect at this stage. Expand `price`, the scalar HJ
residual after adding back the baseline correction and adding `move`,
priced in units p². The expansion has three terms. It's the
*cross term* which can give the main source.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.DetunedLane

open Analysis.AsymptoticField Packet HamiltonJacobi
open scoped FastPack

variable [Scale]

section

/-!
## Quantitative pricing

There is ample slack even compared to Tσ. Use successively larger
tolerances `rectErr` for the errors in rectification, `stepErr` for
the momentum correction, `slopeErr` for the material coordinates and
`ratio` as a contraction constant.
-/

abbrev rectErr : ℝ := Real.exp (-Ex.b / 16)
abbrev stepErr : ℝ := Real.exp (-Ex.b / 32)
abbrev slopeErr : ℝ := Real.exp (-Ex.b / 64)

def Rock.freeV (b : Rock) : V := vel b.Y free

theorem Rock.v_eq (b : Rock) : b.v = b.freeV + b.p • mv (mat b.Y) b.R := by
  simp only [Rock.v, Rock.k, Rock.freeV, vel_add, mv_smul]

namespace Shadow

variable {b : Rock} (s : Shadow b)

/-- How vacuum changes `free`. -/
def k : V := free + gpred s.φ
def nearFree : V := vel s.Y s.k
def Z : V := b.R + grad s.shift
/-- Scalar defect before the baseline correction. -/
def cost : Qpkt := ham s.Y s.k - ham b.Y free - s.χ

def crossTerm : Qpkt :=
  dt s.shift + dot s.nearFree s.Z - dot b.freeV b.R
def squareTerm : Qpkt :=
  halfQ * (dot s.Z (mv (mat s.Y) s.Z) - dot b.R (mv (mat b.Y) b.R))

variable {s}

theorem Valid.coarse_eq (h : s.Valid) : s.coarse = s.k + b.p • s.Z := by
  rw [coarse, move, grad_mul_const h.rock.grad, k, Z, Rock.k, smul_add,
    add_add_add_comm]

theorem Valid.v_eq (h : s.Valid) : s.v = s.nearFree + b.p • mv (mat s.Y) s.Z := by
  simp only [v, h.coarse_eq, nearFree, vel_add, mv_smul]

theorem Valid.price_eq (h : s.Valid) :
    s.price = b.q * (b.q * s.cost + s.crossTerm) + s.squareTerm := by
  have pay :
      ham s.Y s.coarse - ham b.Y b.k - s.χ + dt s.move =
        s.cost + b.p * (s.crossTerm + b.p * s.squareTerm) := by
    rw [h.coarse_eq, Rock.k, sub_eq_iff_eq_add.mp (ham_step ..),
      sub_eq_iff_eq_add.mp (ham_step ..), move, pd_mul, h.rock.dt]
    unfold cost crossTerm squareTerm nearFree Rock.freeV
    ring
  have qp (x) : b.q * (b.p * x) = x := by rw [mul_left_comm, h.rock.pq]
  rw [price, pay, mul_add b.q s.cost, qp, ← add_assoc, mul_add b.q (_ + _), qp]

end Shadow

/-- Quiet baseline controls; in particular `R` varies very slowly. -/
structure Rock.Bounds (b : Rock) : Prop where
  q : ‖b.q‖ ≤ ‖U‖⁻¹
  fixed : grad b.q = 0
  p : ‖b.p‖ ≤ 1
  R : ‖b.R‖ ≤ 1
  vt : ‖vt b.R‖ ≤ Real.exp (-4)
  slopeR : ‖vgrad b.R‖ ≤ Real.exp (-4)
  metric : ‖mat b.Y - idMat‖ ≤ rectErr
  slopeV : ‖vgrad b.v‖ ≤ Real.exp (-4)
  slopeδ : ‖vgrad b.δ‖ ≤ Real.exp (-4)

/-- Here `m` is plate drift plus wake, still in velocity units. -/
structure Shadow.Bounds {b : Rock} (s : Shadow b) (m : V) : Prop extends s.Valid where
  base : b.Bounds
  cost : ‖s.cost‖ ≤ Real.exp (-4)
  β : ‖s.β‖ ≤ Real.exp (-0.4)
  nearFree : ‖s.nearFree‖ ≤ 1
  metric : ‖mat s.Y - idMat‖ ≤ rectErr
  rectified : ‖push s.β s.nearFree - b.freeV - m‖ ≤ rectErr * ‖U‖
  norm : ‖m‖ ≤ 1
  slopeM : ‖vgrad m‖ ≤ rectErr * ‖emissionTimescale‖⁻¹

omit [Scale] in
private theorem product {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {x : E} {y : F} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x‖ * ‖y‖ ≤ a * b :=
  mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

attribute [local spend_rule] product

theorem dt_dot (x y : V) :
    dt (dot x y) = dot (vt x) y + dot x (vt y) := by
  exact (Differential.pd _).dot_var x y

namespace Tiny

variable {β : V} (h : Tiny β)
include h

theorem undo_gap {x y : Qpkt} {r : ℝ}
    (hx : ‖x - y‖ ≤ r) (hy : ‖β‖ * ‖grad y‖ ≤ r) :
    ‖undo β x - y‖ ≤ r := by
  refine um_trans ?_ ((h.undo_sub y).trans hy)
  rwa [← map_sub, h.norm_undo]

theorem vundo_gap {x y : V} {r : ℝ}
    (hx : ‖x - y‖ ≤ r) (hy : ‖β‖ * ‖vgrad y‖ ≤ r) :
    ‖vmap (undo β) x - y‖ ≤ r :=
  max_le
    (h.undo_gap ((norm_fst_le (x - y)).trans hx)
      ((mul_le_mul_of_nonneg_left (norm_fst_le (vgrad y)) (norm_nonneg _)).trans hy))
    (h.undo_gap ((norm_snd_le (x - y)).trans hx)
      ((mul_le_mul_of_nonneg_left (norm_snd_le (vgrad y)) (norm_nonneg _)).trans hy))

end Tiny

theorem Rock.Valid.cancel' {b : Rock} (h : b.Valid) (x : V) :
    b.q • b.p • x = x := by
  rw [smul_smul, mul_comm, h.inverse, one_smul]

theorem push_step (β v w : V) :
    push β (v + w) = push β v + mv (Jac β) w := by
  rw [push, push, mv_add, add_assoc]

namespace Shadow.Bounds

variable {b : Rock} {s : Shadow b} {m : V} (h : s.Bounds m)
include h

theorem Z_gap : ‖s.Z - b.R‖ ≤ rectErr := by
  rw [Z, add_sub_cancel_left, shift]
  spend2 [h.β, h.base.R]

theorem Z : ‖s.Z‖ ≤ 1 := by
  rw [← sub_add_cancel s.Z b.R]
  spend2 [h.Z_gap, h.base.R]

theorem jac : ‖Jac s.β‖ ≤ 1 := by
  rw [Jac]
  spend2 [h.β]

/-- Spatial derivative gain on the leading source profile. -/
theorem slow : ‖grad (dot m b.R)‖ ≤ rectErr * ‖emissionTimescale‖⁻¹ := by
  rw [grad_dot]
  spend2 [h.slopeM, h.base.slopeR, h.base.R, h.norm]

/-- Key cancellation: the shift β changes the cross term to reflect
the rectified velocity, up to derivatives hitting the very slow R. -/
theorem cross : ‖s.crossTerm - dot m b.R‖ ≤ rectErr * ‖U‖ := by
  have e : s.crossTerm - dot m b.R =
      dot (push s.β s.nearFree - b.freeV - m) b.R +
        dot s.β (vt b.R) + dot (mv (vgrad b.R) s.nearFree) s.β := by
    simp only [crossTerm, shift, Shadow.Z, dt_dot, grad_dot, dot_add, dot_transp_mv,
      push_eq, sub_dot, add_dot]
    abel
  rw [e]
  spend2 [h.rectified, h.base.R, h.β, h.base.vt, h.base.slopeR, h.nearFree]

theorem metric_Z :
    ‖mv (mat s.Y) s.Z - mv (mat b.Y) b.R‖ ≤ rectErr := by
  have hg : ‖mat s.Y - mat b.Y‖ ≤ rectErr := by
    exact um_trans h.metric ((norm_sub_rev ..).trans_le h.base.metric)
  rw [← sub_add_sub_cancel _ (mv (mat b.Y) s.Z), ← sub_mv, ← mv_sub]
  spend2 [hg, h.Z, h.Z_gap, h.rock.near.norm_mat]

theorem square : ‖s.squareTerm‖ ≤ rectErr := by
  rw [squareTerm, ← sub_add_sub_cancel _ (dot b.R (mv _ s.Z)), ← sub_dot, ← dot_sub]
  spend2 [h.Z_gap, h.near.norm_mat, h.Z, h.base.R, h.metric_Z]

theorem norm_metric : ‖s.metric‖ ≤ 1 := by
  rw [Shadow.metric, mmap_iso h.tiny.norm_undo, pushMat]
  spend2 [h.jac, h.near.norm_mat]

theorem norm_quadratic : ‖s.quadratic‖ ≤ 1 := by
  rw [quadratic]
  spend2 [h.norm_metric]

theorem price : ‖s.price - b.q * dot m b.R‖ ≤ rectErr := by
  rw [h.price_eq, add_sub_right_comm, ← mul_sub, add_sub_assoc]
  spend2 [h.base.q, h.cost, h.cross, h.square]

/-- `-m · R / p` captures the source. -/
theorem rhs : ‖s.rhs - b.q * (-dot m b.R)‖ ≤ rectErr := by
  rw [Shadow.rhs, mul_neg, neg_sub_neg, norm_sub_rev]
  refine h.tiny.undo_gap h.price ?_
  rw [grad_mul_const h.base.fixed]
  spend2 [h.base.q, h.slow, h.β]

theorem transport :
    ‖s.transport - b.q • (b.v + m)‖ ≤ rectErr := by
  have e : s.transport - b.q • (b.v + m) =
      b.q • (push s.β s.nearFree - b.freeV - m) +
        (mv (mat s.Y) s.Z - mv (mat b.Y) b.R) +
        mv (vgrad s.β) (mv (mat s.Y) s.Z) := by
    rw [Shadow.transport, h.v_eq, b.v_eq, push_step, mv_smul]
    simp only [smul_add, smul_sub, h.rock.cancel', Jac, add_mv, id_mv]
    abel
  rw [e]
  spend2 [h.base.q, h.rectified, h.metric_Z, h.β, h.near.norm_mat, h.Z]

/-- Transport is within a small multiple of p of bed plus m. -/
theorem drift_gap : ‖s.drift - b.q • (b.v + m)‖ ≤ rectErr := by
  refine h.tiny.vundo_gap h.transport ?_
  rw [vgrad_const h.base.fixed, map_add vgrad]
  spend2 [h.β, h.base.q, h.slopeM, h.base.slopeV]

variable {θ : Qpkt} (hθ : ‖pgrad b.p θ‖ ≤ stepErr)
include hθ

theorem carried_gap : ‖s.carried θ - b.q • (b.v + m)‖ ≤ stepErr := by
  rw [Shadow.carried, add_sub_right_comm]
  spend2 [h.drift_gap, h.norm_metric, hθ]

theorem anchor_gap : ‖s.anchorRHS θ - b.q • (-m)‖ ≤ stepErr := by
  have ed : ‖(s.carried θ - b.q • b.v) - b.q • m‖ ≤ stepErr := by
    rw [sub_sub, ← smul_add]
    exact h.carried_gap hθ
  have sz : ‖s.carried θ - b.q • b.v‖ ≤ ‖U‖⁻¹ := by
    rw [← sub_add_cancel (_ - _) (b.q • m)]
    spend2 [ed, h.base.q, h.norm]
  rw [anchorRHS, smul_neg, neg_sub_neg, norm_sub_rev, Jac, add_mv, id_mv,
    add_sub_right_comm]
  spend2 [ed, sz, h.base.slopeδ]

theorem velocity_term : ‖b.p • grad (pull s.β θ)‖ ≤ stepErr := by
  have : ‖vmap (pull s.β) (pgrad b.p θ)‖ ≤ stepErr := by
    rwa [vmap_iso h.tiny.norm_pull]
  rw [h.carried_grad]
  spend2 [h.jac, this]

theorem v_gap :
    ‖b.q • ((s.velocity θ - b.v) - (s.nearFree - b.freeV))‖ ≤ stepErr := by
  have e : s.v - b.v - (s.nearFree - b.freeV) =
      b.p • (mv (mat s.Y) s.Z - mv (mat b.Y) b.R) := by
    rw [h.v_eq, b.v_eq, add_sub_add_comm, add_sub_cancel_left, smul_sub]
  rw [s.velocity_eq, add_sub_right_comm, add_sub_right_comm, e]
  rw [← smul_add, h.rock.cancel']
  spend2 [h.metric_Z, h.near.norm_mat, h.velocity_term hθ]

theorem norm_velocity : ‖s.velocity θ‖ ≤ 1 := by
  rw [s.velocity_eq, h.v_eq]
  spend2 [h.nearFree, h.base.p, h.near.norm_mat, h.Z, h.velocity_term hθ]

omit hθ in
theorem slope_labelShift {ψ : V} (hψ : ‖b.p • vgrad ψ‖ ≤ slopeErr) :
    ‖vgrad (s.labelShift ψ)‖ ≤ slopeErr := by
  have hs : ‖mmap (pull s.β) (vgrad (b.δ + b.p • ψ))‖ ≤ slopeErr := by
    rw [mmap_iso h.tiny.norm_pull, map_add vgrad, vgrad_const h.rock.grad]
    spend2 [h.base.slopeδ, hψ]
  rw [labelShift, map_add vgrad, h.tiny.slope_pull]
  spend2 [h.β, hs, h.jac]

end Shadow.Bounds
end

/-!
## Structural checks through rectification

As well as checking symbol classes, we need to keep track of changes
at the incoming end. We use a relation to a simpler reference value:
regular packet class and equality at early times to that reference.
-/

section

/-- Regular packet and agreement at early times with reference. -/
structure Match (x y : Qpkt) : Prop where
  rm : RMacro .narrow x
  agree : Agree earlyTime x y

def VMatch (x y : V) : Prop := Both Match x y

namespace Match

variable {x y a b : Qpkt}

theorem silent (hx : Match x a) : Silent (x - a) := earlyAgree.mp hx.agree

theorem rfl (hx : RMacro .narrow x) : Match x x := ⟨hx, same⟩
theorem ofGood (hx : Good .narrow x) : Match x 0 := ⟨hx.rm, hx.silent⟩
theorem good (hx : Match x 0) : Good .narrow x :=
  hx.rm.good (by simpa only [sub_zero] using hx.silent)

theorem add (hx : Match x a) (hy : Match y b) : Match (x + y) (a + b) :=
  ⟨hx.rm.add hy.rm, hx.agree.add hy.agree⟩

theorem addGood (hx : Match x a) (hy : Good .narrow y) : Match (x + y) a := by
  simpa only [add_zero] using hx.add (.ofGood hy)

theorem mul (hx : Match x a) (hy : Match y b) : Match (x * y) (a * b) :=
  ⟨hx.rm.mul hy.rm, hx.agree.mul hy.agree⟩

theorem mulV {y b : V} (hx : Match x a) (hy : VMatch y b) :
    VMatch (x • y) (a • b) :=
  ⟨hx.mul hy.1, hx.mul hy.2⟩

theorem diffGood (hx : Match x a) (ha : RMacro .narrow a) : Good .narrow (x - a) :=
  (hx.rm.sub ha).good hx.silent

end Match

namespace VMatch

variable {x y a : V}

theorem rm (hx : VMatch x a) : VMacro .narrow x := ⟨hx.1.rm, hx.2.rm⟩
theorem silent (hx : VMatch x a) : VSilent (x - a) := ⟨hx.1.silent, hx.2.silent⟩
theorem agree (hx : VMatch x a) : VAgree earlyTime x a := ⟨hx.1.agree, hx.2.agree⟩
theorem mk (hx : VMacro .narrow x) (hs : VAgree earlyTime x a) : VMatch x a :=
  ⟨⟨hx.1, hs.1⟩, ⟨hx.2, hs.2⟩⟩

theorem rfl (hx : VMacro .narrow x) : VMatch x x := ⟨.rfl hx.1, .rfl hx.2⟩

theorem addGood (hx : VMatch x a) (hy : VGood .narrow y) : VMatch (x + y) a :=
  ⟨hx.1.addGood hy.1, hx.2.addGood hy.2⟩

theorem diffGood (hx : VMatch x a) (ha : VMacro .narrow a) : VGood .narrow (x - a) :=
  ⟨hx.1.diffGood ha.1, hx.2.diffGood ha.2⟩

end VMatch

namespace Match

variable {Y Y' : Qpkt} {k k' : V}

theorem join (h : Match Y Y') (ne : Near Y) (ne' : Near Y') :
    Join earlyTime Y Y' := ne.early ne' h.silent

theorem vel (h : Match Y Y') (ne : Near Y) (ne' : Near Y') (hk : VMatch k k') :
    VMatch (vel Y k) (vel Y' k') :=
  .mk (ne.macro_vel h.rm hk.rm) ((h.join ne ne').vel hk.agree)

theorem ham (h : Match Y Y') (ne : Near Y) (ne' : Near Y') (hk : VMatch k k') :
    Match (ham Y k) (ham Y' k') :=
  ⟨ne.macro_ham h.rm hk.rm, (h.join ne ne').ham hk.agree⟩

end Match

namespace Tiny

variable {β : V} (h : Tiny β) (hb : VGood .narrow β) {x y : Qpkt}

include h hb

theorem pull_silent (x : Qpkt) : Silent (pull β x - x) := by
  rw [pull, ← (h.small.sum_tail x).tsum_eq]
  refine Silent.tsum fun n => ?_
  rw [TaylorSubstitution.coeff_succ, Fintype.sum_bool]
  exact ((hb.2.silent.mul_right _).add (hb.1.silent.mul_right _)).csmul _

theorem pull_macro (hx : Macro .narrow x) : Macro .narrow (pull β x) := by
  rw [pull, ← (h.small.sum_apply x).tsum_eq]
  refine Macro.tsum fun n => ?_
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [TaylorSubstitution.coeff_succ, Fintype.sum_bool]
    exact ((hb.2.macro.mul (ih hx.da)).add (hb.1.macro.mul (ih hx.dz))).csmul _

omit h in
private theorem real (i : Bool) : star (pairAt β i) = pairAt β i := by
  cases i
  · exact hb.1.real
  · exact hb.2.real

theorem pull_match (hx : Match x y) : Match (pull β x) y where
  rm := by
    refine ⟨h.pull_macro hb hx.rm.macro, ?_⟩
    rw [pull, h.small.star_pull spatial_star (real hb), hx.rm.real]
  agree := (earlyAgree.mpr (h.pull_silent hb x)).trans hx.agree

theorem undo_macro (hx : Macro .narrow x) : Macro .narrow (undo β x) := by
  rw [undo, ← (h.small.sum_undo_apply x).tsum_eq]
  refine Macro.tsum fun n => ?_
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ']
    exact ih.sub (h.pull_macro hb ih)

theorem undo_rm (hx : RMacro .narrow x) : RMacro .narrow (undo β x) := by
  refine ⟨h.undo_macro hb hx.macro, ?_⟩
  rw [undo, h.small.star_undo spatial_star (real hb), hx.real]

theorem undo_match (hx : Match x y) : Match (undo β x) y where
  rm := h.undo_rm hb hx.rm
  agree := by
    have hs := h.pull_silent hb (undo β x)
    rw [h.pull_undo] at hs
    exact (earlyAgree.mpr hs).symm.trans hx.agree

theorem pull_good (hx : Good .narrow x) : Good .narrow (pull β x) :=
  (h.pull_match hb (.ofGood hx)).good

theorem undo_good (hx : Good .narrow x) : Good .narrow (undo β x) :=
  (h.undo_match hb (.ofGood hx)).good

theorem vpull_match {x y : V} (hx : VMatch x y) : VMatch (vmap (pull β) x) y :=
  ⟨h.pull_match hb hx.1, h.pull_match hb hx.2⟩

theorem vundo_match {x y : V} (hx : VMatch x y) : VMatch (vmap (undo β) x) y :=
  ⟨h.undo_match hb hx.1, h.undo_match hb hx.2⟩

theorem mundo {A : M} (hA : MMacro .narrow A) : MMacro .narrow (mmap (undo β) A) :=
  ⟨⟨h.undo_rm hb hA.1.1, h.undo_rm hb hA.1.2⟩,
   ⟨h.undo_rm hb hA.2.1, h.undo_rm hb hA.2.2⟩⟩

end Tiny

theorem macro_free : VMacro .narrow free := ⟨.smul .one _, .zero⟩

theorem macro_half : RMacro .narrow halfQ := .smul .one _

theorem push_match {β : V} (hb : VGood .narrow β) {x a} (hx : VMatch x a) :
    VMatch (push β x) a := by
  rw [push_eq]
  exact hx.addGood (hb.vt.add ⟨hb.1.grad.dot_rm hx.rm, hb.2.grad.dot_rm hx.rm⟩)

/-! ## Propagation -/

structure Rock.Regular (b : Rock) : Prop where
  p : RMacro .narrow b.p
  q : RMacro .narrow b.q
  R : VMacro .narrow b.R
  Y : RMacro .narrow b.Y
  δ : VMacro .narrow b.δ

structure Shadow.Regular {b : Rock} (s : Shadow b) : Prop extends s.Valid where
  reference : b.Regular
  β : VGood .narrow s.β
  Y : Match s.Y b.Y
  φ : Good .narrow s.φ
  χ : Good .narrow s.χ

theorem Rock.Regular.k {b : Rock} (h : b.Regular) : VMacro .narrow b.k :=
  macro_free.add (h.p.vmul h.R)

namespace Shadow.Regular

variable {b : Rock} {s : Shadow b} (h : s.Regular)
include h

theorem move : Good .narrow s.move :=
  h.reference.p.mul_good (h.β.dot_rm h.reference.R)

theorem coarse : VMatch s.coarse b.k :=
  .addGood (.rfl h.reference.k) (h.φ.gpred.add h.move.grad)

theorem v_match : VMatch s.v b.v := h.Y.vel h.near h.rock.near h.coarse

theorem price : Good .narrow s.price := by
  have l := h.Y.ham h.near h.rock.near h.coarse
  have r := h.rock.near.macro_ham h.reference.Y h.reference.k
  exact h.reference.q.mul_good (h.reference.q.mul_good (((l.diffGood r).sub h.χ).add h.move.dt))

theorem rhs : Good .narrow s.rhs := (h.tiny.undo_good h.β h.price).neg

theorem drift_match : VMatch s.drift (b.q • b.v) :=
  h.tiny.vundo_match h.β (Match.mulV (.rfl h.reference.q) (push_match h.β h.v_match))

theorem metric : MMacro .narrow s.metric :=
  let hj := VMacro.jac h.β.rm
  h.tiny.mundo h.β <| MMacro.mm hj (MMacro.mm (h.near.macro_mat h.Y.rm) (hj.transpose))

theorem quad : MMacro .narrow s.quadratic := macro_half.mmul h.metric

theorem bed_v : VMacro .narrow b.v :=
  h.rock.near.macro_vel h.reference.Y h.reference.k

theorem shift_match {ψ : V} (hψ : VGood .narrow ψ) : VMatch (s.labelShift ψ) b.δ := by
  rw [labelShift, add_comm]
  refine (h.tiny.vpull_match h.β ?_).addGood h.β
  exact .addGood (.rfl h.reference.δ) (h.reference.p.vmul_good hψ)

variable {θ : Qpkt} (hθ : Good .narrow θ)
include hθ

theorem momentum_match : VMatch (s.momentum θ) b.k :=
  h.coarse.addGood (h.reference.p.vmul_good
    (h.reference.p.vmul_good (h.tiny.pull_good h.β hθ).grad))

theorem carried_match : VMatch (s.carried θ) (b.q • b.v) :=
  h.drift_match.addGood (h.metric.mv_good (h.reference.p.vmul_good hθ.grad))

theorem anchor_good : VGood .narrow (s.anchorRHS θ) :=
  ((VMacro.jac h.reference.δ).mv_good
    ((h.carried_match hθ).diffGood (h.reference.q.vmul h.bed_v))).neg

end Shadow.Regular
end

end HarmonicTransfer.DetunedLane

end

end OAI.MathematicalPhysics.NavierStokes
