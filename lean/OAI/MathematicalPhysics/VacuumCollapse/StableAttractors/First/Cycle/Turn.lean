module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Turning of a horizon generator

Punctured picture. Let `f` specify a spatial section (`event s f`).
If a horizon flows through this section, what is its angular drift?
The `turn`: together with the background scaling motion, this makes
the generator orthogonal to the section.

Here, as often, we use nonzero angular vectors `n` (not necessarily
unit). The turn scales like `n`. The `face` bundles both the `rateTest`
and a degree-zero version of the turn, ready to linearize (`Probe` file).
-/

open scoped Accelerate FastAdditive
open Drive Cyl Filter Topology

@[expose] public section

theorem norm_reg {g : Met} {x : X 4} {k : ℕ∞} (hg : CAt k g x) (s : Side) :
    CAt k (scaleNorm s g) x := by
  have a : CAt k (T s) x := by
    unfold CAt T; clear hg; fun_prop
  exact CAt.bil hg a a

namespace Section
open Extensions

/-- Section derivative. -/
abbrev spanD (s : Side) (f : Profile) (n : X 3) := fderiv ℝ (event s f) n

/-- Drift equation on a section, in the ambient angular space.
`w` lifts angular velocity (thus scales like its basepoint `n`). -/
structure Turns (g : Met) (s : Side) (f : Profile) (n w : X 3) : Prop where
  tan : ang n ⬝ᵥ w = 0
  orth (v : X 3) : (g (event s f n)).bil
    (T s (event s f n) + spanD s f n w) (spanD s f n v) = 0

section
variable (s : Side) {n : X 3} {f : Profile}

theorem event_reg {k : ℕ∞} (hn : n ≠ 0) (hf : CAt k f n) :
    CAt k (event s f) n :=
  contDiffAt_const.xcons (hf.smul (contDiffAt_ang hn))

theorem spanD_apply (hn : n ≠ 0) (hf : DifferentiableAt ℝ f n) (v : X 3) :
    spanD s f n v = X.cons 0
      (f n • fderiv ℝ ang n v + fderiv ℝ f n v • ang n) := by
  have ha := differentiableAt_ang hn
  unfold spanD event
  rw [X.fderiv_cons (g := fun y => f y • ang y)
    (differentiableAt_const _) (hf.smul ha), fderiv_fun_smul hf ha]
  simp

theorem spanD_zero (hn : n ≠ 0) (hf : DifferentiableAt ℝ f n)
    {v : X 3} (hv : ang n ⬝ᵥ v = 0)
    (hf' : f n ≠ 0)
    (hz : spanD s f n v = 0) : v = 0 := by
  rw [spanD_apply _ hn hf, fderiv_ang hn] at hz
  have e := congrArg X.tail hz
  rw [X.tail_cons, X.tail_zero, tanPart, hv, zero_smul, sub_zero] at e
  have ez := congrArg (fun w => w ⬝ᵥ v) e
  simpa [add_dotProduct, smul_dotProduct, hv, hf', len_ne_zero.mpr hn] using ez

end

/-- Section data where the turning condition makes sense. -/
structure Sound (s : Side) (g : Met) (f : Profile) (n : X 3) : Prop where
  ne : n ≠ 0
  reg : DifferentiableAt ℝ f n
  height : f n ≠ 0
  radial : ∀ x, f (ang x) = f x
  temporal : Temporal (g (event s f n))

/-- Make the section Gramian positive definite on all of angular 3-space. -/
def gram (s : Side) (g : Met) (f : Profile) (n : X 3) : Mat 3 :=
  (g (event s f n)).pull (.ofCLM (spanD s f n)) +
    (fun i j => ang n i * ang n j)

/-- Explicit solution of `Turns`, for a `Sound` section. -/
def turn (s : Side) (g : Met) (f : Profile) (n : X 3) :=
  let x := event s f n
  (gram s g f n).inv.mv
    (-(Mat.ofCLM (spanD s f n)).tp.mv ((g x).mv (T s x)))

/-- Rate and drift; radially constant. -/
def face (s : Side) (g : Met) (f : Profile) (n : X 3) :=
  X.cons (rateTest s g f n) ((len n)⁻¹ • turn s g f n)

theorem gram_bil (s : Side) (g : Met) (f : Profile) (n v w : X 3) :
    (gram s g f n).bil v w =
      (g (event s f n)).bil (spanD s f n v) (spanD s f n w) +
      (ang n ⬝ᵥ v) * (ang n ⬝ᵥ w) := by
  rw [gram, Mat.add_bil, Mat.pull_bil, Mat.mv_ofCLM, Mat.mv_ofCLM]
  congr 1
  unfold dotProduct
  rw [Finset.sum_mul_sum]
  simp [Mat.bil, mul_assoc, mul_left_comm, mul_comm]

variable {s : Side} {g : Met} {f : Profile} {n : X 3}
namespace Sound
variable (a : Sound s g f n)
include a

theorem event_scale {r : ℝ} (hr : 0 < r) (x : X 3) :
    event s f (r • x) = event s f x := by
  rw [event, event, ← a.radial (_ • x), ang_smul hr, a.radial]

theorem diff : DifferentiableAt ℝ (event s f) n :=
  (differentiableAt_const _).xcons (a.reg.smul (differentiableAt_ang a.ne))

theorem span_ang : spanD s f n (ang n) = 0 := by
  suffices spanD s f n n = 0 by rw [ang, map_smul, this, smul_zero]
  exact radial_zero fun _ h => a.event_scale h n

theorem sheet_pos {v : X 3} (hv : ang n ⬝ᵥ v = 0) (nv : v ≠ 0) :
    0 < (g (event s f n)).bil (spanD s f n v) (spanD s f n v) := by
  apply a.temporal.pos
  · exact fun e => nv (spanD_zero s a.ne a.reg hv a.height e)
  · simp [spanD_apply s a.ne a.reg]

theorem left_ang (w : X 3) :
    (gram s g f n).bil (ang n) w = ang n ⬝ᵥ w := by
  rw [gram_bil, a.span_ang, Mat.bil_zero_left]
  rw [dot_of_mem_shell (ang_mem a.ne), one_mul, zero_add]

theorem det : (gram s g f n).det ≠ 0 := by
  apply Mat.det_ne_of_ker
  intro x hx
  have z v : (gram s g f n).bil v x = 0 := by rw [Mat.bil_eq_dot, hx, dotProduct_zero]
  have hx' := z (ang n)
  rw [a.left_ang] at hx'
  have hx'' := z x
  rw [gram_bil, hx', zero_mul, add_zero] at hx''
  by_contra nx
  exact (a.sheet_pos hx' nx).ne' hx''

theorem turns : Turns g s f n (turn s g f n) := by
  have sym := a.temporal.lorentz.isMetric.symm
  have eq v : (gram s g f n).bil v (turn s g f n) =
      -(g (event s f n)).bil (spanD s f n v) (T s (event s f n)) := by
    rw [Mat.bil_eq_dot, turn, Mat.mv_inv_mv a.det, dotProduct_neg,
      Mat.dot_tp_mv, Mat.mv_ofCLM, dotProduct_comm, ← Mat.bil_eq_dot]
  have e := eq (ang n)
  rw [a.left_ang, a.span_ang, Mat.bil_zero_left, neg_zero] at e
  refine ⟨e, fun v => ?_⟩
  have r := eq v
  rw [gram_bil, e, mul_zero, add_zero] at r
  rw [sym.bil, Mat.bil_add_right, r, add_neg_cancel]

theorem unique {v : X 3} (b : Turns g s f n v) :
    turn s g f n = v := by
  by_contra ne
  have p := a.sheet_pos (by rw [dotProduct_sub, a.turns.tan, b.tan, sub_self]) (sub_ne_zero.mpr ne)
  nth_rw 1 [map_sub, ← add_sub_add_left_eq_sub _ _ (T s (event s f n))] at p
  rw [Mat.bil_sub_left, a.turns.orth, b.orth, sub_self] at p
  exact lt_irrefl _ p

theorem span_scale {c : ℝ} (hc : 0 < c) (b : Sound s g f (c • n)) (v : X 3) :
    spanD s f (c • n) (c • v) = spanD s f n v := by
  have e := b.diff.along_line (c • v)
  have d (t : ℝ) : c • n + t • (c • v) = c • (n+t • v) := by module
  simp only [d, a.event_scale hc] at e
  exact e.unique (a.diff.along_line v)

theorem turn_scale {c : ℝ} (hc : 0 < c) (b : Sound s g f (c • n)) :
    turn s g f (c • n) = c • turn s g f n := by
  apply b.unique
  constructor
  · rw [ang_smul hc, dotProduct_smul, a.turns.tan, smul_zero]
  · intro v
    rw [a.event_scale hc, ← smul_inv_smul₀ hc.ne' v,
      a.span_scale hc b, a.span_scale hc b, a.turns.orth]

theorem face_ang (b : Sound s g f (ang n)) :
    face s g f (ang n) = face s g f n := by
  have p := inv_pos.mpr (len_pos.mpr a.ne)
  rw [face, face, len_ang a.ne, ang, a.turn_scale p b]
  simp [rateTest, a.event_scale p]

end Sound

theorem soundRound (hg : Base g) (s : Side) (hn : n ≠ 0) :
    Sound s g Drive.round n :=
  ⟨hn, differentiableAt_const _, by unfold Drive.round; norm_num,
    fun _ => rfl, hg.temporal _ (event_ne_zero _ _ _)⟩

theorem turnRound (hg : Base g) (s : Side) (hn : n ≠ 0) :
    turn s g Drive.round n = 0 := by
  refine (soundRound hg s hn).unique ⟨dotProduct_zero _, fun v => ?_⟩
  rw [map_zero, add_zero]
  exact hg.drag _ _ hn v

end Section
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
