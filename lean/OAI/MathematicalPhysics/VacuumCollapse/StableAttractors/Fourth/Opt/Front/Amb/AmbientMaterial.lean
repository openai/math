module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.FrameMasks
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Ambient
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Local material estimates (low orders)

In the tails the recovered metric is normalized in the widths
(1, N, √N d^(.5-α₁), √N d^(.5-α₂)), which we call V. The
tt and time-angular slots are special, and are treated in another
file via the comoving shell estimates from the wedge construction.

Here we develop the remaining, direct estimates. These include
the slot-specific sizes from the cylinder Jacobian, and keep track
of the determinant lower bound.

As we also want uniformity of constants for the long wide corridor
estimate, these direct arguments are purely local in the input fields,
and independent of any epoch.

* `Stage` mirrors the ambient cylinder data and the outer parametrization.
  `Location` for control of the scales; `Basic` adds cylinder bounds;
  `Ready` includes the special slots.
* `Script` adds a second parametrization step, the unperturbed optical
  chart in outer coordinates. Low estimates (`Plot`) give `Frame.Mild`
  including control of κ via generator acceleration.
* `Wide` gives a type-definable test for a uniform bill in the
  long wide case, with a given cylinder reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Est PD VDom

open Filter Topology ER Wedge Axial
open scoped Accelerate

@[local simp] lemma cons_one (t : ℝ) (x : X 3) : X.cons t x 1 = x 0 := by
  exact X.cons_succ _ _ 0

@[elab_as_elim] lemma three {motive : Fin 4 → Prop}
    (first : motive 0) (second : motive 1) (rest : ∀ i : Fin 2, motive i.succ.succ)
    (i) : motive i :=
  Fin.cases first (Fin.cases second rest) i

/-- Raw local data; `φ` is the nice alignment chart. -/
structure Stage (j : Task) (b : Cyl.Rates) where
  a : ℝ
  N : ℝ
  φ : X 4 → X 4
  ψ : X 4 → X 4
  g : TenF
  aux : AuxF
  deriving Inhabited

variable {j : Task} {b : Cyl.Rates}

namespace Stage
variable (s : Stage j b)

def place : X 4 → X 4 :=
  if j.tail then s.φ ∘ com Cyl.focus b s.a else id

def d : ℝ → ℝ :=
  if j.tail then depth b s.a else 1

def ti (t : ℝ) : X 2 :=
  if j.tail then
    fun i => Real.sqrt s.N * s.d t ^ (0.5 - αs b i)
  else 1

def V (t : ℝ) : X 4 := X.cons 1 (X.cons s.N (s.ti t))

def wide : X 4 := X.cons 1 (X.cons s.N⁻¹ 1)

def depth (t : ℝ) : ℝ := s.N * s.d t

/-- Sizes in the aligned coordinates of the placement columns after V. -/
def sides (t : ℝ) : X 4 := X.cons 1 (X.cons (s.depth t) (fun _ => Real.sqrt (s.depth t)))

/-- From box widths to cylinder. -/
def jacobi (q : X 4) : Mat 4 := fun i k => jac s.place q i k * s.V (q 0) k

/-- From column sizes to cylinder. Also has inverse uniformly bounded. -/
def motor (q : X 4) : Mat 4 := fun i k => s.jacobi q i k / s.sides (q 0) k

def metric (q : X 4) : Mat 4 :=
  (s.depth (q 0))⁻¹ • (tensor s.g (s.place q)).pull (s.jacobi q)

/-- Shear from comoving time, the remaining geometric factor in the motor. -/
def shear (q : X 4) : Mat 4 := fun i =>
  Fin.cons (pd 0 (com Cyl.focus b s.a) q i) (Mat.one 4 i ∘ Fin.succ)

structure Legal : Prop where
  one : 1 ≤ s.N
  plain : ¬ j.tail → s.N = 1
  map : COn ⊤ s.φ Set.univ
  inv : COn ⊤ s.ψ Set.univ
  clock (x) : s.φ x 0 = x 0
  left : Function.LeftInverse s.ψ s.φ
  host : COn ⊤ s.g Set.univ
  aux : COn ⊤ s.aux Set.univ
  temp (x) : Temporal (tensor s.g x)

lemma d_pos (t : ℝ) : 0 < s.d t := by
  unfold d
  split
  · exact depth_pos ..
  · exact zero_lt_one

namespace Legal
variable {s} (h : s.Legal)
include h

lemma pos : 0 < s.N := lt_of_lt_of_le zero_lt_one h.one

lemma depth (t) : 0 < s.depth t := mul_pos h.pos (s.d_pos _)

lemma sides (t) (i) : 0 < s.sides t i := by
  cases i using three
  all_goals simp [Stage.sides, h.depth]

lemma ti (t) (i) : 0 < s.ti t i := by
  unfold Stage.ti
  split
  · exact mul_pos (Real.sqrt_pos.2 h.pos) (Real.rpow_pos_of_pos (s.d_pos _) _)
  · exact zero_lt_one

lemma V (t) (i) : 0 < s.V t i := by
  cases i using three <;> simp [Stage.V, h.pos, h.ti]

lemma smooth (x) : CAt ⊤ s.place x := by
  unfold Stage.place
  split
  · exact (h.map _ trivial).chain (com_reg _ _ _ _)
  · est

lemma time (x) : s.place x 0 = x 0 := by
  unfold Stage.place
  split <;> simp [h.clock]

lemma injective : Function.Injective s.place := by
  unfold Stage.place
  split
  · exact h.left.injective.comp (Function.LeftInverse.injective (uncom_com _ _ _))
  · exact Function.injective_id

end Legal

end Stage

def diagonal {n} (v : X n) : Mat n := Matrix.diagonal v

@[simp] lemma diag_mm {n} (v : X n) (A : Mat n) (i k) :
    (diagonal v).mm A i k = v i * A i k :=
  Matrix.diagonal_mul v A.toMatrix i k

@[simp] lemma mm_diag {n} (A : Mat n) (v : X n) (i k) :
    A.mm (diagonal v) i k = A i k * v k :=
  Matrix.mul_diagonal v A.toMatrix i k

lemma pull_diag {n} (A : Mat n) (v : X n) (i k) :
    A.pull (diagonal v) i k = A i k * v i * v k := by
  have e : (diagonal v).tp = diagonal v := Matrix.diagonal_transpose v
  rw [Mat.pull, e, diag_mm, mm_diag]
  ring

lemma det_diag {n} (v : X n) : (diagonal v).det = ∏ i, v i :=
  Matrix.det_diagonal

lemma jac_pd {n m} (F : X n → X m) (x) (i k) : jac F x i k = pd k F x i := rfl

namespace Stage

variable (s : Stage j b)

lemma jacobi_diag (q) :
    s.jacobi q = (jac s.place q).mm (diagonal (s.V (q 0))) := by
  ext; rw [mm_diag]; rfl

lemma metric_eq (q) (i k) :
    s.metric q i k =
      pullMetric s.place (tensor s.g) q i k * s.V (q 0) i * s.V (q 0) k / s.depth (q 0) := by
  rw [metric, jacobi_diag, Mat.pull_mm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    pull_diag, mul_comm, ← div_eq_mul_inv]
  rfl

lemma shear_det (q) : (s.shear q).det = 1 := by
  have he : (s.shear q).toMatrix.submatrix Fin.succ Fin.succ = 1 := by
    ext i k
    simp [shear, Mat.one, Matrix.one_apply]
  rw [Mat.det, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [he, shear, Mat.one, pd_com_time, Ne.symm (Fin.succ_ne_zero _)]

lemma V_plain (h : ¬ j.tail) (hn : s.N = 1) (t) : s.V t = 1 := by
  ext i
  cases i using three <;> simp [V, hn, ti, h]

namespace Legal
variable {s} (h : s.Legal)
include h

lemma jacobi_motor (q) :
    s.jacobi q = (s.motor q).mm (diagonal (s.sides (q 0))) := by
  ext i k
  rw [mm_diag, motor, div_mul_cancel₀ _ (h.sides _ _).ne']

lemma metric_det (q) :
    (s.metric q).det =
      (tensor s.g (s.place q)).det * (s.motor q).det ^ 2 := by
  rw [metric, Mat.det_smul, Mat.det_pull, h.jacobi_motor, Mat.det_mm, det_diag]
  simp only [Fin.prod_univ_succ, Stage.sides, X.cons_zero, X.cons_succ, Fin.prod_univ_zero,
    one_mul, mul_one, Real.mul_self_sqrt (h.depth _).le]
  have := h.depth (q 0)
  field_simp

lemma warp_succ (ht : j.tail) (t) (i : Fin 3) :
    s.V t i.succ * s.d t ^ wt b i = s.sides t i.succ := by
  cases i using Fin.cases with
  | zero => simp [Stage.V, Stage.sides, Stage.depth]
  | succ i =>
    simp only [Stage.V, X.cons_succ, Stage.ti, ite_eq_left ht, Stage.sides, Stage.depth, wt_succ]
    rw [mul_assoc, ← Real.rpow_add (s.d_pos _), sub_add_cancel, Real.sqrt_mul h.pos.le]
    congr 1
    rw [Real.sqrt_eq_rpow]
    norm_num

lemma motor_tail (ht : j.tail) (q) :
    s.motor q = (jac s.φ (com Cyl.focus b s.a q)).mm (s.shear q) := by
  funext i k
  rw [motor, div_eq_iff (h.sides _ _).ne', jacobi, Stage.place, ite_eq_left ht,
    jac_comp ((h.map _ trivial).diff le_top) ((com_reg _ _ _ _).diff le_top),
    Mat.mm, Mat.mm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, mul_assoc]
  congr 1
  cases k using Fin.cases with
  | zero => simp [Stage.V, Stage.sides, shear, jac_pd]
  | succ k =>
    rw [jac_pd, pd_com_succ, ← h.warp_succ ht, Stage.d, ite_eq_left ht]
    simp [shear, Mat.one, Pi.single_apply, mul_comm]

lemma motor_plain (ht : ¬ j.tail) (q) : s.motor q = Mat.one 4 := by
  have es : s.sides (q 0) = 1 := by
    funext i
    cases i using three <;>
      simp [Stage.sides, Stage.depth, Stage.d, ht, h.plain ht]
  ext i k
  simp [motor, jacobi, es, s.V_plain ht (h.plain ht), Stage.place, ht]

end Legal

end Stage

namespace Stage

variable (s : ℋ (Stage j b))

section Time
variable {G : Gauge} {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {k : ℕ∞} {x : ℋ E} {t : ℋ (E → ℝ)} {c : ℋ (ι → ℝ)} {m : Mask ι}

lemma d_sym (ht : G.Drift k t x c 1 m) :
    G.Sym k (fun y => s.d (t y)) x c (s.d (t x)) m := by
  unfold d
  split
  · exact ((ht.sub (.const _)).clm (ContinuousLinearMap.mul ℝ ℝ b.κ)).exp .refl
  · exact .const .refl

lemma depth_sym (ht : G.Drift k t x c 1 m) :
    G.Sym k (fun y => s.depth (t y)) x c (s.depth (t x)) m :=
  .mul (.const .refl) (d_sym s ht)

lemma ti_sym (ht : G.Drift k t x c 1 m) (i) :
    G.Sym k (fun y => s.ti (t y) i) x c (s.ti (t x) i) m := by
  unfold ti
  split
  · exact .mul (.const .refl) ((d_sym s ht).drift.rpow .refl (.all (s.d_pos _)) _)
  · exact .const .refl

lemma V_sym (ht : G.Drift k t x c 1 m) (i) :
    G.Sym k (fun y => s.V (t y) i) x c (s.V (t x) i) m := by
  refine three ?_ ?_ ?_ i
  · exact .const .refl
  · exact .const .refl
  · simpa [V] using ti_sym s ht

lemma sides_sym (ht : G.Drift k t x c 1 m) (hs : Ev (Legal s)) (i) :
    G.Sym k (fun y => s.sides (t y) i) x c (s.sides (t x) i) m := by
  refine three ?_ ?_ ?_ i
  · exact .const .refl
  · exact depth_sym s ht
  · intro j
    simpa [sides] using (depth_sym s ht).drift.sqrt .refl (hs.mono fun h => h.depth _)

end Time

lemma time_wide (q : ℋ (X 4)) :
    ordinary.Drift ⊤ (fun y => y 0) q s.wide 1 :=
  .coord_self 0 (by simp only [wide, X.cons_zero]; vdom)

end Stage

/-- Working at an outer point. Depth decays in the tails;
here we only need bounds at one fixed power. -/
structure Location (s : ℋ (Stage j b)) (q : ℋ (X 4)) : Prop where
  weights : Weights b
  legal : Ev (s.Legal)
  shell : j.tail → ∀ i : Fin 3,
    Ev (s.d (q 0) ^ wt b i * (s.N + ‖X.tail q‖) ≤ 1)

namespace Location

variable {s : ℋ (Stage j b)} {q : ℋ (X 4)} (h : Location s q)
include h

lemma one : ordinary.Dom (1 : ℋ ℝ) s.N := by
  vdom [h.legal.mono fun e => e.one]

lemma narrow (i) : ordinary.Dom (s.wide i) 1 := by
  cases i using three <;> simp only [Stage.wide, X.cons_zero, cons_one, X.cons_succ, Pi.one_apply]
  all_goals dominance only [h.one]

lemma gap (i) : ordinary.Dom (s.N * s.d (q 0) ^ αs b i) 1 := by
  by_cases ht : j.tail
  · have e := h.shell ht i.succ
    rw [wt_succ] at e
    vdom [e, h.legal.mono fun e => e.one, Ev.all (s.d_pos (q 0))]
  · simp only [Stage.d, ite_eq_right ht, Pi.one_apply, Real.one_rpow, mul_one]
    vdom [h.legal.mono fun e => e.plain ht]

lemma d : ordinary.Dom (s.d (q 0)) 1 := by
  dominance only [h.gap 0, h.one, (h.weights 0).1, Ev.all (s.d_pos (q 0))]

lemma depth_gain :
    ordinary.Dom (s.depth (q 0)) (s.d (q 0) ^ (0.5 : ℝ)) := by
  unfold Stage.depth
  dominance only [h.gap 0, h.d, (h.weights 0).2, Ev.all (s.d_pos (q 0))]

lemma depth : ordinary.Dom (s.depth (q 0)) 1 := by
  dominance only [h.depth_gain, h.d, Ev.all (s.d_pos (q 0))]

lemma sides (i) : ordinary.Dom (s.sides (q 0) i) 1 := by
  cases i using three <;> simp only [Stage.sides, X.cons_zero, cons_one, X.cons_succ] <;>
    dominance only [h.depth, h.legal.mono fun e => e.depth (q 0)]

lemma ti (i) : ordinary.Dom (s.ti (q 0) i) 1 := by
  unfold Stage.ti
  split
  · dominance only [h.legal.mono (·.pos), h.gap i, h.d, (h.weights i).2, Ev.all (s.d_pos (q 0))]
  · exact .refl

lemma cap (i) : ordinary.Dom (s.wide i) ((s.V (q 0))⁻¹ i) := by
  cases i using three <;>
    simp only [Stage.wide, Stage.V, X.cons_zero, X.cons_succ, cons_one, Pi.inv_apply, Pi.one_apply]
  · vdom
  · exact .refl
  · rename_i i
    dominance only [h.ti i, h.legal.mono fun e => e.ti (q 0) i]

lemma com (ht : j.tail) :
    ordinary.Drift ⊤ (com Cyl.focus b s.a) q s.wide 1 := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => simpa using Stage.time_wide s q
  | succ i =>
    unfold Wedge.com
    simp only [X.cons_succ, Pi.add_apply, dil_apply]
    refine .add (.const _) ?_
    let R : ℋ ℝ := s.N + ‖X.tail q‖
    have ne := h.legal.mono (·.one)
    have hc : ordinary.Sym ⊤ (fun y => X.tail y i) q s.wide R := by
      unfold R
      refine (Gauge.Drift.coord_self (E := X 4) i.succ ?_).sym ?_
      · have r : ordinary.Dom s.N (s.N + ‖X.tail q‖) := by vdom [ne]
        cases i using Fin.cases <;> simp only [Stage.wide, X.cons_succ, X.cons_zero, Pi.one_apply]
        all_goals dominance only [h.one, r]
      · change ordinary.Dom (X.tail q i) _
        vdom [ne]
    have hp := (Stage.d_sym s (Stage.time_wide s q)).drift.rpow
      .refl (.all (s.d_pos _)) (wt b i)
    have rr : ordinary.Dom (s.d (q 0) ^ wt b i * R) 1 := by
      unfold R
      vdom [h.shell ht i, Ev.all (s.d_pos (q 0)), ne]
    simpa [Stage.d, ht] using (hp.mul hc).drift.mono rr

lemma shear (ht : j.tail) : ordinary.Sym ⊤ s.shear q s.wide 1 := by
  refine .pi fun i => .pi fun k => ?_
  cases k using Fin.cases with
  | zero =>
    simpa [Stage.wide, Stage.shear] using ((h.com ht).pd 0 (l := ⊤) le_top).apply i
  | succ k =>
    simp only [Stage.shear, Fin.cons_succ, Function.comp_apply]
    exact .fixed _

end Location

/-- Regular inputs to the low estimates. -/
structure Basic (s : ℋ (Stage j b)) (q : ℋ (X 4)) : Prop extends Location s q where
  φ : j.tail → ordinary.Drift 70 s.φ (com Cyl.focus b s.a q) 1 1
  ψ : ordinary.Drift 70 s.ψ (s.place q) 1 1
  host : ordinary.Sym 70 s.g (s.place q) 1 1
  aux : ordinary.Sym 70 s.aux (s.place q) 1 1
  adm : ordinary.Adm (tensor s.g (s.place q))

/-- Special slots of the outer metric in tails. -/
def Polar (s : ℋ (Stage j b)) (q : ℋ (X 4)) (z : ℋ ℝ) : Prop :=
  ∀ i, i ≠ 1 → ordinary.Sym 67 (fun u => s.metric u 0 i) q s.wide z

structure Ready (s : ℋ (Stage j b)) (q : ℋ (X 4)) : Prop extends Basic s q where
  polar : j.tail → Polar s q 1

namespace Basic
variable {s : ℋ (Stage j b)} {q : ℋ (X 4)} (h : Basic s q)
include h

lemma place : ordinary.Drift 70 s.place q s.wide 1 := by
  unfold Stage.place
  split
  next ht =>
    exact (h.φ ht).comp (((h.toLocation.com ht).lower le_top).fits_one)
  next ht =>
    refine Gauge.Drift.id.cost fun i => ?_
    cases i using three <;>
      simp only [Stage.wide, X.cons_zero, cons_one, X.cons_succ, Pi.one_apply] <;>
      vdom [h.legal.mono fun e => e.plain ht]

lemma motor : ordinary.Sym 67 s.motor q s.wide 1 := by
  by_cases ht : j.tail
  · have f := ((h.φ ht).along_jac (l := 67) (by decide)).comp
      (((h.toLocation.com ht).lower le_top).fits_one)
    exact ((f.mm ((h.toLocation.shear ht).lower le_top)).mono (by vdom)).congr
      (h.legal.mono fun e => Eventually.of_forall (e.motor_tail ht))
  · exact (Gauge.Sym.fixed (Mat.one 4)).congr
      (h.legal.mono fun e => Eventually.of_forall (e.motor_plain ht))

lemma motor_det : ordinary.Dom (1 : ℋ ℝ) (s.motor q).det := by
  by_cases ht : j.tail
  · have h1 := (h.ψ.along_jac (l := 0) (by decide)).det.val
    have h2 : Ev ((jac s.ψ (s.place q)).det * (s.motor q).det = 1) := by
      refine h.legal.mono fun e => ?_
      rw [e.motor_tail ht, Stage.place, ite_eq_left ht, Function.comp_apply, Mat.det_mm,
        Stage.shear_det, mul_one, ← Mat.det_mm, jac_left_inv
          ((e.inv _ trivial).diff le_top) ((e.map _ trivial).diff le_top)
          (Eventually.of_forall e.left), Mat.det_one]
    vdom [h2, h1]
  · have e : Ev ((s.motor q).det = 1) :=
      h.legal.mono fun e => by rw [e.motor_plain ht, Mat.det_one]
    vdom [e]

lemma jacobi (i k) :
    ordinary.Sym 67 (fun u => s.jacobi u i k) q s.wide (s.sides (q 0) k) := by
  refine (((h.motor.apply i |>.apply k).mul
    ((Stage.sides_sym s (Stage.time_wide s q) h.legal k).lower le_top)).mono (by vdom)).congr ?_
  exact h.legal.mono fun e => Eventually.of_forall fun _ => by
    dsimp only
    rw [e.jacobi_motor, mm_diag]

lemma jacobi_all : ordinary.Sym 67 s.jacobi q s.wide 1 :=
  .pi fun _ => .pi fun _ => (h.jacobi _ _).mono (h.toLocation.sides _)

lemma tensor :
    ordinary.Sym 67 (ER.tensor s.g ∘ s.place) q s.wide 1 :=
  ((h.host.comp h.place.fits_one).lower (by decide)).along_unpack

lemma slot (i k) :
    ordinary.Sym 67 (fun u => s.metric u i k) q s.wide
      ((s.depth (q 0))⁻¹ * (s.sides (q 0) i * s.sides (q 0) k)) := by
  refine .mul (((Stage.depth_sym s (Stage.time_wide s q)).lower le_top).inv (by vdom)
    (h.legal.mono fun e => (e.depth _).ne')) ?_
  unfold Mat.pull Mat.mm Mat.tp
  refine .sum _ fun u _ => ?_
  refine .mul (h.jacobi u i) ?_
  refine .sum _ fun v _ => ?_
  exact (((h.tensor.apply u).apply v).mul (h.jacobi v k)).mono (by vdom)

end Basic

lemma adm_det {g : ℋ (Mat 4)} (h : ordinary.Adm g) :
    ordinary.Dom (1 : ℋ ℝ) g.det := by
  have w := h.inv.det
  simp only [Mat.det_inv, one_pow] at w
  dominance! only [w, h.temporal.mono fun e => e.lorentz.det]

lemma adm_neg {g : ℋ (Mat 4)} (h : ordinary.Adm g) :
    ordinary.Dom (1 : ℋ ℝ) (g.inv 0 0) := by
  have a := h.lapse
  unfold Mat.lapse at a
  dominance! only [a, h.temporal.mono fun e => neg_pos.mpr e.inv_zero_neg]

variable {s : ℋ (Stage j b)} {q : ℋ (X 4)}

lemma Basic.metric_det (h : Basic s q) : ordinary.Dom (1 : ℋ ℝ) (s.metric q).det := by
  vdom +npow [adm_det h.adm, h.motor_det, h.legal.mono fun e => e.metric_det q]

lemma Stage.Legal.symmetric {s : Stage j b} (h : s.Legal) (q) :
    (s.metric q).Symm :=
  ((h.temp _).lorentz.symm.pull _).smul _

lemma Basic.zz (h : Basic s q) (k : Fin 3) :
    ordinary.Sym 67 (fun u => s.metric u 1 k.succ) q s.wide
      (s.d (q 0) ^ (0.1 : ℝ)) := by
  refine (h.slot _ _).mono ?_
  cases k using Fin.cases <;> simp only [Stage.sides, cons_one, X.cons_zero, X.cons_succ] <;>
    dominance only [h.toLocation.depth_gain, h.toLocation.d, Ev.all (s.d_pos (q 0)),
      h.legal.mono fun e => e.depth (q 0)]

lemma Ready.zero_slot (h : Ready s q) (i) :
    ordinary.Sym 67 (fun u => s.metric u 0 i) q s.wide 1 := by
  by_cases ht : j.tail
  · by_cases hi : i = 1
    · subst i
      exact (h.toBasic.slot _ _).mono
        (by simp only [Stage.sides, cons_one, X.cons_zero]; dominance only)
    exact h.polar ht i hi
  refine (h.toBasic.slot _ _).mono ?_
  have e : Ev (s.depth (q 0) = 1) := h.legal.mono fun z => by
    simp [Stage.depth, Stage.d, ht, z.plain ht]
  dominance only [e, h.toBasic.toLocation.sides i, h.toBasic.toLocation.sides 0]

lemma Ready.metric (h : Ready s q) :
    ordinary.Sym 67 s.metric q s.wide 1 := by
  refine .pi fun i => .pi fun k => ?_
  refine Fin.cases (h.zero_slot _) (fun i => ?_) i
  cases k using Fin.cases
  · exact (h.zero_slot i.succ).congr (h.legal.mono fun e =>
      Eventually.of_forall fun u => e.symmetric u _ _)
  rename_i k
  refine (h.toBasic.slot _ _).mono ?_
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    simp only [Stage.sides, X.cons_zero, X.cons_succ] <;>
    dominance only [h.toBasic.toLocation.depth, h.legal.mono fun e => e.depth (q 0)]

/-! ## Passage to the straight chart -/

open Opt.Frame (J m oneU)

namespace Stage
variable (s : Stage j b) (v : Shape)

def T : ℝ → X 2 := if j.quick then 1 else fun t => s.ti (v.lag + t)
def U (x : X 4) : X 4 := X.cons 1 (X.cons 1 (s.T v (x 1)))
def D (x : X 4) : ℝ := s.depth (v.lag + x 1)
def c (x : X 4) : X 4 := (s.U v x)⁻¹
def basis (x : X 4) : Mat 4 :=
  fun i k => jac v.q x i k * s.U v x k / s.V (v.q x 0) i

/-- A box cut out by `v`. -/
structure Script (p : Frame.Pack) (x : X 4) : Prop where
  y : p.host.y = s.place ∘ v.q
  g : p.host.g = s.g
  aux : p.host.a = s.aux
  T : p.T = s.T v
  D : p.host.depth = s.D v
  smooth : CAt ⊤ v.q x
  clock : j.tail → ∀ᶠ z in 𝓝 x, v.q z 0 = v.lag + z 1

namespace Legal
variable {s} (h : s.Legal)
include h

lemma U (x : X 4) (i) : 0 < s.U v x i := by
  refine three zero_lt_one zero_lt_one ?_ i
  intro i
  simp only [Stage.U, X.cons_succ, T]
  split
  · exact zero_lt_one
  · exact h.ti _ _
end Legal

namespace Script
variable {s v} {p : Frame.Pack} {x : X 4}
variable (h : s.Script v p x)
include h

lemma unit (i z) : Frame.unit p i z = s.U v z i := by rw [Frame.unit, h.T]; rfl
lemma uc : Frame.uc p = s.c v := by funext z i; rw [Frame.uc, h.unit]; rfl

lemma depth : p.host.depth =ᶠ[𝓝 x] (fun z => s.depth (v.q z 0)) := by
  rw [h.D]
  by_cases ht : j.tail
  · filter_upwards [h.clock ht] with z hz
    rw [hz]; rfl
  · unfold Stage.D Stage.depth Stage.d
    rw [ite_eq_right ht]; exact .rfl

lemma jac (e : s.Legal) :
    ∀ᶠ z in 𝓝 x,
      (p.host.J z).mm (diagonal (s.U v z)) = (s.jacobi (v.q z)).mm (s.basis v z) := by
  filter_upwards [(h.smooth.lower (show 1 ≤ _ from le_top)).eventually (by simp)] with z hz
  rw [Box.J, h.y, jac_comp ((e.smooth _).diff le_top) (CAt.diff hz le_rfl), s.jacobi_diag,
    Mat.mm_assoc, Mat.mm_assoc]
  congr 1
  ext i k
  rw [mm_diag, diag_mm, basis, mul_div_cancel₀ _ (e.V _ _).ne']

lemma column (e : s.Legal) (i k) :
    J p p.host i k =ᶠ[𝓝 x]
      fun z => (s.jacobi (v.q z)).mm (s.basis v z) i k := by
  filter_upwards [h.jac e] with z hz
  rw [J, h.unit, ← hz, mm_diag]

lemma metric (e : s.Legal) (i k) :
    m p p.host i k =ᶠ[𝓝 x] fun z => (s.metric (v.q z)).pull (s.basis v z) i k := by
  filter_upwards [h.jac e, h.depth] with z hz hd
  rw [m, h.unit, h.unit, ← pull_diag, Box.metric, hd, h.y, h.g,
    Mat.smul_pull, ← Mat.pull_mm, hz, Stage.metric, Mat.smul_pull, Mat.pull_mm]
  rfl

lemma future (e : s.Legal) (i) : p.host.J x 0 i = StableAttractors.jac v.q x 0 i := by
  have eq : (fun z => p.host.y z 0) = (fun z => v.q z 0) := by
    rw [h.y]; ext; apply e.time
  have sm : DifferentiableAt ℝ p.host.y x := by
    rw [h.y]
    exact ((e.smooth _).diff le_top).comp _ (h.smooth.diff le_top)
  rw [Box.J, jac_pd, jac_pd, ← pd_apply i sm, eq, pd_apply _ (h.smooth.diff le_top)]

end Script

end Stage

namespace Stage

variable (s : ℋ (Stage j b)) (v : ℋ Shape) (x : ℋ (X 4)) (G : Gauge) (C : ℋ (X 4))

lemma TU (hc : G.Dom (1 : ℋ ℝ) (C 1)) :
    G.Sym ⊤ (s.D v) x C (s.D v x) ∧
    ∀ i, G.Sym ⊤ (fun z => s.U v z i) x C (s.U v x i) := by
  have t : G.Drift ⊤ (fun z => v.lag + z 1) x C 1 :=
    .add (.const _) (.coord_self 1 (by simpa))
  refine ⟨depth_sym s t, fun i => three ?_ ?_ ?_ i⟩
  · exact .const .refl
  · exact .const .refl
  · intro i
    simp only [U, X.cons_succ, T]
    split
    · exact .const .refl
    · exact ti_sym s t i

end Stage

/-- Input for low passage through a chart. Through 26 derivatives with
at most one label: control of all columns of the dimensionless Jacobian,
except the label column itself is differentiated only tangentially. -/
structure Plot (G : Gauge) (s : ℋ (Stage j b)) (v : ℋ Shape)
    (p : ℋ Frame.Pack) (x : ℋ (X 4)) : Prop extends Ready s (v.q x) where
  script : Ev (s.Script v p x)
  low : G.Sym 26 (s.basis v) x (s.c v x) 1 tang
  more (i) (k : Fin 3) : G.Sym 26 (fun z => s.basis v z i k.succ) x (s.c v x) 1 oneU
  tight : G.Dom (1 : ℋ ℝ) (s.basis v x).det
  future : G.Dom (1 : ℋ ℝ) (jac v.q x 0 1)

namespace Plot

variable {v : ℋ Shape} {p : ℋ Frame.Pack} {x : ℋ (X 4)} {G : Gauge}
variable (h : Plot G s v p x)
include h

lemma cap (i) : G.Dom (s.c v x i) (Frame.uc p x i) := by
  vdom [h.script.mono fun e => congrFun (congrFun e.uc x) i]

lemma time : G.Dom (1 : ℋ ℝ) (Frame.uc p x 1) := by
  apply Gauge.Dom.trans _ (h.cap 1)
  simp only [Stage.c, Stage.U, Pi.inv_apply, cons_one, X.cons_zero]
  vdom

lemma U (i) : G.Sym ⊤ (fun z => s.U v z i) x (Frame.uc p x) (s.U v x i) :=
  (Stage.TU _ _ _ _ _ h.time).2 i

lemma V (i) : G.Sym ⊤ (fun z => s.V (v.q z 0) i) x (Frame.uc p x)
    (s.V (v.q x 0) i) := by
  by_cases ht : j.tail
  · apply Stage.V_sym
    exact ((Gauge.Drift.const v.lag).add (.coord_self 1 (by simpa using h.time))).congr
      (h.script.mono fun e => e.clock ht)
  exact (Gauge.Sym.const .refl).congr (h.legal.mono fun g =>
    Eventually.of_forall fun _ => by simp [s.V_plain ht (g.plain ht)])

lemma column (i k) (m : Mask (Fin 4)) (hm : m ≤ oneU) (ht : k = 0 → m ≤ tang) :
    G.Sym 26 (fun z => s.basis v z i k) x (Frame.uc p x) 1 m := by
  cases k using Fin.cases with
  | zero => exact (((h.low.apply i).apply 0).cost h.cap).mask (ht rfl)
  | succ k => exact ((h.more _ _).cost h.cap).mask hm

lemma path (i) :
    G.Drift 26 (fun z => v.q z i) x (Frame.uc p x) (s.V (v.q x 0) i) oneU := by
  refine .of_pd_after (fun _ _ => h.script.mono fun r => ?_)
    (by decide : (26 : ℕ∞) ≤ 26 + 1) fun _ k hk => ?_
  · have := r.smooth
    est
  have ht : k = 0 → oneU.after [k] hk ≤ tang := by
    rintro rfl
    exact fun _ hw => (Frame.oneU.afterZero _).mp hw
  have b := h.column i k _ (oneU.after_le hk) ht
  have dy := (b.mul (((h.V i).lower le_top).mask le_top)).div
    (((h.U k).lower le_top).mask le_top) (by vdom) (h.legal.mono fun e => (e.U v x k).ne')
  refine (dy.mono ?_).congr ?_
  · have hh := h.cap k
    simp only [Stage.c, Pi.inv_apply] at hh
    dominance only [hh]
  · evt [h.script, h.legal] with r e
    filter_upwards [(r.smooth.lower (show 1 ≤ _ from le_top)).eventually (by simp)] with z hz
    rw [pd_apply _ (CAt.diff hz le_rfl), Stage.basis,
      div_mul_cancel₀ _ (e.V _ _).ne', mul_div_cancel_right₀ _ (e.U v _ _).ne', jac_pd]

lemma fits : G.Fits 26 v.q x (Frame.uc p x) s.wide oneU := by
  refine .of_coord fun i => ⟨_, h.path i, ?_⟩
  have a := h.toLocation.cap i
  simp only [Pi.inv_apply] at a
  dominance only [a]

lemma pass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)} {z : ℋ ℝ}
    (hf : ordinary.Sym 67 f (v.q x) s.wide z) :
    G.Sym 26 (f ∘ v.q) x (Frame.uc p x) z oneU :=
  (hf.lower (by decide)).of_ordinary.comp h.fits

lemma place {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    (hf : ordinary.Sym 67 f (s.place (v.q x)) 1 1) :
    G.Sym 26 (f ∘ s.place ∘ v.q) x (Frame.uc p x) 1 oneU :=
  h.pass (hf.comp (h.toBasic.place.lower (by decide)).fits_one)

lemma vec (i k) (m : Mask (Fin 4)) (hm : m ≤ oneU) (ht : k = 0 → m ≤ tang) :
    G.Sym 26 (J p p.host i k) x (Frame.uc p x) 1 m := by
  have f := (h.pass h.toBasic.jacobi_all).mask hm
  refine Gauge.Sym.congr ?_ ((h.script.and h.legal).mono fun e => e.1.column e.2 i k)
  refine .sum _ fun l _ => ?_
  exact (((f.apply i).apply l).mul (h.column _ k m hm ht)).mono (by vdom)

lemma pair (i k) (M : Mask (Fin 4)) (hm : M ≤ oneU)
    (hi : i = 0 → M ≤ tang) (hk : k = 0 → M ≤ tang) :
    G.Sym 26 (m p p.host i k) x (Frame.uc p x) 1 M := by
  have f := (h.pass h.toReady.metric).mask hm
  refine Gauge.Sym.congr ?_ ((h.script.and h.legal).mono fun e => e.1.metric e.2 i k)
  unfold Mat.pull Mat.tp Mat.mm
  refine .sum _ fun l _ => ?_
  refine ((h.column _ i _ hm hi).mul (t := 1) ?_).mono (by vdom)
  refine .sum _ fun r _ => ?_
  exact (((f.apply l).apply r).mul (h.column _ k _ hm hk)).mono (by vdom)

lemma unit (i) : G.Sym 25 (Frame.unit p i) x (Frame.uc p x) (Frame.unit p i x) :=
  (((h.U i).lower le_top).mono (by vdom [h.script.mono fun e => e.unit i x])).congr
    (h.script.mono fun e => Eventually.of_forall (e.unit i))

lemma depth : G.Sym 25 p.host.depth x (Frame.uc p x) (p.host.depth x) :=
  (((Stage.TU s v x _ _ h.time).1.lower le_top).mono
    (by vdom [h.script.mono fun e => congrFun e.D x])).congr
      (h.script.mono fun e => Eventually.of_forall (congrFun e.D))

end Plot

/-- Matrix of the host metric in box sizes. -/
def table (p : Frame.Pack) (x : X 4) : Mat 4 := fun i k => m p p.host i k x

namespace Stage.Script
variable {s : Stage j b} {v : Shape} {p : Frame.Pack} {x : X 4}

lemma table_eq (r : s.Script v p x) (e : s.Legal) :
    table p x = (s.metric (v.q x)).pull (s.basis v x) := by
  ext i k
  exact (r.metric e i k).self_of_nhds

end Stage.Script

lemma Plot.det {G : Gauge} {v : ℋ Shape} {p : ℋ Frame.Pack} {x : ℋ (X 4)}
    (h : Plot G s v p x) :
    G.Dom (1 : ℋ ℝ) (table p x).det := by
  have h1 : Ev ((table p x).det = (s.metric (v.q x)).det * (s.basis v x).det ^ 2) := by
    evt [h.script, h.legal] with r e
    rw [r.table_eq e, Mat.det_pull]
  vdom +npow [h1, h.tight, h.toBasic.metric_det]

lemma table_pull (p : Frame.Pack) (x) :
    table p x = (p.host.metric x).pull (diagonal (fun i => Frame.unit p i x)) := by
  ext
  rw [pull_diag]
  rfl

lemma table_ne {p : Frame.Pack} {x} (h : (table p x).det ≠ 0) :
    (p.host.J x).det ≠ 0 := by
  rw [table_pull, Mat.det_pull, Box.metric, Mat.det_smul, Mat.det_pull] at h
  contrapose! h
  simp [h]

lemma screen_eq (i) : screen i = i.succ.succ := by fin_cases i <;> rfl

lemma cut_pos {p : Frame.Pack} {x} (h : IsLorentz (table p x))
    (flat : ∀ i : Fin 3, table p x 1 i.succ = 0) :
    0 < Frame.cut p p.host x 0 0 ∧ 0 < (Frame.cut p p.host x).det := by
  have hc : (Frame.cut p p.host x).PosDef := by
    refine ⟨fun i k => h.symm _ _, fun v hv => ?_⟩
    by_contra! hn
    let u := axis (X 4) 1
    let w := X.cons 0 (X.cons 0 v)
    have hu : (table p x).bil u u ≤ 0 := by
      rw [Mat.bil_axis_axis]
      exact (flat 0).le
    have hw : (table p x).bil w w ≤ 0 := by
      calc
        _ = (Frame.cut p p.host x).bil v v := by
          unfold Mat.bil
          simp only [Fin.sum_univ_succ, w, X.cons_zero, X.cons_succ,
            mul_zero, zero_mul, Fin.sum_univ_zero, add_zero, zero_add,
            table, Frame.cut, screen_eq]
        _ ≤ 0 := hn
    obtain ⟨a, e⟩ := h.ortho_causal hu hw (by simp [u, axis_pi]) (by
      rw [Mat.bil_axis_left]
      unfold Mat.mv
      rw [Fin.sum_univ_succ]
      simp [flat, w])
    apply hv
    ext i
    have eq := congrFun e i.succ.succ
    simp only [w, X.cons_succ] at eq
    fin_cases i <;> simpa [u] using eq
  exact ⟨by simpa using hc.pos (axis (X 2) 0) (by simp [axis_pi]), hc.det_pos⟩

lemma null_det (g : Mat 4) (h : g.Symm) (flat : ∀ i : Fin 3, g 1 i.succ = 0) :
    g.det = -(g 0 1)^2 * (g.toMatrix.submatrix screen screen).det := by
  let minor := g.toMatrix.submatrix (Fin.succAbove 1) Fin.succ
  have a : g.det = -g 1 0 * minor.det := by
    rw [Mat.det, Matrix.det_succ_row _ 1, Fin.sum_univ_succ]
    simp [flat, minor]
  have b (i : Fin 2) : minor i.succ 0 = 0 := by
    fin_cases i
    · exact (h _ _).trans (flat 1)
    · exact (h _ _).trans (flat 2)
  have c : minor.submatrix Fin.succ Fin.succ = g.toMatrix.submatrix screen screen := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have d : minor.det = minor 0 0 * (g.toMatrix.submatrix screen screen).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [b, c]
  rw [a, d, ← mul_assoc, h 1 0, neg_mul, sq]
  rfl

lemma cut_det {p : Frame.Pack} {x} (h : (table p x).Symm)
    (flat : ∀ i : Fin 3, table p x 1 i.succ = 0) :
    (table p x).det = -(m p p.host 0 1 x)^2 * (Frame.cut p p.host x).det := by
  exact null_det _ h flat

/-! ## Low price of the generator -/

/-- Qualitative identities on the sheet used in the low bounds. -/
structure Flat (p : Frame.Pack) : Prop where
  bare : Frame.Bare p.host
  units (x) : x ∈ p.host.dom → ∀ i, 0 < Frame.unit p i x
  neg (x) : x ∈ p.host.dom → m p p.host 0 1 x < 0
  sheet (x) : x ∈ p.host.dom → ∀ i : Fin 3, table p x 1 i.succ = 0
  future (x) : x ∈ p.host.dom → 0 < p.host.J x 0 1

namespace Flat
variable (p : Frame.Pack)

/-- Unscaled sheet metric. -/
def raw : X 4 → Mat 4 := pullMetric p.host.y (tensor p.host.g)

lemma unit0 : Frame.unit p 0 = 1 := rfl
lemma unit1 : Frame.unit p 1 = 1 := rfl

lemma mul (i k) (x) :
    m p p.host i k x =
      (((p.host.depth x)⁻¹ * raw p x i k) * Frame.unit p i x * Frame.unit p k x) := rfl

lemma raw_symm (x) : (raw p x).Symm :=
  Mat.Symm.pull (unpack_swap _) _

lemma m01 (x) : m p p.host 0 1 x = (p.host.depth x)⁻¹ * raw p x 1 0 := by
  rw [mul, raw_symm p x 1 0]
  simp [unit0, unit1]

variable {p} (f : Flat p) {x : X 4} (hx : x ∈ p.host.dom)
include f hx

lemma host : MetricAt 1 (tensor p.host.g) (p.host.y x) where
  reg := by
    have := f.bare.smooth_g _ ⟨x, hx, rfl⟩
    unfold tensor unpack
    est
  symm := Eventually.of_forall fun _ => unpack_swap _
  det := f.bare.det_g _ ⟨_, hx, rfl⟩

lemma metric : MetricAt 1 (raw p) x :=
  (f.host hx).pull ((f.bare.smooth_y _ hx).lower le_top) (f.bare.det_J _ hx)

lemma zero (i : Fin 3) : raw p x 1 i.succ = 0 := by
  have h := f.sheet _ hx i
  simpa [table, mul, (f.units _ hx _).ne', (f.bare.depth_pos _ hx).ne'] using h

lemma flat_pd (r : Fin 4) (i : Fin 3) : pd r (raw p) x 1 i.succ = 0 := by
  have e : (fun z => raw p z 1 i.succ) =ᶠ[𝓝 x] (fun _ => 0) :=
    (show ∀ᶠ z in 𝓝 x, z ∈ p.host.dom from f.bare.open_dom.mem_nhds hx).mono fun _ hz => f.zero hz i
  have := (f.metric hx).reg
  have h := pd_congr r e
  pdiff at h
  exact h

lemma link : raw p x 1 0 = p.host.depth x * m p p.host 0 1 x := by
  rw [m01, mul_inv_cancel_left₀ (f.bare.depth_pos _ hx).ne']

lemma ne : raw p x 1 0 ≠ 0 := by
  rw [f.link hx]
  exact mul_ne_zero (f.bare.depth_pos _ hx).ne' (f.neg _ hx).ne

lemma pd_lapse :
    pd 1 (raw p) x 1 0 / raw p x 1 0 =
      Frame.κ p x + pd 1 p.host.depth x / p.host.depth x := by
  have h := (f.metric hx).reg
  have := f.bare.smooth_depth _ hx
  have hd := f.bare.depth_pos _ hx
  have hm : CAt 1 (m p p.host 0 1) x := by
    simp_rw [funext (m01 p)]
    est
    exact hd.ne'
  have e : (fun z => raw p z 1 0) =ᶠ[𝓝 x] (fun z => p.host.depth z * m p p.host 0 1 z) :=
    (show ∀ᶠ z in 𝓝 x, z ∈ p.host.dom from f.bare.open_dom.mem_nhds hx).mono fun _ => f.link
  have eq := pd_congr 1 e
  pdiff at eq
  rw [f.link hx, eq, Frame.κ]
  have hn := (f.neg _ hx).ne
  field_simp
  ring

lemma generator (k) :
    christ (raw p) x k 1 1 =
      Mat.one 4 k 1 * (Frame.κ p x + pd 1 p.host.depth x / p.host.depth x) := by
  rw [← f.pd_lapse hx, ← Mat.inv_mm_self (f.metric hx).det]
  unfold christ Mat.mm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raw_symm p x i 1,
    show pd i (raw p) x 1 1 = 0 from f.flat_pd hx i 0]
  cases i using Fin.cases
  · have := f.ne hx
    field_simp
    ring
  · rw [f.zero hx, f.flat_pd hx]; ring

/-- κ in terms of generator acceleration, computable from tangential
columns alone. Avoids needing two label derivatives for κ with one. -/
lemma acceleration :
    Frame.κ p x =
      (pd 1 (pd 1 p.host.y) x 0 +
        (christ (tensor p.host.g) (p.host.y x) 0).bil (pd 1 p.host.y x) (pd 1 p.host.y x)) /
        (p.host.J x 0 1) - pd 1 p.host.depth x / p.host.depth x := by
  have e := jac_pullChrist (christ (tensor p.host.g) (p.host.y x)) (f.bare.det_J _ hx) 0 1 1
  rw [← e, ← christ_pull (f.host hx) ((f.bare.smooth_y _ hx).lower le_top)
      (f.bare.det_J _ hx), ← raw]
  simp only [Fin.isValue, f.generator hx, Mat.one, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Box.J, mul_div_cancel_left₀ _ (f.future _ hx).ne', add_sub_cancel_right]

end Flat

lemma Basic.christ (h : Basic s q) (μ) :
    ordinary.Sym 67 (fun z => StableAttractors.christ (ER.tensor s.g) z μ) (s.place q) 1 1 := by
  have tg : ordinary.Sym 70 (ER.tensor s.g) (s.place q) 1 1 :=
    h.host.along_unpack
  have pdg (i k l) : ordinary.Sym 67 (fun z => pd i (ER.tensor s.g) z k l) (s.place q) 1 1 :=
    (((tg.pd i (by decide : (67 : ℕ∞) + 1 ≤ 70)).apply _).apply _).mono (by vdom)
  have inv := (tg.mat_inv (h.adm.temporal.mono fun e => e.lorentz.det)
    h.adm.inv).lower (by decide : (67 : ℕ∞) ≤ 70)
  unfold StableAttractors.christ
  simp only [div_eq_mul_inv]
  refine .pi fun _ => .pi fun _ => .sum _ fun _ _ => ?_
  exact ((((inv.apply _).apply _).mul (((pdg _ _ _).add
    (pdg _ _ _)).sub (pdg _ _ _))).mul (.fixed _)).mono (by vdom)

namespace Plot
open scoped EO
variable {v : ℋ Shape} {p : ℋ Frame.Pack} {x : ℋ (X 4)} {G : Gauge}
variable (h : Plot G s v p x)
include h

lemma future_low : G.Dom (1 : ℋ ℝ) (p.host.J x 0 1) := by
  vdom [h.future, (h.script.and h.legal).mono fun e => e.1.future e.2 1]

lemma kappa (hf : Ev (Flat p)) (hx : Ev (x ∈ p.host.dom)) :
    G.Sym 24 (Frame.κ p) x (Frame.uc p x) 1 oneU := by
  let c : ℋ (X 4) := Frame.uc p x
  have time : G.Dom (c 1) 1 := by
    simp only [c, Frame.uc, Flat.unit1, Pi.one_apply]; vdom
  have vel : G.Sym 25 (pd 1 p.host.y) x c 1 oneU := by
    refine .pi fun i => ?_
    refine ((h.vec i 1 _ le_rfl (by simp)).lower (by decide)).congr
      (.all (Eventually.of_forall fun z => ?_))
    simp [J, Flat.unit1, Box.J, jac_pd]
  have acc : G.Sym 24 (pd 1 (pd 1 p.host.y)) x c 1 oneU := by
    exact (vel.pd_mask 1 (by decide) (Frame.oneU.afterNe one_ne_zero)).mono (by vdom [time])
  have conn : G.Sym 24 (fun z => christ (tensor p.host.g) (p.host.y z) 0) x c 1 oneU :=
    ((h.place (h.toBasic.christ 0)).lower (by decide)).congr
      (h.script.mono fun e => by rw [e.g, e.y]; exact .rfl)
  have vel' := vel.lower (by decide : (24 : ℕ∞) ≤ 25)
  have den : G.Sym 24 (fun z => p.host.J z 0 1) x c 1 oneU := vel'.apply 0
  have dp := (hf.and hx).mono fun e => e.1.bare.depth_pos _ e.2
  have top := (acc.apply 0).add ((conn.bil vel' vel').mono (by vdom))
  have rhs := (top.div den (by vdom [h.future_low]) (by vdom [h.future_low])).mono (t := 1)
    (by vdom)
  have dep := ((h.depth.pd 1 (by decide : (24 : ℕ∞) + 1 ≤ 25)).div
    (h.depth.lower (by decide)) (by vdom) (by vdom [dp])).mono (t := 1)
      (by dominance +zeta only [time, dp])
  refine (rhs.sub (dep.mask le_top)).congr ?_
  evt [hf, hx]
  filter_upwards [hf.bare.open_dom.mem_nhds hx] with z hz using hf.acceleration hz

lemma host_low (w : List (Fin 4)) (hw : w.length ≤ 2) :
    G.Sym 25 (pds w p.host.g ∘ p.host.y) x (Frame.uc p x) 1 oneU :=
  ((h.place ((h.host.pds w (by enat_omega)).mono
    (by vdom))).lower (by decide)).congr
      (h.script.mono fun e => by rw [e.g, e.y])

lemma aux_low (w : List (Fin 4)) (hw : w.length ≤ 2) :
    G.Sym 25 (pds w p.host.a ∘ p.host.y) x (Frame.uc p x) 1 oneU :=
  ((h.place ((h.aux.pds w (by enat_omega)).mono
    (by vdom))).lower (by decide)).congr
      (h.script.mono fun e => by rw [e.aux, e.y])

lemma entry (i k) : G.Sym 25 (m p p.host i k) x (Frame.uc p x) 1 tang :=
  (h.pair i k _ Frame.oneU.ofTang (fun _ => le_rfl) (fun _ => le_rfl)).lower (by decide)

lemma lapse (hf : Ev (Flat p)) (hx : Ev (x ∈ p.host.dom)) :
    G.Dom (1 : ℋ ℝ) (m p p.host 0 1 x) ∧ G.Dom (1 : ℋ ℝ) (Frame.cut p p.host x).det := by
  have w : G.Sym 25 (Frame.cut p p.host) x (Frame.uc p x) 1 tang :=
    .pi fun _ => .pi fun _ => h.entry _ _
  have e : Ev ((table p x).det = -(m p p.host 0 1 x)^2 * (Frame.cut p p.host x).det) := by
    evt [hf, hx, h.script, h.legal] with f hx r e
    refine cut_det ?_ (f.sheet _ hx)
    rw [r.table_eq e]
    exact (e.symmetric _).pull _
  constructor <;> vdom +npow [h.det, w.det.val, (h.entry 0 1).val, e]

/-- The low frame bounds, in the given gauge, from `Plot` and flatness. -/
lemma mild (hf : Ev (Flat p)) (hx : Ev (x ∈ p.host.dom)) : Frame.Mild G p x where
  g i := (h.host_low [] (by decide)).apply i
  aux i := (h.aux_low [] (by decide)).apply i
  dg μ i := (h.host_low [μ] (by simp)).apply i
  daux μ i := (h.aux_low [μ] (by simp)).apply i
  gdet := by
    have e : Ev ((tensor p.host.g (p.host.y x)).det =
        (tensor s.g (s.place (v.q x))).det) :=
      h.script.mono fun r => by rw [r.g, r.y]; rfl
    vdom [adm_det h.adm, e]
  inv00 := by
    have e : Ev (CF.u 0 0 p.host x = (tensor s.g (s.place (v.q x))).inv 0 0) :=
      h.script.mono fun r => by rw [CF.u, r.g, r.y]; rfl
    vdom [adm_neg h.adm, e]
  depth := h.depth
  depth_bound := by
    have e := h.script.mono fun r => r.depth.self_of_nhds
    vdom [h.toLocation.depth, e]
  unit := h.unit
  metric := h.entry
  screen i k := by
    rw [screen_eq, screen_eq]
    exact (h.pair _ _ _ le_rfl (by simp) (by simp)).lower (by decide)
  kappa := h.kappa hf hx
  jac i k := (h.vec i k _ Frame.oneU.ofTang (fun _ => le_rfl)).lower (by decide)
  jac_cut i k := (h.vec _ _ _ le_rfl (by simp)).lower (by decide)
  lapse := (h.lapse hf hx).1
  cutdet := (h.lapse hf hx).2
  future := h.future_low

/-- Small angular component of the first basis column implies small
metric shifts in the short crossing. -/
lemma shift {z : ℋ ℝ} (ht : j.tail)
    (hs : G.Dom (s.d (v.q x 0) ^ (0.1 : ℝ)) z)
    (steep : ∀ i, G.Sym 4 (fun u => s.basis v u (screen i) 0) x (Frame.uc p x) z tang)
    (k) (hk : k ≠ 1) :
    G.Sym 4 (m p p.host 0 k) x (Frame.uc p x) z tang := by
  -- The t row vanishes on columns 0 and k, since time runs with coordinate 1.
  have col (l) (hl : l ≠ 1) :
      Ev ((fun u => s.basis v u 0 l) =ᶠ[𝓝 x] (fun _ => 0)) := by
    evt [h.script] with r
    filter_upwards [(r.clock ht).eventually_nhds,
      (r.smooth.lower (show 1 ≤ _ from le_top)).eventually (by simp)] with u hu hq
    have d := pd_congr l hu
    change CAt 1 v.q u at hq
    pdiff at d
    simp [Stage.basis, jac_pd, d, Ne.symm hl]
  have A (i l) := (h.column i l _ Frame.oneU.ofTang (fun _ => le_rfl)).lower
    (by decide : (4 : ℕ∞) ≤ 26)
  have B := ((h.pass h.toReady.metric).mask Frame.oneU.ofTang).lower (by decide : (4 : ℕ∞) ≤ 26)
  -- The z row of the metric pairs small with column k.
  have row : G.Sym 4
      (fun u => (s.metric (v.q u)).mm (s.basis v u) 1 k) x (Frame.uc p x) z tang := by
    refine .sum _ fun i _ => ?_
    cases i using Fin.cases with
    | zero =>
      have az : G.Sym 4 (fun u => s.basis v u 0 k) x (Frame.uc p x) z tang :=
        Gauge.Sym.zero.congr (col k hk)
      exact (((B.apply 1).apply 0).mul az).mono (by vdom)
    | succ i =>
      exact (((((h.pass (h.toBasic.zz i)).mask Frame.oneU.ofTang).lower (by decide)).mono hs).mul
        (A _ _)).mono (by vdom)
  -- Pair against column 0. Only its z component can be large.
  refine Gauge.Sym.congr ?_ ((h.script.and h.legal).mono fun e => e.1.metric e.2 0 k)
  unfold Mat.pull Mat.tp
  refine .sum _ fun i _ => ?_
  by_cases hi : i = 1
  · subst i; exact ((A _ _).mul row).mono (by vdom)
  have ai : G.Sym 4 (fun u => s.basis v u i 0) x (Frame.uc p x) z tang := by
    cases i using three
    · exact Gauge.Sym.zero.congr (col 0 zero_ne_one)
    · contradiction
    · rw [← screen_eq]; exact steep _
  exact (ai.mul (((B.mm (.pi fun i => .pi fun k => A i k)).apply i).apply k)).mono (by vdom)
end Plot

/-! ## Uniformity of the long low estimates

In the long wide case the final low constant must be determined early.
We use saturation, encoding the inputs to the argument as a countable
test. On the cylinder and nice alignment chart the tests compare to
reference data (the station, chosen early). For the special slots of
the metric the test is simply infinitesimal size at the point.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Through bounded jets, infinitesimal at the given costs. -/
structure Fading (k : ℕ∞) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) (c : ℋ (X 4))
    (m : Mask (Fin 4) := ⊤) : Prop where
  reg : UCAt k f x
  fade (w : List (Fin 4)) : w.length ≤ k → w ∈ m → ∀ n : ℕ,
    Ev (n * ‖pds w f x‖ ≤ |(w.map c).prod|)

variable {k : ℕ∞} {m : Mask (Fin 4)} {f : ℋ (X 4 → E)} {x c : ℋ (X 4)}

lemma Fading.of_sym {ε : ℋ ℝ} (h : ordinary.Sym k f x c ε m) (hε : Cv ε 0) :
    Fading k f x c m where
  reg := h.uc
  fade w hw hw' n := by
    obtain ⟨C, hC⟩ := h.bound w hw hw'
    have u : Cv (n * C * |ε|) 0 := by simpa using hε.abs.const_mul (n*C)
    evt [hC, u.eventually_le_const (show (0 : ℝ) < 1 from zero_lt_one)] with hc hu
    rw [abs_mul] at hc
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ = n * C * |ε| * |(w.map c).prod| := by ring
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hu

lemma Fading.sym (h : Fading k f x c m) : ordinary.Sym k f x c 1 m where
  uc := h.reg
  bound w hw hw' := by vdom [h.fade w hw hw' 1]

lemma Fading.cv (h : Fading k f x c m) : Cv (f x) 0 := by
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  have h1 := h.fade [] (by simp) m.nil n
  simp only [pds_nil, List.map_nil, List.prod_nil, abs_one] at h1
  exact h1.mono fun hu => by
    rw [dist_zero_right]
    by_contra! hh
    exact not_le.mpr ((div_lt_iff₀ hε).mp hn)
      ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans hu)
end

lemma adm_neighbor {g g' : ℋ (Mat 4)}
    (hg : ordinary.Adm g) (ht : Ev g'.Symm) (h : Cv (g' - g) 0) :
    ordinary.Adm g' := by
  obtain ⟨a, ha, cv⟩ := exists_temporal_cv hg.temporal hg.size
  have u : Cv g' a := by simpa using h.add cv
  exact u.adm ha ht

lemma cv_unpack {g g' : ℋ TenF} {x : ℋ (X 4)} (h : Cv (g x - g' x) 0) :
    Cv (tensor g x - tensor g' x) 0 :=
  tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp h _

namespace Wide
open scoped Sat.Tactic

/-- Low reference data used in the long wide case. -/
structure Key where
  φ : X 4 → X 4
  ψ : X 4 → X 4
  g : TenF
  aux : AuxF

structure Good (K : ℋ Key) : Prop where
  φ (x : ℋ (X 4)) : ordinary.Drift 70 K.φ x 1 1
  ψ (x : ℋ (X 4)) : ordinary.Drift 70 K.ψ x 1 1
  g {x : ℋ (X 4)} : Ev (x ∈ interior (Cyl.tube 1)) → ordinary.Sym 70 K.g x 1 1
  aux {x : ℋ (X 4)} : Ev (x ∈ interior (Cyl.tube 1)) → ordinary.Sym 70 K.aux x 1 1
  adm {x : ℋ (X 4)} : Ev (x ∈ interior (Cyl.tube 1)) → ordinary.Adm (tensor K.g x)

def swap : Mat 4 := fun i k => if i = Equiv.swap 0 1 k then 1 else 0

variable {s : ℋ (Stage .wide b)} {v : ℋ Shape} {x : ℋ (X 4)}
  {p : ℋ Frame.Pack} {K : ℋ Key}

/-- Test using low reference, infinitesimal errors and setup equations. -/
structure Request (K : ℋ Key) (s : ℋ (Stage .wide b)) (v : ℋ Shape)
    (p : ℋ Frame.Pack) (x : ℋ (X 4)) : Prop extends Location s (v.q x) where
  frame : Ev (Frame.Base p)
  dom : Ev (x ∈ p.dom)
  script : Ev (s.Script v p x)
  inside : Ev (s.place (v.q x) ∈ interior (Cyl.tube 1))
  φ : Fading 70 (s.φ - K.φ) (com Cyl.focus b s.a (v.q x)) 1
  ψ : Fading 70 (s.ψ - K.ψ) (s.place (v.q x)) 1
  g : Fading 70 (s.g - K.g) (s.place (v.q x)) 1
  aux : Fading 70 (s.aux - K.aux) (s.place (v.q x)) 1
  polar (i) : i ≠ 1 → Fading 67 (fun u => s.metric u 0 i) (v.q x) s.wide
  swap_low : Fading 26 (fun u => s.basis v u - swap) x (s.c v x) tang
  swap_more (i) (k : Fin 3) :
    Fading 26 (fun u => (s.basis v u - swap) i k.succ) x (s.c v x) oneU

structure Quote (b : Cyl.Rates) where
  s : Stage .wide b
  v : Shape
  p : Frame.Pack
  x : X 4

lemma sat : Sat fun q : ℋ (Quote b) => Request K q.s q.v q.p q.x := by sati

def Works (b : Cyl.Rates) (K : ℋ Key) (c : ℝ) : Prop :=
  ∀ q : ℋ (Quote b), Request K q.s q.v q.p q.x → Ev (|Frame.charge q.p q.x| ≤ c)

/-- A bound uniform in the test; only uses key and rates. -/
def fee (b : Cyl.Rates) (K : ℋ Key) : ℝ :=
  Classical.epsilon (Works b K)

lemma swap_ne : swap.det ≠ 0 := by
  have e : swap.mm swap = Mat.one 4 := by
    ext i k
    simp [Mat.mm, swap, Mat.one]
  exact Mat.det_ne_of_left_inv e

variable (g : Good K) (h : Request K s v p x)
include g h

lemma plot : Plot ordinary s v p x := by
  have cv : Cv (s.basis v x) swap := by
    simpa using h.swap_low.cv.add (cv_const (a := swap))
  refine {
    toLocation := h.toLocation
    φ := fun _ => by simpa using h.φ.sym.drift.add (g.φ _)
    ψ := by simpa using h.ψ.sym.drift.add (g.ψ _)
    host := by simpa using h.g.sym.add (g.g h.inside)
    aux := by simpa using h.aux.sym.add (g.aux h.inside)
    adm := adm_neighbor (g.adm h.inside) (.all (unpack_swap _)) (cv_unpack h.g.cv)
    polar := fun _ i hi => (h.polar i hi).sym
    script := h.script
    low := by simpa using h.swap_low.sym.add (.fixed swap)
    more := fun i k => by simpa using (h.swap_more i k).sym.add (.fixed (swap i k.succ))
    tight := ?_
    future := ?_ }
  · exact (cv.post Mat.continuous_det.continuousAt).lower_dom swap_ne
  · have cj : Cv (jac v.q x 0 1) (1 : ℝ) := by
      simpa [Stage.basis, Stage.V, Stage.U, swap] using
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp cv 0) 1
    exact cj.lower_dom one_ne_zero

lemma mild : Frame.Mild ordinary p x := by
  apply (plot g h).mild
  · evt [h.frame, h.script, h.legal] with hf r e
    refine ⟨hf.host, fun x _ i => by rw [r.unit]; exact e.U .., ?_, ?_, ?_⟩
    · rw [hf.same]; exact fun _ hx => (hf.flat _ hx).1
    · rw [hf.same]; exact fun _ hx => (hf.flat _ hx).2.1
    · rw [hf.same]; exact fun _ hx => (hf.flat _ hx).2.2.2.2
  · evt [h.frame, h.dom] with hf hx; rw [hf.same]; exact hx

lemma uniform : Ev (|Frame.charge p x| ≤ fee b K) := by
  let Q (n : ℕ) (q : ℋ (Quote b)) := Ev (|Frame.charge q.p q.x| ≤ (n : ℝ))
  have eq : ∃ n : ℕ, Works b K n := by
    refine sat.uniform (Q := Q) (fun _ => by unfold Q; sati) ?_ ?_
    · exact fun _ i j hij h => Ev.mono h fun e => e.trans (by exact_mod_cast hij)
    · intro q h
      obtain ⟨C, hC⟩ := (Frame.mild_iff _ _ h.frame _ h.dom).mp (mild g h)
      obtain ⟨n, hn⟩ := exists_nat_gt C
      refine ⟨n, hC.mono fun e => ?_⟩
      exact (by simpa using e : |Frame.charge q.p q.x| ≤ C).trans hn.le
  obtain ⟨n, hn⟩ := eq
  have spec : Works b K (fee b K) := Classical.epsilon_spec ⟨_, hn⟩
  exact spec ⟨s, v, p, x⟩ h

end Wide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb
