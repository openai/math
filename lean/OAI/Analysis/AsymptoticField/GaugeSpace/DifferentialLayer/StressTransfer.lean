module

public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialAlgebra
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.Combinatorics.Fin OAI.LinearAlgebra.CrossProduct

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace.DifferentialLayer

open Matrix

variable {A : Type} [CommRing A]

section Piola

variable {D : Vec (Der A)} {F : Mat3 A}

theorem phys_apply (D : Vec (Der A)) (F : Mat3 A) (i x) :
    phys D F i x = ∑ j, F.adjugate j i * D j x := by
  rw [phys, Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

theorem phys_single (D : Vec (Der A)) (F : Mat3 A) (i x) :
    phys D F i x = divergence (phys D F) (Pi.single i x) := by
  rw [divergence, Finset.sum_eq_single i, Pi.single_eq_same]
  · intro j _ h; rw [Pi.single_eq_of_ne h, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem div_apply (D : Vec (Der A)) (F S : Mat3 A) (i) :
    div D F S i = divergence (phys D F) (S i) := by
  simp only [div, divergence, phys_apply]

theorem divergence_trace (D : Vec (Der A)) (F : Mat3 A) (w) :
    divergence (phys D F) w = trace (F.adjugate * jacobian D w) := by
  simp only [divergence, phys_apply, trace, diag_apply, mul_apply, jacobian_apply]
  rw [Finset.sum_comm]

theorem Rows.divergence_eq (h : Rows D F) (w) :
    divergence (phys D F) w = divergence D (F.adjugate *ᵥ w) := by
  rw [divergence_trace, ← h.piola_trace]
  rfl

private theorem rotate_sum (i : Fin 3) (f : Fin 3 → A) :
    (∑ j, f j) = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]
  cases i using cases_fin_three <;> simp only [Fin.reduceAdd] <;> abel

private theorem curl_alg (F M : Mat3 A) (i : Fin 3) :
    (∑ j, F.adjugate j (i + 1) * M (i + 2) j) - (∑ j, F.adjugate j (i + 2) * M (i + 1) j) =
      ∑ j, F i j * beta (F, M) (j + 2) (j + 1) := by
  simp only [Fin.sum_univ_three, adjugate_entry, add_assoc, Fin.reduceAdd, add_zero]
  simp only [beta, Matrix.sub_apply, mul_apply, rotate_sum i, transpose_apply]
  ring

/-- Covector transport law for curl. -/
theorem Rows.curl_eq (h : Rows D F) (w) :
    curl (phys D F) w = F *ᵥ curl D (Fᵀ *ᵥ w) := by
  funext i
  rw [curl_apply, phys_apply, phys_apply]
  refine (curl_alg F (jacobian D w) i).trans ?_
  simp only [h.beta_eq, Matrix.sub_apply, transpose_apply, jacobian_apply, mulVec, dotProduct,
    curl_apply]

end Piola

namespace Cell

variable {c : Cell A}

local notation "J" => jacobian c.d
local notation "U" => c.velocity

/-! ## The momentum defect -/

variable (c)

/-- Pullback of the velocity covector to labels. -/
def alpha (Y) := (J Y)ᵀ *ᵥ U Y

/-- Momentum defect (zero iff `Momentum`). -/
def defect (Y S r) := curl c.d (c.alpha Y + (c.prim ∘ force c.d (J Y) S) - r)

/-- Eulerian body force corresponding to the dynamic source `r`
(in label coordinates). -/
def input (Y r) := (J Y).adjugateᵀ *ᵥ (c.dt ∘ r)

/-- Material rate plus divergence of stress, minus body force. -/
def dyn (Y S r) := c.dt ∘ U Y + div c.d (J Y) S - c.input Y r

theorem osc_zero_iff (w : Vec A) : c.osc ∘ w = 0 ↔ c.Slow w :=
  ⟨fun e i => (c.osc_eq_zero _).mp (congrFun e i),
   fun h => funext fun i => (c.osc_eq_zero _).mpr (h i)⟩

variable {c}

theorem Slow.sub {u v} (hu : c.Slow u) (hv : c.Slow v) : c.Slow (u - v) :=
  fun i => (hu i).sub (hv i)

namespace Laws

variable (l : c.Laws)
include l

theorem osc_curl (w) : c.osc ∘ curl c.d w = curl c.d (c.osc ∘ w) :=
  curl_map _ (fun i => (l.d_osc i).symm) c.osc_sub w

theorem ext_zero {w : Vec A} (hi : c.init ∘ w = 0) (hd : c.dt ∘ w = 0) : w = 0 :=
  funext fun i => l.ext_time
    ((congrFun hi i).trans (map_zero _).symm)
    ((congrFun hd i).trans (map_zero _).symm)

theorem slow_alpha {Y} (hy : c.Slow Y) : c.Slow (c.alpha Y) :=
  l.slow_mulVec (l.slow_jacobian hy).transpose (l.slow_velocity hy)

theorem dt_jacobian (Y) : (J Y).map c.dt = J (U Y) :=
  jacobian_map _ l.dt_d Y

theorem dt_prim_vec (w : Vec A) : c.dt ∘ c.prim ∘ w = w :=
  funext fun _ => l.dt_prim _

theorem init_prim_vec (w : Vec A) : c.init ∘ c.prim ∘ w = 0 :=
  funext fun _ => l.init_prim _

theorem init_defect (Y S r) :
    c.init ∘ c.defect Y S r = curl c.d (c.init ∘ c.alpha Y - c.init ∘ r) := by
  rw [defect, curl_map _ l.init_d (map_sub _), post_sub, post_add, l.init_prim_vec, add_zero]

/-- Derivative-of-frame term is closed. (No division by two needed.) -/
theorem curl_self (w) : curl c.d ((J w)ᵀ *ᵥ w) = 0 := by
  rw [curl_eq_zero_iff, ← sub_eq_zero, ← (jacobian_rows l.dd w).beta_eq]
  exact sub_self _

/-- Pass to the physical curl, killing the frame-rate gradient. -/
theorem dyn_curl {Y} (hy : c.Volume Y) (S r) :
    curl (phys c.d (J Y)) (c.dyn Y S r) = J Y *ᵥ (c.dt ∘ c.defect Y S r) := by
  rw [(jacobian_rows l.dd _).curl_eq, dyn, input, mulVec_sub, mulVec_add, mulVec_mulVec,
    ← transpose_mul, adj_mul_cancel hy, transpose_one, one_mulVec]
  rw [defect, curl_map _ l.dt_d (map_sub _), post_sub, post_add, l.dt_prim_vec,
    alpha, der_mulVec, transpose_map, l.dt_jacobian, force]
  simp only [curl_sub, curl_add, l.curl_self, zero_add]

end Laws

/-! ## Relative velocities -/

variable (c)

/-- Jacobians of position and relative velocity. -/
def relative (Y P : Vec A) : Defo A := (J Y, J (U Y - P))

/-- Gradient relation for an irrotational ambient velocity. -/
structure Potential (Y P : Vec A) (B : Mat3 A) : Prop where
  symm : Bᵀ = B
  grad : J P = B * J Y

/-- Forcing integral used with a dynamic source. -/
def integral (Y f : Vec A) : Vec A := c.prim ∘ ((J Y)ᵀ *ᵥ f)

def Forced (Y : Vec A) (S : Mat3 A) (r f : Vec A) : Prop :=
  c.Momentum Y S (r + c.integral Y f)

variable {c}

theorem Potential.closed (l : c.Laws) {Y P B} (h : c.Potential Y P B) :
    curl c.d ((J Y)ᵀ *ᵥ P) = 0 := by
  rw [curl_eq_zero_iff, ← sub_eq_zero, ← (jacobian_rows l.dd Y).beta_eq]
  rw [h.grad, beta]
  simp [transpose_mul, h.symm, mul_assoc]

/-- Poincaré property on oscillatory covectors. -/
def Exact (c : Cell A) : Prop :=
  ∀ ⦃w⦄, c.avg ∘ w = 0 → curl c.d w = 0 → ∃ a, c.avg a = 0 ∧ grad c.d a = w

/-! ## The label shift -/

variable [Algebra ℚ A] [TopologicalSpace A] {v : Vec A}

/-- Shift calculus. Pull acts on slow scalars; push acts on densities,
returning slow densities. The last two hypotheses are injectivity
for the operators in the transfer proof, on slow data. -/
structure Shift (c : Cell A) (v : Vec A) : Prop extends c.Laws where
  converges : c.Converges (c.h v)
  pull_add ⦃f g⦄ :
    c.slow f → c.slow g →
    c.pull (c.h v) (f + g) = c.pull (c.h v) f + c.pull (c.h v) g
  pull_mul ⦃f g⦄ :
    c.slow f → c.slow g →
    c.pull (c.h v) (f * g) = c.pull (c.h v) f * c.pull (c.h v) g
  push_add (f g) : c.push (c.h v) (f + g) = c.push (c.h v) f + c.push (c.h v) g
  module_left ⦃f⦄ : c.slow f → ∀ g,
    c.push (c.h v) (c.pull (c.h v) f * g) = f * c.push (c.h v) g
  slow_push (f) : c.slow (c.push (c.h v) f)
  init_push (f) : c.init (c.push (c.h v) f) = c.avg (c.init f)
  der_pull (L : Der A) :
    (∀ i, Function.Commute L (c.d i)) → Function.Commute L c.avg → Continuous L →
    ∀ ⦃f⦄, c.slow f →
    L (c.pull (c.h v) f) = c.pull (c.h v) (L f) +
      ∑ i, L (c.h v i) * c.pull (c.h v) (c.d i f)
  der_push (L : Der A) :
    (∀ i, Function.Commute L (c.d i)) → Function.Commute L c.avg → Continuous L →
    ∀ f,
    L (c.push (c.h v) f) = c.push (c.h v) (L f) -
      ∑ i, c.d i (c.push (c.h v) (L (c.h v i) * f))
  cont_dt : Continuous c.dt
  cont_d (i) : Continuous (c.d i)
  pull_bridge ⦃f⦄ : c.slow f →
    c.pull (c.h v) f = f + (c.bridge (c.h v) ∘ grad c.d f) ⬝ᵥ c.h v
  inj ⦃x⦄ : c.slow x → c.push (c.h v) x = 0 → x = 0
  vecInj ⦃w⦄ : c.Slow w → c.push (c.h v) ∘ (c.km v *ᵥ w) = 0 → w = 0

local notation "H" => c.h v
local notation "K" => c.km v
local notation "P" => c.push H
local notation "T" => c.pull H

theorem pull_one (c : Cell A) (h) : c.pull h 1 = 1 :=
  c.pull_constant (fun _ => Derivation.map_one_eq_zero _) h

namespace Shift

variable (s : c.Shift v)
include s

theorem init_pull ⦃f⦄ (hf : c.slow f) : c.init (T f) = c.init f := by
  rw [s.pull_bridge hf]
  simp only [dotProduct, Cell.h, Function.comp_apply, map_add, map_sum, map_mul,
    s.toLaws.init_prim, mul_zero, Finset.sum_const_zero, add_zero]

def pushAdd : A →+ A where
  toFun := P
  map_zero' := c.push_zero _
  map_add' := s.push_add

theorem push_sub (f g) :
    P (f - g) = P f - P g :=
  map_sub s.pushAdd f g

theorem push_sum {ι : Type*} (t : Finset ι) (f : ι → A) :
    P (∑ i ∈ t, f i) = ∑ i ∈ t, P (f i) :=
  map_sum s.pushAdd f t

theorem module_right (g) {f} (hf : c.slow f) :
    P (g * T f) = P g * f := by
  rw [mul_comm, s.module_left hf, mul_comm]

/-- Pull slow matrix coefficients out of a pushed density. -/
theorem push_mulVec {M} (hM : c.SlowM M) (w) :
    P ∘ (M.map T *ᵥ w) = M *ᵥ (P ∘ w) := by
  funext i
  simp only [mulVec, dotProduct, Function.comp_apply, s.push_sum, map_apply,
    s.module_left (hM i _)]

def pullHom : s.toLaws.slowRing →+* A where
  toFun x := T x
  map_zero' := c.pull_zero _
  map_add' x y := s.pull_add x.prop y.prop
  map_one' := c.pull_one H
  map_mul' x y := s.pull_mul x.prop y.prop

theorem pull_sub {f g} (hf : c.slow f) (hg : c.slow g) :
    T (f - g) = T f - T g :=
  eq_sub_iff_add_eq.mpr (by rw [← s.pull_add (hf.sub hg) hg, sub_add_cancel])

theorem pull_mulVec {M w} (hM : c.SlowM M) (hw : c.Slow w) :
    T ∘ (M *ᵥ w) = M.map T *ᵥ (T ∘ w) := by
  let M' : Mat3 s.toLaws.slowRing := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let w' : Vec s.toLaws.slowRing := fun i => ⟨w i, hw i⟩
  have e : M *ᵥ w = fun i => (↑((M' *ᵥ w') i) : A) :=
    funext fun i => (s.toLaws.slowRing.subtype.map_mulVec M' w' i).symm
  rw [e]
  exact funext (s.pullHom.map_mulVec M' w')

theorem pull_adj {M} (hM : c.SlowM M) :
    M.adjugate.map T = (M.map T).adjugate := by
  let M' : Mat3 s.toLaws.slowRing := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have e : M.adjugate = M'.adjugate.map (↑) :=
    (s.toLaws.slowRing.subtype.map_adjugate M').symm
  rw [e]
  exact s.pullHom.map_adjugate M'

theorem dt_pull {x} (hx : c.slow x) :
    c.dt (T x) = T (c.dt x) + ∑ i, v i * T (c.d i x) := by
  rw [s.der_pull _ s.dt_d s.dt_avg s.cont_dt hx]
  simp only [Cell.h, Function.comp_apply, s.dt_prim]

theorem dt_push (x) :
    c.dt (P x) = P (c.dt x) - ∑ i, c.d i (P (v i * x)) := by
  rw [s.der_push _ s.dt_d s.dt_avg s.cont_dt]
  simp only [Cell.h, Function.comp_apply, s.dt_prim]

theorem grad_pull {x} (hx : c.slow x) :
    grad c.d (T x) = (c.km v)ᵀ *ᵥ (T ∘ grad c.d x) := by
  rw [km, transpose_add, transpose_one, add_mulVec, one_mulVec]
  exact funext fun i => s.der_pull _ (s.dd i) (s.d_avg i) (s.cont_d i) hx

open Finset in
theorem push_d (j x) :
    P (c.d j x) = ∑ i, c.d i (P (c.km v i j * x)) := by
  have hz : (∑ i, c.d i (P ((1 : Mat3 A) i j * x))) = c.d j (P x) := by
    rw [sum_eq_single j, one_apply_eq, one_mul]
    · intro i _ h; rw [one_apply_ne h, zero_mul, push_zero, map_zero]
    · exact fun h => (h (mem_univ _)).elim
  simp only [km, Matrix.add_apply, add_mul, s.push_add, map_add, sum_add_distrib, hz]
  exact (eq_sub_iff_add_eq.mp (s.der_push _ (s.dd j) (s.d_avg j) (s.cont_d j) x)).symm

/-! ## Reading the residual

Notation here and below:

* `Y`: slow parent motion. `Z`: lift through the layer.
* `U`: velocity operator (rate). `J`: label Jacobian.
* `P`, `T`: push (to parent), pull (to child).
* `K`: Jacobian of the shift itself.
* `F`: deformation data (gradient and rate) for `Y`.
* `Frel` (later): similar but with velocity taken relative to a potential wind.
-/

theorem push_divergence (w) :
    P (divergence c.d w) = divergence c.d (P ∘ (K *ᵥ w)) := by
  simp only [divergence, s.push_sum, s.push_d, mulVec, dotProduct,
    Function.comp_apply, map_sum]
  exact Finset.sum_comm

/-- Push of det is constant in time, by the Piola identity. -/
theorem push_det : P (K).det = 1 := by
  have h : c.dt (K).det = divergence c.d ((K).adjugate *ᵥ v) := by
    rw [s.toLaws.dt_det, ← (s.toLaws.rows_km v).divergence_eq, divergence_trace]
    rfl
  apply s.toLaws.ext_time
  · rw [s.init_push, s.toLaws.init_det, s.avg_one, map_one]
  · rw [s.dt_push, h, s.push_divergence, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
      Derivation.map_one_eq_zero, sub_eq_zero]
    simp only [divergence, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_comm (K).det]

theorem push_one (hm : P ∘ v = 0) : P 1 = 1 := by
  have e (i) : P (v i) = 0 := congrFun hm i
  apply s.toLaws.ext_time
  · rw [s.init_push, map_one, s.avg_one]
  · simp only [s.dt_push, Derivation.map_one_eq_zero, push_zero, mul_one, e, map_zero,
      Finset.sum_const_zero, sub_zero]

theorem push_pull (hp : P 1 = 1) {x} (hs : c.slow x) : P (T x) = x := by
  simpa [hp] using s.module_left hs 1

/-- Gauge condition (`hm`) together with oscillatory cancellation
of the determinant *rate* gives exact volume. -/
theorem volume_test (hm : P ∘ v = 0) :
    c.slow (c.detRate v) ↔ det K = 1 := by
  constructor
  · intro h
    have hs : c.slow (det K) := by
      rw [s.toLaws.det_eq]
      exact s.toLaws.slow_one.add (s.toLaws.slow_prim h)
    refine sub_eq_zero.mp (s.inj (hs.sub s.toLaws.slow_one) ?_)
    rw [s.push_sub, s.push_det, s.push_one hm, sub_self]
  · intro h
    rw [← s.toLaws.dt_det, h]
    exact s.toLaws.slow_dt s.toLaws.slow_one

/-- Read (RD2),(RD3) in the residual. -/
theorem res_iff (F S m a) :
    c.res F S m (v, a) = 0 ↔ P ∘ v = 0 ∧ det K = 1 ∧
      c.avg a = 0 ∧ grad c.d a = c.osc ∘ c.pressure F S m v := by
  refine (s.toLaws.pack_zero_iff (fun i => s.slow_push (v i)) _ _ _).trans ?_
  exact and_congr_right (fun hm => and_congr (s.volume_test hm) Iff.rfl)

variable {Y} (hy : c.Slow Y)
include hy

local notation "Z" => c.lift Y v
local notation "F" => c.deform Y

theorem init_lift : c.init ∘ Z = c.init ∘ Y :=
  funext fun i => s.init_pull (hy i)

theorem atQ : c.atQ F v = (J Y).map T := by
  rw [Cell.atQ, s.toLaws.parent_deform hy]; rfl

theorem velocity_lift : U Z = T ∘ U Y + c.slip F v := by
  rw [slip, s.atQ hy]
  funext i
  simp only [velocity, lift, Pi.add_apply, Function.comp_apply, s.dt_pull (hy i),
    mulVec, dotProduct, map_apply, jacobian_apply, mul_comm (v _)]

theorem jacobian_lift : J Z = (J Y).map T * K := by
  ext i j
  change grad c.d (T (Y i)) j = _
  rw [s.grad_pull (hy i)]
  simp only [mulVec, dotProduct, transpose_apply, Function.comp_apply, grad, mul_apply,
    map_apply, jacobian_apply, mul_comm (K _ _)]

theorem det_lift : c.slow (det (J Y)) ∧ det (J Z) = T (det (J Y)) * det K := by
  let M : Mat3 s.toLaws.slowRing := Matrix.of fun i j => ⟨_, s.toLaws.slow_jacobian hy i j⟩
  have e : det (J Y) = ↑M.det := (s.toLaws.slowRing.subtype.map_det M).symm
  rw [e, s.jacobian_lift hy, det_mul]
  exact ⟨M.det.property, congrArg (· * det K) (s.pullHom.map_det M).symm⟩

theorem volume_lift (hv : c.Volume Y) : c.Volume Z ↔ det K = 1 := by
  rw [Volume, (s.det_lift hy).2, show det (J Y) = 1 from hv, c.pull_one, one_mul]

/-- Conversely, push the determinant identity to recover parent volume. -/
theorem volume_parent (hm : P ∘ v = 0) (hz : c.Volume Z) : c.Volume Y := by
  obtain ⟨hs, he⟩ := s.det_lift hy
  have h := s.module_left hs (det K)
  rw [← he, show det (J Z) = 1 from hz, s.push_one hm, s.push_det, mul_one] at h
  exact h.symm

theorem dt_atQ : ((J Y).map T).map c.dt = c.rateQ F v := by
  simp only [rateQ, s.toLaws.parent_deform hy]
  simp only [deform]
  rw [← s.toLaws.dt_jacobian]
  ext i j
  simp only [map_apply, s.dt_pull (s.toLaws.slow_jacobian hy i j), Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]

theorem deform_lift : c.deform Z = c.child F v := by
  rw [child, s.atQ hy, deform, ← s.toLaws.dt_jacobian, s.jacobian_lift hy, der_mulMat, s.dt_atQ hy,
    s.toLaws.dt_km]

theorem bridge_eq : Z - Y = (J Y).map (c.bridge H) *ᵥ H := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact funext fun i => s.pull_bridge (hy i)

theorem displ_lift : (Z - Y, U Z - U Y) = c.displ F v := by
  rw [s.velocity_lift hy, add_comm, add_sub_assoc, ← lift,
    s.bridge_eq hy, s.bridge_eq (s.toLaws.slow_velocity hy)]
  simp only [displ, s.toLaws.parent_deform hy]
  rfl

omit hy in
theorem push_add_vec (u w : Vec A) : P ∘ (u + w) = P ∘ u + P ∘ w :=
  funext fun _ => s.push_add _ _

/-- The gauge condition means the lift has prescribed mean velocity. -/
theorem push_velocity (hm : P ∘ v = 0) : P ∘ U Z = U Y := by
  have e : P ∘ T ∘ U Y = U Y :=
    funext fun i => s.push_pull (s.push_one hm) (s.toLaws.slow_velocity hy i)
  rw [s.velocity_lift hy, s.push_add_vec, e, slip, s.atQ hy,
    s.push_mulVec (s.toLaws.slow_jacobian hy), hm, mulVec_zero, add_zero]

section Pushing

/-! ## Pushing the curl -/

variable (hk : det (c.km v) = 1)
include hk

/-- Divergence (physical, not label) intertwines when the shift is isochoric. -/
theorem push_div (w) :
    P (divergence (phys c.d (J Z)) w) = divergence (phys c.d (J Y)) (P ∘ w) := by
  rw [(jacobian_rows s.dd _).divergence_eq, (jacobian_rows s.dd Y).divergence_eq,
    s.push_divergence, s.jacobian_lift hy, mulVec_mulVec,
    adjugate_mul_distrib, ← mul_assoc, mul_adj_cancel hk, one_mul,
    ← s.pull_adj (s.toLaws.slow_jacobian hy),
    s.push_mulVec (s.toLaws.slow_adj (s.toLaws.slow_jacobian hy))]

theorem push_stress (S) :
    P ∘ div c.d (J Z) S = div c.d (J Y) (S.map P) := by
  funext i
  rw [Function.comp_apply, div_apply, div_apply]
  exact s.push_div hy hk _

theorem push_phys (i x) :
    P (phys c.d (J Z) i x) = phys c.d (J Y) i (P x) := by
  rw [phys_single, s.push_div hy hk, phys_single]
  refine congrArg _ (funext fun j => ?_)
  rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
  split
  · rfl
  · exact c.push_zero _

theorem push_curl (w) :
    P ∘ curl (phys c.d (J Z)) w = curl (phys c.d (J Y)) (P ∘ w) := by
  funext i
  simp only [curl_apply, Function.comp_apply, s.push_sub, s.push_phys hy hk]

omit hk in
theorem push_jacobian (w) :
    P ∘ (J Z *ᵥ w) = J Y *ᵥ (P ∘ (K *ᵥ w)) := by
  rw [s.jacobian_lift hy, ← mulVec_mulVec, s.push_mulVec (s.toLaws.slow_jacobian hy)]

variable (hv : c.Volume Y) (hm : c.push (c.h v) ∘ v = 0)
include hv hm

omit hk in
/-- Pushing the material acceleration picks up precisely the divergence
of the covariance. -/
theorem push_accel :
    P ∘ c.dt ∘ U Z = c.dt ∘ U Y +
      div c.d (J Y) ((vecMulVec (c.slip F v) (c.slip F v)).map P) := by
  let w := c.slip F v
  funext i
  have cov : (vecMulVec w w).map P i = J Y *ᵥ (P ∘ (w i • v)) := by
    change P ∘ (w i • w) = _
    have e : w = (J Y).map T *ᵥ v := by rw [← s.atQ hy]; rfl
    rw [e, ← mulVec_smul, s.push_mulVec (s.toLaws.slow_jacobian hy)]
  have flux : P ∘ (w i • v) = fun j => P (v j * U Z i) := by
    rw [s.velocity_lift hy]
    funext j
    rw [mul_comm (v j), Pi.add_apply, Function.comp_apply, add_mul, s.push_add,
      Function.comp_apply, s.module_left (s.toLaws.slow_velocity hy i),
      show P (v j) = 0 from congrFun hm j, mul_zero, zero_add]
    rfl
  rw [Pi.add_apply, div_apply, (jacobian_rows s.dd _).divergence_eq, cov, flux,
    adj_mulVec_cancel hv]
  rw [← s.push_velocity hy hm]
  simp only [Function.comp_apply, s.dt_push, divergence, sub_add_cancel]

omit hy hk hm in
theorem push_input (r) :
    P ∘ c.input Z r = c.input Y (c.source Y v r) := by
  have e : c.dt ∘ c.avg ∘ c.init ∘ r = 0 := by
    funext i
    simp only [Function.comp_apply, s.dt_avg _, s.toLaws.dt_init, map_zero, Pi.zero_apply]
  rw [source, input, input, post_add, e, zero_add, s.toLaws.dt_prim_vec, mulVec_mulVec,
    ← transpose_mul, mul_adj_cancel hv, transpose_one, one_mulVec]

theorem push_dyn (S r) :
    P ∘ c.dyn Z S r = c.dyn Y (c.stress F S v) (c.source Y v r) := by
  have sub (u w : Vec A) : P ∘ (u - w) = P ∘ u - P ∘ w :=
    funext fun _ => s.push_sub _ _
  rw [dyn, dyn, sub, s.push_add_vec, s.push_accel hy hv hm, s.push_stress hy hk,
    s.push_input hv, stress, Matrix.map_add _ s.push_add, div_stress_add, add_assoc]
  rw [add_comm (div _ _ ((vecMulVec _ _).map _))]

/-- The central identity for momentum transfer: push the physical
curl in `dyn_curl`. -/
theorem defect_rate (S r) :
    (c.dt ∘ c.defect Y (c.stress F S v) (c.source Y v r)) =
      P ∘ (K *ᵥ (c.dt ∘ c.defect Z S r)) := by
  have hinv : Function.LeftInverse (mulVec (J Y).adjugate) (mulVec (J Y)) :=
    adj_mulVec_cancel hv
  apply hinv.injective
  rw [← s.toLaws.dyn_curl hv, ← s.push_jacobian hy, ← s.toLaws.dyn_curl
    ((s.volume_lift hy hv).mpr hk),
    s.push_curl hy hk, s.push_dyn hy hk hv hm]

omit hk hv in
theorem init_alpha : c.avg ∘ c.init ∘ c.alpha Z = c.init ∘ c.alpha Y := by
  have map_alpha (W) : c.init ∘ c.alpha W = (J (c.init ∘ W))ᵀ *ᵥ (c.init ∘ U W) := by
    rw [← jacobian_map _ s.toLaws.init_d, ← transpose_map]
    exact funext (c.init.map_mulVec _ _)
  have slow : c.SlowM (J (c.init ∘ Y)) :=
    s.toLaws.slow_jacobian (fun i => s.toLaws.slow_init (hy i))
  rw [map_alpha, map_alpha, s.init_lift hy, ← s.push_velocity hy hm]
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, transpose_apply,
    s.toLaws.avg_mul_left (slow _ _), s.init_push]

omit hy hk hv hm in
theorem init_source (r) :
    c.init ∘ c.source Y v r = c.avg ∘ c.init ∘ r := by
  rw [source, post_add, s.toLaws.init_prim_vec, add_zero]
  funext i
  simp only [Function.comp_apply, s.toLaws.init_avg _, s.toLaws.init_init]

omit hk hv in
theorem defect_init (S r) :
    c.init ∘ c.defect Y (c.stress F S v) (c.source Y v r) =
      c.avg ∘ c.init ∘ c.defect Z S r := by
  rw [s.toLaws.init_defect, s.toLaws.init_defect, s.init_source, curl_map _
    (fun i => (s.d_avg i).symm) (map_sub _), post_sub, s.init_alpha hy hm]

/-- Transfer theorem (isochoric case, with gauge condition). In
particular child momentum implies parent momentum. The returned source
`source` accommodates time-dependent forcing. -/
theorem momentum_iff (S r) :
    c.Momentum Z S r ↔
      c.Momentum Y (c.stress F S v) (c.source Y v r) ∧ c.Slow (c.defect Z S r) := by
  change c.defect Z S r = 0 ↔ c.defect Y (c.stress F S v) (c.source Y v r) = 0 ∧ _
  have ht := s.defect_rate hy hk hv hm S r
  have hi := s.defect_init hy hm S r
  constructor
  · intro hz
    refine ⟨s.toLaws.ext_zero ?_ ?_, hz.symm ▸ (fun _ => c.slow_zero)⟩
    · rw [hi, hz, post_zero, post_zero]
    · rw [ht, hz, post_zero, mulVec_zero]
      exact funext fun _ => c.push_zero _
  · rintro ⟨hz, hs⟩
    refine s.toLaws.ext_zero ?_ (s.vecInj (fun i => s.toLaws.slow_dt (hs i)) ?_)
    · have e : c.avg ∘ c.init ∘ c.defect Z S r = c.init ∘ c.defect Z S r :=
        funext fun i => s.toLaws.slow_init (hs i)
      rw [← e, ← hi, hz, post_zero]
    · rw [← ht, hz, post_zero]

omit hy hk hv hm in
theorem static_source {r m} (hr : c.Slow r) (ham : c.avg ∘ m = 0)
    (htr : c.dt ∘ r = 0) (htm : c.dt ∘ m = 0) :
    c.source Y v (r + m) = r := by
  have ht : c.dt ∘ (r + m) = 0 := by rw [post_add, htr, htm, add_zero]
  have hi : c.init ∘ (r + m) = r + m :=
    funext fun i => s.toLaws.init_of_dt (congrFun ht i)
  have h : P ∘ (0 : Vec A) = 0 := funext fun _ => c.push_zero _
  rw [source, ht, mulVec_zero, h, mulVec_zero, post_zero, add_zero, hi, post_add, ham, add_zero]
  exact funext hr

end Pushing

/-! ## Detecting the oscillatory momentum defect -/

section Relative

variable {wind} (hp : c.Slow wind) {B : Mat3 A}

local notation "Q" => c.lift wind v
local notation "Frel" => c.relative Y wind

omit hy in
theorem pull_mat_mul {M N} (hm : c.SlowM M) (hn : c.SlowM N) :
    (M * N).map T = M.map T * N.map T :=
  Matrix.ext fun i j => congrFun (s.pull_mulVec hm (hn.transpose j)) i

include hp

theorem potential (hb : c.SlowM B) (h : c.Potential Y wind B) :
    c.Potential Z Q (B.map T) where
  symm := by rw [← transpose_map, h.symm]
  grad := by
    rw [s.jacobian_lift hp, h.grad, s.pull_mat_mul hb (s.toLaws.slow_jacobian hy),
      mul_assoc, s.jacobian_lift hy]

theorem parent_rel : c.parent Frel = Frel :=
  Prod.ext (Matrix.ext (s.toLaws.slow_jacobian hy)) (Matrix.ext
    (s.toLaws.slow_jacobian ((s.toLaws.slow_velocity hy).sub hp)))

theorem displ_rel : (Z - Y, (U Z - Q) - (U Y - wind)) = c.displ Frel v := by
  simp only [displ, s.parent_rel hy hp]
  have sub : T ∘ (U Y - wind) = T ∘ U Y - T ∘ wind :=
    funext fun i => s.pull_sub (s.toLaws.slow_velocity hy i) (hp i)
  refine Prod.ext (s.bridge_eq hy) ?_
  change (U Z - Q) - (U Y - wind) = c.slip (c.deform Y) v + (J (U Y - wind)).map _ *ᵥ H
  rw [← s.bridge_eq ((s.toLaws.slow_velocity hy).sub hp), s.velocity_lift hy]
  unfold lift
  rw [sub]
  abel

theorem rateQ_rel :
    c.rateQ Frel v = c.rateQ (c.deform Y) v - (J wind).map T := by
  have sub : (J (U Y) - J wind).map T = (J (U Y)).map T - (J wind).map T :=
    Matrix.ext fun i j => s.pull_sub
      (s.toLaws.slow_jacobian (s.toLaws.slow_velocity hy) i j) (s.toLaws.slow_jacobian hp i j)
  simp only [rateQ, s.parent_rel hy hp, s.toLaws.parent_deform hy]
  simp only [relative, deform, jacobian_sub, sub]
  abel

theorem jacobian_rel : c.relative Z Q = c.child Frel v := by
  have e₁ := congrArg Prod.fst (s.deform_lift hy)
  refine Prod.ext e₁ ?_
  have e := congrArg Prod.snd (s.deform_lift hy)
  change J (U Z) = c.rateQ (c.deform Y) v * _ + c.atQ Frel v * _ at e
  change J (U Z - Q) = c.rateQ Frel v * _ + _
  rw [jacobian_sub, e, s.jacobian_lift hp, s.rateQ_rel hy hp, sub_mul]
  abel

variable (hb : c.SlowM B) (h : c.Potential Y wind B)
include hb h

/-- Relative increment agrees with pullback momentum difference,
modulo a closed form. -/
theorem curl_inc_rel : curl c.d (c.inc Frel v) = curl c.d (c.alpha Z - c.alpha Y) := by
  have exact_half (a) : curl c.d ((1 / 2 : ℚ) • grad c.d a) = 0 := by
    have e : (1 / 2 : ℚ) • grad c.d a = grad c.d ((1 / 2 : ℚ) • a) :=
      funext fun _ => (map_rat_smul ..).symm
    rw [e, curl_grad s.dd]
  simp only [inc, s.parent_rel hy hp, ← s.displ_rel hy hp, ← s.jacobian_rel hy hp]
  rw [curl_sub, exact_half, sub_zero]
  have e := grad_dot c.d (U Y - wind) (Z - Y)
  have e' : (J Z)ᵀ *ᵥ ((U Z - Q) - (U Y - wind)) - (J (U Y - wind))ᵀ *ᵥ (Z - Y) =
      ((J Z)ᵀ *ᵥ (U Z - Q) - (J Y)ᵀ *ᵥ (U Y - wind)) -
        grad c.d ((U Y - wind) ⬝ᵥ (Z - Y)) := by
    rw [e, jacobian_sub c.d Z, transpose_sub, sub_mulVec, mulVec_sub]
    abel
  simp only [relative]
  rw [e', curl_sub, curl_grad s.dd, sub_zero]
  simp only [mulVec_sub, curl_sub, (s.potential hy hp hb h).closed s.toLaws,
    h.closed s.toLaws, sub_zero, alpha]

/-- Closedness of the pressure oscillation amounts to slowness
of the momentum defect. -/
theorem pressure_rel_iff {r m} (hm : c.Slow (r - m)) (S) :
    curl c.d (c.osc ∘ c.pressure Frel S m v) = 0 ↔ c.Slow (c.defect Z S r) := by
  let u := r - m - c.alpha Y
  have e : curl c.d (c.pressure Frel S m v) = c.defect Z S r + curl c.d u := by
    rw [pressure, ← s.jacobian_rel hy hp, curl_add, curl_sub, s.curl_inc_rel hy hp hb h]
    simp only [defect, curl_sub, curl_add, u, relative]
    abel
  have hz := (c.osc_zero_iff u).mpr (hm.sub (s.toLaws.slow_alpha hy))
  have add (x y : Vec A) : c.osc ∘ (x + y) = c.osc ∘ x + c.osc ∘ y :=
    funext fun _ => c.osc_add _ _
  rw [← s.toLaws.osc_curl, e, add, s.toLaws.osc_curl, hz, curl_zero, add_zero, osc_zero_iff]

variable {m r f : Vec A}

omit hy hp hb h in
theorem forced_source (hz : c.Volume Z) (hr : c.Slow r) (hi : c.init ∘ r = r)
    (hm : c.avg ∘ c.init ∘ m = 0) (hd : m = c.init ∘ m + c.integral Z f) :
    c.source Y v (r + m) = r + c.integral Y (c.push H ∘ f) := by
  have ht (w : Vec A) : c.dt ∘ c.init ∘ w = 0 :=
    funext fun _ => s.toLaws.dt_init _
  have d : c.dt ∘ (r + m) = (J Z)ᵀ *ᵥ f := by
    rw [← hi, hd, post_add, post_add, ht, ht, integral, s.toLaws.dt_prim_vec, zero_add, zero_add]
  rw [source, post_add, hi, post_add, hm, add_zero, show c.avg ∘ r = r from funext hr,
    d, mulVec_mulVec, ← transpose_mul, mul_adj_cancel hz, transpose_one, one_mulVec]
  rfl

/-- Form of forward transfer used in solving over a potential background.
Here `wind` is subtracted when forming the rate part of the deformation
data (`Frel`). `m` includes dynamic forcing on the child. -/
theorem transfer_rel {S a} (hv : c.Volume Y) (he : c.res Frel S m (v, a) = 0)
    (hr : c.Slow r) (hi : c.init ∘ r = r)
    (hm : c.avg ∘ c.init ∘ m = 0) (hd : m = c.init ∘ m + c.integral Z f) :
    c.Forced Y (c.stress Frel S v) r (c.push H ∘ f) ↔ c.Forced Z S (r + c.init ∘ m) f := by
  obtain ⟨hu, hk, -, hg⟩ := (s.res_iff ..).mp he
  have hz := (s.volume_lift hy hv).mpr hk
  have hs : c.Slow (r + m - m) := by rwa [add_sub_cancel_right]
  rw [Forced, Forced, add_assoc, ← hd, s.momentum_iff hy hk hv hu, s.forced_source hz hr hi hm hd,
    ← s.pressure_rel_iff hy hp hb h hs, ← hg, curl_grad s.dd, and_iff_left rfl]
  rfl

end Relative

theorem pressure_iff {r m} (h : c.Slow (r - m)) (S) :
    curl c.d (c.osc ∘ c.pressure F S m v) = 0 ↔ c.Slow (c.defect Z S r) := by
  have e : c.relative Y 0 = F := by rw [relative, sub_zero]; rfl
  have pot : c.Potential Y 0 0 :=
    ⟨transpose_zero, by rw [jacobian_zero, zero_mul]⟩
  rw [← e]
  exact s.pressure_rel_iff hy (fun _ => c.slow_zero) (fun _ _ => c.slow_zero) pot h S

/-- Return to the parent (static). No homotopy hypothesis: we return
the curl condition, and the client can integrate for pressure with
a localized homotopy. -/
theorem static_backward {S r m} (hv : c.Volume Y) (hz : c.Volume Z)
    (hm : P ∘ v = 0)
    (hr : c.Slow r) (ham : c.avg ∘ m = 0) (htr : c.dt ∘ r = 0) (htm : c.dt ∘ m = 0)
    (hmom : c.Momentum Z S (r + m)) :
    c.Momentum Y (c.stress F S v) r ∧
    curl c.d (c.osc ∘ c.pressure F S m v) = 0 := by
  have hk := (s.volume_lift hy hv).mp hz
  have hs : c.Slow (r + m - m) := by rwa [add_sub_cancel_right]
  rwa [s.momentum_iff hy hk hv hm, s.static_source hr ham htr htm,
    ← s.pressure_iff hy hs] at hmom

omit hy in
/-- Return to the parent (general, including a dynamic source);
recover residual via oscillatory exactness. -/
theorem backward {S r} (he : c.Exact) (hy : c.Slow Y) (hv : c.Volume Y) (hz : c.Volume Z)
    (hm : P ∘ v = 0) (hmom : c.Momentum Z S r) :
    c.Momentum Y (c.stress F S v) (c.source Y v r) ∧
    ∃ a, c.res F S r (v, a) = 0 := by
  have hk := (s.volume_lift hy hv).mp hz
  obtain ⟨hp, hs⟩ := (s.momentum_iff hy hk hv hm S r).mp hmom
  have hr : c.Slow (r - r) := by rw [sub_self]; exact fun _ => c.slow_zero
  obtain ⟨a, ha, ha'⟩ := he (funext fun _ => s.toLaws.avg_osc _)
    ((s.pressure_iff hy hr S).mpr hs)
  exact ⟨hp, a, (s.res_iff ..).mpr ⟨hm, hk, ha, ha'⟩⟩

end Shift
end Cell
end GaugeSpace.DifferentialLayer

end

end OAI.Analysis.AsymptoticField
