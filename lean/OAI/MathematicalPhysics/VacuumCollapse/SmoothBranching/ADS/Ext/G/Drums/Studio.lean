module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Ground
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Studios

Empty-space ambient frame. Calculation setup for Drums: a studio on a
family of discs (`Site`) records the kit and fields on those discs.
Here we translate the reduction operators to tensors of fields,
set up their polynomial calculus, expand the principal part,
and check skew symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped TensorLinear

open ZoomCalc AxK Cal Site
open scoped Matrix Accounting

variable [Zoom] {S : Site}

/-! ## Ambient frame

Use the constant bundle of rank 5, signature (--+++). We also include
a sixth, positive, component as needed (to the ambient vector X we
adjoin Ω, etc.); we set up:

* X, null in that larger space;
* Eᵢ (augmented by qᵢ), given by the ambient covariant derivative with the empty connection P;
* U (augmented by σ), completing the null frame.

We use component notation for a transparent calculation,
with a shorthand `ip[b;u,v]` for the inner product in the 5 slots.
-/

namespace Ground

def T (_ : Ground S) (a : i5) : S.R := δ[a,0]
def H (_ : Ground S) (a : i5) : S.R := δ[a,1]
def L (_ : Ground S) (l : i3) (a : i5) : S.R := δ[a,l.succ.succ]

variable (b : Ground S)

def η (a c) := δ[a,c] - 2 * (b.T a * b.T c + b.H a * b.H c)

end Ground

namespace Site

scoped macro "ip[" b:term ";" x:term "," y:term "]" : term =>
  `(∑ a, ∑ c, $x a * (($b).η a c * $y c))

end Site

namespace Ground

variable (b : Ground S)

theorem ev_η (p : S.Point) (a c) : p.ev (b.η a c) = Drum.form a c := by
  reading [η, T, H, Drum.form, Matrix.diagonal_apply]
  fin_cases a <;> simp [eq_comm (a := c)] <;> split <;> norm_num

theorem euclid_TT : ∑ a, b.T a * b.T a = 1 := by
  simp [T]

theorem euclid_HT : ∑ a, b.H a * b.T a = 0 := by
  simp [H, T]

theorem euclid_HH : ∑ a, b.H a * b.H a = 1 := by
  simp [H]

omit [Zoom] in
private theorem ne₀ (l : i3) : (0:i5) ≠ l.succ.succ := by fin_cases l <;> decide

omit [Zoom] in
private theorem ne₁ (l : i3) : (1:i5) ≠ l.succ.succ := by fin_cases l <;> decide

omit [Zoom] in
private theorem fiveCases (P : i5 → Prop) (ht : P 0) (hh : P 1) (hl : ∀ l : i3, P l.succ.succ)
    (a) : P a :=
  Fin.cases ht (Fin.cases hh hl) a

theorem euclid_LT (l) : ∑ a, b.L l a * b.T a = 0 := by
  simp [L, T, ne₀]

theorem euclid_LH (l) : ∑ a, b.L l a * b.H a = 0 := by
  simp [L, H, ne₁]

theorem euclid_LL (l m) : ∑ a, b.L l a * b.L m a = δ[l,m] := by
  simp [L]
  simp only [eq_comm]

theorem η_sym (a c) : b.η a c = b.η c a := by
  tensor_linear over ℚ unfolding [η]

theorem η_T (a) : ∑ c, b.η a c * b.T c = -b.T a := by
  tensor_linear over ℚ unfolding [η] [b.euclid_TT, b.euclid_HT]

theorem η_H (a) : ∑ c, b.η a c * b.H c = -b.H a := by
  tensor_linear over ℚ unfolding [η] [b.euclid_HT, b.euclid_HH]

theorem η_L (l a) : ∑ c, b.η a c * b.L l c = b.L l a := by
  tensor_linear over ℚ unfolding [η] [b.euclid_LT, b.euclid_LH]

theorem η_η (a c) : ∑ d, b.η a d * b.η c d = δ[a,c] := by
  conv_lhs => enter [2, d, 2]; unfold η
  tensor_linear over ℚ [b.η_T, b.η_H, formula% b.η]

def drift (a c) :=
  b.rate * (b.H a * b.T c - b.T a * b.H c) +
    ∑ l, ∑ m, b.turn l m * b.L l a * b.L m c

def P (i a c) := b.clock i * b.drift a c

theorem P_skew (i a c) : ∑ d, b.η a d * b.P i d c = -∑ d, b.η c d * b.P i d a := by
  tensor_linear over ℚ unfolding [P, drift] [b.η_T, b.η_H, b.η_L, b.turn_skew]

theorem P_flat (i j a c) : ∑ d, b.P i a d * b.P j d c = ∑ d, b.P j a d * b.P i d c := by
  tensor_linear over ℚ unfolding [P]

theorem P_T (i a) : ∑ c, b.P i a c * b.T c = b.time i * b.H a := by
  tensor_linear over ℚ unfolding [P, drift, time] [b.euclid_TT, b.euclid_HT, b.euclid_LT]

theorem P_L (i l a) : ∑ c, b.P i a c * b.L l c = b.clock i * ∑ m, b.turn m l * b.L m a := by
  tensor_linear over ℚ unfolding [P, drift] [b.euclid_LL, b.euclid_LH, b.euclid_LT]

theorem ev_drift (p : S.Point) (a c) : p.ev (b.drift a c) = (b.d p.obj).drift a c := by
  reading [drift, L, T, H, b.ev_rate, b.ev_turn]
  induction a using fiveCases <;> induction c using fiveCases <;>
    simp [ne₀, ne₁, Ne.symm (ne₁ _), Drum.drift] <;> rfl

theorem ev_P (p : S.Point) (i a c) :
    p.ev (b.P i a c) = (b.d p.obj).primer i a c := by
  reading [P, b.ev_clock, b.ev_drift, Drum.primer]

def radial5 (a) := ∑ l, b.N l * b.L l a
def angle5 (i a) := ∑ l, b.angle l i * b.L l a
def X (a) := b.T a + b.sn * b.radial5 a

def E (i a) :=
  b.time i * b.H a + b.Ω * b.radial i * b.radial5 a + b.sn * b.angle5 i a

def q (i) := -b.sn * b.radial i
def U (a) := -b.T a + ½ * b.X a
def σ := ½ * b.Ω

theorem ev_X (p : S.Point) (a) : p.ev (b.X a) = Drum.X p.x a := by
  reading [X, T, radial5, L, b.ev_sn, b.ev_N]
  induction a using fiveCases <;> simp [Drum.X, ne₀, ne₁]
  rfl

theorem TT : ip[b; b.T, b.T] = -1 := by
  tensor_linear over ℚ [b.η_T, b.euclid_TT]

theorem XT : ip[b; b.X, b.T] = -1 := by
  tensor_linear over ℚ unfolding [X, radial5] [b.η_T, b.euclid_TT, b.euclid_LT]

theorem XL (l) : ip[b; b.X, b.L l] = b.sn * b.N l := by
  tensor_linear over ℚ unfolding [X, radial5] [b.η_L, b.euclid_LT, b.euclid_LL]

theorem ET (i) : ip[b; b.E i, b.T] = 0 := by
  tensor_linear over ℚ unfolding [E, radial5, angle5] [b.η_T, b.euclid_HT, b.euclid_LT]

theorem EH (i) : ip[b; b.E i, b.H] = -b.time i := by
  tensor_linear over ℚ unfolding [E, radial5, angle5] [b.η_H, b.euclid_HH, b.euclid_LH]

theorem EL (i l) : ip[b; b.E i, b.L l] = b.Ω * b.radial i * b.N l + b.sn * b.angle l i := by
  tensor_linear over ℚ unfolding [E, radial5, angle5] [b.η_L, b.euclid_LH, b.euclid_LL]

theorem XX : ip[b; b.X, b.X] + b.Ω * b.Ω = 0 := by
  tensor_linear over ℚ [b.XT, b.XL, b.N_N, b.sn_sq, formula% b.X, formula% b.radial5]

theorem UU : ip[b; b.U, b.U] + b.σ * b.σ = 0 := by
  tensor_linear over ℚ unfolding [U, σ] [b.TT, b.XT, b.η_sym, b.XX]

theorem XU : ip[b; b.X, b.U] + b.Ω * b.σ = 1 := by
  tensor_linear over ℚ unfolding [U, σ] [b.XT, b.XX]

theorem EX (i) : ip[b; b.E i, b.X] + b.q i * b.Ω = 0 := by
  tensor_linear over ℚ unfolding [X, radial5, q] [b.ET, b.EL, b.N_N, b.angle_N]

theorem EU (i) : ip[b; b.E i, b.U] + b.q i * b.σ = 0 := by
  tensor_linear over ℚ unfolding [U, σ] [b.ET, b.EX]

theorem EE (i j) : ip[b; b.E i, b.E j] + b.q i * b.q j = b.blank i j := by
  tensor_linear over ℚ unfolding [blank, angular, q]
    [b.EH, b.EL, b.N_N, b.angle_N, formula% b.E, formula% b.radial5, formula% b.angle5,
      b.sn_sq => [1]]

theorem En (a) : ∑ i, b.E i a * b.n i = -b.Ω * b.radial5 a := by
  tensor_linear over ℚ unfolding [E, n, angle5] [b.time_radial, b.radial_radial, b.angle_radial]

def depth : S.R := S.lift (fun _ => z)
  (fun o => (Hol.const _).sub (b.round o).radius)

theorem ev_depth (p : S.Point) : p.ev b.depth = z p.x := ev_lift ..

section
variable [ArcTheory]

theorem d_T (i a) : ∂[i] (b.T a) = 0 := diff_delta ..
theorem d_H (i a) : ∂[i] (b.H a) = 0 := diff_delta ..
theorem d_L (i l a) : ∂[i] (b.L l a) = 0 := diff_delta ..

theorem d_η (i a c) : ∂[i] (b.η a c) = 0 := by
  simp [η, diff_sub, diff_delta, diff_mul, diff_ofNat, diff_add, b.d_T, b.d_H]

theorem d_P (i j a c) : ∂[i] (b.P j a c) = 0 := by
  simp [P, drift, diff_mul, diff_add, diff_sub, diff_sum, b.d_clock,
    b.d_rate, b.d_H, b.d_T, b.d_turn, b.d_L]

theorem conn_radial5 (i a) :
    ∂[i] (b.radial5 a) + ∑ c, b.P i a c * b.radial5 c = b.angle5 i a := by
  tensor_linear over ℚ unfolding [angle5]
    [dd% formula% b.radial5, formula% b.radial5, b.d_N, b.d_L, b.P_L]

theorem d_X (i a) :
    ∂[i] (b.X a) = b.E i a - ∑ c, b.P i a c * b.X c := by
  tensor_linear over ℚ unfolding [E]
    [dd% formula% b.X, b.d_T, b.d_sn, b.conn_radial5, formula% b.X, b.P_T]

theorem conn_U (i a) :
    ∂[i] (b.U a) + ∑ c, b.P i a c * b.U c = ½ * b.E i a - b.time i * b.H a := by
  tensor_linear over ℚ [dd% formula% b.U, b.d_T, b.d_X, formula% b.U, b.P_T]

theorem q_eq (i) : ∂[i] b.Ω = b.q i := b.d_Ω i

theorem ev_q (p : S.Point) (i) : p.ev (b.q i) = D i omega p.x := by
  rw [← b.q_eq]
  exact ev_diff0 (fun _ => omega) b.ev_Ω ..

theorem d_depth (i) : ∂[i] b.depth = b.n i := by
  have h (p : S.Point) : p.ev (b.depth + b.r) = K.pi / 2 := by
    rw [map_add, b.ev_depth, b.ev_r, z, sub_add_cancel]
  have e : ∂[i] (b.depth + b.r) = 0 := Site.ext fun p =>
    (ev_diff0 (fun _ _ => K.pi / 2) h p i).trans ((difZ_const ..).trans p.zero.symm)
  rw [diff_add, b.d_r] at e
  exact eq_neg_of_add_eq_zero_left e

end

theorem fixed_T (a) : b.fixed.cost 0 (b.T a) := by
  unfold T
  billing

theorem fixed_H (a) : b.fixed.cost 0 (b.H a) := by
  unfold H
  billing

theorem fixed_L (l a) : b.fixed.cost 0 (b.L l a) := by
  unfold L
  billing

theorem fixed_η (a c) : b.fixed.cost 0 (b.η a c) := by
  unfold η
  billing [b.fixed_T, b.fixed_H]

theorem fixed_drift (a c) : b.fixed.cost 0 (b.drift a c) := by
  unfold drift
  billing [b.fixed_rate, b.fixed_H, b.fixed_T, b.fixed_turn, b.fixed_L]

theorem fixed_P (i a c) : b.fixed.cost 0 (b.P i a c) := by
  unfold P
  billing [b.fixed_clock, b.fixed_drift]

theorem fixed_radial5 (a) : b.fixed.cost 0 (b.radial5 a) := by
  unfold radial5
  billing [b.fixed_N, b.fixed_L]

theorem fixed_angle5 (i a) : b.fixed.cost 0 (b.angle5 i a) := by
  unfold angle5
  billing [b.fixed_angle, b.fixed_L]

theorem fixed_X (a) : b.fixed.cost 0 (b.X a) := by
  unfold X
  billing [b.fixed_T, b.fixed_sn, b.fixed_radial5]

theorem fixed_E (i a) : b.fixed.cost 0 (b.E i a) := by
  unfold E
  billing [b.fixed_time, b.fixed_H, b.fixed_Ω, b.fixed_radial, b.fixed_radial5,
    b.fixed_sn, b.fixed_angle5]

theorem fixed_q (i) : b.fixed.cost 0 (b.q i) := by
  unfold q
  billing [b.fixed_sn, b.fixed_radial]

theorem fixed_U (a) : b.fixed.cost 0 (b.U a) := by
  unfold U
  billing [b.fixed_T, b.fixed_X]

theorem fixed_σ : b.fixed.cost 0 b.σ := by
  unfold σ
  billing [b.fixed_Ω]

/-! ### Changing the connection -/

def frame (A : i4 → i5 → i5 → S.R) (i a) := b.E i a + ∑ c, A i a c * b.X c

def metric (A) (i j) := ip[b; b.frame A i, b.frame A j] + b.q i * b.q j

theorem frame_zero (i a) : b.frame 0 i a = b.E i a := by simp [frame]

theorem metric_zero (i j) : b.metric 0 i j = b.blank i j := by
  simp only [metric, b.frame_zero]; exact b.EE i j

section
variable [ArcTheory] (p : S.Point)

theorem ev_frame {A} {m : Paint K} (h : ∀ i a c, p.ev (A i a c) = m i a c) (i a) :
    p.ev (b.frame A i a) = (b.d p.obj).coframe p.x m i a := by
  rw [frame, eq_add_of_sub_eq (b.d_X i a).symm]
  reading [ev_diff1 (fun _ => Drum.X) b.ev_X, b.ev_X, b.ev_P, h, Drum.coframe,
    add_mul, Finset.sum_add_distrib, add_assoc]

theorem ev_E (i a) :
    p.ev (b.E i a) = (b.d p.obj).coframe p.x 0 i a := by
  rw [← b.frame_zero]
  exact b.ev_frame p (fun _ _ _ => map_zero _) ..

theorem ev_metric {A} {m : Paint K} (h : ∀ i a c, p.ev (A i a c) = m i a c) (i j) :
    p.ev (b.metric A i j) = (b.d p.obj).fabricAt p.x m i j := by
  reading [metric, b.ev_frame p h, b.ev_η, b.ev_q, Drum.fabricAt, Drum.pair, Finset.mul_sum]

theorem fabric_zero :
    (b.d p.obj).fabricAt p.x 0 = (b.d p.obj).blank p.x := by
  ext i j
  rw [← b.ev_blank, ← b.metric_zero,
      b.ev_metric p (A := 0) (m := 0) (fun _ _ _ => map_zero _)]

end

end Ground

/-! ## Dynamic fields

A studio extends a ground (empty frame on a site) with kit fields:
paint and dye are the disc-dependent functions as in the reduction
contract, represented by A and ink in the ring, respectively.
We also have the inverse metric u. Studios require regularity, but
not skew symmetry of A (that is `Skilled`).
-/

/-- Data of a family of regular kits on a site -/
structure Studio (S : Site) extends Ground S where
  paint : S.Obj → KV 4 → Paint K
  dye : S.Obj → KV 4 → Sq 5 K
  A : i4 → i5 → i5 → S.R
  ink : i5 → i5 → S.R
  u : i4 → i4 → S.R
  paint_eq (p : S.Point) (i a c) : p.ev (A i a c) = paint p.obj p.x i a c
  dye_eq (p : S.Point) (a c) : p.ev (ink a c) = dye p.obj p.x a c
  mul (i j) : ∑ k, toGround.metric A i k * u j k = δ[i,j]

def Ground.clear (b : Ground S) : Studio S where
  toGround := b
  paint := 0
  dye := 0
  A := 0
  ink := 0
  u := b.inv
  paint_eq _ _ _ _ := map_zero _
  dye_eq _ _ _ := map_zero _
  mul i j := by simp only [b.metric_zero]; exact b.blank_inv i j

namespace Studio

variable (s : Studio S)

def kit (o : S.Obj) : Kit := ⟨s.d o, s.dye o, s.paint o⟩

def e := s.frame s.A
def g := s.metric s.A

def conn (i a c) := s.P i a c + s.A i a c

theorem e_eq (i a) : s.e i a = s.E i a + ∑ c, s.A i a c * s.X c := rfl

theorem g_eq (i j) : s.g i j = ip[s; s.e i, s.e j] + s.q i * s.q j := rfl

theorem g_sym (i j) : s.g i j = s.g j i := by
  tensor_linear over ℚ [s.g_eq, s.η_sym]

def dynamic : Fabric S := ⟨s.g, s.u, s.g_sym, s.mul⟩

theorem gu (i j) : ∑ k, s.g i k * s.u j k = δ[i,j] := s.mul i j

theorem u_sym (i j) : s.u i j = s.u j i := s.dynamic.u_sym ..

section
variable [ArcTheory]

def Γ := s.dynamic.Γ
def Rm := s.dynamic.Rm

theorem Γ_sym (k i j) : s.Γ k i j = s.Γ k j i := s.dynamic.Γ_sym ..

theorem d_g (i j k) :
    ∂[i] (s.g j k) = ∑ p, (s.Γ p i j * s.g k p + s.Γ p i k * s.g j p) :=
  s.dynamic.dg ..

theorem d_u (i j k) :
    ∂[i] (s.u j k) = -∑ p, (s.Γ j i p * s.u k p + s.Γ k i p * s.u j p) :=
  s.dynamic.du ..

theorem Γ_eq (k i j) :
    s.Γ k i j =
      ½ * ∑ p, s.u k p * (∂[i] (s.g j p) + ∂[j] (s.g i p) - ∂[p] (s.g i j)) := rfl

theorem Rm_eq (i j k p) :
    s.Rm i j k p =
      ∂[i] (s.Γ p j k) - ∂[j] (s.Γ p i k) +
        ∑ l, (s.Γ p i l * s.Γ l j k - s.Γ p j l * s.Γ l i k) := rfl

theorem d_X (i a) :
    ∂[i] (s.X a) = s.e i a - ∑ c, s.conn i a c * s.X c := by
  tensor_linear over ℚ unfolding [conn] [s.toGround.d_X, s.e_eq]

end

end Studio

/-! ### The reduction operators -/

namespace Site

scoped macro "br[" x:term "," y:term ";" a:term "," c:term "]" : term =>
  `((∑ d, $x $a d * $y d $c) - ∑ d, $y $a d * $x d $c)

end Site

namespace Ground

variable (b : Ground S)

def adj (M : i5 → i5 → S.R) (a c) :=
  ∑ f, (∑ d, b.η a d * M f d) * b.η f c

def sk (M) (a c) := ½ * (M a c - b.adj M a c)

variable [ArcTheory]

/-- Blank Riemann tensor -/
def curv := b.fabric.Rm

theorem curv_eq (i j k p) :
    b.curv i j k p =
      ∂[i] (b.lc p j k) - ∂[j] (b.lc p i k) +
        ∑ l, (b.lc p i l * b.lc l j k - b.lc p j l * b.lc l i k) := rfl

theorem fixed_curv (i j k p) : b.fixed.cost 0 (b.curv i j k p) := by
  rw [curv_eq]
  billing [b.fixed_diff, b.fixed_lc]

/-- First and second derivatives in the empty connection -/
def B (A : i4 → i5 → i5 → S.R) (i j a c) :=
  ∂[i] (A j a c) + br[b.P i, A j; a,c] - ∑ k, b.lc k i j * A k a c

def Hess (A) (i j k a c) :=
  ∂[i] (b.B A j k a c) + br[b.P i, b.B A j k; a,c] -
    ∑ l, (b.lc l i j * b.B A l k a c + b.lc l i k * b.B A j l a c)

end Ground

namespace Studio

variable (s : Studio S)

def target (a c) := s.depth ^ 3 * s.sk s.ink a c

variable [ArcTheory]

def shift (k i j) := s.Γ k i j - s.lc k i j

def F (i j a c) := s.B s.A i j a c - s.B s.A j i a c + br[s.A i, s.A j; a,c]

def div (a c) := ∑ i, ∑ j, s.u i j * s.B s.A i j a c

/-- Lorenz defect -/
def C (a c) := s.div a c - s.target a c

def cov (M : i5 → i5 → S.R) (i a c) := ∂[i] (M a c) + br[s.conn i, M; a,c]

/-- Covariant derivative of F -/
def dF (i j k a c) :=
  s.cov (s.F j k) i a c -
    (∑ l, s.Γ l i j * s.F l k a c) -
    (∑ l, s.Γ l i k * s.F j l a c)

/-- Yang–Mills current -/
def J (i a c) := ∑ j, ∑ k, s.u j k * s.dF j k i a c

/-- Reduced wave -/
def W (i a c) := s.J i a c + s.cov s.C i a c

/-- Torsion defect -/
def tor (i j a) := ∑ c, s.F i j a c * s.X c

def v (j a) := ∑ i, ∑ k, s.u i k * ∑ c, s.F i j a c * s.e k c

/-- 5-by-5 endomorphism appearing in the lower-order terms -/
def mixed (i j a c) :=
  s.B s.A i j a c + s.B s.A i j a c + br[s.A i, s.A j; a,c]

def bracketTerm (i j k a c) :=
  br[s.A i, (fun d f => s.F j k d f + s.B s.A j k d f); a,c]

def connectionTerm (i j k a c) :=
  ∑ l, (s.curv i k j l * s.A l a c -
        s.shift l i j * s.F l k a c -
        s.shift l i k * s.mixed j l a c)

def expanded (i a c) :=
  (∑ j, ∑ k, s.u j k *
    (s.Hess s.A j k i a c + s.bracketTerm j k i a c + s.connectionTerm j k i a c)) -
    s.cov s.target i a c

end Studio

/-! ## Principal expansion

Main calculation: `W_expanded`. Although the Yang–Mills current
uses the metric induced by the connection, involving the unknown A,
the divergence in the Lorenz condition uses some empty-background
geometry. In particular div is a contraction with the dynamic metric
of a derivative with respect to the *empty* geometry. This gives a
particularly uncluttered principal part for the reduced system:
the first derivatives of the Christoffels introduced by the computation
are all of the empty background.
-/

namespace Ground

variable [ArcTheory] [ZoomTheory] (b : Ground S)

theorem Hess_comm (A : i4 → i5 → i5 → S.R) (i j k a c) :
    b.Hess A i j k a c - b.Hess A j i k a c = -∑ l, b.curv i j k l * A l a c := by
  have h (i j k a c) := diff_comm i (A k a c) j
  tensor_linear over ℚ unfolding [Hess]
    [b.lc_sym, dd% formula% b.B A, formula% b.B A, h, b.d_P, b.P_flat, b.curv_eq]

end Ground

namespace Studio

variable [ArcTheory] (s : Studio S)

theorem dF_eq (i j k a c) :
    s.dF i j k a c =
      s.Hess s.A i j k a c - s.Hess s.A i k j a c +
      br[s.B s.A i j, s.A k; a,c] + br[s.A j, s.B s.A i k; a,c] +
      br[s.A i, s.F j k; a,c] -
      ∑ l, (s.shift l i j * s.F l k a c + s.shift l i k * s.F j l a c) := by
  tensor_linear over ℚ unfolding [dF, cov, conn, Ground.Hess, shift]
    [dd% formula% s.F, formula% s.F, formula% s.B s.A => [1]]

theorem cov_div (i a c) :
    s.cov s.div i a c =
      ∑ j, ∑ k, s.u j k *
        (s.Hess s.A i j k a c + br[s.A i, s.B s.A j k; a,c] -
          ∑ l, (s.shift l i j * s.B s.A l k a c + s.shift l i k * s.B s.A j l a c)) := by
  tensor_linear over ℚ unfolding [cov, conn, Ground.Hess, shift]
    [dd% formula% s.div, formula% s.div, s.d_u, s.u_sym]

theorem cov_C (i a c) : s.cov s.C i a c = s.cov s.div i a c - s.cov s.target i a c := by
  tensor_linear over ℚ unfolding [cov] [dd% formula% s.C, formula% s.C]

theorem mixed_eq (i j a c) :
    s.mixed i j a c = s.F i j a c + s.B s.A i j a c + s.B s.A j i a c := by
  tensor_linear over ℚ unfolding [mixed, F]

theorem shift_sym (l i j) : s.shift l i j = s.shift l j i := by
  rw [shift, s.Γ_sym, s.lc_sym]
  rfl

theorem W_expanded [ZoomTheory] (i a c) : s.W i a c = s.expanded i a c := by
  tensor_linear over ℚ unfolding [W, J, expanded, bracketTerm, connectionTerm]
    [s.cov_C, s.cov_div, s.dF_eq, s.mixed_eq, s.shift_sym, s.u_sym, s.Hess_comm s.A]

theorem F_eq (i j a c) :
    s.F i j a c =
      ∂[i] (s.conn j a c) - ∂[j] (s.conn i a c) + br[s.conn i, s.conn j; a,c] := by
  tensor_linear over ℚ unfolding [F, Ground.B]
    [formula% s.conn, dd% formula% s.conn, s.lc_sym, s.d_P, s.P_flat]

theorem F_anti (i j a c) : s.F i j a c = -s.F j i a c := by
  tensor_linear over ℚ unfolding [F]

end Studio

/-! ## Skew symmetry -/

namespace Site

scoped macro "anti[" b:term ";" M:term ";" a:term "," c:term "]" : term =>
  `(∑ d, ($b).η $a d * $M d $c = -∑ d, ($b).η $c d * $M d $a)

end Site

namespace Ground
variable (b : Ground S)

theorem anti_sk (M) (a c) : anti[b; b.sk M; a,c] := by
  tensor_linear over ℚ unfolding [sk, adj] [b.η_sym, b.η_η]

theorem sk_id {M} (h : ∀ a c, anti[b; M; a,c]) (a c) : b.sk M a c = M a c := by
  tensor_linear over ℚ unfolding [sk, adj] [h, b.η_sym, b.η_η]

theorem ev_sk (p : S.Point) {M} {m : Sq 5 K}
    (h : ∀ a c, p.ev (M a c) = m a c) (a c) :
    p.ev (b.sk M a c) = Drum.sk m a c := by
  reading [sk, adj, b.ev_η, h, Drum.sk, map_inv₀, map_ofNat]

end Ground

namespace Studio

structure Skilled (s : Studio S) : Prop where
  A (i a c) : anti[s; s.A i; a,c]

theorem target_skew (s : Studio S) (a c) : anti[s; s.target; a,c] := by
  tensor_linear over ℚ unfolding [target] [s.anti_sk s.ink]

namespace Skilled

variable {s : Studio S} (h : s.Skilled)
include h

theorem conn (i a c) : anti[s; s.conn i; a,c] := by
  tensor_linear over ℚ unfolding [Studio.conn] [h.A, s.P_skew]

variable [ArcTheory]

theorem B (i j a c) : anti[s; s.B s.A i j; a,c] := by
  tensor_linear over ℚ unfolding [Ground.B]
    [h.A, s.P_skew, dd% h.A => [1], s.d_η, s.η_sym]

theorem F (i j a c) : anti[s; s.F i j; a,c] := by
  tensor_linear over ℚ unfolding [Studio.F] [h.B, h.A, s.η_sym]

theorem div (a c) : anti[s; s.div; a,c] := by
  tensor_linear over ℚ unfolding [Studio.div] [h.B]

theorem C (a c) : anti[s; s.C; a,c] := by
  tensor_linear over ℚ unfolding [Studio.C] [h.div, s.target_skew]

theorem dF (i j k a c) : anti[s; s.dF i j k; a,c] := by
  tensor_linear over ℚ unfolding [Studio.dF, cov]
    [h.F, h.conn, dd% h.F => [1], s.d_η, s.η_sym]

theorem J (i a c) : anti[s; s.J i; a,c] := by
  tensor_linear over ℚ unfolding [Studio.J] [h.dF]

theorem W (i a c) : anti[s; s.W i; a,c] := by
  tensor_linear over ℚ unfolding [Studio.W, cov]
    [h.J, h.C, h.conn, dd% h.C => [1], s.d_η, s.η_sym]

end Skilled

end Studio

theorem Ground.clear_skilled (b : Ground S) : b.clear.Skilled where
  A := by simp [Ground.clear]

/-! ## Evaluation

Interpreting equations in the ring at a point: mostly definitional
after applying the `ev_*` rules (`reading` notation).
-/

namespace Studio

variable (s : Studio S)

theorem hol_A (o) : Hol (s.kit o).A (S.discAt o) :=
  hol3 _ s.paint_eq o

theorem hol_ink (o) : Hol (s.kit o).ink (S.discAt o) :=
  hol2 _ s.dye_eq o

theorem ev_target (p : S.Point) (a c) :
    p.ev (s.target a c) = (s.kit p.obj).target p.x a c := by
  rw [target, p.mul, p.pow, s.ev_depth, s.ev_sk p (s.dye_eq p)]
  rfl

theorem skilled_iff :
    s.Skilled ↔ ∀ p : S.Point, Drum.skew ((s.kit p.obj).A p.x) = (s.kit p.obj).A p.x := by
  constructor
  · intro h p
    ext i a c
    exact (s.ev_sk p (s.paint_eq p i) a c).symm.trans <|
      (congrArg p.ev (s.sk_id (h.A i) a c)).trans (s.paint_eq p i a c)
  · intro h
    refine ⟨fun i => ?_⟩
    have e : s.A i = s.sk (s.A i) := by
      funext a c
      apply Site.ext
      intro p
      rw [s.paint_eq, s.ev_sk p (s.paint_eq p i)]
      exact congrArg (fun m => m i a c) (h p).symm
    rw [e]
    exact s.anti_sk (s.A i)

variable [ArcTheory]

theorem ev_g (p : S.Point) (i j) :
    p.ev (s.g i j) = (s.kit p.obj).g p.x i j :=
  s.ev_metric p (s.paint_eq p) ..

theorem dynamic_shows : s.dynamic.Shows (fun o => (s.kit o).g) := s.ev_g

variable (p : S.Point)

theorem fit : (s.kit p.obj).FitAt p.x :=
  ⟨s.loc p, holAt_of_hol (s.hol_ink _) p.mem, holAt_of_hol (s.hol_A _) p.mem,
    s.dynamic_shows.det p⟩

theorem sound (h : s.Skilled) : (s.kit p.obj).SoundAt p.x :=
  ⟨s.fit p, Filter.mem_of_superset (mem_nhds p.mem)
    (fun _ hx => s.skilled_iff.mp h ⟨_,_,hx⟩)⟩

theorem ev_u (i j) :
    p.ev (s.u i j) = (s.kit p.obj).u p.x i j :=
  s.dynamic_shows.inv ..

theorem ev_Γ (k i j) :
    p.ev (s.Γ k i j) = Drum.gamma (s.kit p.obj).g p.x k i j :=
  s.dynamic_shows.gamma ..

theorem ev_e (i a) :
    p.ev (s.e i a) = (s.d p.obj).coframe p.x (s.paint p.obj p.x) i a :=
  s.ev_frame p (s.paint_eq p) ..

theorem ev_B (i j a c) :
    p.ev (s.B s.A i j a c) = (s.d p.obj).backdrop (s.paint p.obj) p.x i j a c := by
  reading [Ground.B, ev_diff3 s.paint s.paint_eq, s.ev_P, s.paint_eq, s.ev_lc,
    Drum.backdrop, Drum.comm, Matrix.sum_apply]

theorem ev_F (i j a c) :
    p.ev (s.F i j a c) = (s.d p.obj).curvature (s.paint p.obj) p.x i j a c := by
  reading [F, s.ev_B, s.paint_eq, Drum.curvature, Drum.comm]

theorem ev_tor (i j a) :
    p.ev (s.tor i j a) = ((s.kit p.obj).tone p.x).1 i j a := by
  reading [tor, s.ev_F, s.ev_X]

theorem ev_v (j a) :
    p.ev (s.v j a) = ((s.kit p.obj).tone p.x).2 j a := by
  reading [v, s.ev_F, s.ev_e, s.ev_u, Kit.tone, Finset.sum_apply]

theorem ev_div (a c) :
    p.ev (s.div a c) = (s.d p.obj).div (s.paint p.obj) p.x a c := by
  reading [div, s.ev_u, s.ev_B, Drum.div, Matrix.sum_apply]

theorem ev_C (a c) : p.ev (s.C a c) = (s.kit p.obj).gauge p.x a c := by
  reading [C, s.ev_div, s.ev_target]

theorem ev_cov {M} (f : S.Obj → KV 4 → Sq 5 K)
    (h : ∀ (p : S.Point) a c, p.ev (M a c) = f p.obj p.x a c) (i a c) :
    p.ev (s.cov M i a c) = (s.d p.obj).cov (s.paint p.obj) (f p.obj) p.x i a c := by
  reading [cov, ev_diff2 f h, conn, s.paint_eq, s.ev_P, h, Drum.cov, Drum.comm]

theorem ev_J (i a c) : p.ev (s.J i a c) = (s.kit p.obj).yang p.x i a c := by
  have cov (j) := s.ev_cov p (fun o y => (s.d o).curvature (s.paint o) y j i)
    (fun p => s.ev_F p j i)
  reading [J, dF, s.ev_u, cov, s.ev_F, s.ev_Γ, Kit.yang, Drum.yang, Matrix.sum_apply]

theorem ev_W (i a c) : p.ev (s.W i a c) = (s.kit p.obj).wave p.x i a c := by
  reading [W, s.ev_J, s.ev_cov p (fun o => (s.kit o).gauge) s.ev_C]

theorem ev_shift (k i j) :
    p.ev (s.shift k i j) = (s.kit p.obj).shiftGamma p.x k i j := by
  reading [shift, s.ev_Γ, s.ev_lc]

theorem ev_curv (i j k l) :
    p.ev (s.curv i j k l) = (s.kit p.obj).emptyR p.x i j k l := by
  have e (a b c) := ev_diff0 (fun o x => Drum.gamma (s.d o).blank x a b c)
    (fun p => s.ev_lc p a b c) p
  reading [s.curv_eq, e, s.ev_lc]

theorem ev_Hess (i j k a c) :
    p.ev (s.Hess s.A i j k a c) = (s.kit p.obj).backdrop2 p.x i j k a c := by
  have e := ev_diff2 (fun o x => (s.d o).backdrop (s.paint o) x j k)
    (fun p => s.ev_B p j k) p
  reading [Ground.Hess, e, s.ev_P, s.ev_lc, s.ev_B, Kit.backdrop2, Drum.comm, Matrix.sum_apply]

theorem ev_expanded (i a c) :
    p.ev (s.expanded i a c) = (s.kit p.obj).expanded p.x i a c := by
  reading [expanded, bracketTerm, connectionTerm, mixed,
    s.ev_Hess, s.ev_u, s.ev_shift, s.ev_curv, s.ev_F, s.ev_B, s.paint_eq,
    s.ev_cov p (fun o => (s.kit o).target) s.ev_target,
    Kit.expanded, Drum.comm, Matrix.sum_apply]

theorem wave_expanded [ZoomTheory] : (s.kit p.obj).wave p.x = (s.kit p.obj).expanded p.x := by
  ext i a c
  rw [← s.ev_W, ← s.ev_expanded, s.W_expanded]

theorem wave_skew (h : s.Skilled) :
    Drum.skew ((s.kit p.obj).wave p.x) = (s.kit p.obj).wave p.x := by
  ext i a c
  change Drum.sk _ a c = _
  rw [← s.ev_sk p (s.ev_W p i), s.sk_id (h.W i), s.ev_W]

end Studio

namespace Site

theorem codes {u : S.R} {k : S.Obj → Kit} {f}
    (e : ∀ p : S.Point, p.ev u = f (k p.obj) p.x) : Codes k u f :=
  fun _ _ hx => e ⟨_,_,hx⟩

theorem Codes.diff [ArcTheory] {u : S.R} {k : S.Obj → Kit} {f}
    (e : Codes k u f) (i) : Codes k (∂[i] u) (fun s => D i (f s)) :=
  fun o => (e o).diff i

end Site

namespace Studio
variable (s : Studio S)

theorem codes_A (i a c) :
    Codes s.kit (s.A i a c) (fun k x => k.A x i a c) :=
  codes fun p => s.paint_eq p i a c

theorem codes_target (a c) :
    Codes s.kit (s.target a c) (fun k x => k.target x a c) :=
  codes fun p => s.ev_target p a c

variable [ArcTheory]

theorem codes_u (i j) :
    Codes s.kit (s.u i j) (fun k x => k.u x i j) :=
  codes fun p => s.ev_u p i j

theorem codes_g (i j) :
    Codes s.kit (s.g i j) (fun k x => k.g x i j) :=
  codes fun p => s.ev_g p i j

theorem codes_tor (i j a) :
    Codes s.kit (s.tor i j a) (fun k x => (k.tone x).1 i j a) :=
  codes fun p => s.ev_tor p i j a

theorem codes_v (j a) :
    Codes s.kit (s.v j a) (fun k x => (k.tone x).2 j a) :=
  codes fun p => s.ev_v p j a

theorem codes_C (a c) :
    Codes s.kit (s.C a c) (fun k x => k.gauge x a c) :=
  codes fun p => s.ev_C p a c

theorem codes_J (i a c) :
    Codes s.kit (s.J i a c) (fun k x => k.yang x i a c) :=
  codes fun p => s.ev_J p i a c

theorem codes_W (i a c) :
    Codes s.kit (s.W i a c) (fun k x => k.wave x i a c) :=
  codes fun p => s.ev_W p i a c

def box (u : S.R) := ∑ i, ∑ j, s.u i j * ∂[i] (∂[j] u)

theorem codes_box {u f} (e : Codes s.kit u f) :
    Codes s.kit (s.box u) (fun k => k.principal (f k)) :=
  fun o => Rep.sum fun i => Rep.sum fun j =>
    (s.codes_u i j o).mul (((e o).diff j).diff i)

end Studio

/-! ## Polynomial calculus

The `wt` scale is defined by representability by formulas of a given
weight. We check each polynomial in the reduction contract, evaluated
in a studio, is holomorphic (`realize`); and if of weight ≤1 we can
differentiate in this scale at cost 1. This will let us keep track
of lots of costs just by syntax.
-/

namespace Studio

variable (s : Studio S)

abbrev wt := weight s.kit

theorem wt_base {v} (h : Basic v) : s.wt.cost 0 (s.base h) :=
  ⟨v, Poly.basic h, s.codes_base _ (fun _ => rfl) h⟩

theorem wt_fixed (n u) : s.fixed.cost n u → s.wt.cost 0 u :=
  s.of_fixed s.wt s.wt_base n u

theorem wt_A (i a c) : s.wt.cost 0 (s.A i a c) :=
  ⟨_, Poly.A (i,a,c,()), s.codes_A i a c⟩

theorem wt_target (a c) : s.wt.cost 1 (s.target a c) :=
  ⟨_, Poly.target (a,c,()), s.codes_target a c⟩

theorem wt_conn (i a c) : s.wt.cost 0 (s.conn i a c) := by
  unfold conn
  billing [s.wt_A, s.wt_fixed, s.fixed_P]

theorem wt_e (i a) : s.wt.cost 0 (s.e i a) := by
  rw [s.e_eq]
  billing [s.wt_A, s.wt_fixed, s.fixed_E, s.fixed_X]

theorem wt_g (i j) : s.wt.cost 0 (s.g i j) := by
  rw [s.g_eq]
  billing [s.wt_e, s.wt_fixed, s.fixed_q, s.fixed_η]

variable [ArcTheory]

theorem wt_u (i j) : s.wt.cost 0 (s.u i j) :=
  ⟨_, Poly.u i j, s.codes_u i j⟩

theorem wt_dA (l i a c) : s.wt.cost 1 (∂[l] (s.A i a c)) :=
  ⟨_, Poly.dA l (i,a,c,()), (s.codes_A i a c).diff l⟩

theorem wt_de (l i a) : s.wt.cost 1 (∂[l] (s.e i a)) := by
  rw [dd% s.e_eq]
  billing [s.wt_A, s.wt_dA, s.wt_fixed, s.fixed_diff, s.fixed_E, s.fixed_X]

theorem wt_dg (l i j) : s.wt.cost 1 (∂[l] (s.g i j)) := by
  rw [dd% s.g_eq]
  billing [s.wt_e, s.wt_de, s.wt_fixed, s.fixed_diff, s.fixed_q, s.fixed_η]

theorem wt_Γ (l i j) : s.wt.cost 1 (s.Γ l i j) := by
  rw [s.Γ_eq]
  billing [s.wt_u, s.wt_dg]

theorem wt_du (l i j) : s.wt.cost 1 (∂[l] (s.u i j)) := by
  rw [s.d_u]
  billing [s.wt_u, s.wt_Γ]

theorem realize {n v} (h : Poly n v) :
    ∃ u, Codes s.kit u v ∧ (n ≤ 1 → ∀ i, s.wt.cost (n+1) (∂[i] u)) := by
  induction h with
  | rat q =>
    refine ⟨_, fun _ => Rep.coeff q, fun _ i => ?_⟩
    rw [diff_coeff]
    exact s.wt.zero
  | basic h =>
    exact ⟨_, s.codes_base _ (fun _ => rfl) h, fun _ i =>
      s.wt.mono (s.wt_fixed _ _ (s.fixed_diff_base h i)) (Nat.zero_le _)⟩
  | A i => exact ⟨_, s.codes_A _ _ _, fun _ _ => s.wt_dA ..⟩
  | u i j => exact ⟨_, s.codes_u _ _, fun _ _ => s.wt_du ..⟩
  | dA i j =>
    exact ⟨_, (s.codes_A _ _ _).diff i, fun _ l =>
      ⟨_, Poly.ddA l i j, ((s.codes_A _ _ _).diff i).diff l⟩⟩
  | ddA i j _ => exact ⟨_, ((s.codes_A _ _ _).diff j).diff i, by omega⟩
  | target i =>
    exact ⟨_, s.codes_target _ _, fun _ l =>
      ⟨_, Poly.dtarget l i, (s.codes_target _ _).diff l⟩⟩
  | dtarget i _ => exact ⟨_, (s.codes_target _ _).diff i, by omega⟩
  | add _ _ ih ik =>
    obtain ⟨u,e,d⟩ := ih
    obtain ⟨v,f,g⟩ := ik
    refine ⟨_, fun o => (e o).add (f o), fun l i => ?_⟩
    rw [diff_add]
    exact s.wt.add (d l i) (g l i)
  | @mul n m _ _ h k ih ik =>
    obtain ⟨u,e,d⟩ := ih
    obtain ⟨v,f,g⟩ := ik
    have hx : s.wt.cost n u := ⟨_, h, e⟩
    have hy : s.wt.cost m v := ⟨_, k, f⟩
    refine ⟨_, fun o => (e o).mul (f o), fun l i => ?_⟩
    rw [diff_mul]
    exact s.wt.add (s.wt.mono (s.wt.mul (d (by omega) i) hy) (by omega))
      (s.wt.mono (s.wt.mul hx (g (by omega) i)) (by omega))
  | mono _ le ih =>
    obtain ⟨u,e,d⟩ := ih
    exact ⟨u,e,fun l i => s.wt.mono (d (le.trans l) i) (by omega)⟩
  | congr _ eq ih =>
    obtain ⟨u,e,d⟩ := ih
    exact ⟨u, fun o => (e o).congr (fun _ hx => eq _ _ (s.fit ⟨_,_,hx⟩)), d⟩

theorem wt_diff (i n u) (h : s.wt.cost n u) (le : n ≤ 1) : s.wt.cost (n+1) (∂[i] u) := by
  obtain ⟨_,h,e⟩ := h
  obtain ⟨_,f,d⟩ := s.realize h
  rw [eq_of_codes e f]
  exact d le i

theorem wt_B (i j a c) : s.wt.cost 1 (s.B s.A i j a c) := by
  unfold Ground.B
  billing [s.wt_A, s.wt_fixed, s.fixed_lc, s.fixed_P, s.wt_diff]

theorem wt_F (i j a c) : s.wt.cost 1 (s.F i j a c) := by
  unfold F
  billing [s.wt_B, s.wt_A]

theorem wt_div (a c) : s.wt.cost 1 (s.div a c) := by
  unfold div
  billing [s.wt_u, s.wt_B]

theorem wt_C (a c) : s.wt.cost 1 (s.C a c) := by
  unfold C
  billing [s.wt_div, s.wt_target]

theorem wt_tor (i j a) : s.wt.cost 1 (s.tor i j a) := by
  unfold tor
  billing [s.wt_F, s.wt_fixed, s.fixed_X]

theorem wt_v (i a) : s.wt.cost 1 (s.v i a) := by
  unfold v
  billing [s.wt_F, s.wt_e, s.wt_u]

theorem wt_shift (k i j) : s.wt.cost 1 (s.shift k i j) := by
  unfold shift
  billing [s.wt_Γ, s.wt_fixed, s.fixed_lc]

theorem wt_dF (i j k a c) : s.wt.cost 2 (s.dF i j k a c) := by
  unfold dF cov
  billing [s.wt_F, s.wt_diff, s.wt_Γ, s.wt_conn]

theorem wt_J (i a c) : s.wt.cost 2 (s.J i a c) := by
  unfold J
  billing [s.wt_u, s.wt_dF]

theorem wt_W (i a c) : s.wt.cost 2 (s.W i a c) := by
  unfold W cov
  billing [s.wt_J, s.wt_C, s.wt_conn, s.wt_diff]

theorem wt_Hess_error (j k i a c) :
    s.wt.cost 1 (s.Hess s.A j k i a c - ∂[j] (∂[k] (s.A i a c))) := by
  let err := br[s.P k, s.A i; a,c] - ∑ l, s.lc l k i * s.A l a c
  have e : s.B s.A k i a c = ∂[k] (s.A i a c) + err := add_sub_assoc ..
  rw [Ground.Hess, e, diff_add, add_assoc, add_sub_assoc, add_sub_cancel_left]
  have h : s.wt.cost 0 err := by
    unfold err
    billing [s.wt_fixed, s.fixed_lc, s.fixed_P, s.wt_A]
  billing [s.wt_B, s.wt_fixed, s.fixed_lc, s.fixed_P, s.wt_diff, h]

theorem light_lower [ZoomTheory] (i a c) :
    (light s.kit).cost 2 (s.W i a c - s.box (s.A i a c)) := by
  have tgt (j a c) : (light s.kit).cost 2 (∂[j] (s.target a c)) :=
    ⟨_, Light.target j (a,c,()), (s.codes_target a c).diff j⟩
  rw [s.W_expanded, expanded, box, sub_right_comm]
  simp only [← Finset.sum_sub_distrib, ← mul_sub, add_sub_right_comm]
  unfold bracketTerm connectionTerm mixed cov
  billing [light_of_weight s.kit, s.wt_fixed, s.fixed_curv, s.wt_Hess_error,
    s.wt_B, s.wt_u, s.wt_A, s.wt_F, s.wt_shift, s.wt_conn, s.wt_target, tgt]

theorem facts (p : S.Point) : FitFacts (s.kit p.obj) p.x where
  near := Filter.mem_of_superset (mem_nhds p.mem) (fun _ hx => s.fit ⟨_,_,hx⟩)
  g := holAt_of_hol (s.dynamic_shows.hol _) p.mem
  u := holAt_of_hol (hol2 (fun o => (s.kit o).u) s.ev_u _) p.mem
  gauge := holAt_of_hol (hol2 (fun o => (s.kit o).gauge) s.ev_C _) p.mem
  tone := by
    apply holAt_of_hol _ p.mem
    intro f h d
    exact ⟨hol3 (fun o x => ((s.kit o).tone x).1) s.ev_tor _ h d,
      hol2 (fun o x => ((s.kit o).tone x).2) s.ev_v _ h d⟩
  yang := holAt_of_hol (hol3 (fun o => (s.kit o).yang) s.ev_J _) p.mem
  wave := holAt_of_hol (hol3 (fun o => (s.kit o).wave) s.ev_W _) p.mem
  poly h :=
    let ⟨_,e,_⟩ := s.realize h
    (e p.obj).holAt p.mem

end Studio

/-! ## Coverage

Each fit germ can be handled on a disc. Here we package sites
presenting sample families, including one family of all fit points.
-/

def HasRound : Prop :=
  ∀ {d : Drum K} {x}, d.RegularAt x → ∃ r, Round d (disc r x)

open Filter

theorem round_tail (R : HasRound) {d : Drum K} {x} (h : d.RegularAt x) :
    ∀ᶠ r in atTop, Round d (disc r x) :=
  let ⟨_,e⟩ := R h
  (eventually_ge_atTop _).mono fun _ le => e.mono (disc_anti le)

theorem hol_tail {A : Type} [Arcs A] {f : KV 4 → A} {x} (h : HolAt f x) :
    ∀ᶠ r in atTop, Hol f (disc r x) :=
  let ⟨_,e⟩ := h
  (eventually_ge_atTop _).mono fun _ le => e.mono (disc_anti le)

theorem disc_tail {P : KV 4 → Prop} {x} (h : ∀ᶠ y in nhdsZ x, P y) :
    ∀ᶠ r in atTop, ∀ y ∈ disc r x, P y :=
  let ⟨_,e⟩ := h
  (eventually_ge_atTop _).mono fun _ le _ hy => e (disc_anti le hy)

namespace Site

def single (r : ℝ) (x : KV 4) : Site :=
  ⟨Unit, fun _ => x, fun _ => r⟩

def mark (r : ℝ) (x : KV 4) : (single r x).Point :=
  ⟨(), x, mem_disc_self⟩

end Site

theorem HasRound.visit (R : HasRound) {d : Drum K} {x} (h : d.RegularAt x) :
    ∃ S, ∃ b : Ground S, ∃ p : S.Point, b.d p.obj = d ∧ p.x = x :=
  let ⟨r,e⟩ := R h
  ⟨single r x, ⟨fun _ => d, fun _ => e⟩, mark r x, rfl, rfl⟩

def loadPaint (A : S.Obj → KV 4 → Paint K)
    (h : ∀ o, Hol (A o) (S.discAt o)) (i : i4) (a c : i5) : S.R :=
  S.lift (fun o x => A o x i a c) (fun o _ p q => h o p q i a c)

variable [ArcTheory]

theorem round_fabric {d : Drum K} {x r} (h : Round d (disc r x))
    {A} (g : Hol A (disc r x)) : Hol (d.fabric A) (disc r x) := by
  let b : Ground (single r x) := ⟨fun _ => d, fun _ => h⟩
  let M := loadPaint (S := single r x) (fun _ => A) (fun _ => g)
  exact hol2 (fun _ => d.fabric A)
    (fun p => b.ev_metric p (A := M) (fun _ _ _ => ev_lift ..)) ()

structure Ready (k : Kit) (s : Set (KV 4)) : Prop where
  round : Round k.d s
  A : Hol k.A s
  ink : Hol k.ink s
  u : Hol k.u s
  det : ∀ x ∈ s, (k.g x).det ≠ 0

omit [ArcTheory] in
theorem kit_mul (k : Kit) {x} (h : (k.g x).det ≠ 0) (i j) :
    ∑ l, k.g x i l * k.u x j l = δ[i,j] := by
  have e : k.g x * (k.u x)ᵀ = 1 := by
    have h' : (k.u x).IsSymm := (k.d.fabric_symm k.A x).inv
    rw [h'.eq]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  exact (congrArg (fun m => m i j) e).trans Matrix.one_apply

set_option backward.isDefEq.respectTransparency.types false in
def openStudio (k : S.Obj → Kit) (h : ∀ o, Ready (k o) (S.discAt o)) : Studio S :=
  let b : Ground S := ⟨_, fun o => (h o).round⟩
  let A := loadPaint _ (fun o => (h o).A)
  { toGround := b
    paint := fun o => (k o).A
    dye := fun o => (k o).ink
    A := A
    ink := fun a c =>
      S.lift (fun o x => (k o).ink x a c) (fun o _ p q => (h o).ink p q a c)
    u := fun i j =>
      S.lift (fun o x => (k o).u x i j) (fun o _ p q => (h o).u p q i j)
    paint_eq := fun _ _ _ _ => ev_lift ..
    dye_eq := fun _ _ _ => ev_lift ..
    mul := fun i j => Site.ext fun p => by
      have ev := b.ev_metric p (A := A) (fun _ _ _ => ev_lift ..)
      reading [ev, ev_lift]
      exact kit_mul _ ((h _).det _ p.mem) i j }

variable [ZoomTheory]

namespace HasRound
variable (R : HasRound)
include R

theorem ready {k : Kit} {x} (h : k.FitAt x) : ∀ᶠ r in atTop, Ready k (disc r x) := by
  have e := (round_tail R h.loc).and (hol_tail h.A)
  have hg : niceM k.g x := by
    obtain ⟨r,a,b⟩ := e.exists
    exact niceM_zoom.mpr ⟨r, round_fabric a b⟩
  have hu : HolAt k.u x := niceM_zoom.mp (hg.inv h.det)
  filter_upwards [e, hol_tail h.ink, hol_tail hu, disc_tail (hg.det.eventually_ne h.det)]
    with r p i u n
  exact ⟨p.1,p.2,i,u,n⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem fitPoint {k : Kit} {x} (h : k.FitAt x) :
    ∃ S, ∃ s : Studio S, ∃ p : S.Point, k = s.kit p.obj ∧ x = p.x :=
  let ⟨r,e⟩ := (R.ready h).exists
  ⟨single r x, openStudio (fun _ => k) (fun _ => e), mark r x, rfl, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem soundSession {ι : Type} (d : Sample ι)
    (h : ∀ i, (d.kit i).SoundAt (d.pt i)) :
    ∃ S, ∃ s : Studio S, s.Skilled ∧ Nonempty (Session s.kit d) := by
  choose r e using fun i =>
    ((R.ready (h i).toFitAt).and (disc_tail (h i).skew)).exists
  let S : Site := ⟨ι, d.pt, r⟩
  let s := openStudio (S := S) d.kit (fun i => (e i).1)
  exact ⟨S, s, s.skilled_iff.mpr (fun p => (e p.obj).2 p.x p.mem),
    ⟨⟨fun i => ⟨i,_,mem_disc_self⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩

end HasRound

/-- This studio contains all fit points. -/
def Studio.Full (s : Studio S) : Prop :=
  ∀ {k : Kit} {x}, k.FitAt x → ∃ p : S.Point, k = s.kit p.obj ∧ x = p.x

set_option backward.isDefEq.respectTransparency.types false in
theorem HasRound.full (R : HasRound) : ∃ S, ∃ s : Studio S, s.Full := by
  let I := (k : Kit) × { x // k.FitAt x }
  choose r e using fun i : I => (R.ready i.2.2).exists
  let S : Site := ⟨I, fun i => i.2.1, r⟩
  refine ⟨S, openStudio _ e, fun {k x} h => ?_⟩
  exact ⟨⟨⟨k,x,h⟩,_,mem_disc_self⟩,rfl,rfl⟩

namespace Studio.Full

omit [ZoomTheory]

variable {s : Studio S} (h : s.Full)
include h

section
omit [ArcTheory]

theorem eq {u f g} (e : Codes s.kit u f) (t : Codes s.kit u g)
    (k : Kit) (x) (hk : k.FitAt x) : f k x = g k x := by
  obtain ⟨p,rfl,rfl⟩ := h hk
  exact (e p.obj).eqOn (t p.obj) p.mem

theorem poly {n u f} (hu : s.wt.cost n u) (e : Codes s.kit u f) : Poly n f :=
  let ⟨_,ht,t⟩ := hu
  ht.congr (h.eq t e)

end

theorem weights : Weights where
  g i j := h.poly (s.wt_g i j) (s.codes_g _ _)
  gauge _ := h.poly (s.wt_C ..) (s.codes_C _ _)
  tone
    | .inl _ => h.poly (s.wt_tor ..) (s.codes_tor _ _ _)
    | .inr _ => h.poly (s.wt_v ..) (s.codes_v _ _)
  yang _ := h.poly (s.wt_J ..) (s.codes_J _ _ _)
  wave _ := h.poly (s.wt_W ..) (s.codes_W _ _ _)

end Studio.Full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
