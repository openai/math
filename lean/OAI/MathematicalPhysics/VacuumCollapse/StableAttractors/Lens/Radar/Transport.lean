module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# Generator transport estimates

Generator factorization, commutation through the angular operator,
angular elliptic estimates and transport estimates, to be used in
the profile construction.

Gronwall transport strategy: estimate each slice norm in terms of
starting data and a spacetime bound on the derivative along the
generator. Allows a feedback cost (used with the angular elliptic
estimate). All bounds up to subpowers of k at generic probes, except
the feedback coefficient and angular expansion cost ordinary constants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ER.Tensor Est Price TensRing

open ER
open scoped Accelerate FastAdditive Fly
set_option synthInstance.maxSize 512
open Corner (rad dir)
open Robust (principal)
open MeasureTheory Topology
open Filter hiding principal
open scoped ContDiff Real
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Twist
open scoped PD

/-! ## Generator-factorization -/

def ell (W : Twist) (x : Pt) (m n : Rot) :=
  W.angular x m n - 1 / 2 * (if m = n then 1 else 0)

/-- The Schur complement acting on angular derivatives. -/
def sectionOp (W : Twist) (f : ScalF) (x : Pt) :=
  ∑ m, ∑ n, W.ell x m n * turn m (turn n f) x

lemma factor (W : Twist) (s : Bool) (x : Pt) (H : Four (Four ℝ))
    (h : ∀ i j, H i j = H j i) :
    rad x ^ 2 * (∑ i, ∑ j, W.G x i j * H i j) =
      -(rad x ^ 2 * ∑ i, ∑ j, W.dirV s x i * W.dirV (!s) x j * H i j) +
      ∑ m, ∑ n, W.ell x m n *
        ∑ i, ∑ j, omega m x i * omega n x j * H i j := by
  wlog hs : s = true generalizing s
  · cases s
    · rw [this true rfl]
      simp only [Bool.not_false, Bool.not_true]
      tens_ring [h]
    · contradiction
  subst s
  ein_tensor [G, outrigger, flat_formula, dirV, ell, angular, v, Bool.not_true,
    poleSign_true, poleSign_false, dotProduct, ray, center] with [h, omega_frame x]

section
variable {x : Pt} {W : Twist} {k : ℕ∞}

-- Regularity for coefficients and operators.

@[est] lemma cAt_v (s) (hx : 0 < rad x) (hw : CAt k W x) : CAt k (W.v s) x := by
  unfold v; est

@[est] lemma cAt_dirV (s) (hx : 0 < rad x) (hw : CAt k W x) : CAt k (W.dirV s) x := by
  unfold dirV; est

@[est] lemma cAt_angular (hx : 0 < rad x) (hw : CAt k W x) : CAt k W.angular x := by
  unfold angular; est

@[est] lemma cAt_ell (hx : 0 < rad x) (hw : CAt k W x) : CAt k W.ell x := by
  unfold ell; est

@[est] lemma cAt_gen (s) (hx : 0 < rad x) (hw : CAt k W x)
    {f : Pt → E} (hf : CAt (k+1) f x) : CAt k (W.gen s f) x := by
  unfold gen; est

@[est] lemma cAt_section (hx : 0 < rad x) (hw : CAt k W x)
    {f : ScalF} (hf : CAt (k+2) f x) : CAt k (W.sectionOp f) x := by
  unfold sectionOp; est

variable {f : ScalF}

/-- Exact double-null factorization. Either sign may be chosen as the integration
direction; this will let us get a bound back for the principal wave operator
from lower-order bounds, a bound on `sectionOp` and a gradient bound on a
*single* generator derivative. -/
lemma split (s) (hx : 0 < rad x) (hw : CAt 1 W x) (hf : CAt 2 f x) :
    rad x ^ 2 * principal W.G f x =
      W.sectionOp f x - rad x ^ 2 * W.gen s (W.gen (!s) f) x +
        (rad x ^ 2 * (∑ j, W.gen s (W.dirV (!s)) x j * pd j f x) -
         ∑ m, ∑ n, W.ell x m n * ∑ j, turn m (omega n) x j * pd j f x) := by
  have sym (i j) : hes4 f x i j = hes4 f x j i := pd_comm i j hf
  change rad x ^ 2 * (∑ i, ∑ j, W.G x i j * hes4 f x i j) = _
  rw [factor W s x _ sym]
  unfold gen
  simp only [sectionOp, fun n => funext (turn_sum_pd n f), turn_sum_pd]
  pdiff
  ein_tensor [hes4]

end

/-! ## Generator/angular commutator -/

/-- Tangential commutator coefficients. -/
def catchV (W : Twist) (s : Bool) (m : Rot) (x : Pt) (n) :=
  turn m (W.v s) x n + ∑ p, thread m p n * W.v s x p

section
variable {W : Twist} {x : Pt} (s : Bool) (m : Rot) {f : ScalF}

@[est] lemma cAt_catchV {k} (hx : 0 < rad x) (hw : CAt (k+1) W x) :
    CAt k (W.catchV s m) x := by
  unfold catchV; est

lemma turn_dirV (hx : 0 < rad x) (hw : CAt 1 W x) (i) :
    turn m (W.dirV s) x i =
      (∑ j, spin m i j * W.dirV s x j) +
      ∑ n, W.catchV s m x n * omega n x i := by
  unfold dirV catchV
  rw [turn_add m (by est) (by est), turn_sub m (by est) (by est), turn_const,
    sub_zero, turn_normal hx]
  simp (disch := est) only [turn_sum, turn_smul, turn_app]
  ein_tensor [weave, omega_spin m (normal x)] with [spin_axis m i]

lemma gen_turn (hx : 0 < rad x) (hw : CAt 1 W x) (hf : CAt 2 f x) :
    W.gen s (turn m f) x =
      turn m (W.gen s f) x - ∑ n, W.catchV s m x n * turn n f x := by
  unfold gen
  simp (disch := est) only [turn_sum, turn_smul, turn_app,
    turn_dirV s m hx hw, turn_pd m hf, turn_sum_pd _ f]
  tens_ring

lemma pd_time_dirV (hx : 0 < rad x) (hw : CAt 1 W x) (i) :
    pd 0 (W.dirV s) x i = ∑ n, pd 0 (W.v s) x n * omega n x i := by
  unfold dirV
  pdiff
  simp [pd_time_normal hx, Finset.sum_apply, pd_omega, spin_zero]

lemma gen_time (hx : 0 < rad x) (hw : CAt 1 W x) (hf : CAt 2 f x) :
    W.gen s (pd 0 f) x =
      pd 0 (W.gen s f) x - ∑ n, pd 0 (W.v s) x n * turn n f x := by
  unfold gen
  pdiff
  ein_tensor [pd_time_dirV s hx hw, turn_sum_pd] with [fun i j => pd_comm i j hf]

lemma gen_turn_turn (n) (hx : 0 < rad x) (hw : CAt 2 W x) (hf : CAt 3 f x) :
    W.gen s (turn m (turn n f)) x - turn m (turn n (W.gen s f)) x =
      -(∑ p, (turn m (W.catchV s n) x p * turn p f x +
        W.catchV s n x p * turn m (turn p f) x)) -
      ∑ p, W.catchV s m x p * turn p (turn n f) x := by
  have h : W.gen s (turn n f) =ᶠ[𝓝 x]
      fun y => turn n (W.gen s f) y - ∑ p, W.catchV s n y p * turn p f y := by
    filter_upwards [near_lt_rad hx,
      hw.ev (by decide), hf.ev (by decide)] with y hy hw' hf'
    exact gen_turn s n hy (hw'.lower (by decide)) (hf'.lower (by decide))
  rw [gen_turn s m hx (by est) (by est), turn_congr m h]
  simp (disch := est) only [turn_sub, turn_sum, turn_mul, turn_app]
  abel

end

/-! ## Generator calculus -/

section
variable (W : Twist) (s : Bool) {x : Pt} {u v : Pt → E}

lemma gen_congr (h : u =ᶠ[𝓝 x] v) : W.gen s u x = W.gen s v x := by
  rw [gen_fderiv, gen_fderiv, h.fderiv_eq]

lemma gen_sub (hu : CAt 1 u x) (hv : CAt 1 v x) :
    W.gen s (fun y => u y - v y) x = W.gen s u x - W.gen s v x := by
  rw [gen_fderiv, gen_fderiv, gen_fderiv, fderiv_fun_sub hu.diff1 hv.diff1]; rfl

lemma gen_mul {f g : ScalF} (hf : CAt 1 f x) (hg : CAt 1 g x) :
    W.gen s (fun y => f y * g y) x =
      W.gen s f x * g x + f x * W.gen s g x := by
  unfold gen
  simp only [pd_mul _ hf.diff1 hg.diff1]
  tens_ring

end

lemma comm_section {W : Twist} (s) {x} {f : ScalF}
    (hx : 0 < rad x) (hw : CAt 2 W x) (hf : CAt 3 f x) :
    W.gen s (W.sectionOp f) x - W.sectionOp (W.gen s f) x =
      ∑ m, ∑ n, (W.gen s W.ell x m n * turn m (turn n f) x +
        W.ell x m n * (W.gen s (turn m (turn n f)) x - turn m (turn n (W.gen s f)) x)) := by
  unfold sectionOp gen
  pdiff
  ein_tensor

end Twist

open scoped Weigh

/-! ## Generator estimates -/

variable {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B)
  {x : ℋ Pt} (hx : Ev (K.val⁻¹ ≤ rad x ∧ rad x ≤ 2))

include t hx

lemma angular :
    ordinary.Sym ⊤ B.W.angular x (con k x) (rad x + ε) := by
  unfold Twist.angular
  est [sym_rad (G := ordinary) hx, sym_omega (G := ordinary) K (bulk_cap hx),
    t.v hx, t.twist x]
  weigh [bulk hx]

lemma ell :
    ordinary.Sym ⊤ B.W.ell x (con k x) 1 :=
  ((t.angular hx).mono (by weigh [hx])).sub (.fixed _)

lemma gen_ell (s) :
    ordinary.Dom (B.W.gen s B.W.ell x) (1 + ε / rad x) := by
  apply t.gen
  have he (W : Twist) : grad4 W.ell = grad4 W.angular := grad_sub_const W.angular _
  simp only [he]
  exact (t.angular hx).con_grad.val.trans (by weigh [bulk hx])

lemma catchV (s) (m) :
    ordinary.Sym ⊤ (B.W.catchV s m) x (con k x) (1 + ε / rad x) := by
  unfold Twist.catchV
  est [t.v hx, sym_turn (t.v hx s) (bulk_cap hx)]
  weigh

variable {Y : ℋ ScalF} {d : ℋ ℝ}

/-- Commutator costs only angular derivatives, and only an integrable (in fact
uniformly integrable on the bulk radius range) ordinary loss. -/
lemma comm_section (s) (hy : Ev (CAt 3 Y x))
    (h₁ : ∀ m, ordinary.Dom (turn m Y x) d)
    (h₂ : ∀ m n, ordinary.Dom (turn m (turn n Y) x) d) :
    ordinary.Dom (B.W.gen s (B.W.sectionOp Y) x - B.W.sectionOp (B.W.gen s Y) x)
      ((1 + ε / rad x) * d) := by
  apply reshape
  · evt [t.ok, bulk_pos hx, hy] with ok hp hy
    have hw : CAt 2 B.W x := by est [ok.smooth_W]
    rewrite [Twist.comm_section s hp hw hy]
    simp only [Twist.gen_turn_turn _ _ _ hp hw hy]
    rfl
  have hc (n) := (t.catchV hx s n).val
  have ht (m n) := (sym_turn (t.catchV hx s n) (bulk_cap hx) m).val
  est [(t.ell hx).val, t.gen_ell hx s]
  weigh

lemma comm_time {G : Gauge} (s) (hy : Ev (CAt 2 Y x))
    (h : ∀ m, G.Dom (turn m Y x) d) :
    G.Dom (B.W.gen s (pd 0 Y) x - pd 0 (B.W.gen s Y) x)
      ((1 + ε / rad x) * d) := by
  apply reshape
  · evt [t.ok, bulk_pos hx, hy] with ok hp hy
    have hw : CAt 1 B.W x := by est [ok.smooth_W]
    rw [Twist.gen_time s hp hw hy, sub_sub_cancel_left]
  est [(t.v hx s).con_time.val.of_ordinary (G := G)]

lemma split (s) (hy : Ev (CAt 2 Y x)) :
    ordinary.Dom
      (rad x ^ 2 * principal B.W.G Y x -
        (B.W.sectionOp Y x - rad x ^ 2 * B.W.gen s (B.W.gen (!s) Y) x))
      (rad x * ‖grad4 Y x‖) := by
  apply reshape
  · evt [t.ok, bulk_pos hx, hy] with ok hp hy
    have hw : CAt 1 B.W x := by est [ok.smooth_W]
    rw [Twist.split s hp hw hy, add_sub_cancel_left]
  have ho (m n) := (sym_turn (sym_omega (G := ordinary) K (bulk_cap hx) n) (bulk_cap hx) m).val
  have hg : ordinary.Dom (grad4 Y x) ‖grad4 Y x‖ := by weigh
  est [(t.ell hx).val, t.gen s (t.dirV hx (!s)).con_grad.val]
  weigh [bulk hx]

lemma gradient_from_motion (s)
    (h : ∀ m, K.g.Dom (turn m Y x) d)
    (ht : K.g.Dom (pd 0 Y x) (d / rad x))
    (hg : K.g.Dom (B.W.gen s Y x) (d / rad x)) :
    K.g.Dom (grad4 Y x) (d / rad x) := by
  have hv := (t.v hx s).val.of_ordinary (G := K.g)
  have hr : K.g.Dom (fderiv ℝ Y x (normal x)) (d / rad x) := by
    apply reshape
    · evt []
      exact (sub_eq_iff_eq_add.mp (eq_sub_iff_add_eq.mpr (Twist.gen_eq B.W s Y x).symm))
    est
    weigh [bulk hx]
  refine .pi fun i => ?_
  change K.g.Dom (pd i Y x) _
  have hw : K.g.Dom (rad x ^ 2 * pd i Y x) (d * rad x) := by
    simp only [Twist.grad_split]
    est
    weigh
  weigh [hx, hw]

lemma principal_from_motion (s) (hy : Ev (CAt 2 Y x))
    (h : ∀ m n, K.g.Dom (turn m (turn n Y) x) d)
    (hd : K.g.Dom (grad4 Y x) (d / rad x))
    (hg : K.g.Dom (grad4 (B.W.gen s Y) x) (d / rad x ^ 2)) :
    K.g.Dom (principal B.W.G Y x) (d / rad x ^ 2) := by
  have hs : K.g.Dom (B.W.sectionOp Y x) d := by
    unfold Twist.sectionOp
    est [(t.ell hx).val.of_ordinary (G := K.g)]
    weigh
  have he := (t.split hx (!s) hy).of_ordinary (G := K.g)
  simp only [Bool.not_not] at he
  have hp : K.g.Dom (rad x ^ 2 * principal B.W.G Y x) d := by
    apply fill_diff (he.trans (by weigh [hd]))
    est [t.gen (!s) hg]
    weigh
  weigh [hp, hx]

end Table

namespace Halo
variable {u : Pt → E}

lemma gen {W : Twist} (hu : Halo u) (hw : Regular W) (s) :
    Halo (W.gen s u) :=
  hu.via (by intro x hx; est [hu.reg]) fun x h => by
    rw [W.gen_congr s h, W.gen_fderiv]; simp

lemma section_op {W : Twist} {f : ScalF} (hf : Halo f) (hw : Regular W) :
    Halo (W.sectionOp f) :=
  .sum fun m => .sum fun n => ((hf.turn_halo n).turn_halo m).mul (by intro x hx; est)

end Halo

/-! ## Angular integration by parts -/

section
variable {r : ℝ} {f g : ScalF}

lemma rim_turn (hr : 0 < r) (hf : Halo f) (m) : rim (turn m f) r = 0 := by
  rw [rim, integral_areaT ((hf.turn_halo m).rim_int hr)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) (integral_zero ..)
  have h (x : X 3) (hx : x ∈ shell 3) :
      CAt 1 f (seat 0 r (X.cons t x)) := by
    apply (hf.reg _ ?_).lower le_top
    have hz : X.cons t x ∈ shellT 3 := show X.tail _ ∈ shell 3 by rwa [X.tail_cons]
    rw [rad_seat 0 r hz, abs_of_pos hr]; exact hr
  have hh (x) (hx : x ∈ shell 3) : CAt 1 (f ∘ seat 0 r) (X.cons t x) :=
    (h x hx).chain (cAt_seat_at _ _)
  have hg : COn 1 (fun x => (f ∘ seat 0 r) (X.cons t x)) (shell 3) :=
    fun x hx => (hh x hx).chain (by est)
  refine Eq.trans (integral_congr_ae ?_) (integral_rot m.1 m.2 hg)
  filter_upwards [ae_area 3] with x hx
  rw [← seat_scale]
  exact ((rot_slice _ _ (hh x hx).diff1).trans (turn_seat (h x hx) m)).symm

lemma rim_parts (hr : 0 < r) (hf : Halo f) (hg : Halo g) (m) :
    rim (fun x => turn m f x * g x) r = -rim (fun x => f x * turn m g x) r := by
  apply eq_neg_of_add_eq_zero_left
  rw [← rim_add hr ((hf.turn_halo m).mul' hg) (hf.mul' (hg.turn_halo m)),
    ← rim_turn hr (hf.mul' hg) m]
  exact rim_congr hr fun x hx =>
    (turn_mul m ((hf.reg _ hx).lower le_top) ((hg.reg _ hx).lower le_top)).symm

end

/-! ## Angular elliptic estimate -/

/-- Twice angular Laplacian (without the factor 1/2). -/
def twice (f : ScalF) (x) := ∑ m, turn m (turn m f) x

lemma Halo.twice_halo {f} (hf : Halo f) : Halo (twice f) :=
  .sum fun m => (hf.turn_halo m).turn_halo m

lemma twice_slice {f : ScalF} {t : ℝ} {x : X 3} (hf : CAt 2 f (X.cons t x)) :
    twice f (X.cons t x) = 2 * angLap (fun y => f (X.cons t y)) x := by
  rw [angLap_slice hf]
  unfold twice turn angLapT
  rw [Fintype.sum_prod_type]
  simp

lemma twice_turn {f : ScalF} (hf : Halo f) {z} (hz : 0 < rad z) (m) :
    twice (turn m f) z = turn m (twice f) z := by
  obtain ⟨t, x, rfl⟩ : ∃ t x, X.cons t x = z := ⟨_, _, X.cons_tail _⟩
  let u := fun y => f (X.cons t y)
  have hu : CAt 3 u x := by unfold u; est [hf.reg]
  have he : ∀ᶠ y in 𝓝 x, CAt 2 f (X.cons t y) :=
    (show ContinuousAt (X.cons t) x from
      (by est : CAt 1 (X.cons t) x).continuousAt).eventually
        (((hf.reg _ hz).lower le_top).ev (by decide))
  rw [twice_slice (by est [hf.reg] : CAt 2 (turn m f) (X.cons t x))]
  have h1 : (fun y => turn m f (X.cons t y)) =ᶠ[𝓝 x] rot m.1 m.2 u :=
    he.mono fun y hy => (rot_slice _ _ (hy.diff (by decide))).symm
  have h2 : (fun y => twice f (X.cons t y)) =ᶠ[𝓝 x]
      fun y => (2 : ℝ) • angLap u y :=
    he.mono fun y hy => twice_slice hy
  have hd : CAt 1 (angLap u) x := hu.angLap (by decide)
  unfold turn at *
  rw [angLap_local h1, angLap_rot _ _ hu,
    ← rot_slice _ _ ((hf.twice_halo.reg _ hz).diff le_top),
    rot_local _ _ h2, rot_const_smul _ _ _ hd.diff1, smul_eq_mul]

section
variable {f : ScalF} (hf : Halo f) {r : ℝ} (hr : 0 < r)
include hf hr

lemma slice_first (m) :
    slice (turn m f) r ^ 2 ≤ slice f r * slice (turn m (turn m f)) r := by
  rw [slice_sq, rim_parts hr hf (hf.turn_halo m)]
  exact (neg_le_abs _).trans (rim_le hr hf ((hf.turn_halo m).turn_halo m))

lemma sum_first :
    ∑ m, slice (turn m f) r ^ 2 = -rim (fun x => f x * twice f x) r := by
  simp only [slice_sq, twice, Finset.mul_sum]
  rw [rim_sum hr (fun m => hf.mul' ((hf.turn_halo m).turn_halo m)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => rim_parts hr hf (hf.turn_halo m) m

lemma sum_second :
    ∑ m, ∑ n, slice (turn n (turn m f)) r ^ 2 = slice (twice f) r ^ 2 := by
  calc
    _ = ∑ m, rim (fun x => turn m (turn m f) x * twice f x) r := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sum_first (hf.turn_halo m) hr,
        rim_parts hr (hf.turn_halo m) hf.twice_halo]
      congr 1
      exact rim_congr hr fun x hx => by rw [twice_turn hf hx]
    _ = _ := by
      rw [← rim_sum hr (fun m => ((hf.turn_halo m).turn_halo m).mul' hf.twice_halo),
        slice_sq]
      simp only [← Finset.sum_mul]
      rfl

lemma slice_second (m n) :
    slice (turn m (turn n f)) r ≤ slice (twice f) r := by
  apply le_of_sq_le_sq _ (slice_nonneg ..)
  rw [← sum_second hf hr]
  refine LE.le.trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ n))
  · exact Finset.single_le_sum (f := fun i => slice (turn i (turn n f)) r ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end

lemma slice_sum {r : ℝ} (hr : 0 < r) {ι : Type} [Fintype ι] {f : ι → ScalF}
    (hf : ∀ i, Halo (f i)) :
    slice (fun x => ∑ i, f i x) r ≤ ∑ i, slice (f i) r :=
  norm2_sum_le' (fun i _ => (hf i).mem hr)

lemma slice_sub {r : ℝ} (hr : 0 < r) {f g : ScalF} (hf : Halo f) (hg : Halo g) :
    slice (fun x => f x - g x) r ≤ slice f r + slice g r :=
  norm2_sub_le (hf.mem hr) (hg.mem hr)

lemma slice_mul (f : ScalF) (r c : ℝ) :
    slice (fun x => c * f x) r = |c| * slice f r :=
  norm2_const_smul (f := fun z => f (scaleTail r z)) c

/-- A slice estimate for `twice` (then for any two rotations) via
`sectionOp`, absorbing the small angular perturbation. -/
lemma elliptic {f : ScalF} {W : Twist} (hf : Halo f) (hw : Regular W)
    (hs : ∀ x, W.Small x) {r} (hr : 0 < r) :
    slice (twice f) r ≤ 3 * slice (W.sectionOp f) r := by
  let e (m n) : ScalF := fun x => W.angular x m n * turn m (turn n f) x
  have he (m n) : Halo (e m n) :=
    ((hf.turn_halo n).turn_halo m).mul (by intro x hx; est)
  have h0 : (0 : ℝ) ≤ 1 / 10000 := by norm_num
  have h (m n) : slice (e m n) r ≤ 1/10000 * slice (twice f) r := by
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left (slice_second hf hr m n) h0)
    apply norm2_le_mul h0 (((hf.turn_halo n).turn_halo m).mem hr)
    intro z
    dsimp only [e]
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_le_pi_norm _ n).trans ((norm_le_pi_norm _ m).trans (hs _).elliptic)
  have eq : (fun x => 1/2 * twice f x) =
      fun x => (∑ m, ∑ n, e m n x) - W.sectionOp f x := by
    funext x
    ein_tensor [twice, e, Twist.sectionOp, Twist.ell]
  have h' : slice (fun x => 1/2 * twice f x) r ≤
      (∑ _m : Rot, ∑ _n : Rot, 1/10000 * slice (twice f) r) + slice (W.sectionOp f) r := by
    rw [eq]
    have hem m := Halo.sum (he m)
    apply (slice_sub hr (.sum hem) (hf.section_op hw)).trans
    apply add_le_add _ le_rfl
    exact (slice_sum hr hem).trans (Finset.sum_le_sum fun m _ =>
      (slice_sum hr (he m)).trans (Finset.sum_le_sum fun n _ => h m n))
  simp only [slice_mul, Finset.sum_const, Finset.card_univ, Rot, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul] at h'
  price! only [h', slice_nonneg (twice f) r]

/-! ## Differentiation along rings -/

lemma Twist.v_zero (s) (x : Pt) (m) : (0 : Twist).v s x m = 0 := by
  simp [Twist.v]

lemma Twist.flat_gen (s) (f : Pt → E) (x) :
    (0 : Twist).gen s f x =
      fderiv ℝ f x (normal x) - poleSign s • pd 0 f x := by
  simp [(0 : Twist).gen_eq, Twist.v_zero]

section
variable (s : Bool)

lemma flight_vector {r : ℝ} (hr : 0 < r) {z} (hz : z ∈ shellT 3) :
    HasDerivAt (fun r => flight s r z)
      ((0 : Twist).dirV s (flight s r z)) r := by
  rw [hasDerivAt_pi]
  simp only [Twist.dirV, Twist.v_zero, zero_smul, Finset.sum_const_zero, add_zero,
    normal, dir_flight _ hr hz]
  unfold flight
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa [seat, e₀] using
      (((hasDerivAt_id' r).const_mul (-poleSign s)).const_add (z 0))
  | succ i =>
    simpa [seat, e₀] using ((hasDerivAt_id' r).const_mul (poleSign s)).mul_const (X.tail z i)

private def slab (R : ℝ) : Set Pt := {z ∈ shellT 3 | z 0 ∈ Icc (-R) R}

private lemma restrict_flight {r : ℝ} (hr : 0 < r) {f : ScalF} (hf : Halo f) :
    ∀ᶠ R in atTop,
      (fun t => ∫ z in slab R, f (flight s t z) ∂areaT 3) =ᶠ[𝓝 r] rim f := by
  obtain ⟨T, hT⟩ := hf.short
  filter_upwards [eventually_ge_atTop (T + 4*r)] with R hR
  filter_upwards [Ioo_mem_nhds hr (lt_add_of_pos_right r hr)] with t ht
  rw [← integral_flight s _ f]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_areaT 3] with z hz he
  apply hT
  · rw [rad_flight _ ht.1 hz]; exact ht.1
  · rw [rad_flight _ ht.1 hz, flight, seat_head]
    have hb : R < |z 0| := not_le.mp fun h => he ⟨hz, abs_le.mp h⟩
    cases s <;> simp only [poleSign_true, poleSign_false] <;> price! only [ht, hb, hR]

lemma rim_diff {f : ScalF} (hf : Halo f) {r} (hr : 0 < r) :
    CAt ⊤ (rim f) r ∧
    deriv (rim f) r = rim ((0 : Twist).gen s f) r := by
  have hg := hf.gen (W := 0) (fun _ _ => CAt.const _) s
  obtain ⟨R, h₁, h₂⟩ := ((restrict_flight s hr hf).and (restrict_flight s hr hg)).exists
  have hS : IsCompact (slab R) := isCompact_shellT 3 isCompact_Icc
  have hj : IntJet ⊤ ((areaT 3).restrict (slab R)) (fun t z => f (flight s t z)) r := by
    apply intJet_compact hS
    intro z hz
    change CAt ⊤ (fun p => f (flight s p.1 p.2)) (r, z)
    unfold flight
    est [hf.reg]
    change 0 < rad (flight s r z)
    rw [rad_flight s hr hz.1]
    exact hr
  refine ⟨hj.reg.congr h₁.symm, ?_⟩
  rw [← h₂.self_of_nhds, ← h₁.deriv_eq, ← fderiv_apply_one_eq_deriv, hj.fderiv_apply le_top]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
  have hx : 0 < rad (flight s r z) := by rw [rad_flight s hr hz.1]; exact hr
  rw [fderiv_apply_one_eq_deriv, Twist.gen_fderiv]
  exact (((hf.reg _ hx).diff le_top).hasFDerivAt.comp_hasDerivAt r
    (flight_vector s hr hz.1)).deriv

end

/-- Angular divergence of drift. -/
def Twist.expansion (W : Twist) (s : Bool) (x : Pt) :=
  ∑ m, turn m (W.v s) x m

lemma rim_transport {f : ScalF} (hf : Halo f) {r} (hr : 0 < r)
    {W : Twist} (hw : Regular W) (s) :
    deriv (rim f) r =
      rim (fun x => W.gen s f x + W.expansion s x * f x) r := by
  have hg (m) : Halo (fun x => W.v s x m * f x) :=
    hf.mul (by intro x hx; est)
  have h0 : Halo ((0 : Twist).gen s f) := hf.gen (fun _ _ => CAt.const _) s
  calc
    _ = rim (fun x => (0 : Twist).gen s f x +
          ∑ m, turn m (fun y => W.v s y m * f y) x) r := by
      have ht m := (hg m).turn_halo m
      rw [(rim_diff s hf hr).2, rim_add hr h0 (.sum ht), rim_sum hr ht,
        Finset.sum_eq_zero (fun m _ => rim_turn hr (hg m) m), add_zero]
    _ = _ := by
      refine rim_congr hr fun x hx => ?_
      rw [Twist.flat_gen, W.gen_eq, Twist.expansion]
      have hu := hf.reg x hx
      simp (disch := est) only [turn_mul, turn_app,
        Finset.sum_add_distrib, ← Finset.sum_mul, smul_eq_mul]
      rw [add_comm (_ * f x), ← add_assoc]

lemma rim_energy {f : ScalF} (hf : Halo f) {r} (hr : 0 < r)
    {W : Twist} (hw : Regular W) (s) :
    deriv (fun t => slice f t ^ 2) r =
      rim (fun x => (2 * W.gen s f x + W.expansion s x * f x) * f x) r := by
  simp only [slice_sq, rim_transport (hf.mul' hf) hr hw s]
  refine rim_congr hr fun x hx => ?_
  have h : CAt 1 f x := (hf.reg _ hx).lower le_top
  rw [W.gen_mul s h h]
  ring

lemma gen_send (W : Twist) (s : Bool) {g : Pt → E} (hg : PlaneData g) {x} (hx : 0 < rad x) :
    W.gen s (g ∘ sonde s) x =
      ∑ m, W.v s x m • turn m (g ∘ sonde s) x := by
  rw [W.gen_eq, add_eq_right, ← Twist.flat_gen, Twist.gen_fderiv]
  let t := rad x
  let z := sonde s x
  have hz : z ∈ shellT 3 := sonde_mem s hx
  have he : flight s t z = x := flight_sonde s x
  have hd := (((send_halo s hg).reg _ (he.symm ▸ hx)).diff le_top).hasFDerivAt.comp_hasDerivAt t
    (flight_vector s hx hz)
  rw [← he]
  apply hd.unique
  refine (hasDerivAt_const t (g z)).congr_of_eventuallyEq ?_
  exact (lt_mem_nhds hx).mono fun _ h => congrArg g (sonde_flight s h hz)

/-! ## Radial integration with a Gronwall factor -/

def orient (x y : ℝ) : ℝ := if x ≤ y then 1 else -1

lemma ftc_rad {x y : ℝ} {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (h : ∀ t, 0 < t → HasDerivAt f (orient x y * g t) t) (hx : 0 < x) (hy : 0 < y) :
    f y - f x ≤ ∫ t, (uIoc x y).indicator
      (fun t => (g t)⁺ / t ^ 2) t ∂radVol 3 := by
  rw [uIoc, integral_to_rad (le_min hx.le hy.le)]
  have hs : uIcc x y ⊆ Ioi 0 := fun _ ht => lt_of_lt_of_le (lt_min hx hy) ht.1
  have hi := hg.mono hs
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => h t (hs ht)) (continuousOn_const.mul hi).intervalIntegrable,
    intervalIntegral.integral_const_mul]
  apply le_trans _ (integral_mono hi.intervalIntegrable.def'
    (hi.sup continuousOn_const).intervalIntegrable.def' (fun t => le_posPart _))
  apply le_of_eq
  by_cases he : x ≤ y
  · simp [intervalIntegral.integral_of_le he, orient, he]
  · have h' : y ≤ x := le_of_not_ge he
    rw [intervalIntegral.integral_symm]
    simp [intervalIntegral.integral_of_le h', orient, he, uIoc_of_ge h']

def factor (σ C a t : ℝ) :=
  Real.exp (-(σ * C) * (t + a * Real.log t))

/-- Derivative of `factor * f` in direction `σ = ±1`. -/
def rate (σ C a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  factor σ C a t * (σ * deriv f t - C * (1 + a/t) * f t)

lemma energy_path (C a : ℝ) {f : ℝ → ℝ} (hf : ∀ t, 0 < t → CAt 1 f t)
    {x y} (hx : 0 < x) (hy : 0 < y) :
    factor (orient x y) C a y * f y - factor (orient x y) C a x * f x ≤
      ∫ t, (uIoc x y).indicator
        (fun t => (rate (orient x y) C a f t)⁺ / t ^ 2) t ∂radVol 3 := by
  refine ftc_rad (f := fun t => factor (orient x y) C a t * f t) ?_ ?_ hx hy
  · intro t ht
    have h := hf t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    have hd : CAt 0 (deriv f) t := by
      simpa only [fderiv_apply_one_eq_deriv] using
        (by est : CAt 0 (fun y => fderiv ℝ f y 1) t)
    have hr : CAt 0 (rate (orient x y) C a f) t := by
      unfold rate factor; est
    exact hr.continuousAt.continuousWithinAt
  · intro t ht
    convert! ((((hasDerivAt_id' t).add ((Real.hasDerivAt_log ht.ne').const_mul a)).const_mul
      (-(orient x y * C))).exp.mul (hf _ ht).diff1.hasDerivAt) using 1
    unfold rate factor
    simp only [Pi.add_apply]
    have hs : orient x y ^ 2 = 1 := by unfold orient; split <;> simp
    tens_ring [hs]

/-! ## Integrating factor

Use √log(k) in place of the ordinary constant multiplying the feedback,
to avoid any uniformity requirement as we test at generic radii.
-/

section
variable (K)

lemma log_pos : Ev (0 < Real.log k) := Ev.all (Real.log_pos K.one_lt)

lemma log_large : ¬ ordinary.Dom (Real.log k) 1 := by
  rintro ⟨c, h⟩
  suffices Ev False from Ev.const_iff.mp this
  have he : Ev (c < Real.log k) := K.log_tendsto.eventually (eventually_gt_atTop c)
  evt [h, he]
  price only [h, he]

lemma exp_cost {x : ℋ ℝ} (h : ordinary.Dom x (√(Real.log k))) :
    K.g.Dom (Real.exp x) 1 := by
  intro d hd
  have h' : Ev (|x| ≤ Real.log k * d) := by
    weigh [h, hd, log_large K, log_pos K]
  evt [h']
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_one, mul_one,
    Real.rpow_def_of_pos K.pos, Real.exp_le_exp]
  exact (le_abs_self _).trans h'

end

variable {r : ℋ ℝ}

lemma bulk_wheel (h : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) :
    Ev (0 < r ∧ r ≤ wheel k r ∧ wheel k r ≤ 2 * r) := by
  evt [h, bulkP h] with h hp
  rw [wheel, min_eq_right h.2, two_mul]
  exact ⟨hp, le_add_of_nonneg_right (inv_pos.mpr K.pos).le, add_le_add le_rfl h.1⟩

lemma factor_cost (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1))
    {σ : ℋ ℝ} (hs : Ev (|σ| = 1)) :
    let w : ℋ ℝ := factor σ (√(Real.log k)) ε r
    K.g.Dom w 1 ∧ K.g.Dom (1 : ℋ ℝ) w ∧ Ev (0 < w) := by
  have h : Ev (|Real.log r| ≤ Real.log k) := by
    evt [hr, bulkP hr] with hr hp
    rw [abs_of_nonpos (Real.log_nonpos hp.le hr.2), neg_le]
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr K.pos) hr.1
  have hx : ordinary.Dom (-(σ * √(Real.log k)) * (r + ε * Real.log r))
      (√(Real.log k)) := by
    weigh [hs, h, hr, K.log_mag]
  dsimp only [factor]
  refine ⟨exp_cost K hx, ?_, Ev.all (Real.exp_pos _)⟩
  have hn := exp_cost K hx.neg
  simp only [Real.exp_neg] at hn
  weigh [hn]

/-- Ordinary cost A plus an error of size N (up to subpowers). -/
def Feedback (K : Scale) (x A N : ℋ ℝ) :=
  ∃ y : ℋ ℝ, K.g.Dom y N ∧ ordinary.Dom x (|A| + |y|)

lemma Feedback.of_dom {x A N : ℋ ℝ} (h : K.g.Dom x N) :
    Feedback K x A N :=
  ⟨x, h, by weigh⟩

lemma Feedback.rate_bound {σ : ℋ ℝ} {f : ℋ (ℝ → ℝ)} {N : ℋ ℝ}
    (hs : Ev (|σ| = 1)) (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) (hf : Ev (0 ≤ f r))
    (h : Feedback K (deriv f r) ((1 + ε / r) * f r) N) :
    K.g.Dom ((rate σ (√(Real.log k)) ε f r)⁺) N := by
  obtain ⟨y, hy, hd⟩ := h
  let c : ℋ ℝ := √(Real.log k)
  by_cases hp : Ev (0 ≤ rate σ c ε f r)
  · apply reshape
    · evt [hp]; exact posPart_of_nonneg hp
    -- In order for the weighted energy to be increasing,
    -- the feedback term must already be absorbed by y.
    have he : Ev (rate σ c ε f r + factor σ c ε r * (c * (1 + ε/r) * f r) =
        factor σ c ε r * (σ * deriv f r)) := by
      evt []
      rw [rate, ← mul_add, sub_add_cancel]
    dsimp only [c] at *
    weigh [hd, he, hp, factor_cost hr hs, hs, hf, bulkP hr, log_large K, log_pos K, hy]
  · apply reshape
    · evt [Ev.not_iff.mpr hp] with hp
      exact posPart_of_nonpos (le_of_not_ge hp)
    exact .zero

section
variable {lo hi x N : ℋ ℝ}

lemma path_bulk (hb : Ev (k⁻¹ ≤ lo ∧ hi ≤ 1)) (hr : Ev (r ∈ Icc lo hi)) :
    Ev (k⁻¹ ≤ r ∧ r ≤ 1) := by
  evt [hb, hr]
  exact ⟨hb.1.trans hr.1, hr.2.trans hb.2⟩

/-- Apply radial FTC to weighted energy; only the positive part of the derivative
(along the orientation estimated in `Feedback.rate_bound`) need be integrated.
We go straight to a maximum so the square root on the RHS is harmless. -/
lemma gronwall {f : ℋ (ℝ → ℝ)} (hf : Ev (∀ t, 0 ≤ f t))
    (hc : Ev (∀ t, 0 < t → CAt 1 f t))
    (hb : Ev (k⁻¹ ≤ lo ∧ hi ≤ 1)) (hx : Ev (x ∈ Icc lo hi))
    (h0 : K.g.Dom (f x) (N ^ 2))
    (h : ∀ᶠ z in spoke K, Ev (z.x ∈ Icc lo hi) →
      Feedback K (deriv f z.x) ((1 + ε / z.x) * f z.x) (N * √(f z.x) / z.x * z.b))
    (hr : Ev (r ∈ Icc lo hi)) : K.g.Dom (f r) (N ^ 2) := by
  have p (t : ℋ ℝ) : Ev (0 ≤ f t) := by evt [hf]; exact hf _
  have hmax : Ev (∃ y, y ∈ Icc lo hi ∧ IsMaxOn f (Icc lo hi) y) := by
    evt [hc, hb, hx]
    apply isCompact_Icc.exists_isMaxOn ⟨x, hx⟩
    intro t ht
    have ht' := (((inv_pos.mpr K.pos).trans_le hb.1).trans_le ht.1)
    exact (hc t ht').continuousAt.continuousWithinAt
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp hmax
  obtain ⟨hy, peak⟩ := Ev.and_iff.mp hy
  have mx {t : ℋ ℝ} (ht : Ev (t ∈ Icc lo hi)) : Ev (f t ≤ f y) := by
    evt [peak, ht]; exact peak ht
  let σ : ℋ ℝ := orient x y
  let c : ℋ ℝ := √(Real.log k)
  have hs : Ev (|σ| = 1) := by evt []; unfold σ orient; split <;> simp
  let u : ℋ (ℝ → ℝ) := (uIoc x y).indicator fun t =>
    (rate σ c ε f t)⁺ / t ^ 2
  let I : ℋ ℝ := ∫ t, u t ∂radVol 3
  have hi' : K.g.Dom I (N * √(f y)) := by
    apply spoke_integral
    filter_upwards [h, spoke_one K] with z hz ho
    by_cases he : Ev (z.x ∈ uIoc x y)
    · have hm : Ev (z.x ∈ Icc lo hi) := by
        evt [hx, hy, he]
        exact uIcc_subset_Icc hx hy ⟨he.1.le, he.2⟩
      apply reshape
      · evt [he]; exact indicator_of_mem he _
      dsimp only [c]
      have ht := path_bulk hb hm
      have hw := Feedback.rate_bound hs ht (p _) (hz hm)
      weigh [hw, p y, p z.x, mx hm, bulk_wheel ht, ho (Ev.and_iff.mp ht).2]
    · apply reshape
      · evt [Ev.not_iff.mpr he] with he; exact indicator_of_notMem he _
      exact .zero
  have hx' := path_bulk hb hx
  have hy' := path_bulk hb hy
  have he : Ev (factor σ c ε y * f y ≤ I + factor σ c ε x * f x) := by
    evt [bulkP hx', bulkP hy', hc] with hx hy hc
    exact sub_le_iff_le_add.mp (energy_path c ε hc hx hy)
  dsimp only [c] at he
  weigh [he, p y, h0, hi', factor_cost hx' hs, factor_cost hy' hs, p r, mx hr]

end

/-! ## Slice transport -/

lemma slice_ev (f : ℋ ScalF) (t : ℋ ℝ) : Ev (0 ≤ slice f t) :=
  Ev.all (slice_nonneg ..)

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B) {N : ℋ ℝ}
include t

lemma regW : Ev (Regular B.W) := by
  evt [t.ok] with o; exact fun x _ => o.smooth_W x

lemma expansion (s) {x : ℋ Pt} (hx : Ev (k⁻¹ ≤ rad x ∧ rad x ≤ 2)) :
    ordinary.Dom (B.W.expansion s x) (1 + ε / rad x) := by
  unfold Twist.expansion
  est [fun m => (sym_turn (t.v hx s) (bulk_cap hx) m).val]

variable {f : ℋ ScalF}

lemma energy_rate (s : Bool) (hf : Ev (Halo f)) (hr : Ev (k⁻¹ ≤ r ∧ r ≤ 1)) :
    ordinary.Dom (deriv (fun t => slice f t ^ 2) r)
      ((slice (B.W.gen s f) r + (1 + ε / r) * slice f r) * slice f r) := by
  apply reshape
  · evt [hf, t.regW, bulkP hr] with hf hw hr
    exact rim_energy hf hr hw s
  apply hoop_integral
  have hp := bulkP hr
  have hg : Ev (Halo (B.W.gen s f)) := by
    evt [hf, t.regW] with hf hw; exact hf.gen hw s
  filter_upwards [hoop_rad hp, hoop_budget hp hf, hoop_budget hp hg] with z hz hu hv
  weigh [t.expansion s (bulk_of hr hz), hu, hv, hz, hp, slice_ev f r, slice_ev (B.W.gen s f) r,
    rad_Ev z.x]

/-- Slice transport estimate on an interval of radius. The source cost
is measured by a generic spoke budget; feedback is an additional
ordinary-constant term, absorbed via Gronwall. -/
lemma convey (s : Bool) (hf : Ev (Halo f)) {lo hi start : ℋ ℝ}
    (hb : Ev (k⁻¹ ≤ lo ∧ hi ≤ 1)) (hx : Ev (start ∈ Icc lo hi))
    (h0 : K.g.Dom (slice f start) N)
    (h : ∀ᶠ z in spoke K, Ev (z.x ∈ Icc lo hi) →
      Feedback K (slice (B.W.gen s f) z.x)
        ((1 + ε / z.x) * slice f z.x) (N / z.x * z.b))
    (hr : Ev (r ∈ Icc lo hi)) : K.g.Dom (slice f r) N := by
  apply Gauge.probe_dom_of_sq
  refine gronwall (f := fun r => slice f r ^ 2)
    (Ev.all fun _ => sq_nonneg _) ?_ hb hx (h0.pow _) ?_ hr
  · evt [hf]
    intro r hr
    simp only [slice_sq]
    exact (rim_diff s (hf.mul' hf) hr).1.lower le_top
  filter_upwards [h] with z h hz
  obtain ⟨y, hy, hd⟩ := h hz
  have hz' := path_bulk hb hz
  refine ⟨y * slice f z.x, ?_, (t.energy_rate s hf hz').trans ?_⟩
  · weigh [hy]
  · weigh [hd]

lemma convey_hoop (s : Bool) (hf : Ev (Halo f)) {lo hi start : ℋ ℝ}
    (hb : Ev (k⁻¹ ≤ lo ∧ hi ≤ 1)) (hx : Ev (start ∈ Icc lo hi))
    (h0 : K.g.Dom (slice f start) N)
    (h : ∀ᶠ z in spoke K, Ev (z.x ∈ Icc lo hi) →
      ∀ᶠ p in hoop z.x, K.g.Dom (B.W.gen s f p.x) (N / z.x * z.b * p.b))
    (hr : Ev (r ∈ Icc lo hi)) : K.g.Dom (slice f r) N :=
  t.convey s hf hb hx h0
    (h.mono fun _ h hz => Feedback.of_dom (hoop_dom (h hz))) hr

end Table

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
