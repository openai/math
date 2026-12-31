module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Motion.Kinematics
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.PhysicalEstimates
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-! # Two panels at a knot

Instantaneous comparison in Paper V §13, including the epoch
velocity estimate from curl and the transfer telescope back into
age charts. We work at a single knot of synchronized epochs (here
"synchronized" means the epoch indices to compare, ages, and knot
indices are matched, not that times coincide).

* `Snap` is everything needed in a snapshot; `Pair` has the
  comparison inputs.
* `Pair.curl_match` assembles the local residual bounds into a
  curl bound on a large epoch ball.
* `Pair.recover` gets velocity matching nearby too.
* `Pair.speed` improves the value comparison in epoch coordinates.
* `Pair.mismatch` prices the discrepancy of velocity prediction
  errors in moving coordinates, on work buffers. It combines the
  high-order bounds on reconstruction and transfer discrepancies
  (`jet_z` and `jet_T`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes
open StableCascade
open PhysicalCascade
open Prober
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery

open scoped Analysis.VectorCalculus.FastVector
open ReturningProfiles Analysis.AsymptoticField StableCascade.PhysicalRecovery
  StableCascade.Calendar StableCascade.PhysicalCascade.Lens Set Metric Locking

public section

open Chronicle

variable [Scale] [Params] [Calendar] [Almanac] [Markers] [Cinema]

/-- Difference of actual velocity minus own prediction within the work area,
from difference of actual vorticity minus own report on shells.
Also gives the improved velocity estimate on a large ball
(to feed back to `GI`). History `h` first (tip), `g` second (base). -/
class Equipped (i : ℕ) : Prop where
  instant {p} {h g : History i} {e f σ} :
    h.Good p → g.Good p →
    GI.Pair p h e g f σ →
    Motion.Switch i σ h e g f →
    (∀ a ≤ maxAge, ∀ j ≤ K i, Echo.Bond i a j σ (h.spot e a j) (g.spot f a j)) →
    (∀ a ≤ maxAge, ∀ j ≤ K i, ∀ x ∈ Lens.shell i a j,
      ‖rise σ (curl (g.u f a j) - (g.spot f a j).q)
               (curl (h.u e a j) - (h.spot e a j).q) x‖ ≤ (high 960 i)⁻¹) →
    GI.Recovered h e g f σ ∧
      (Motion.Read p h e g f σ →
      ∀ a ≤ active, ∀ j, Positive i j →
        VentPrice i a j (m + 1)
          (rise σ (g.u f a j - (g.spot f a j).inner i a)
            (h.u e a j - (h.spot e a j).inner i a)))

class Licensed : Prop where
  good : Ev i, Equipped i

end

attribute [local trop_rule] radial_pos length_pos

/-! ## From curl to velocity, on matched panels

Paper V §13. First recover each small error (physical velocity minus
model) separately. Thus *before* passing to differences, we may move
the sampling point of the second error or its curl a little. Feed the
normalized discrepancy through the **same** spatial estimate; the low
frequency term uses the discrepancy on a much larger ball, at modest
accuracy. This avoids charging changes of the Biot–Savart kernel even at
the far end of the panel.
-/

section

variable [Scale] [p : Params]

/-- Small displacement allowed when matching. -/
def Nearby (i : ℕ) (σ : ℝ) (x y : R3) : Prop :=
  ‖x - y‖ ≤ σ / high 950.9 i * d x

def KernelOK (i : ℕ) : Prop :=
  ∃ C, 1 ≤ C ∧ C ≤ high 950 i ∧ CurlEstimate C

variable {i : ℕ} {σ : ℝ}

lemma Nearby.refl (x : R3) (hσ : 0 ≤ σ) : Nearby i σ x x := by
  unfold Nearby
  rw [sub_self, norm_zero]
  exact mul_nonneg (div_nonneg hσ (scalePower_pos ..).le) (d_pos x).le

end

/-! ## Snapshots -/

lemma safe_vel {v : Flow} (f : Frame) (hv : Safe v) : Safe (f.vel v) := by
  refine ⟨f.smooth_vel hv.smooth, funext fun x => ?_⟩
  rw [Frame.divg_vel _ hv.diff, hv.sol, Pi.zero_apply, mul_zero]
  rfl

lemma curl_sub {u v : Flow} (hu : Safe u) (hv : Safe v) :
    curl (u - v) = curl u - curl v :=
  funext fun x => curl_op.sub_pi (hu.diff x) (hv.diff x)

def others (p : GeoBudget) (a : ℕ) := (Finset.range (p.W + 1)).erase a

lemma count (p : GeoBudget) (a : ℕ) : ((others p a).card : ℝ) ≤ p.B := by
  refine le_trans ?_ (Panel.width p)
  exact_mod_cast (Finset.card_erase_le ..).trans (Finset.card_range _).le

section

variable [Scale] [params : Params] [Calendar] [Almanac] [Markers] [Cinema]

/-- One snapshot. -/
structure Snap (i j : ℕ) (p : GeoBudget) where
  spot : ℕ → Spot
  f : ℕ → Frame
  v : Flow

variable {i j : ℕ} {p : GeoBudget}

namespace Snap

variable (s : Snap i j p)

/-- Age panel. -/
def g : Panel Ctrl := fun a => (s.spot a).site i a j

/-- Error in epoch coordinates. -/
def w : Flow := s.v - s.g.field p s.f

def u (a : ℕ) : Flow := (s.f a).vel s.v

/-- Vorticity residual in age coordinates. -/
def y (a : ℕ) : Flow := curl (s.u a) - (s.spot a).q

/-- Velocity residual in age coordinates. -/
def mismatch (a : ℕ) : Flow := s.u a - (s.spot a).inner i a

/-- Local coordinates. -/
abbrev loc (a : ℕ) (X : R3) := (s.f a).symm.space X

/-- Also in epoch coordinates, error from site prediction to panel model. -/
def transfer (a : ℕ) : Flow :=
  (s.f a).symm.vel ((s.spot a).inner i a) - s.g.field p s.f

/-- Boosted panel model. -/
def model (a : ℕ) := (s.f a).vel (s.g.field p s.f)

/-- Reconstruction discrepancy and transfer discrepancy,
in age coordinates. -/
def z (a : ℕ) := s.u a - s.model a
def T (a : ℕ) := (s.spot a).inner i a - s.model a

lemma z_eq (a : ℕ) : s.z a = (s.f a).pull s.w := Frame.vel_sub_vel ..

lemma T_eq (a : ℕ) : s.T a = (s.f a).pull (s.transfer a) := by
  rw [transfer, ← Frame.vel_sub_vel, Frame.vel_vel_symm]
  rfl

def part (a b : ℕ) := (s.f a).vort ((s.f b).symm.vort (s.spot b).q)

/-- Other-age vorticity in age coordinates. -/
def stray (a : ℕ) := ∑ b ∈ others p a, s.part a b

lemma mismatch_eq (a : ℕ) : s.mismatch a = s.z a - s.T a :=
  (sub_sub_sub_cancel_right ..).symm

end Snap

structure Valid (s : Snap i j p) : Prop where
  cost : Cost i p
  panel : s.g.Good p s.f
  aim : s.g.Aimed p s.f s.v
  seen : ∀ a ≤ p.W, Seen i a j (s.spot a)
  joined : ∀ a < p.W, Joined i a j (s.spot (a + 1)) (s.spot a)
  v : Safe s.v
  close : p.toParam.Close s.v (s.g.field p s.f)

/-- Inputs from admissible slot secants, kinematics, a coarser
velocity bound and shell discrepancy. -/
structure Pair (σ : ℝ) (s t : Snap i j p) : Prop where
  left : Valid s
  right : Valid t
  pos : 0 < σ
  bond : ∀ a ≤ p.W, Echo.Bond i a j σ (s.spot a) (t.spot a)
  place : ∀ a ≤ p.W, Locks (s.f a) (t.f a) (σ / high 951.05 i)
  coarse : ∀ X, d X ≤ p.R → ‖s.v X - t.v X‖ ≤ σ * high 951.6 i / d X
  shell_diff : ∀ a ≤ p.W, ∀ x ∈ shell i a j, ‖s.y a x - t.y a x‖ ≤ σ * (high 960 i)⁻¹

variable {s t : Snap i j p} {σ : ℝ} {a b : ℕ} {x X Y : R3}

/-! ## On one panel -/

namespace Valid

variable (h : Valid s)
include h

lemma field : Safe (s.g.field p s.f) := ⟨h.panel.higher.smooth, funext h.panel.model.sol⟩
lemma w : Safe s.w := h.v.sub h.field
lemma u : Safe (s.u a) := safe_vel _ h.v
lemma model : Safe (s.model a) := safe_vel _ h.field
lemma z : Safe (s.z a) := h.u.sub h.model

lemma curl_model (ha : a ≤ p.W) : curl (s.model a) - (s.spot a).q = s.stray a := by
  rw [Snap.model, Frame.curl_vel _ h.field.diff,
    ← (s.f a).vort_vort_symm (s.spot a).q, ← Frame.vort_sub]
  funext x
  rw [Frame.vort, Pi.sub_apply]
  change _ • transp _ (curl _ _ - (s.f a).symm.vort (s.g a).q _) = _
  rw [h.panel.other ha, map_sum, Finset.smul_sum, Snap.stray, Finset.sum_apply]
  rfl

lemma curl_z (ha : a ≤ p.W) : curl (s.z a) = s.y a - s.stray a := by
  rw [Snap.z, curl_sub h.u h.model, ← h.curl_model ha, Snap.y, sub_sub_sub_cancel_right]

lemma curl_w (ha : a ≤ p.W) : curl s.w = (s.f a).symm.vort (s.y a - s.stray a) := by
  rw [← h.curl_z ha, s.z_eq, Frame.curl_pull _ h.w.diff, Frame.vort_symm_vort]

lemma y_bound (ha : a ≤ p.W) (hx : x ∈ shell i a j) : ‖s.y a x‖ ≤ (high 960 i)⁻¹ := by
  have step := (h.panel.ok _ ha).aim_bound _ hx _ (h.aim a ha _)
  rw [← h.cost.h]
  exact step.trans (div_le_self p.curl_pos.le (one_le_pow₀ p.one_le_B))

/-- Later ages along the inward path are also on the cabin. -/
lemma inward (hab : a ≤ b) (hb : b ≤ p.W) (hx : s.loc a X ∈ cabin i) :
    s.loc b X ∈ cabin i := by
  rcases hab.eq_or_lt with rfl | lt
  · exact hx
  · exact h.panel.cabin lt hb ((h.panel.ok _ (lt.le.trans hb)).inside_of_cabin hx)

lemma telescope (ha : a < p.W) :
    s.transfer a X =
      (∑ b ∈ Finset.range p.W, s.g.edge s.f a (fun c => (s.g c).r) b X) +
      (s.f p.W).symm.pull (s.g p.W).r X := by
  rw [Snap.transfer, Pi.sub_apply,
    show (s.spot a).inner i a = (s.g a).r + (s.g a).b + (s.g a).s from rfl]
  exact h.panel.telescope ha (fun c => (s.g c).r) (fun _ _ => rfl)

section

variable [Profile i] (ha : a ≤ p.W) (hj : Positive i j)
include ha hj

lemma focus : Focused i a j (s.spot a) := Profile.focus (h.seen _ ha) hj

lemma inner : Safe ((s.spot a).inner i a) :=
  ⟨(h.focus ha hj).smooth, (h.focus ha hj).sol⟩

lemma T : Safe (s.T a) := (h.inner ha hj).sub h.model

lemma curl_T (hx : x ∈ work i a j) : curl (s.T a) x = -(s.stray a x) := by
  rw [Snap.T, curl_sub (h.inner ha hj) h.model, Pi.sub_apply, (h.focus ha hj).curl hx,
    ← h.curl_model ha, Pi.sub_apply, neg_sub]

end

lemma part (ha : a < p.W) :
    s.part a b = (s.spot (a + 1)).arm.vort (s.part (a + 1) b) := by
  rw [Snap.part, h.panel.placed.link _ ha, Frame.vort_comp]
  rfl

lemma younger (ha : a ≤ p.W) (hx : x ∈ outside i a j)
    (hb : b < a) : s.part a b x = 0 := by
  have hx : s.loc a ((s.f a).space x) ∈ outside i a j :=
    by rwa [Snap.loc, Frame.space_symm_space]
  have zero : (s.spot b).q _ = 0 := h.panel.younger ha hx hb
  rw [Snap.part, Frame.vort, Frame.vort, zero, map_zero, smul_zero, map_zero, smul_zero]

variable [Separated params] [Funded i] [Snapshots i]

lemma older [Stamped i] (hx : s.loc a X ∈ inside i a j)
    (hab : a < b) (hb : b ≤ p.W) :
    0.009 ≤ E i (time i b j) (s.loc b X) := by
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero _ hab)
  | succ b =>
    rw [Snap.loc, h.panel.inward hb]
    exact Lens.through ((Snapshots.armed (h.seen _ hb)).place (.inl (Nat.succ_pos b)))
      (h.panel.up (Nat.le_of_lt_succ hab) (Nat.le_of_succ_le hb) hx)

end Valid

/-! ## Comparing the panels -/

namespace Pair

variable (h : Pair σ s t)
include h

lemma le : σ ≤ 1 := (h.bond 0 (Nat.zero_le _)).le

lemma frames (ha : a ≤ p.W) : FramePair i σ (s.f a) (t.f a) :=
  ⟨h.pos.le, h.le, h.place a ha⟩

variable [Separated params] [Funded i]

/-- Use for leakage comparison and telescope. -/
lemma shift (ha : a ≤ p.W) (near : Nearby i σ X Y) :
    ‖s.loc a X - t.loc a Y‖ ≤ σ / high 950.8 i * d (s.loc a X) := by
  rw [← dist_eq_norm]
  refine ((h.frames ha).from_epoch X Y).trans ?_
  rw [dist_eq_norm]
  unfold Nearby at near
  bank [near, h.left.panel.radial ha X, h.left.cost.B, h.pos]

/-- Produce a comparison point in the second epoch from age coordinates. -/
lemma nearby (ha : a ≤ p.W) (hx : x ∈ zone i a j) :
    Nearby i σ ((s.f a).space x) ((t.f a).space x) :=
  ((h.frames ha).place_error x).trans (by
    bank [(h.left.panel.zone ha hx).1, (h.left.panel.ok _ ha).size _ hx.1, h.left.cost.B, h.pos])

/-- Single-scenario error recovery through two derivatives from GH.
Thus can compare that error and its curl under small moves. -/
lemma move (hX : d X ≤ big 1106 i ^ 2 / 2) (near : Nearby i σ X Y) :
    ‖t.w X - t.w Y‖ ≤ σ * (high 959 i)⁻¹ / d X ∧
      ‖curl t.w X - curl t.w Y‖ ≤ σ * (high 959 i)⁻¹ / d X ^ 2 := by
  have jets z (_ : d X / 2 ≤ d z) (hz : d z ≤ 2 * d X) :
      JetBoundAt 2 1 (d z) t.w z (p.δ / d z) :=
    h.right.close z (by rw [h.right.cost.A]; pay [hX, hz])
  unfold Nearby at near
  have half : ‖X - Y‖ ≤ d X / 2 := by bank [near, h.le]
  refine ⟨(radial_move (by decide) p.delta_pos.le jets half).trans ?_,
    (radial_curl_move p.delta_pos.le jets half).trans ?_⟩ <;>
    bank [near, h.pos, h.right.cost.δ]

section

variable [Echo.Equipped i]

/-- Comparison of a single Biot–Savart contribution to the model.
Suppression on either side of the observation scale; cf. the geometric
bound in V §13.2. -/
lemma body (near : Nearby i σ X Y) (ha : a ≤ p.W) :
    Price σ ((s.f a).symm.pull (s.g a).b X) ((t.f a).symm.pull (t.g a).b Y)
      (high 951.17 i * (s.f a).l / (d X + (s.f a).l)^2) := by
  have step := Echo.Equipped.body_diff (h.bond _ ha) (h.shift ha near)
  exact ((h.frames ha).send step).payTo
    (by bank [h.left.panel.radial ha X, h.left.cost.B, one_le_d (s.loc a X)])

lemma field (X) :
    Price σ (s.g.field p s.f X) (t.g.field p t.f X) (high 951.18 i / d X) := by
  rw [Panel.field_eq, Panel.field_eq]
  refine (Price.sum h.pos.le (M := high 951.175 i / d X) ?_).payTo ?_
  · exact fun a ha =>
      (h.body (Nearby.refl X h.pos.le) (Panel.mem.mp ha)).payTo (by bank [])
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    bank [Panel.width p, h.left.cost.B]

variable [Snapshots i] [Stamped i]

/-! ### Curl comparison at matched points -/

/-- Another age leaks negligibly at these zone points. Younger reports are
absent. Older ages in the first snapshot meet the pocket leakage test; there
is enough margin that we can still compare after shifting. -/
lemma leakage (ha : a ≤ p.W) (hx : x ∈ zone i a j)
    (hb : b ≤ p.W) (hne : b ≠ a) :
    Price σ (s.part a b x) (t.part a b x) (high 961 i)⁻¹ := by
  rcases hne.lt_or_gt with younger | older
  · rw [h.left.younger ha hx.2 younger, h.right.younger ha hx.2 younger]
    exact (Price.zero h.pos.le).payTo (by bank [])
  have gap := h.shift hb (h.nearby ha hx)
  have hx : s.loc a ((s.f a).space x) ∈ zone i a j :=
    by rwa [Snap.loc, Frame.space_symm_space]
  have leak := Echo.Equipped.leak (h.bond _ hb) ((Nat.zero_le a).trans_lt older)
    (h.left.older hx.1 older hb) gap
  have radial := h.left.panel.inside_d hb (h.left.panel.up older.le hb hx.1)
  exact ((h.frames ha).receive_twice ((h.frames hb).send_twice leak)).payTo
    (by bank [radial, h.left.panel.zone_d' ha hx, h.left.cost.B])

lemma stray (ha : a ≤ p.W) (hx : x ∈ zone i a j) :
    Price σ (s.stray a x) (t.stray a x) (high 960 i)⁻¹ := by
  simp only [Snap.stray, Finset.sum_apply]
  refine (Price.sum h.pos.le (M := (high 961 i)⁻¹) ?_).payTo ?_
  · intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    exact h.leakage ha hx (Panel.mem.mp hb) hne
  · bank [count p a, h.left.cost.B]

lemma curl_match (hX : d X ≤ big 1106 i ^ 2 / 2) :
    ∃ Y, Nearby i σ X Y ∧ ‖curl s.w X - curl t.w Y‖ ≤ σ * (high 959 i)⁻¹ / d X ^ 2 := by
  obtain ⟨a, ha, shell⟩ := h.left.panel.cover (X := X) (by bank [hX, h.left.cost.R])
  have hx : s.loc a X ∈ zone i a j := (h.left.panel.ok _ ha).shell_zone shell
  let Y := (t.f a).space (s.loc a X)
  have eq : t.loc a Y = s.loc a X := Frame.space_symm_space ..
  have near := h.nearby ha hx
  rw [Snap.loc, Frame.space_space_symm] at near
  refine ⟨Y, near, ?_⟩
  rw [h.left.curl_w ha, h.right.curl_w ha]
  have home : Price σ (s.y a (s.loc a X)) (t.y a (s.loc a X)) (high 960 i)⁻¹ :=
    ⟨h.pos.le, h.left.y_bound ha shell, h.shell_diff a ha _ shell⟩
  refine ((h.frames ha).send_twice (M := (high 960 i)⁻¹ + (high 960 i)⁻¹) ?_).diff.trans ?_
  · rw [← Snap.loc, ← Snap.loc, eq]
    exact home.sub (h.stray ha hx)
  · bank [h.left.panel.zone_d ha hx, h.left.cost.B, h.pos]

/-! ### Epoch velocity -/

lemma same (kernel : KernelOK i) (hX : d X ≤ big 1106 i) :
    ‖s.w X - t.w X‖ ≤ σ * (high 958.8 i)⁻¹ / d X := by
  have hw := h.left.w.sub h.right.w
  have hc z (hz : d z ≤ big 1106 i ^ 2 / 2) :
      ‖curl (s.w - t.w) z‖ ≤ σ * (high 958.9 i)⁻¹ / d z ^ 2 := by
    obtain ⟨y, hy, hd⟩ := h.curl_match hz
    rw [curl_sub h.left.w h.right.w, Pi.sub_apply]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (curl t.w y) _).trans
    rw [norm_sub_rev (curl t.w y)]
    bank [hd, (h.move hz hy).2, h.pos]
  have hv z (hz : d z ≤ big 1106 i ^ 2 / 2) :
      ‖(s.w - t.w) z‖ ≤ σ * high 953 i / d z := by
    rw [Pi.sub_apply, Snap.w, Snap.w, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
    apply (norm_sub_le ..).trans
    bank [h.coarse z (by bank [hz, h.left.cost.R]), (h.field z).diff, h.pos]
  obtain ⟨C, hlo, hhi, estimate⟩ := kernel
  have bound := estimate (by bank []) (by bank [h.pos]) (by bank [h.pos])
    (hw.smooth.of_le (by decide)) (fun z => congrFun hw.sol z) hv hc X (by bank [hX])
  exact bound.trans (by bank [hX, hlo, hhi, h.pos])

lemma recover (kernel : KernelOK i) (hX : d X ≤ big 1106 i) (hy : Nearby i σ X Y) :
    Price σ (s.w X) (t.w Y) ((high 958 i)⁻¹ / d X) := by
  refine ⟨h.pos.le, (h.left.close.value X (by rwa [h.left.cost.A])).trans
    (by bank [h.left.cost.δ]), ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (t.w X) _).trans
  bank [h.same kernel hX, (h.move (by bank [hX]) hy).1, h.pos]

/-- Value improvement for GI. -/
lemma speed (kernel : KernelOK i) (hX : d X ≤ big 1106 i) :
    ‖s.v X - t.v X‖ ≤ σ * high 951.2 i / d X := by
  have q := h.recover kernel hX (Nearby.refl X h.pos.le)
  have price := q.add (h.field X)
  rw [Snap.w, Snap.w, Pi.sub_apply, Pi.sub_apply, sub_add_cancel, sub_add_cancel] at price
  exact price.diff.trans (by bank [h.pos])

/-! ### Age velocity

Inward residuals are paid on the cabin in child coordinates.
Outward residuals are paid further out, in parent coordinates, with decay.
Both pay at rate `1 / (d X)` in the epoch. -/

variable (hj : Positive i j)
include hj

omit [Stamped i] [Snapshots i] in
lemma transfer (near : Nearby i σ X Y) (ha : a ≤ p.D)
    (hx : s.loc a X ∈ zone i a j ∩ cabin i) :
    Price σ (s.transfer a X) (t.transfer a Y) ((high 957.5 i)⁻¹ / d X) := by
  have hw := ha.trans_lt p.D_lt
  rw [h.left.telescope hw, h.right.telescope hw]
  have edge b (hb : b ∈ Finset.range p.W) :
      Price σ (s.g.edge s.f a (fun c => (s.g c).r) b X)
        (t.g.edge t.f a (fun c => (t.g c).r) b Y) ((high 957.8 i)⁻¹ / d X) := by
    have hb := Finset.mem_range.mp hb
    rw [Panel.edge, Panel.edge]
    have hc : b + 1 ≤ p.W := hb
    have link := h.bond _ hc
    have left := h.left.joined b hb
    have right := h.right.joined b hb
    split
    next young =>
      -- Outward error evaluated clear of child.
      have clear := h.left.panel.down (b := b + 1) hw.le young hx.1.2
      have step := Echo.Equipped.outgoing_diff hj link (h.bond _ hb.le) left right
        clear (h.shift hc near)
      exact ((h.frames hc).send step).payTo
        (by bank [h.left.panel.radial hc X, h.left.cost.B])
    next old =>
      -- Inward error evaluated in cabin.
      have point := h.left.inward (not_lt.mp old) hb.le hx.2
      have inside := (h.left.panel.ok _ hb.le).inside_of_cabin point
      have step := Echo.Equipped.incoming_diff hj link left right point (h.shift hb.le near)
      exact ((h.frames hb.le).send step).payTo
        (by bank [h.left.panel.inside_d hb.le inside, h.left.cost.B])
  have top := Echo.Equipped.reg_diff hj (h.bond _ le_rfl)
    (h.left.inward hw.le le_rfl hx.2) (h.shift le_rfl near)
  refine ((Price.sum h.pos.le edge).add ((h.frames le_rfl).send top)).payTo ?_
  have width : (p.W : ℝ) ≤ p.B :=
    (le_add_of_nonneg_right zero_le_one).trans (Panel.width p)
  rw [Finset.card_range]
  bank [width, h.left.panel.tail ha, h.left.panel.zone_d hw.le hx.1,
    h.left.cost.P, h.left.cost.B, h.left.cost.fine]

omit [Snapshots i] in
lemma T_value (ha : a ≤ p.D) (hx : x ∈ work i a j) :
    ‖(s.T a - t.T a) x‖ ≤ σ / high 957 i := by
  have hw := ha.trans p.D_lt.le
  have hx : x ∈ zone i a j ∩ cabin i := ⟨arena_zone (work_arena hx), hx.1⟩
  have xs : s.loc a ((s.f a).space x) ∈ zone i a j ∩ cabin i :=
    by rwa [Snap.loc, Frame.space_symm_space]
  have price := h.transfer hj (h.nearby hw hx.1) ha xs
  rw [s.T_eq, t.T_eq]
  exact ((h.frames hw).receive price).diff.trans
    (by bank [h.left.panel.zone_d' hw xs.1, h.left.cost.B, h.pos])

omit hj

lemma z_value (kernel : KernelOK i) (ha : a ≤ p.D) (hx : x ∈ zone i a j) :
    ‖(s.z a - t.z a) x‖ ≤ σ / high 957 i := by
  have hw := ha.trans p.D_lt.le
  have xs : s.loc a ((s.f a).space x) ∈ zone i a j :=
    by rwa [Snap.loc, Frame.space_symm_space]
  have active := h.left.panel.active ha xs
  rw [h.left.cost.A] at active
  rw [s.z_eq, t.z_eq]
  exact ((h.frames hw).receive (h.recover kernel active (h.nearby hw hx))).diff.trans
    (by bank [h.left.panel.zone_d' hw xs, h.left.cost.B, h.pos])

end

/-! ## Local high-order bounds

For velocity errors on buffers, it suffices now to have even
coarse curl-jet bounds at full order. Lift by the elliptic gain
(aligned with IV single-reading estimates).

First price leakage jets. For **older** reports, we do an induction
through arms, *shrinking* the spatial arguments; the frame-change
cost uses the spare jet available at the right endpoint. Younger
reports disappear. -/

omit h

/-- Coarse vorticity secant bill. -/
structure Coarse (i : ℕ) (σ : ℝ) (u v : Flow) (S : Set R3) : Prop where
  base : JetBoundOn (m + 2) 1 1 v univ (high 950 i)
  diff : JetBoundOn (m + 1) 1 1 (u - v) S (σ * high 950 i)

omit [Calendar] [Almanac] [Markers] [Cinema] in
lemma Coarse.inward {u v S} (c : Coarse i σ u v S)
    {F G : Frame} {S' : Set R3} (hf : F.l ≤ 2 / ratio i) (hg : G.l ≤ 2 / ratio i)
    (pos : 0 < σ) (lock : Locks F G (σ / high 951.1 i))
    (small : ∀ x ∈ S', ‖x‖ ≤ high 950 i) (hi : MapsTo F.space S' S) :
    Coarse i σ (F.vort u) (G.vort v) S' := by
  have ff : F.l * 1 ≤ 1 := by bank [hf]
  have gg : G.l * 1 ≤ 1 := by bank [hg]
  have eq (A : Frame) (w) : A.vort w = A.l • A.pull w := by
    funext x; rw [Frame.vort, sq, mul_smul]; rfl
  rw [eq, eq]
  have right x := G.jet_pull ((c.base _ trivial).shrink gg) (x := x)
  constructor
  · exact fun x _ => ((right x).const_smul G.l).weaken (by
      rw [Real.norm_of_nonneg G.pos.le]
      bank [hg])
  intro x hx
  rw [← sub_add_sub_cancel _ (F.l • G.pull v), ← smul_sub, ← sub_smul,
    ← sub_add_sub_cancel _ (F.pull v), ← Frame.pull_sub]
  have change := F.jet_pull ((c.diff _ (hi hx)).shrink ff)
  have moved := lock.jet_pull_sub (x := x) zero_le_one one_pos ff gg
    (c.base.subset (subset_univ _))
  refine (((change.add moved).const_smul F.l).add
    (((right x).order (by decide)).const_smul (F.l - G.l))).weaken ?_
  rw [Real.norm_of_nonneg F.pos.le, Real.norm_eq_abs]
  push_cast
  bank [hf, hg, pos, lock.len, small x hx]

include h

lemma part (hab : a ≤ b) (hb : b ≤ p.W) :
    Coarse i σ (s.part a b) (t.part a b) (inside i a j) := by
  induction hab using Nat.decreasingInduction with
  | self =>
    simp only [Snap.part, Frame.vort_vort_symm]
    obtain ⟨P, r, hs, hl, hr, e⟩ := (h.bond _ hb).extend ⟨le_rfl, h.le⟩
    rw [← hl, ← hr]
    exact ⟨e.q.base.weaken (by bank []),
      ((e.q.diff .fst).subset (subset_univ _)).weaken (by bank [P.cost_pos .fst, hs.tight])⟩
  | of_succ a hab ih =>
    have ha : a < p.W := hab.trans_le hb
    rw [h.left.part ha, h.right.part ha]
    refine ih.inward ?_ ?_ h.pos (h.bond _ ha).arm_locks (fun x hx => ?_) (fun x hx => ?_)
    · rw [← h.left.cost.n]; exact (h.left.panel.ok _ ha).knot.len.2
    · rw [← h.right.cost.n]; exact (h.right.panel.ok _ ha).knot.len.2
    · have size := (h.left.panel.ok _ ha.le).size x hx
      unfold d at size
      bank [size, h.left.cost.B]
    · exact (h.left.panel.ok _ ha).inside_of_cabin ((h.left.panel.adjacent _ ha).inward hx)

lemma jet_stray (ha : a ≤ p.W) (hx : x ∈ arena i a j) :
    JetBoundAt (m + 1) 1 1 (s.stray a - t.stray a) x (σ * high 951 i) := by
  rw [Snap.stray, Snap.stray, ← Finset.sum_sub_distrib, Finset.sum_fn]
  refine (JetBoundAt.sum (B := fun _ => σ * high 950 i) ?_).weaken ?_
  · intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    rcases hne.lt_or_gt with young | old
    · have ok := h.left.panel.ok _ ha
      have pos : 0 < 1 / p.B := by bank [h.left.cost.B]
      refine (JetBoundAt.zero.weaken (by bank [h.pos])).congr ?_
      filter_upwards [closedBall_mem_nhds x pos] with y hy
      have outside : y ∈ outside i a j := (ok.arena_zone _ hx hy).2
      rw [Pi.sub_apply, h.left.younger ha outside young, h.right.younger ha outside young,
        sub_self]
    exact (h.part old.le (Panel.mem.mp hb)).diff x (arena_zone hx).1
  · rw [Finset.sum_const, nsmul_eq_mul]
    bank [count p a, h.left.cost.B, h.pos]

open Chronicle

variable (vs : JetBoundOn (m + 3) 1 1 (rise σ (t.u a) (s.u a)) (arena i a j) (high 951.9 i))

include vs in
lemma curl_jet (ha : a ≤ p.W) (hx : x ∈ arena i a j) :
    JetBoundAt (m + 1) 1 1 (curl (s.z a - t.z a)) x (σ * high 953 i) := by
  rw [curl_sub h.left.z h.right.z, h.left.curl_z ha, h.right.curl_z ha, sub_sub_sub_comm]
  have q := (h.part le_rfl ha).diff _ (arena_zone hx).1
  simp only [Snap.part, Frame.vort_vort_symm] at q
  rw [Snap.y, Snap.y, sub_sub_sub_comm (curl _), ← curl_sub h.left.u h.right.u,
    ← rise_scale σ (t.u a) _ h.pos.ne']
  have ju := ((vs x hx).order (show m + 1 + 1 ≤ _ by decide)).const_smul σ
  refine (((ju.curl one_pos).sub q).sub (h.jet_stray ha hx)).weaken ?_
  rw [Real.norm_of_nonneg h.pos.le, pdCost_unit]
  push_cast
  bank [h.pos]

variable [Snapshots i] [Stamped i] [Echo.Equipped i] [Profile i]
variable (kernel : KernelOK i)

include vs kernel in
lemma jet_z (ha : a ≤ p.D) (hx : ball x (microRadius i) ⊆ arena i a j) :
    JetBoundAt (m + 1) 1 1 (s.z a - t.z a) x (σ / high 956.8 i) :=
  have ok := h.left.z.sub h.right.z
  Profile.elliptic (by decide) ok.smooth ok.sol h.pos.le
    (fun _ hy => h.z_value kernel ha (arena_zone (hx hy)))
    (fun _ hy => h.curl_jet vs (ha.trans p.D_lt.le) (hx hy))

omit [Snapshots i] in
lemma jet_T (hj : Positive i j) (ha : a ≤ p.D) (hx : ball x (microRadius i) ⊆ work i a j) :
    JetBoundAt (m + 1) 1 1 (s.T a - t.T a) x (σ / high 956.8 i) := by
  have hw := ha.trans p.D_lt.le
  have ok := (h.left.T hw hj).sub (h.right.T hw hj)
  refine Profile.elliptic (by decide) ok.smooth ok.sol h.pos.le
    (fun _ hy => h.T_value hj ha (hx hy)) ?_
  rw [curl_sub (h.left.T hw hj) (h.right.T hw hj)]
  intro y hy
  refine ((h.jet_stray hw (work_arena (hx hy))).neg.weaken (by bank [h.pos])).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  rw [Pi.sub_apply, h.left.curl_T hw hj (hx hz), h.right.curl_T hw hj (hx hz),
    Pi.sub_apply, neg_sub_neg, neg_sub]

include vs kernel in
lemma mismatch (hj : Positive i j) (ha : a ≤ p.D) :
    VentPrice i a j (m + 1) (rise σ (t.mismatch a) (s.mismatch a)) := by
  rw [s.mismatch_eq, t.mismatch_eq, rise, sub_sub_sub_comm]
  intro x hx
  have z := h.jet_z vs kernel ha (hx.trans work_arena)
  refine ((z.sub (h.jet_T hj ha hx)).const_smul σ⁻¹).weaken ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h.pos.le)]
  bank [h.pos]

end Pair

/-! ## Application to histories -/

open Chronicle

def snap (p : GeoBudget) (h : History i) (e j : ℕ) : Snap i j p where
  spot a := h.spot e a j
  f a := h.place e a j
  v := h.U e (h.time e j)

lemma valid {h : History i} {e : ℕ}
    (hh : h.Good p) (hj : j ≤ K i) :
    Valid (snap p h e j) := by
  have hit := (hh.verified e).hit _ (hj.trans hh.cost.K.ge)
  have close := hit.close
  have aim := hit.aim
  unfold Board.Aims at aim
  unfold Board.model at close
  rw [hh.cost.W] at aim close
  have ht := hh.time_mem e hj
  exact
    { cost := hh.cost
      panel := hh.panel e hj
      aim := aim
      seen := fun _ ha => hh.seen e (ha.trans_eq hh.cost.W) hj
      joined := fun a ha => hh.joined e a (ha.trans_eq hh.cost.W) j hj
      v := ⟨hh.U_smooth e ht, funext ((hh.trace e).sol ht)⟩
      close := close }

variable [Separated params] [Funded i] [Snapshots i] [Stamped i] [Echo.Equipped i] [Profile i]

theorem equipped (kernel : KernelOK i) : Equipped i where
  instant := by
    intro p h g e f σ hh hg both move bond shell
    have pos := (bond _ (Nat.zero_le _) _ (Nat.zero_le _)).pos
    have pair j (hj : j ≤ K i) : Pair σ (snap p h e j) (snap p g f j) :=
      { left := valid hh hj
        right := valid hg hj
        pos := pos
        bond := fun a ha => bond a (ha.trans_eq hh.cost.W) j hj
        place := fun a ha => move.place a (ha.trans_eq hh.cost.W) j hj
        coarse := fun X hx =>
          (both.jet (hh.time_mem e hj) (hg.time_mem f hj)
            (by bank [move.time j hj, pos]) X).norm_le.trans
              (div_le_div_of_nonneg_left (by bank [pos]) (d_pos X)
                (by rw [p.core_eq]; exact le_min hx (p.d_le X)))
        shell_diff := fun a ha x hx => by
          have input := shell a (ha.trans_eq hh.cost.W) j hj x hx
          rw [rise_apply, norm_rise _ _ _ pos.le, inv_mul_le_iff₀ pos] at input
          exact input }
    refine ⟨fun j hj _ hx => (pair j hj).speed kernel hx, ?_⟩
    intro read a ha j hj
    rw [← hh.cost.D] at ha
    have hw := (ha.trans p.D_lt.le).trans_eq hh.cost.W
    exact (pair j hj.lt.le).mismatch (read.jet hw hj.lt.le) kernel hj ha

end

lemma eventually_kernel [Scale] [p : Params] : Ev i, KernelOK i := by
  obtain ⟨C, hlo, hc⟩ := curl_estimate
  have bound : Ev i, C ≤ high 950 i :=
    holds_le_scalePower (mul_pos (p.B_pos _) (p.B_pos _)) _
  filter_upwards [bound] with i hi using ⟨C, hlo, hi, hc⟩

public theorem recover :
    WStep (Recorded Classic Profiled Echo.Licensed) (: Licensed) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [eventually_funded, Recorded.good, Classic.good,
    Profiled.good, Echo.Licensed.good, eventually_kernel] with i _ _ _ _ _ kernel
    using equipped kernel

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery
