module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Push
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Zoom


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open Analysis.AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Testing on small balls
-/

section

open Metric Function

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
  {T : Tube} {x y : AsymptoticVector3} {r : ℝ}

lemma buffer (hx : x ∈ T.space) (p : r < 1) :
    ∃ K, KSet K ∧ closedBall x r ⊆ K ∧ K ⊆ T.space := by
  obtain ⟨_, k, e, s⟩ := exists_kSet_between_balls x p
  exact ⟨_, k, e, fun _ hy => Tube.space_near hx (mem_ball_iff_norm.mp (s hy))⟩

lemma local_space (hx : x ∈ T.space) (p : r < 1) {g : AsymptoticVector3 → Y}
    (n : NearlyInternalOn g T.space) (s : support g ⊆ closedBall x r) :
    Spaceable g := by
  obtain ⟨_, k, e, j⟩ := buffer hx p
  exact IsChange.spaceable_of_support T.openRep_space k j n (s.trans e)

lemma local_regular (hx : x ∈ T.space) (p : r < 1) {g : AsymptoticVector3 → Y}
    (n : RegularOn g T.space) (s : support g ⊆ closedBall x r) :
    Regular g := by
  obtain ⟨_, k, e, j⟩ := buffer hx p
  exact IsChange.regular_of_support T.openRep_space k j n (s.trans e)

lemma ball_integral [IsUltrametricDist Y] (p : 0 < r) {g : AsymptoticVector3 → Y}
    (n : NearlyInternal g) (s : support g ⊆ closedBall x r)
    {A : ℝ} (b : ∀ y ∈ closedBall x r, ‖g y‖ ≤ A) :
    ‖spaceIntegral g‖ ≤ A * r ^ 3 := by
  have a := (norm_nonneg _).trans (b x (mem_closedBall_self p.le))
  exact norm_spaceIntegral_le_ball n x p.le (fun y hy => mem_closedBall_iff_norm.mp (s hy))
    (A := A) (fun y => by
      by_cases e : g y = 0
      · rwa [e, norm_zero]
      exact b y (s e))

variable [Params]

/-- Test atom for `Weak`. -/
structure Atom (T : Tube) (x : AsymptoticVector3) (r : ℝ)
    (φ : AsymptoticVector3 → AsymptoticVector3) : Prop where
  center : x ∈ T.space
  pos : 0 < r
  small : r ≤ dn (-1e-5)
  reg : Regular φ
  supp : support φ ⊆ closedBall x r
  jet : ∀ y, JetBound (closedBall 0 (r * dn (-1e-5))) φ y 1

namespace Atom
variable [FarApart] {φ} (a : Atom T x r φ)
include a

lemma tiny : r < 1 := a.small.trans_lt (by trop [])

lemma subspace : closedBall x r ⊆ T.space :=
  fun _ hy => Tube.space_near a.center ((mem_closedBall_iff_norm.mp hy).trans_lt a.tiny)

lemma radius (t : T.Ready) (hy : y ∈ closedBall x r) : T.radius y = T.radius x :=
  t.radius_eq a.center ((mem_closedBall_iff_norm.mp hy).trans_lt a.tiny)

omit [FarApart] in
lemma dot_supp (w : AsymptoticVector3 → AsymptoticVector3) :
    support (fun y => φ y ⬝ᵥ w y) ⊆ closedBall x r :=
  fun y hy => a.supp fun e => hy (by simp [e])

lemma dot_space {w} (n : NearlyInternalOn w T.space) : Spaceable (fun y => φ y ⬝ᵥ w y) :=
  local_space a.center a.tiny ((a.reg.ni.mono (subset_univ _)).dot n) (a.dot_supp w)

lemma cost {v P : ℝ} {w} (n : NearlyInternalOn w T.space)
    (b : ∀ y ∈ closedBall x r, ‖w y‖ ≤ P) (h : Weak T v w) :
    ‖spaceIntegral (fun y => φ y ⬝ᵥ w y)‖ ≤
      min P (v * weakLoss T x r) * r ^ 3 := by
  rw [min_mul_of_nonneg _ _ (pow_nonneg a.pos.le _)]
  refine le_min (ball_integral a.pos (a.dot_space n).ni (a.dot_supp w) fun y hy =>
    (norm_dotProduct_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (a.jet y).norm).trans (b y hy)))
    ((h _ a.center _ a.pos a.small _ a.reg a.supp a.jet).trans_eq ?_)
  unfold weakCost; ac_rfl

end Atom

/-- Small-scale density budget from straight plus deviation. -/
abbrev envelope (T : Tube) (x : AsymptoticVector3) (r : ℝ) : ℝ :=
  max (min (T.radius x * dn 1e-22) (dn (-1.79) * weakLoss T x r))
      (min (T.radius x * dn (-0.04)) (dn (-1.75) * weakLoss T x r))

lemma FG.atom_w [FarApart] {f : Frame} {s} (h : FG f s) {φ} (a : Atom f.tube x r φ) :
    ‖spaceIntegral (fun y => φ y ⬝ᵥ f.w y)‖ ≤ envelope f.tube x r * r ^ 3 := by
  let u y := vort (s.initial (f.phase, y))
  let v y := vort ((f.state - s.initial) (f.phase, y))
  have nu : NearlyInternalOn u f.tube.space :=
    ((reg_slice (initial_aux h.r h.straight).reg h.phase).clm vort).ni
  have nv : NearlyInternalOn v f.tube.space := ((reg_slice h.st.box.reg h.phase).clm vort).ni
  have e : (fun y => φ y ⬝ᵥ f.w y) = (fun y => φ y ⬝ᵥ u y + φ y ⬝ᵥ v y) := by
    funext y
    rw [Frame.w, SG.split s, add_comm, dotProduct_add]
  rw [e, spaceIntegral_add (a.dot_space nu) (a.dot_space nv), envelope,
    max_mul_of_nonneg _ _ (pow_nonneg a.pos.le _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max
    (a.cost nu (fun y hy => ?_) h.straight.weak)
    (a.cost nv (fun y hy => ?_) (h.st.box.weak h.phase)))
  · rw [← a.radius h.r hy]
    exact spin_piece h.r (a.subspace hy) h.straight.b (h.straight.b.bound y)
  · rw [← a.radius h.r hy]
    exact (h.st.box.vort (h.pair (a.subspace hy))).size

end

/-!
## Local physical density estimates in bulk
-/

section

open Metric Function

/-- Physical vorticity tested at a scale (shell estimates need even less). -/
def Density (f : Frame) (y : AsymptoticVector3) (r A : ℝ) : Prop :=
  ∀ i, BallTestBound y r (fun z => f.raw.ω z i) A

lemma Density.mono {f y r A B} (h : Density f y r A) (p : 0 < r) (e : A ≤ B) :
    Density f y r B :=
  fun i => (h i).mono p e

variable [Params]

/-- Largest radius for the weak testing transfer. -/
abbrev edge : ℝ := dn (-2e-5)

/-- Thick part of the cylinder; the charge here is essentially one. -/
structure Bulk (T : Tube) (x : AsymptoticVector3) : Prop where
  mem : x ∈ T.space
  big : dn (-30) < T.radius x

namespace Bulk
variable {T : Tube} {x y : AsymptoticVector3} (b : Bulk T x)
include b

lemma charge (t : T.Ready) : 1 ≤ T.depth x ∧ T.depth x ≤ dn 1e-9 :=
  ⟨t.charge_lb b.mem.1, t.charge_small b.mem.1 b.big⟩

lemma near (t : T.Ready) (d : ‖y - x‖ < 1) : Bulk T y :=
  ⟨Tube.space_near b.mem d, b.big.trans_eq (t.radius_eq b.mem d).symm⟩

end Bulk

variable [FarApart]

/-- Inflated radius when pulling a weak test back (bulk). -/
abbrev puff (r : ℝ) := r * dn 1e-8
private abbrev fee : 𝓡 := dscale (-1e-9)

namespace FG
variable {f : Frame} {s} (h : FG f s) {x y : AsymptoticVector3} {r : ℝ}

include h

lemma puff_sep (b : Bulk f.tube x) (hy : y ∈ f.tube.space)
    (d : ‖f.S y - f.S x‖ ≤ r) :
    ‖y - x‖ ≤ puff r := by
  rw [norm_sub_rev] at d ⊢
  exact (h.sep b.mem hy).trans (by trop [d, b.charge h.r])

lemma bulk_dirs (b : Bulk f.tube x) :
    closedBall 0 (dn (-1e-7)) ⊆ dirs f.tube x :=
  closed_dirs (by trop [b.charge h.r])

lemma bulk_J (b : Bulk f.tube x) :
    JetBound (closedBall 0 (dn (-1e-7))) f.J x (dn 1e-9) :=
  ((h.J_jet b.mem).mono_set (h.bulk_dirs b)).mono
    ((h.stretch_le b.mem).trans (b.charge h.r).2)

private lemma bulk_map (b : Bulk f.tube x) (p : 0 < r) (d : r ≤ edge) :
    PositiveOrderJetBound (closedBall 0 (puff r * dn (-1e-5))) f.S x {v | ‖v‖ ≤ r} := by
  have s := ((h.S_jet b.mem).mono_set (h.bulk_dirs b)).map
  simp only [closedBall, dist_zero_right] at s
  have j := s.shrink_ball p (by trop [d])
  rw [mul_one] at j
  exact j.mono_set (fun _ hv => (mem_closedBall_zero_iff.mp hv).trans (by trop [p]))

/-- Pulling a test on one component back to test the vector field.
The fee factor pays for the cost of the Jacobian. -/
private def pull (g : Frame) (i : Fin 3) (φ : AsymptoticVector3 → 𝓡) :
    AsymptoticVector3 → AsymptoticVector3 :=
  g.tube.space.indicator fun y => fee • φ (g.S y) • g.J y i

private lemma atom_pull (b : Bulk f.tube x) (p : 0 < r) (d : r ≤ edge)
    (i) {φ} (t : BallTest (f.S x) r φ) :
    Atom f.tube x (puff r) (pull f i φ) := by
  have s : Function.support (pull f i φ) ⊆ closedBall x (puff r) := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    by_contra! e
    apply hy
    by_cases m : y ∈ f.tube.space
    · simp [pull, m, t.zero _ (lt_of_not_ge fun z => e.not_ge (h.puff_sep b m z))]
    exact indicator_of_notMem m _
  have q : puff r < 1 := by trop [p, d]
  refine ⟨b.mem, by trop [p], by trop [p, d], ?_, s, ?_⟩
  · exact local_regular b.mem q (((RegularOn.const fee).smul
      ((t.reg.after h.reg_S).smul (h.reg_J.row i))).congr
        (fun z hy => indicator_of_mem (show z ∈ f.tube.space from hy) _)) s
  · intro y
    by_cases e : y ∈ closedBall x (puff r)
    · rw [mem_closedBall, dist_eq_norm] at e
      have c := b.near h.r (e.trans_lt q)
      have j := (h.bulk_J c).mono_set (closedBall_subset_closedBall
        (show puff r * dn (-1e-5) ≤ dn (-1e-7) by trop [p, d]))
      refine (((JetBound.const fee).smul
        (((t.jetNorm _).comp (h.bulk_map c p d)).smul (j.row i))).mono ?_).congr ?_
      · trop []
      exact Eventually.mono (f.tube.isOpen_space.mem_nhds c.mem)
        fun z hy => indicator_of_mem (show z ∈ f.tube.space from hy) _
    refine ((JetBound.const 0).mono (by simp)).congr ?_
    exact Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds e)
      fun _ hy => not_ne_iff.mp fun n => hy (s n)

lemma ω_space (i : Fin 3) : Spaceable (fun y => f.raw.ω y i) :=
  ⟨(h.regular_ω.apply i).ni, h.bounded_i i⟩

private lemma pull_integral (i : Fin 3) {φ : AsymptoticVector3 → 𝓡} (n : NearlyInternal φ) :
    spaceIntegral (fun y => pull f i φ y ⬝ᵥ f.w y) =
      fee • spaceIntegral (fun y => φ y • f.raw.ω y i) := by
  let g := fun y => fee • φ y • f.raw.ω y i
  have e : (fun y => pull f i φ y ⬝ᵥ f.w y) = pullVol f.tube.space f.S g := by
    funext y
    by_cases m : y ∈ f.tube.space
    · have d : (jacobianWithin univ f.S y).det = 1 := h.det m
      simp only [pull, pullVol, g, indicator_of_mem m, d, abs_one, one_smul, h.raw_ω m,
        smul_dotProduct]
      rfl
    simp [pull, pullVol, m]
  have s := (h.ω_space i).smul_left n
  rw [e, h.change_S.spaceIntegral_pullVol f.tube.kSet_support f.tube.support_subset
    ((NearlyInternalOn.const fee).smul s.ni)]
  · exact spaceIntegral_smul s fee
  intro y hy
  apply image_mono inter_subset_left
  apply h.src
  exact fun z => hy (by simp [z])

/-- The small-spacing physical density estimate: pull a test back to
slightly inflated radius in the weak estimate for straight and correction. -/
private lemma density_bulk (b : Bulk f.tube x) (p : 0 < r) (d : r ≤ edge) :
    Density f (f.S x) r (‖fee‖⁻¹ * (envelope f.tube x (puff r) * dn 1e-8 ^ 3)) := by
  intro i φ t
  rw [mul_assoc, mul_assoc, ← mul_pow, mul_comm _ r,
    le_inv_mul_iff₀ (show 0 < ‖fee‖ by trop []), ← norm_smul, ← h.pull_integral i t.reg.ni]
  exact h.atom_w (h.atom_pull b p d i t)

end FG

end

/-!
## Density estimates at all scales
-/

section

open Metric

variable [Params]

/-- Outside the bulk image. -/
def Cold (f : Frame) (y : AsymptoticVector3) : Prop :=
  ¬∃ x, Bulk f.tube x ∧ f.S x = y

/-- Splitting radius. -/
abbrev rho (T : Tube) (x : AsymptoticVector3) := T.radius x / T.depth x ^ 2 * dn (-3e-5)

lemma loss_eq (T : Tube) (x) (r) :
    weakLoss T x r = max 1 (weakRadius T x / r) ^ 2 := rfl

attribute [scoped trop_rule] loss_eq

variable [FarApart]

namespace FG
variable {f : Frame} {s} (h : FG f s) {x y z : AsymptoticVector3} {r : ℝ}

include h

lemma cold (hx : x ∈ f.tube.space) (n : ¬Bulk f.tube x) : Cold f (f.S x) := by
  rintro ⟨z, b, e⟩
  obtain rfl := h.inj_S b.mem hx e
  exact n b

omit [FarApart] h in
lemma cold_ext (n : y ∉ f.S '' f.tube.space) : Cold f y := by
  rintro ⟨_, b, rfl⟩
  exact n (mem_image_of_mem _ b.mem)

/-- The bulk image contains a uniform radius around each of its points.
Use surjectivity by minimizing distance to a target on a KSet buffer. -/
lemma cover (b : Bulk f.tube x) (d : ‖f.S x - y‖ ≤ edge) :
    ¬Cold f y := by
  have p : 0 < puff edge := by trop []
  have r : puff edge < 1 := by trop []
  obtain ⟨K, k, sub, mem⟩ := buffer b.mem r
  have near {z} (hz : z ∈ K) (i : ‖f.S z - y‖ ≤ edge) :
      z ∈ closedBall x (puff edge) := by
    apply mem_closedBall_iff_norm.mpr
    apply h.puff_sep b (mem hz)
    rw [← sub_sub_sub_cancel_right (f.S z) (f.S x) y]
    trop [i, d]
  have hits : y ∈ f.S '' K :=
    k.surj_near (h.reg_S.ni.mono mem) (sub (mem_closedBall_self p.le)) (fun z hz g => ⟨
      mem_of_superset
        ((IsUltrametricDist.isOpen_closedBall _ p.ne').mem_nhds (near hz (g.trans d))) sub,
      (h.at_S (mem hz)).diff,
      h.change_S.bijective z (mem hz)⟩)
  obtain ⟨z, hz, e⟩ := hits
  have nb := mem_closedBall_iff_norm.mp
    (near hz (by rw [e, sub_self, norm_zero]; exact (Real.exp_pos _).le))
  exact not_not.mpr ⟨_, b.near h.r (nb.trans_lt r), e⟩

lemma density_size (p : 0 < r) {A : ℝ} (a : 0 ≤ A)
    (b : ∀ z ∈ f.tube.marked, ‖f.S z - y‖ ≤ r → f.tube.radius z * dn 1e-22 ≤ A) :
    Density f y r A := by
  intro i
  apply BallTestBound.of_le (h.ω_space i).ni p
  intro v hv
  apply (norm_le_pi_norm ..).trans
  by_cases e : f.raw.ω v = 0
  · rwa [e, norm_zero]
  obtain ⟨z, hz, rfl⟩ := h.src e
  have m := hz.2.1
  exact (h.norm_ω m).trans ((div_le_self (mul_nonneg (h.r.radius_pos m).le
    (Real.exp_pos _).le) (h.width_lb m)).trans (b _ hz hv))

/-- No bulk source can contribute here. -/
lemma density_cold (n : Cold f y) (p : 0 < r) (d : r ≤ edge) :
    Density f y r (dn (-25)) := by
  apply h.density_size p (Real.exp_pos _).le
  intro z hz e
  have c : f.tube.radius z ≤ dn (-30) :=
    le_of_not_gt fun g => h.cover ⟨hz.2.1, g⟩ (e.trans d) n
  trop [c, h.r.radius_pos hz.2.1]

lemma rho_range (hx : x ∈ f.tube.space) :
    0 < rho f.tube x ∧ rho f.tube x ≤ edge := by
  constructor <;> trop [levels h.r hx]

/-- At this inner radius a contribution is only possible from
the same radius field, and only if the observer too is on annulus. -/
lemma inner (hx : x ∈ f.tube.space) (hz : z ∈ f.tube.marked)
    (e : ‖f.S z - f.S x‖ ≤ rho f.tube x) :
    f.tube.radius z = f.tube.radius x ∧ x ∈ f.tube.annulus := by
  rw [norm_sub_rev] at e
  have d : ‖x - z‖ < f.tube.radius x :=
    (h.sep hx hz.2.1).trans_lt (by trop [e, levels h.r hx])
  have q := h.r.radius_eq hz.2.1 (d.trans_le (h.r.ell_le hx.1))
  exact ⟨q.symm, h.r.annulus_of_near hz.2 (d.trans_eq q)⟩

lemma density_inner (hx : x ∈ f.tube.space) (p : 0 < r) (d : r ≤ rho f.tube x) :
    Density f (f.S x) r (f.tube.radius x * dn 1e-22) := by
  apply h.density_size p (mul_nonneg (h.r.radius_pos hx).le (Real.exp_pos _).le)
  intro z hz e
  exact le_of_eq (by rw [(h.inner hx hz (e.trans d)).1])

lemma density_zero (hx : x ∈ f.tube.space) (n : x ∉ f.tube.annulus)
    (p : 0 < r) (d : r ≤ rho f.tube x) :
    Density f (f.S x) r 0 :=
  h.density_size p le_rfl fun _ hz e => False.elim (n (h.inner hx hz (e.trans d)).2)

private lemma density_edge : Density f y edge (dn (-1.749)) := by
  have p : 0 < edge := Real.exp_pos _
  by_cases e : Cold f y
  · exact (h.density_cold e p le_rfl).mono p (by trop [])
  obtain ⟨x, b, rfl⟩ := not_not.mp e
  exact (h.density_bulk b p le_rfl).mono p (by trop [levels h.r b.mem])

/-- Large physical shell estimates by zoom near the edge scale. -/
lemma density_large (d : edge ≤ r) :
    Density f y r (dn (-1.749) / r ^ 3) := by
  have p := (Real.exp_pos _).trans_le d
  intro i φ t
  rw [div_mul_cancel₀ _ (pow_pos p _).ne']
  let g := fun x => φ x • f.raw.ω x i
  have n : NearlyInternal g := t.reg.ni.smul (h.ω_space i).ni
  refine (norm_spaceIntegral_le_zoom_uniform (A := dn (-1.749)) n 0 (fun _ => 1) ?_
    (show 0 < edge from Real.exp_pos _) (fun _ => by trop []) ?_).trans_eq (by simp)
  · intro x hx j
    have v := h.src_ball (show f.raw.ω x ≠ 0 from fun e => hx (by simp [g, e]))
    simpa using (norm_le_pi_norm x j).trans (mem_closedBall_zero_iff.mp v)
  · exact fun _ => (h.density_edge i).smul t d

end FG

end

open NearlyInternal.Annular

lemma Density.pay {f y r A} {n : ℕ} {B : ℝ} (d : Density f y r A)
    (cost : A * r ^ 3 ≤ B * r ^ (n + 1)) : Paid f.raw.ω y r n B := by
  intro φ t i
  refine (d i _ ⟨t.reg, t.jetNorm, ?_⟩).trans cost
  intro z hz
  rw [norm_sub_rev] at hz
  exact not_ne_iff.mp fun h => hz.ne' (t.support z h)

private lemma Density.pay_two {f y r A} {n m : ℕ} {B C : ℝ} (d : Density f y r A)
    (a : A * r ^ 3 ≤ B * r ^ (n + 1))
    (b : A * r ^ 3 ≤ C * r ^ (m + 1)) : Paid f.raw.ω y r n B ∧ Paid f.raw.ω y r m C :=
  ⟨d.pay a, d.pay b⟩

/-!
## Velocity estimates: scale arithmetic
-/

section

variable [Params]

/-- Convenient common price for low velocity gradient, in both bulk
and non-bulk. -/
abbrev cap (T : Tube) (x : AsymptoticVector3) :=
  min (dn (-1.10)) (dn (-0.66) / T.depth x)

/-- Cutoff matches splitting radius at this observer. -/
structure Cut (T : Tube) (x : AsymptoticVector3) (c : 𝓡) : Prop where
  pos : 0 < c
  eq : ‖c‖ = rho T x

namespace FG
variable [FarApart] {f : Frame} {s} (h : FG f s) {x y : AsymptoticVector3} {r : ℝ}

include h

lemma cut (hx : x ∈ f.tube.space) : ∃ c, Cut f.tube x c := by
  obtain ⟨_, p, e⟩ := exists_col_pos (h.rho_range hx).1
  exact ⟨_, p, e⟩

private lemma pays_cold (c : Cold f y) (p : 0 < r) :
    Paid f.raw.ω y r 1 (dn (-1.74)) ∧ Paid f.raw.ω y r 2 (dn (-1.74)) := by
  rcases le_total edge r with d | d
  · apply (h.density_large d).pay_two <;> trop [d]
  apply (h.density_cold c p d).pay_two <;> trop [p, d]

/-- For the low piece, both the velocity and gradient benefit from
oscillatory cancellation. -/
private lemma pays_low (hx : x ∈ f.tube.space) (q : rho f.tube x ≤ r) :
    Paid f.raw.ω (f.S x) r 1 (dn (-1.74)) ∧ Paid f.raw.ω (f.S x) r 2 (cap f.tube x) := by
  have l := levels h.r hx
  have p := (h.rho_range hx).1.trans_le q
  rcases le_total edge r with d | d
  · apply (h.density_large d).pay_two <;> trop [d, l]
  by_cases b : Bulk f.tube x
  · have D := h.density_bulk b p d
    apply D.pay_two <;> trop [d, q, l, b.charge h.r]
  have D := h.density_cold (h.cold hx b) p d
  apply D.pay_two <;> trop [p, d, l]

private lemma pays_high (hx : x ∈ f.tube.space) (p : 0 < r) (q : r ≤ rho f.tube x) :
    Paid f.raw.ω (f.S x) r 1 (f.tube.radius x * dn (-0.89) / f.tube.depth x ^ 4) ∧
    Paid f.raw.ω (f.S x) r 0 (f.tube.radius x ^ 2 * dn (-1.10) / f.tube.depth x ^ 6) := by
  have l := levels h.r hx
  by_cases b : Bulk f.tube x
  · have D := h.density_bulk b p (q.trans (h.rho_range hx).2)
    apply D.pay_two <;> trop [p, q, l, b.charge h.r]
  have t := le_of_not_gt fun a => b ⟨hx, a⟩
  have D := h.density_inner hx p q
  apply D.pay_two <;> trop [p, q, l, t]

variable {c : 𝓡}

lemma norm_low (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖low c f (f.S x)‖ ≤ dn (-1.74) :=
  (Paid.low h.regular_ω h.bounded k.pos fun _ q => (h.pays_low hx (k.eq.symm.trans_le q)).1).norm

lemma jac_low (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖jacobianWithin univ (low c f) (f.S x)‖ ≤ cap f.tube x :=
  (Paid.low h.regular_ω h.bounded k.pos fun _ q => (h.pays_low hx
    (k.eq.symm.trans_le q)).2).jacobian (h.regular_low k.pos)

variable [NearlyInternal.ColKernelTheory]

lemma norm_potential (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖potential c f (f.S x)‖ ≤ f.tube.radius x ^ 2 * dn (-1.10) / f.tube.depth x ^ 6 :=
  (Paid.potential h.regular_ω h.bounded k.pos fun _ p
    q => (h.pays_high hx p (q.trans_eq k.eq)).2).norm

lemma norm_high (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖high c f (f.S x)‖ ≤ f.tube.radius x * dn (-0.89) / f.tube.depth x ^ 4 :=
  (Paid.high h.regular_ω h.bounded k.pos fun _ p q => (h.pays_high hx p (q.trans_eq k.eq)).1).norm

lemma high_zero (hx : x ∈ f.tube.space) (k : Cut f.tube x c)
    (n : x ∉ f.tube.annulus) : high c f (f.S x) = 0 :=
  norm_le_zero_iff.mp (Paid.high h.regular_ω h.bounded k.pos fun _ p q =>
    (h.density_zero hx n p (q.trans_eq k.eq)).pay (by simp)).norm

lemma norm_V (hx : x ∈ f.tube.space) :
    ‖V f x‖ ≤ weakRadius f.tube x * dn (-0.89) := by
  obtain ⟨c, k⟩ := h.cut hx
  rw [show V f x = high c f (f.S x) + low c f (f.S x) from (sub_add_cancel ..).symm]
  trop [h.norm_low hx k, h.norm_high hx k, levels h.r hx]

lemma cold_small (n : Cold f y) :
    max ‖f.raw.b y‖ ‖jacobianWithin univ f.raw.b y‖ ≤ dn (-1.73) :=
  (max_le (Paid.full h.regular_ω h.bounded fun _ p => (h.pays_cold n p).1).norm
    ((Paid.full h.regular_ω h.bounded fun _ p => (h.pays_cold n p).2).jacobian h.regular_b)).trans
      (by trop [])

lemma norm_b (y) : ‖f.raw.b y‖ ≤ dn (-0.88) := by
  by_cases e : y ∈ f.S '' f.tube.space
  · obtain ⟨x, hx, rfl⟩ := e
    exact (h.norm_V hx).trans (by trop [levels h.r hx])
  exact (le_max_left ..).trans ((h.cold_small (cold_ext e)).trans (by trop []))

end FG

end

/-!
## Low velocity along horizontal planes
-/

section

variable [Params]

/-- Bound for low part of the registered velocity.
The second entry is useful in the bulk. -/
abbrev lowCost (T : Tube) (x : AsymptoticVector3) :=
  min (dn (-1.22)) (T.depth x * dn (-1.74))

lemma Cut.flat {T : Tube} {x : AsymptoticVector3} {c}
    (k : Cut T x c) {y : AsymptoticVector3} (e : y 2 = x 2) :
    Cut T y c := ⟨k.pos, by simp only [k.eq, rho, Tube.radius, Tube.depth, e]⟩

lemma Cut.peer {T : Tube} {x} {c} (k : Cut T x c) {y} (e : Peer T x y) : Cut T y c :=
  ⟨k.pos, by rw [k.eq, rho, rho, e.radius, e.depth]⟩

namespace FG
variable [FarApart]
  {f : Frame} {s} (h : FG f s) {x v : AsymptoticVector3} {c : 𝓡}

include h

lemma ulo (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖Ulo c f x‖ ≤ lowCost f.tube x := by
  unfold Ulo
  trop [(h.inv_jet hx).norm, h.norm_low hx k, h.stats hx, h.r.charge_le hx.1]

lemma ulo_vert (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖Ulo c f x 2‖ ≤ dn (-1.74) := by
  have b := (h.row_jet hx 2).norm
  rw [ite_eq_left rfl] at b
  exact (norm_dotProduct_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (b.trans (inv_le_one_of_one_le₀ (h.stretch_lb hx)))).trans (h.norm_low hx k))

omit h [FarApart] in
private lemma price_jet {T : Tube} {g : AsymptoticVector3 → AsymptoticVector3} {A}
    (j : JetBound (dirs T x) g x A) (e : v 2 = 0) :
    ‖dirDerivWithin univ v g x‖ ≤ ‖v‖ * A := by
  by_cases z : v = 0
  · simp [z, dirDerivWithin]
  have p := norm_pos_iff.mpr z
  rw [mul_comm]
  exact (j.dirDerivWithin_of_cost v p (fun c q => hori_dirs T x (by simp [e]) (by trop [p, q]))).norm

private lemma price_eval (hx : x ∈ f.tube.space) (k : Cut f.tube x c) (e : v 2 = 0) :
    ‖dirDerivWithin univ (dirDerivWithin univ v f.S x) (low c f) (f.S x)‖ ≤
      cap f.tube x * (‖v‖ / f.width x) := by
  rw [← jacobianWithin_mulVec, ← jacobianWithin_mulVec]
  have p := h.push_size hx v
  rw [e, norm_zero, mul_zero, max_eq_left
    (div_nonneg (norm_nonneg _) (h.width_pos hx).le)] at p
  exact (norm_mulVec_le ..).trans (mul_le_mul (h.jac_low hx k) p (norm_nonneg _)
    ((norm_nonneg _).trans (h.jac_low hx k)))

/-- One component in the low velocity gradient along a
horizontal direction. Differentiate product
(inverse-Jacobian row) dot (low velocity on image). -/
private lemma price_i (hx : x ∈ f.tube.space) (k : Cut f.tube x c) (e : v 2 = 0)
    (i : Fin 3) :
    ‖dirDerivWithin univ v (Ulo c f) x i‖ ≤ ‖v‖ * if i = 2 then cap f.tube x else dn (-1.10) := by
  have j := h.row_jet hx i
  have u := ((h.reg_Ulo k.pos).regAt (f.tube.isOpen_space.mem_nhds hx)).cdr
  have a := ((h.at_S hx).cdat v).after _ ((h.regular_low k.pos).regAt univ_mem)
  rw [← u.dirDerivWithin_apply]
  change ‖dirDerivWithin univ v (fun y => (f.J y)⁻¹ i ⬝ᵥ low c f (f.S y)) x‖ ≤ _
  rw [((j.reg.cdat v).dot a).eqn]
  have b := h.price_eval hx k e
  split_ifs at j ⊢ <;>
    trop [b, h.norm_low hx k, price_jet j e, j.norm, h.stats hx, levels h.r hx]

lemma dirDerivWithin_ulo (hx : x ∈ f.tube.space) (k : Cut f.tube x c) (e : v 2 = 0) :
    ‖dirDerivWithin univ v (Ulo c f) x‖ ≤ ‖v‖ * dn (-1.10) := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  refine fun i => (h.price_i hx k e i).trans
    (mul_le_mul_of_nonneg_left (by split; exact min_le_left ..; exact le_rfl)
      (norm_nonneg _))

lemma dirDerivWithin_ulo_vert (hx : x ∈ f.tube.space) (k : Cut f.tube x c) (e : v 2 = 0) :
    ‖dirDerivWithin univ v (Ulo c f) x 2‖ ≤ ‖v‖ * cap f.tube x :=
  h.price_i hx k e 2

lemma diff_ulo (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖Ulo c f x - Ulo c f (foot x)‖ ≤ ‖hor x‖ * dn (-1.10) := by
  let p (t : 𝓡) := foot x + t • dil x
  have e (t) : p t 2 = x 2 := by simp [p, foot_apply, dil_apply]
  have m : MapsTo p (Icc 0 1) f.tube.space := by
    intro t ht
    have a : p t = mk3 (t • hor x) (x 2) := by
      apply ext_hor <;> simp [p, foot_apply, dil_apply]
    rw [a]
    exact Tube.space_radial hx ht
  simpa only [foot_add_dil, ndil] using
    (h.reg_Ulo k.pos).step f.tube.isOpen_space m fun t ht => h.dirDerivWithin_ulo
      (m ht) (k.flat (e t)) rfl

end FG

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
