module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Program
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Span for metric and phase grades

Pure homogeneous-order calculations for Hb6.2–3, as used in
Md4–5 and Nn. In order:

* uniqueness for homogeneous polynomial perturbations in radial
  gauge, from transverse-traceless pairings on one open patch,
  via divergence identities on the null cone;
* the metric jet span lemma (`metric_span`). We sidestep spinors:
  represent a row functional in the Fischer inner product on the
  principal vacuum kernel. If this gives a rank obstruction,
  gauge tests force its representative into radial gauge and
  plane wave tests force TT pairings there to vanish;
* also the separation complement for estimates (`coefficient_tendsto`);
* pure power and write residual span (`power_span`, `write_span`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot

set_option autoImplicit false
noncomputable section

open Extensions

/-! ## Radial polynomial vacuum perturbations -/
open Matrix in
/-- Spatial transverse-traceless in direction `w`. -/
public structure TT (w : V 3) (H : Mat 4 4) : Prop where
  sym : H.IsSymm
  time : ∀ i, H i 0 = 0
  transverse : H *ᵥ tx 0 w = 0
  trace : H.trace = 0

namespace Radial

open Matrix Taylor _root_.Filter
open scoped _root_.ContDiff Topology

@[expose] public section

abbrev Field4 := V 4 → ℝ
abbrev Pair4 := Fin 4 → Fin 4 → Field4

def sgn (i : Fin 4) : ℝ := eta 4 i i

def curvature (h : Pair4) (i j : Fin 4) (x : V 4) : ℝ :=
  ∑ k, sgn k * (pd i (pd k (h j k)) x + pd j (pd k (h i k)) x -
    pd j (pd i (h k k)) x - pd k (pd k (h i j)) x)

end

/-! ### Radial linearized vacuum implies transverse, traceless and harmonic -/

abbrev Cov4 := Fin 4 → Field4

variable {f : Field4} {n : ℕ}

lemma hom_diff (hf : IsHom n f) (x : V 4) : DifferentiableAt ℝ f x :=
  hf.differentiable x

lemma hom_euler (hf : IsHom n f) (x : V 4) :
    ∑ i, x i * pd i f x = n * f x :=
  hf.euler x

lemma hom_degree_zero (hf : IsHom 0 f) (x y : V 4) : f x = f y := by
  have h (z) : f 0 = f z := by simpa using hf.scale 0 z
  exact (h x).symm.trans (h y)

def signed (v : Cov4) (x : V 4) : ℝ := ∑ i, sgn i * v i x

lemma signed_hom {v : Cov4} (hv : ∀ i, IsHom n (v i)) :
    IsHom n (signed v) :=
  IsHom.sum (f := fun i x => sgn i * v i x) fun i _ => (hv i).const_smul _

lemma signed_pd {v : Cov4} (hv : ∀ i, Differentiable ℝ (v i)) (a : Fin 4) :
    pd a (signed v) = signed (fun i => pd a (v i)) := by
  funext x
  unfold signed
  rw [pd_fun_sum (φ := fun i x => sgn i * v i x) (fun i _ => (hv i x).const_mul _)]
  simp_rw [pd_const_mul]

lemma signed_exchange (g : Fin 4 → Cov4) (x : V 4) :
    ∑ j, x j * signed (g j) x = ∑ i, sgn i * ∑ j, x j * g j i x := by
  simp_rw [signed, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma contraction_pd {v : Cov4} (hv : ∀ i, IsHom n (v i)) (a : Fin 4) (x : V 4) :
    pd a (fun y => ∑ i, y i * v i y) x = v a x + ∑ i, x i * pd a (v i) x := by
  rw [pd_fun_sum (φ := fun i y => y i * v i y)
    (fun i _ => (differentiableAt_apply i x).mul (hom_diff (hv i) x))]
  simp only [pd_fun_mul (differentiableAt_apply _ x) (hom_diff (hv _) x), pd_proj,
    ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  simp

def wave (u : Field4) : Field4 := signed (fun i => pd i (pd i u))

def tr (h : Pair4) : Field4 := signed (fun i => h i i)

def divergence (h : Pair4) (i : Fin 4) : Field4 := signed (fun k => pd k (h i k))

structure Vacuum (n : ℕ) (h : Pair4) : Prop where
  hom : ∀ i j, IsHom (n+1) (h i j)
  sym : ∀ i j, h i j = h j i
  flat : ∀ i j x, curvature h i j x = 0
  radial : ∀ i x, ∑ j, x j * h i j x = 0

variable {h : Pair4}

namespace Vacuum

variable (p : Vacuum n h)
include p

lemma trace_hom : IsHom (n+1) (tr h) := signed_hom fun i => p.hom i i

lemma div_hom (i) : IsHom n (divergence h i) := signed_hom fun k => (p.hom i k).pd _

lemma field_eq (i j x) :
    wave (h i j) x = pd i (divergence h j) x + pd j (divergence h i) x -
      pd j (pd i (tr h)) x := by
  unfold divergence tr wave
  rw [signed_pd (fun k => hom_diff ((p.hom j k).pd k)),
      signed_pd (fun k => hom_diff ((p.hom i k).pd k)),
      signed_pd (fun k => hom_diff (p.hom k k)),
      signed_pd (fun k => hom_diff ((p.hom k k).pd i))]
  have hf := p.flat i j x
  simp only [curvature, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_eq_zero] at hf
  exact hf.symm

lemma radial_one (i a x) :
    ∑ j, x j * pd a (h i j) x = -h i a x := by
  have w := contraction_pd (p.hom i) a x
  rw [funext (p.radial i), pd_const] at w
  exact (eq_neg_of_add_eq_zero_right w.symm)

lemma radial_two (i a b x) :
    ∑ j, x j * pd b (pd a (h i j)) x = -pd b (h i a) x - pd a (h i b) x := by
  have w := contraction_pd (fun j => (p.hom i j).pd a) b x
  rw [funext (p.radial_one i a), pd_fun_neg] at w
  rw [w]
  exact (add_sub_cancel_left _ _).symm

lemma contract_div (x) :
    ∑ j, x j * divergence h j x = -tr h x := by
  unfold divergence tr
  rw [signed_exchange (fun j k => pd k (h j k)), signed, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [p.sym _ k, p.radial_one, mul_neg]

lemma contract_wave (i x) :
    ∑ j, x j * wave (h i j) x = -divergence h i x - divergence h i x := by
  unfold wave
  rw [signed_exchange (fun j k => pd k (pd k (h i j)))]
  simp_rw [p.radial_two, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rfl

lemma divergence_eq (i x) :
    divergence h i x = pd i (tr h) x := by
  have w := contraction_pd p.div_hom i x
  rw [funext p.contract_div, pd_fun_neg] at w
  have t := p.contract_wave i x
  simp only [p.field_eq, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hom_euler (p.div_hom i), hom_euler (p.trace_hom.pd i)] at t
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 from by positivity)
  linear_combination t + w

lemma trace_zero (x) : tr h x = 0 := by
  have t := p.contract_div x
  simp_rw [p.divergence_eq, hom_euler p.trace_hom] at t
  apply mul_left_cancel₀ (show ↑(n+1:ℕ)+(1:ℝ) ≠ 0 from by positivity)
  linear_combination t

lemma divergence_zero (i x) : divergence h i x = 0 := by
  rw [p.divergence_eq, funext p.trace_zero, pd_const]

lemma harmonic (i j x) : wave (h i j) x = 0 := by
  rw [p.field_eq, funext (p.divergence_zero j), funext (p.divergence_zero i), pd_const, pd_const,
    funext p.trace_zero, show pd i (fun _ => (0:ℝ)) = fun _ => 0 from funext fun _ => pd_const _,
    pd_const, add_zero, sub_zero]

end Vacuum

lemma Vacuum.degree_one (p : Vacuum 0 h) (i j x) : h i j x = 0 := by
  have skew (a b c) : pd a (h b c) x + pd c (h b a) x = 0 := by
    have t := p.radial_two b c a x
    have zero (k) : pd a (pd c (h b k)) x = 0 := by
      rw [funext (fun y => hom_degree_zero ((p.hom b k).pd c) y 0), pd_const]
    simp only [zero, mul_zero, Finset.sum_const_zero] at t
    linear_combination t
  have zero (a) : pd a (h i j) x = 0 := by
    have t := skew a i j
    have u := skew j a i
    have v := skew i j a
    rw [p.sym i a] at t
    rw [p.sym a j] at u
    rw [p.sym j i] at v
    linarith only [t, u, v]
  simpa only [zero, mul_zero, Finset.sum_const_zero, zero_add, Nat.cast_one, one_mul] using
    (hom_euler (p.hom i j) x).symm

/-! ### Divergence on the cone -/

def lift (z : V 3) : V 4 := tx (rad z) z

abbrev Field3 := V 3 → ℝ
abbrev Cov3 := Fin 3 → Field3

variable {z : V 3}

lemma lift_sum (z : V 3) (u : Fin 4 → ℝ) :
    ∑ j, lift z j * u j = rad z * u 0 + ∑ i : Fin 3, z i * u i.succ := by
  rw [Fin.sum_univ_succ]
  rfl

lemma lift_diff (hz : z ≠ 0) : DifferentiableAt ℝ lift z :=
  (differentiableAt_rad hz).tx differentiableAt_id

lemma rad_dir_i (z : V 3) (i) : rad z * dir z i = z i :=
  congrFun (rad_smul_dir z) i

lemma dir_sum (hz : z ≠ 0) : ∑ i, dir z i * dir z i = 1 :=
  rad_eq_one.mp (rad_dir hz)

lemma lift_pd (hf : IsHom n f) (hz : z ≠ 0) (i : Fin 3) :
    pd i (f ∘ lift) z = dir z i * pd 0 f (lift z) + pd i.succ f (lift z) := by
  have ht : pd i rad z = dir z i := by rw [pd, fderiv_rad hz, dotProduct_single, mul_one]
  have hl : pd i lift z = tx (dir z i) (Pi.single i 1) := by
    have h := pd_tx (i := i) (differentiableAt_rad hz) differentiableAt_id
    rw [ht, pd_id] at h
    exact h
  rw [pd_comp (hom_diff hf _) (lift_diff hz), fderiv_apply_eq_sum_pd, hl,
    Fin.sum_univ_succ]
  simp [Pi.single_apply]

lemma lift_euler (hf : IsHom n f) (hz : z ≠ 0) :
    ∑ i, z i * pd i (f ∘ lift) z = n * f (lift z) := by
  have zz : ∑ i, z i * dir z i = rad z := by
    calc
      _ = ∑ i, rad z * (dir z i * dir z i) := by simp_rw [← mul_assoc, rad_dir_i]
      _ = rad z := by rw [← Finset.mul_sum, dir_sum hz, mul_one]
  simp_rw [lift_pd hf hz, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, zz, ← hom_euler hf,
    lift_sum z (fun j => pd j f (lift z))]

lemma split_signed (v : Cov4) (x) :
    signed v x = -v 0 x + ∑ i : Fin 3, v i.succ x := by
  unfold signed
  rw [Fin.sum_univ_succ]
  simp [sgn, eta]

/-- `rad` times ordinary divergence in spatial coordinates parametrizing the cone. -/
def D (w : Cov3) (z : V 3) : ℝ := ∑ i, rad z * pd i (w i) z

/-- Restriction of a covector to the graph. -/
def project (v : Cov4) : Cov3 :=
  fun i z => v i.succ (lift z) + dir z i * v 0 (lift z)

lemma dir_diff (hz : z ≠ 0) (j) :
    DifferentiableAt ℝ (fun y => dir y j) z :=
  DifferentiableAt.comp (g := fun a : V 3 => a j) z (differentiableAt_apply j _) (differentiableAt_dir hz)

lemma pd_dir_mul {g : Field3} (hz : z ≠ 0) (hg : DifferentiableAt ℝ g z) (i j) :
    rad z * pd i (fun y => dir y j * g y) z =
      ((if j = i then 1 else 0) - dir z j * dir z i) * g z +
      dir z j * (rad z * pd i g z) := by
  have e : rad z * pd i (fun y => dir y j) z =
      (if j = i then 1 else 0) - dir z j * dir z i := by
    rw [pd_apply (differentiableAt_dir hz), pd, fderiv_dir hz, dotProduct_single,
      mul_one, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (rad_pos_iff.mpr hz).ne',
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]
  rw [pd_fun_mul (dir_diff hz j) hg, mul_add, ← mul_assoc, e, mul_left_comm (rad z)]

lemma project_diff {v : Cov4} (hv : ∀ i, IsHom n (v i)) (hz : z ≠ 0) (i) :
    DifferentiableAt ℝ (project v i) z :=
  ((hom_diff (hv i.succ) _).comp z (lift_diff hz)).add
    ((dir_diff hz i).mul ((hom_diff (hv 0) _).comp z (lift_diff hz)))

/-- Project, then take divergence. The last term on the right is
the divergence of the radial part; the ambient divergence identity
turns the rest into a single contraction (the first term). -/
lemma D_project {v : Cov4} (hv : ∀ i, IsHom n (v i)) (hz : z ≠ 0)
    (hdiv : signed (fun i => pd i (v i)) (lift z) = 0) :
    D (project v) z =
      (∑ j, lift z j * pd 0 (v j) (lift z)) + (n+2:ℝ) * v 0 (lift z) := by
  have hdiff (k) := (hom_diff (hv k) _).comp z (lift_diff hz)
  have e (i : Fin 3) : rad z * pd i (project v i) z =
      z i * pd 0 (v i.succ) (lift z) + rad z * pd i.succ (v i.succ) (lift z) +
      ((1 - dir z i * dir z i) * v 0 (lift z) + z i * pd i (v 0 ∘ lift) z) := by
    change rad z * pd i (fun y => (v i.succ ∘ lift) y + dir y i * (v 0 ∘ lift) y) z = _
    rw [pd_fun_add (hdiff _) ((dir_diff hz i).fun_mul (hdiff 0)), mul_add,
      pd_dir_mul hz (hdiff 0), ite_eq_left rfl, lift_pd (hv _) hz,
      mul_add, ← mul_assoc, rad_dir_i, mul_left_comm (dir z i) (rad z), ← mul_assoc (rad z),
      rad_dir_i]
    rfl
  rw [split_signed] at hdiv
  simp only [D, e, Finset.sum_add_distrib]
  rw [lift_sum z (fun j => pd 0 (v j) (lift z)), ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, dir_sum hz, lift_euler (hv 0) hz]
  norm_num
  linear_combination rad z * hdiv

lemma D_zero {u : Cov3} (he : ∀ i, ∀ᶠ y in 𝓝 z, u i y = 0) :
    D u z = 0 := by
  unfold D
  have h (i) : u i =ᶠ[𝓝 z] fun _ => 0 := he i
  exact Finset.sum_eq_zero fun i _ => by rw [((h i).pd i).eq_of_nhds, pd_const, mul_zero]

/-- Taking a second tangential projection and using divergence. -/
lemma D_second {u v : Cov3} (hz : z ≠ 0) (hv : ∀ i, DifferentiableAt ℝ (v i) z)
    (ht : ∑ i, dir z i * v i z = 0) (j)
    (he : ∀ i, ∀ᶠ y in 𝓝 z, u i y + dir y j * v i y = 0) :
    D u z + (v j z + dir z j * D v z) = 0 := by
  have e (i) : rad z * pd i (u i) z =
      -(((if j = i then 1 else 0) * v i z - dir z j * (dir z i * v i z)) +
        dir z j * (rad z * pd i (v i) z)) := by
    have h : u i =ᶠ[𝓝 z] fun y => -(dir y j * v i y) :=
      (he i).mono fun _ hi => eq_neg_of_add_eq_zero_left hi
    rw [(h.pd i).eq_of_nhds, pd_fun_neg, mul_neg, pd_dir_mul hz (hv i),
      sub_mul, mul_assoc (dir z j)]
  simp only [D, e, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ht, ← Finset.mul_sum]
  simp

/-! ### Uniqueness for homogeneous waves vanishing on a cone patch -/

/-- Vanishing trace implies vanishing full gradient: apply projected
divergence to df, whose projection vanishes. -/
lemma wave_gradient (hf : IsHom (n+1) f) (hz : z ≠ 0)
    (hw : wave f (lift z) = 0) (he : ∀ᶠ y in 𝓝 z, f (lift y) = 0) :
    ∀ j, pd j f (lift z) = 0 := by
  let v := fun j => pd j f
  have hu (i) : ∀ᶠ y in 𝓝 z, project v i y = 0 := by
    have h : f ∘ lift =ᶠ[𝓝 z] fun _ => 0 := he
    filter_upwards [eventually_ne_nhds hz, h.pd i] with y hy hi
    rwa [lift_pd hf hy, add_comm, pd_const] at hi
  have h := D_project (v := v) (fun j => hf.pd j) hz hw
  have t (j) : pd 0 (v j) (lift z) = pd j (v 0) (lift z) :=
    pd_comm hf.contDiff.contDiffAt _ _
  rw [D_zero hu] at h
  simp_rw [t] at h
  have hv : IsHom n (v 0) := hf.pd _
  rw [hom_euler hv, ← add_mul] at h
  have hzero := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  change ∀ j, v j (lift z) = 0
  refine Fin.cases hzero fun i => ?_
  simpa only [project, hzero, mul_zero, add_zero] using (hu i).self_of_nhds

lemma wave_pd (hf : IsHom n f) (j : Fin 4) :
    wave (pd j f) = pd j (wave f) := by
  have h (i) : Differentiable ℝ (pd i (pd i f)) :=
    ((hf.contDiff (k := 3)).pd i (show 2+1 ≤ _ from le_rfl) |>.pd i
      (show 1+1 ≤ _ from le_rfl)).differentiable one_ne_zero
  have commute (i) : pd i (pd i (pd j f)) = pd j (pd i (pd i f)) :=
    funext fun _ => pds_pd_comm (l := [i,i]) hf.contDiff.contDiffAt j
  simp_rw [wave, signed_pd h, commute]

lemma wave_zero (hf : IsHom n f) (hz : z ≠ 0)
    (hw : ∀ x, wave f x = 0) (he : ∀ᶠ y in 𝓝 z, f (lift y) = 0) :
    ∀ x, f x = 0 := by
  induction n generalizing f with
  | zero => exact fun x => (hom_degree_zero hf x _).trans he.self_of_nhds
  | succ n ih =>
    have hg (j) : ∀ x, pd j f x = 0 := by
      apply ih (hf.pd j)
      · intro x
        rw [wave_pd hf, funext hw, pd_const]
      · filter_upwards [eventually_ne_nhds hz, eventually_eventually_nhds.mpr he] with y hy he'
        exact wave_gradient hf hy (hw _) he' _
    intro x
    have h := hom_euler hf x
    simp_rw [hg, mul_zero, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

/-! ### The screen part -/

def ell (z : V 3) := tx (-1) (dir z)

/-- Pullback to the cone, embedded as the spatial block, with
time row and column zero. It's TT by radial gauge and tracelessness,
so pairing against it detects full pullback. -/
def screen (h : Pair4) (z : V 3) : Mat 4 4 :=
  of fun i j => h i j (lift z) + ell z j * h i 0 (lift z) +
    ell z i * (h 0 j (lift z) + ell z j * h 0 0 (lift z))

lemma screen_sp (i : Fin 4) (b : Fin 3) :
    screen h z i b.succ = project (h i) b z + ell z i * project (h 0) b z := rfl

lemma screen_time (i) : screen h z i 0 = 0 := by simp [screen, ell]

namespace Vacuum

variable (p : Vacuum n h)
include p

lemma along (hz : z ≠ 0) (i) :
    ∑ b : Fin 3, dir z b * h i b.succ (lift z) = -h i 0 (lift z) := by
  have w := p.radial i (lift z)
  rw [lift_sum z (fun j => h i j (lift z))] at w
  apply mul_left_cancel₀ (rad_pos_iff.mpr hz).ne'
  simp_rw [Finset.mul_sum, ← mul_assoc, rad_dir_i]
  linear_combination w

lemma transverse (hz : z ≠ 0) (i) : ∑ b, dir z b * project (h i) b z = 0 := by
  simp only [project, mul_add, ← mul_assoc, Finset.sum_add_distrib, p.along hz,
    ← Finset.sum_mul, dir_sum hz, one_mul, neg_add_cancel]

lemma screen_transverse (hz : z ≠ 0) (i) :
    ∑ b : Fin 3, dir z b * screen h z i b.succ = 0 := by
  simp only [screen_sp, mul_add, mul_left_comm (dir z _) (ell z _),
    Finset.sum_add_distrib, ← Finset.mul_sum, p.transverse hz, mul_zero, zero_add]

lemma screen_wave (hz : z ≠ 0) :
    screen h z *ᵥ tx 0 (-dir z) = 0 := by
  funext i
  change (∑ j, screen h z i j * tx 0 (-dir z) j) = 0
  rw [Fin.sum_univ_succ, tx_zero, mul_zero, zero_add]
  simp only [tx_succ, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, mul_comm (screen h z _ _), p.screen_transverse hz, neg_zero]

lemma screen_trace (hz : z ≠ 0) : (screen h z).trace = 0 := by
  change ∑ i, screen h z i i = 0
  rw [Fin.sum_univ_succ, screen_time, zero_add]
  simp only [screen_sp, ell, tx_succ, Finset.sum_add_distrib, p.transverse hz, add_zero]
  simp only [project, p.sym (Fin.succ _) 0, Finset.sum_add_distrib, p.along hz]
  have w := p.trace_zero (lift z)
  rw [tr, split_signed] at w
  exact (add_comm _ _).trans w

lemma screen_sym : (screen h z).IsSymm := by
  ext i j
  simp only [screen, transpose_apply, of_apply]
  rw [p.sym j i, p.sym i 0, p.sym j 0]
  ring

lemma screen_ell (hz : z ≠ 0) (i) : ∑ j, ell z j * screen h z i j = 0 := by
  rw [Fin.sum_univ_succ, screen_time, mul_zero, zero_add]
  exact p.screen_transverse hz i

lemma screen_square (hz : z ≠ 0) :
    ∑ i, ∑ j, screen h z i j * screen h z i j =
    ∑ i, ∑ j, h i j (lift z) * screen h z i j := by
  let a := fun i => h i 0 (lift z)
  let b := fun j => h 0 j (lift z) + ell z j * h 0 0 (lift z)
  have e (i j) : screen h z i j * screen h z i j =
      h i j (lift z) * screen h z i j +
      a i * (ell z j * screen h z i j) +
      b j * (ell z i * screen h z j i) := by
    have r : screen h z i j =
        h i j (lift z) + ell z j * a i + ell z i * b j := rfl
    rw [p.screen_sym.apply i j]
    linear_combination screen h z i j * r
  simp_rw [e, Finset.sum_add_distrib]
  have m : ∑ i, ∑ j, b j * (ell z i * screen h z j i) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, p.screen_ell hz, mul_zero, Finset.sum_const_zero]
  rw [m]
  simp_rw [← Finset.mul_sum, p.screen_ell hz, mul_zero, Finset.sum_const_zero, add_zero]

lemma screen_zero (hz : z ≠ 0)
    (ht : ∀ H, TT (-dir z) H → ∑ i, ∑ j, h i j (tx 1 (dir z)) * H i j = 0) :
    ∀ i j, screen h z i j = 0 := by
  let H := screen h z
  have w := ht H ⟨p.screen_sym, screen_time, p.screen_wave hz, p.screen_trace hz⟩
  have scale (i j) : h i j (lift z) = (rad z)^(n+1) * h i j (tx 1 (dir z)) := by
    have e := (p.hom i j).scale (rad z) (tx 1 (dir z))
    rw [← tx_smul, mul_one, rad_smul_dir] at e
    exact e
  have t : ∑ i, ∑ j, H i j * H i j = 0 := by
    rw [p.screen_square hz]
    simp_rw [scale, mul_assoc, ← Finset.mul_sum]
    rw [w, mul_zero]
  intro i j
  have hi : ∑ j, H i j * H i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _).mp t i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hi j (Finset.mem_univ j))

/-! ### Successive divergences recover full vanishing -/

lemma D_row (hz : z ≠ 0) (i) :
    D (project (h i)) z = ((n:ℝ)+2) * h i 0 (lift z) := by
  rw [D_project (p.hom i) hz (p.divergence_zero i _), p.radial_one, Nat.cast_add, Nat.cast_one]
  ring

lemma mixed (hz : z ≠ 0) (he : ∀ᶠ y in 𝓝 z, ∀ i j, screen h y i j = 0) (b) :
    project (h 0) b z = 0 := by
  have t := D_second (u := project (h b.succ)) hz (project_diff (p.hom 0) hz)
    (p.transverse hz 0) b (fun i => he.mono fun _ hy => hy b.succ i.succ)
  rw [p.D_row hz, p.D_row hz, p.sym b.succ 0] at t
  apply mul_left_cancel₀ (show (n:ℝ)+3 ≠ 0 from by positivity)
  unfold project at *
  linear_combination t

lemma all (hz : z ≠ 0) (he : ∀ᶠ y in 𝓝 z, ∀ i j, screen h y i j = 0)
    (i j) : h i j (lift z) = 0 := by
  have hu (i b) : ∀ᶠ y in 𝓝 z, project (h i) b y = 0 := by
    filter_upwards [eventually_ne_nhds hz, eventually_eventually_nhds.mpr he] with y hy he'
    have t := he'.self_of_nhds i b.succ
    rwa [screen_sp, p.mixed hy he', mul_zero, add_zero] at t
  have ht : h i 0 (lift z) = 0 := by
    have d := D_zero (hu i)
    rw [p.D_row hz] at d
    exact (mul_eq_zero.mp d).resolve_left (by positivity)
  cases j using Fin.cases with
  | zero => exact ht
  | succ b =>
    simpa only [project, ht, mul_zero, add_zero] using (hu i b).self_of_nhds

/-- A radial-gauge polynomial vacuum perturbation is detected on
any open patch of null directions by the TT pairings there. For
degree one the radial condition already forces vanishing. -/
lemma vanish (ht : 2 ≤ n+1 → ∃ w₀, rad w₀ = 1 ∧
    ∀ᶠ w : V 3 in 𝓝 w₀, rad w = 1 → ∀ H, TT w H →
      ∑ i, ∑ j, h i j (tx 1 (-w)) * H i j = 0)
    (i j) : ∀ x, h i j x = 0 := by
  by_cases hn : n = 0
  · subst n; exact p.degree_one i j
  obtain ⟨w, hw, e⟩ := ht (by omega)
  have hz : -w ≠ 0 := rad_pos_iff.mp (by rw [rad_neg, hw]; exact one_pos)
  have td : Tendsto (fun z => -dir z) (𝓝 (-w)) (𝓝 w) := by
    simpa only [dir_neg, dir_eq hw, neg_neg] using (differentiableAt_dir hz).continuousAt.tendsto.neg
  have s : ∀ᶠ z in 𝓝 (-w), ∀ i j, screen h z i j = 0 := by
    filter_upwards [eventually_ne_nhds hz, td.eventually e] with z hzne he
    apply p.screen_zero hzne
    simpa only [neg_neg] using he (by rw [rad_neg, rad_dir hzne])
  apply wave_zero (p.hom i j) hz (p.harmonic i j)
  filter_upwards [eventually_ne_nhds hz, eventually_eventually_nhds.mpr s] with z hz' he
  exact p.all hz' he i j

end Vacuum
end Radial

open Matrix Taylor _root_.Filter Radial
open scoped _root_.ContDiff Topology

/-! ## Metric grade span
### Gauges and polarizations -/
/-- Infinitesimal change of η from a gauge field. -/
@[expose] public def lie (X : V 4 → V 4) (x : V 4) : Mat 4 4 :=
  (jacmat X x)ᵀ * eta 4 + eta 4 * jacmat X x

namespace Polarization

variable {k : ℕ}

def sym (ξ a : V 4) : Mat 4 4 :=
  of fun i j => ξ i * a j + ξ j * a i

def mode (k : ℕ) (ξ : V 4) (H : Mat 4 4) (x : V 4) : Mat 4 4 :=
  (ξ ⬝ᵥ x)^k • H

lemma lie_components (X : V 4 → V 4) (x i j) :
    lie X x i j = sgn j * pd i X x j + sgn i * pd j X x i := by
  simp [lie, eta, sgn, jacmat, mul_comm]

lemma sgn_mul_twice (j) (r : ℝ) : sgn j * (sgn j * r) = r := by
  simp only [sgn, eta, diagonal_apply_eq]
  split <;> ring

lemma primitive (k) (ξ a : V 4) :
    ∃ X, IsHom (k+1) X ∧ lie X = mode k ξ (sym ξ a) := by
  let b := fun j => sgn j * (a j / ((k:ℝ) + 1))
  let X := fun x => (ξ ⬝ᵥ x)^(k+1) • b
  have hh := isHom_dot_pow (n := k+1) ξ
  refine ⟨X, hh.smul_const b, ?_⟩
  ext x i j
  have dx (m l) : sgn l * pd m X x l = (ξ ⬝ᵥ x)^k * (ξ m * a l) := by
    rw [pd_smul_const (hh.differentiable _), pd_dot_pow, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (sgn l), sgn_mul_twice]
    field_simp
  rw [lie_components, dx, dx, ← mul_add]
  rfl

structure Good (ξ : V 4) (H : Mat 4 4) : Prop where
  symmetric : H.IsSymm
  ricci : ∀ i j, ∑ l, sgn l * (ξ i * ξ l * H j l + ξ j * ξ l * H i l -
    ξ i * ξ j * H l l - ξ l * ξ l * H i j) = 0

lemma good_sym (ξ a) : Good ξ (sym ξ a) := by
  constructor
  · ext i j; exact add_comm _ _
  · intro i j; refine Finset.sum_eq_zero fun l _ => ?_
    simp only [sym, of_apply]
    ring

lemma good_tt {w H} (hw : rad w = 1) (ht : TT w H) : Good (tx 1 (-w)) H := by
  refine ⟨ht.sym, ?_⟩
  let ξ := tx 1 (-w)
  have null : ∑ l, sgn l * (ξ l * ξ l) = 0 := by
    rw [Fin.sum_univ_succ]
    simp [sgn, eta, ξ, show ∑ x, w x * w x = 1 from rad_eq_one.mp hw]
  have trace : ∑ l, sgn l * H l l = 0 := by
    have h := ht.trace
    rw [Matrix.trace, Fin.sum_univ_succ] at h
    rw [Fin.sum_univ_succ]
    simpa [sgn, eta, ht.time] using h
  have div (i) : ∑ l, sgn l * (ξ l * H i l) = 0 := by
    have h : ∑ l, H i l * tx 0 w l = 0 := congrFun ht.transverse i
    rw [Fin.sum_univ_succ, tx_zero, mul_zero, zero_add] at h
    rw [Fin.sum_univ_succ]
    simp only [tx_succ] at h
    simp [sgn, eta, ht.time, ξ, mul_comm _ (H i _), h]
  intro i j
  calc
    _ = ξ i * (∑ l, sgn l * (ξ l * H j l)) +
        ξ j * (∑ l, sgn l * (ξ l * H i l)) -
        (ξ i * ξ j) * (∑ l, sgn l * H l l) -
        (∑ l, sgn l * (ξ l * ξ l)) * H i j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          unfold ξ
          exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [null, trace, div, div]; ring

end Polarization

/-- Given a surjective record map to a finite-dimensional space,
and a Gram pairing definite there, represent record functionals
in terms of the pairing. -/
lemma gram_represent {X E : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (G : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) {p : X →ₗ[ℝ] E}
    (hp : Function.Surjective p) (hd : ∀ x, G x x = 0 → p x = 0)
    (hn : ∀ x y, p y = 0 → G x y = 0)
    (L : E →ₗ[ℝ] ℝ) : ∃ x, ∀ y, L (p y) = G x y := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have ps (v) : p (s v) = v := DFunLike.congr_fun hs v
  let B : E →ₗ[ℝ] Module.Dual ℝ E := G.compl₁₂ s s
  have bi : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro v hv
    rw [← ps v]
    exact hd _ (DFunLike.congr_fun hv v)
  have bs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp bi
  obtain ⟨v, hv⟩ := bs L
  refine ⟨s v, fun y => ?_⟩
  have by' : G (s v) (s (p y)) = L (p y) := DFunLike.congr_fun hv (p y)
  rw [← by', ← sub_eq_zero, ← map_sub]
  exact hn _ _ (by rw [map_sub, ps, sub_self])

/-! ### Taylor coordinates for the curvature -/

namespace Radial

@[expose] public def jet (h : Pair4) : MJET := fun i j => coeff (h i j)

variable {m : DKey 4}

/-- Twice principal Ricci, Taylor readout. -/
public lemma coeff_curvature {h : Pair4}
    (hh : ∀ i j, ContDiffAt ℝ (m.card+2) (h i j) 0) (i j) :
    coeff (curvature h i j) m = symbol (jet h) i j m := by
  let u (a b l r) := pd a (pd b (h l r))
  have cd1 (b l r) : ContDiffAt ℝ (m.card+1) (pd b (h l r)) 0 :=
    (hh l r).pd b le_rfl
  have cd (a b l r) : ContDiffAt ℝ m.card (u a b l r) 0 :=
    (cd1 _ _ _).pd a le_rfl
  have cu (a b l r) : coeff (u a b l r) m = jet h l r (b ::ₘ a ::ₘ m) := by
    unfold u jet
    rw [coeff_pd a (cd1 b l r), coeff_pd b]
    simpa only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hh l r
  let v (k) (x) := u i k j k x + u j k i k x - u j i k k x - u k k i j x
  have plus (k) := (cd i k j k).add (cd j k i k)
  have sub (k) := (plus k).sub (cd j i k k)
  have cv (k) : ContDiffAt ℝ m.card (v k) 0 := (sub k).sub (cd k k i j)
  change coeff (fun x => ∑ k, sgn k • v k x) m = _
  rw [coeff_sum (f := fun k x => sgn k • v k x)
    (fun k _ => contDiffAt_const.fun_smul (cv k))]
  unfold symbol
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_const_smul]
  unfold v
  rw [coeff_sub (sub k) (cd _ _ _ _), coeff_sub (plus k) (cd _ _ _ _),
    coeff_add (cd _ _ _ _) (cd _ _ _ _),
    cu, cu, cu, cu, Multiset.cons_swap k i, Multiset.cons_swap k j]
  rfl

lemma curvature_poly {h : Pair4} {k} (hh : ∀ i j, IsHom k (h i j)) (i j) :
    IsPoly k (curvature h i j) := by
  have w (a b l r) : IsPoly k (pd a (pd b (h l r))) :=
    (((hh l r).isPoly.mono (show k ≤ k+1+1 from by omega)).pd b).pd a
  exact .sum fun l _ =>
    ((((w i l j l).add (w j l i l)).sub (w j i l l)).sub (w l l i j)).const_smul (sgn l)

def synth (k : ℕ) (a : MJET) : Pair4 :=
  fun i j => poly (layer _ k) (a i j)

lemma synth_hom (k a i j) : IsHom k (synth k a i j) := isPolyOn_poly

lemma synth_sym {k a} (ha : LinVac k a) (i j) : synth k a i j = synth k a j i := by
  apply (synth_hom k a i j).ext (synth_hom k a j i)
  intro s hs
  simpa only [synth, coeff_poly, ite_eq_left hs] using ha.symm i j s (mem_layer.mp hs)

lemma synth_flat {k a} (ha : LinVac k a) (i j x) :
    curvature (synth k a) i j x = 0 := by
  rw [(curvature_poly (synth_hom k a) i j).eq_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [coeff_curvature (fun l r => (synth_hom k a l r).contDiff.contDiffAt)]
  by_cases hs : s.card + 2 = k
  · rw [show symbol (jet (synth k a)) i j s = symbol a i j s by
      simp [symbol, jet, synth, coeff_poly, hs]]
    rw [ha.eqn i j s hs, smul_zero]
  · simp [symbol, jet, synth, coeff_poly, add_assoc, hs]

end Radial

/-! ### Symbol records -/

lemma symbol_add (a b i j m) :
    symbol (a+b) i j m = symbol a i j m + symbol b i j m := by
  unfold symbol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  ring

lemma symbol_smul (c : ℝ) (a i j m) :
    symbol (c • a) i j m = c * symbol a i j m := by
  unfold symbol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def kernel (k : ℕ) : Submodule ℝ MJET where
  carrier := {a | LinVac k a}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => by simp [symbol]⟩
  add_mem' {a b} (ha : LinVac k a) (hb : LinVac k b) :=
    ⟨fun _ _ _ h => congrArg₂ (· + ·) (ha.symm _ _ _ h) (hb.symm _ _ _ h),
     fun _ _ _ h => by rw [symbol_add, ha.eqn _ _ _ h, hb.eqn _ _ _ h, add_zero]⟩
  smul_mem' c _ (ha : LinVac k _) :=
    ⟨fun _ _ _ h => congrArg (c * ·) (ha.symm _ _ _ h),
     fun _ _ _ h => by rw [symbol_smul, ha.eqn _ _ _ h, mul_zero]⟩

public abbrev Readings (k) := metricRows k → ℝ

@[expose] public def pick (k) : MJET →ₗ[ℝ] Readings k where
  toFun a r := a r.val.1 r.val.2.1 r.val.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def readK (k) : kernel k →ₗ[ℝ] Readings k :=
  (pick k).comp (kernel k).subtype

-- If this single-coordinate reading is unattainable,
-- the other coordinates would already suffice.

lemma readK_single {k} (r : metricRows k) (c : ℝ) :
    Pi.single r c ∈ (readK k).range := by
  by_contra h
  have hs := (metricRows_spec k).1
  let u := (metricRows k).erase r
  apply (Finset.card_erase_lt_of_mem r.prop).not_ge
  apply (metricRows_spec k).2 u
  refine ⟨fun i j m hm => hs.1 i j m (Finset.mem_of_mem_erase hm), ?_⟩
  intro a ha hz
  apply hs.2 a ha
  have off (s : metricRows k) (hne : s ≠ r) : pick k a s = 0 :=
    hz _ _ _ (Finset.mem_erase.mpr ⟨fun e => hne (Subtype.ext e), s.prop⟩)
  have on : pick k a r = 0 := by
    by_contra hn
    apply h
    refine ⟨(c / pick k a r) • (⟨a, ha⟩ : kernel k), ?_⟩
    rw [map_smul]
    funext s
    change c / pick k a r * pick k a s = (Pi.single r c : Readings k) s
    by_cases e : s = r
    · rw [e, div_mul_cancel₀ _ hn, Pi.single_eq_same]
    · rw [off s e, mul_zero, Pi.single_eq_of_ne e]
  intro i j m hm
  let s : metricRows k := ⟨(i,j,m),hm⟩
  change pick k a s = 0
  by_cases h : s = r
  · rwa [h]
  exact off s h

lemma readK_onto (k) : Function.Surjective (readK k) := by
  intro x
  change x ∈ (readK k).range
  rw [← Finset.univ_sum_single x]
  exact Submodule.sum_mem _ fun _ _ => readK_single _ _

lemma readK_zero {k} {a : kernel k} (ha : readK k a = 0) :
    ∀ i j m, Multiset.card m = k → a.val i j m = 0 :=
  (metricRows_spec k).1.2 _ a.prop (fun i j m hm => congrFun ha ⟨(i,j,m),hm⟩)

/-! ### Fischer representation -/

def gram (k : ℕ) : MJET →ₗ[ℝ] MJET →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun a b => ∑ i, ∑ j, ∑ m ∈ layer _ k, a i j m * b i j m * (fact m : ℝ)⁻¹)
    (by intros; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (by intros; simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by
      intro c a b
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring)

lemma gram_eq (k a b) : gram k a b =
    ∑ i, ∑ j, ∑ m ∈ layer _ k, a i j m * b i j m * (fact m : ℝ)⁻¹ := rfl

lemma represent {k} (L : Readings k →ₗ[ℝ] ℝ) :
    ∃ a : kernel k, ∀ b : kernel k, L (readK k b) = gram k a b := by
  let G := (gram k).compl₁₂ (kernel k).subtype (kernel k).subtype
  refine gram_represent G (readK_onto k) ?_ ?_ L
  · intro x (hx : gram k x x = 0)
    funext ⟨⟨i,j,m⟩,hm⟩
    change x.val i j m = 0
    have h0 (l r s) : 0 ≤ x.val l r s * x.val l r s * (fact s : ℝ)⁻¹ :=
      mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (fact_real_pos _).le)
    rw [gram_eq] at hx
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => h0 _ _ _).mp hx i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => h0 _ _ _).mp hi j (Finset.mem_univ j)
    have hv := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => h0 _ _ _).mp hj m
      (mem_layer.mpr ((metricRows_spec k).1.1 _ _ _ hm))
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (inv_ne_zero (fact_real_ne _)))
  · intro x y hy
    change gram k x y = 0
    rw [gram_eq]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ hm => by rw [readK_zero hy _ _ _ (mem_layer.mp hm), mul_zero, zero_mul]

@[expose] public def mjet (g : V 4 → Mat 4 4) : MJET :=
  jet fun i j x => g x i j

namespace Polarization

variable {k : ℕ} {m : DKey 4}

lemma mjet_mode (ξ H i j) (hm : m.card = k) :
    mjet (mode k ξ H) i j m = k.factorial * powMon m ξ * H i j := by
  change coeff (fun x => (ξ ⬝ᵥ x)^k • H i j) m = _
  rw [coeff_smul_const ((isHom_dot_pow ξ).contDiff.contDiffAt), coeff_dot_pow ξ hm]
  rfl

lemma mode_kernel {ξ H} (h : Good ξ H) :
    mjet (mode k ξ H) ∈ kernel k := by
  constructor
  · intro i j m hm
    rw [mjet_mode _ _ _ _ hm, mjet_mode _ _ _ _ hm, h.symmetric.apply i j]
  intro i j m hm
  set c : ℝ := k.factorial * powMon m ξ
  convert congrArg (c * ·) (h.ricci i j) using 1
  · rw [symbol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hs (i j) : Multiset.card (i ::ₘ j ::ₘ m) = k := by
      rw [Multiset.card_cons, Multiset.card_cons]; exact hm
    simp only [mjet_mode _ _ _ _ (hs _ _), powMon_cons, sgn, c]
    ring
  · rw [mul_zero]

end Polarization

open Polarization

lemma gram_mode (k a ξ H) :
    gram k a (mjet (Polarization.mode k ξ H)) =
      k.factorial * ∑ i, ∑ j, synth k a i j ξ * H i j := by
  rw [gram_eq]
  simp only [synth, poly, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ hm => ?_
  rw [mjet_mode _ _ _ _ (mem_layer.mp hm), smul_eq_mul, mon]
  ring

lemma radial_of_gauge {k} (a : kernel k)
    (h : ∀ ξ b, ∑ i, ∑ j, synth k a i j ξ * sym ξ b i j = 0) (i ξ) :
    ∑ j, ξ j * synth k a i j ξ = 0 := by
  have t := h ξ (Pi.single i 1)
  simp only [sym, of_apply, mul_add, ← mul_assoc, Finset.sum_add_distrib] at t
  rw [Finset.sum_comm (f := fun l j =>
    synth k a l j ξ * ξ j * (Pi.single i 1 : V 4) l)] at t
  simp [Pi.single_apply] at t
  simp_rw [synth_sym a.prop _ i, mul_comm _ (ξ _)] at t
  linarith only [t]

/-- Metric grade span (Hb6.3, Md5.2). Pure gauges together with TT plane modes
from any open beam span the selected rows at each positive degree. -/
public theorem metric_span {k : ℕ} (hk : 1 ≤ k) (L : Readings k →ₗ[ℝ] ℝ)
    (gauge : ∀ X, IsHom (k+1) X → L (pick k (mjet (lie X))) = 0)
    (wave : 2 ≤ k → ∃ w₀, rad w₀ = 1 ∧ ∀ᶠ w : V 3 in 𝓝 w₀, rad w = 1 →
      ∀ H, TT w H → L (pick k (mjet (fun x => (tx 1 (-w) ⬝ᵥ x)^k • H))) = 0) :
    ∀ r, L r = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let k := n+1
  obtain ⟨a, rep⟩ := represent L
  let h := synth k a
  have detect (ξ H) (hH : Good ξ H)
      (hl : L (pick k (mjet (Polarization.mode k ξ H))) = 0) :
      ∑ i, ∑ j, h i j ξ * H i j = 0 := by
    have t : gram k a (mjet (Polarization.mode k ξ H)) = 0 :=
      (rep ⟨_, mode_kernel hH⟩).symm.trans hl
    rw [gram_mode] at t
    exact (mul_eq_zero.mp t).resolve_left (by exact_mod_cast k.factorial_ne_zero)
  have vac : Vacuum n h := by
    refine ⟨synth_hom k a, synth_sym a.prop, synth_flat a.prop, radial_of_gauge a ?_⟩
    intro ξ b
    apply detect _ _ (good_sym ξ b)
    obtain ⟨X,hX,e⟩ := primitive k ξ b
    exact e ▸ gauge X hX
  have zero (i j) : h i j = fun _ => 0 := by
    refine funext (vac.vanish ?_ i j)
    intro hk'
    obtain ⟨w₀, hw₀, e⟩ := wave hk'
    refine ⟨w₀, hw₀, e.mono fun w he hw H ht => ?_⟩
    exact detect _ _ (good_tt hw ht) (he hw H ht)
  intro r
  obtain ⟨b, rfl⟩ := readK_onto n.succ r
  rw [rep, gram_eq]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun m hm => ?_
  have z : a.val i j m = 0 := by
    have t := congrArg (fun f => coeff f m) (zero i j)
    simpa only [h, synth, k, coeff_poly, ite_eq_left hm, coeff_zero] using t
  rw [z, zero_mul, zero_mul]

/-! ### Complementary readout: separation with error -/

lemma tests_tendsto {ι : Type*} {l : Filter ι} {I : Type} [Finite I]
    {t : I → Module.Dual ℝ MJET} {x : ι → MJET}
    (ht : ∀ i, Tendsto (fun n => t i (x n)) l (𝓝 0))
    (L : Module.Dual ℝ MJET) (hL : ∀ a, (∀ i, t i a = 0) → L a = 0) :
    Tendsto (fun n => L (x n)) l (𝓝 0) := by
  let T : MJET →ₗ[ℝ] (I → ℝ) := LinearMap.pi t
  have h : L ∈ T.dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun a (ha : T a = 0) => hL a fun i => congrFun ha i
  obtain ⟨M, rfl⟩ := h
  have e := M.continuous_of_finiteDimensional.tendsto 0
  rw [map_zero] at e
  exact e.comp (show Tendsto (fun n => T (x n)) l (𝓝 0) from tendsto_pi_nhds.mpr ht)

def atKey (i j : Fin 4) (m : DKey 4) : Module.Dual ℝ MJET where
  toFun a := a i j m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lower (k) := (through (Fin 4) k).filter fun m => m.card + 2 = k

lemma lower_mem {k} {m : DKey 4} : m ∈ lower k ↔ m.card + 2 = k := by
  rw [lower, Finset.mem_filter, mem_through]
  omega

/-- If the metric row readings, Ricci-symbol readings, and unsymmetric
part all tend to zero, so does the whole degree of metric coefficients. -/
public lemma coefficient_tendsto {k : ℕ} {ι : Type*} {l : Filter ι} {x : ι → MJET}
    (hp : ∀ i j m, (i,j,m) ∈ metricRows k → Tendsto (fun n => x n i j m) l (𝓝 0))
    (hv : ∀ i j m, Multiset.card m + 2 = k →
      Tendsto (fun n => symbol (x n) i j m) l (𝓝 0))
    (hs : ∀ i j m, Multiset.card m = k →
      Tendsto (fun n => x n i j m - x n j i m) l (𝓝 0)) :
    ∀ i j m, Multiset.card m = k → Tendsto (fun n => x n i j m) l (𝓝 0) := by
  let t : (metricRows k ⊕ (Fin 4 × Fin 4 × (lower k ⊕ layer (Fin 4) k))) →
      Module.Dual ℝ MJET
    | .inl r => atKey r.val.1 r.val.2.1 r.val.2.2
    | .inr (i,j,.inl m) => ⟨⟨fun a => symbol a i j m, fun _ _ => symbol_add ..⟩,
        fun _ _ => symbol_smul ..⟩
    | .inr (i,j,.inr m) => atKey i j m - atKey j i m
  have ht : ∀ r, Tendsto (fun n => t r (x n)) l (𝓝 0) := by
    rintro (r|⟨i,j,m|m⟩)
    · exact hp _ _ _ r.prop
    · exact hv i j m (lower_mem.mp m.prop)
    · exact hs i j m (mem_layer.mp m.prop)
  intro i j m hm
  refine tests_tendsto ht (atKey i j m) fun a ha => ?_
  have hk : LinVac k a :=
    ⟨fun i j m h => sub_eq_zero.mp (ha (.inr (i,j,.inr ⟨m,mem_layer.mpr h⟩))),
     fun i j m h => ha (.inr (i,j,.inl ⟨m,lower_mem.mpr h⟩))⟩
  exact (metricRows_spec k).1.2 a hk (fun _ _ _ h => ha (.inl ⟨_,h⟩)) i j m hm

/-! ## Phase grades -/

variable {d k : ℕ}

public abbrev Grade (d k : ℕ) := layer (Fin d) k → ℝ

@[expose] public def grade (k) (f : V d → ℝ) : Grade d k :=
  fun s => coeff f s.val

public lemma grade_add {f g : V d → ℝ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    grade k (fun x => f x + g x) = grade k f + grade k g := by
  funext s
  exact coeff_add (by rwa [mem_layer.mp s.prop]) (by rwa [mem_layer.mp s.prop])

public lemma grade_smul (a : ℝ) (f : V d → ℝ) :
    grade k (fun x => a * f x) = a • grade k f :=
  funext fun _ => coeff_const_smul a

/-- Pure powers from any open set span a phase grade. -/
public lemma power_span (L : Grade d k →ₗ[ℝ] ℝ) (w : V d)
    (hw : ∀ᶠ u in 𝓝 w, L (grade k (fun x => (u ⬝ᵥ x)^k)) = 0) :
    ∀ r, L r = 0 := by
  let M : Grade d k →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  let v := fun u : V d => grade k (fun x => (u ⬝ᵥ x)^k)
  let c := fun s : layer (Fin d) k => (k.factorial : ℝ) * fact s.val
  have ve (s) : (fun x => v x s) = fun x => c s • mon s.val x := by
    funext x
    unfold v grade c
    rw [coeff_dot_pow x (mem_layer.mp s.prop), powMon_eq, smul_eq_mul, mul_assoc]
  have hv : IsHom k v := by
    refine .pi fun s => ?_
    rw [ve]
    have h : IsHom k (mon s.val) := by
      simpa only [mem_layer.mp s.prop] using IsHom.mon s.val
    exact h.const_smul _
  intro r
  change M r = 0
  rw [← Finset.univ_sum_single r, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hc : M (coeff v s.val) = 0 := by
    have ht : (fun x => M (v x)) =ᶠ[𝓝 w] 0 := hw
    have hp : IsPoly s.val.toList.length (fun x => M (v x)) := by
      rw [Multiset.length_toList, mem_layer.mp s.prop]
      exact (hv.clm M).isPoly
    have t := (ht.pds s.val.toList).eq_of_nhds
    rwa [hp.pds_top, pds_zero, Multiset.coe_toList, coeff_clm M hv.contDiff.contDiffAt] at t
  have hm : Pi.single s (r s) = (r s / c s) • coeff v s.val := by
    funext j
    rw [Pi.smul_apply, ← coeff_apply hv.contDiff.contDiffAt, ve, coeff_const_smul,
      coeff_mon, smul_eq_mul, smul_eq_mul]
    by_cases h : j = s
    · have hc : c s ≠ 0 := mul_ne_zero (by exact_mod_cast k.factorial_ne_zero)
        (fact_real_ne _)
      rw [h, Pi.single_eq_same, ite_eq_left rfl, mul_one, div_mul_cancel₀ _ hc]
    · rw [Pi.single_eq_of_ne h, ite_eq_right (fun e => h (Subtype.ext e.symm)), mul_zero, mul_zero]
  rw [hm, map_smul, hc, smul_zero]

/-! ### Write grades

Dual interpolation proof of Hb6.2. On frequencies, take three
hyperplanes orthogonal to the respective ray tangents. On a patch,
lines in the red direction receive three tests there. Modulo the
quotient knobs the power-test response along each line has degree
at most two, so these determine it. -/

namespace Write

def tail (w e : V 4) (t : ℝ) : ℕ → V 4 → ℝ
  | 0 => fun _ => 1
  | m+1 => fun y =>
      (w + t • e) ⬝ᵥ y * tail w e t m y + (m+2:ℝ) * (w ⬝ᵥ y)^(m+1)

lemma tail_hom (w e t m) : IsHom m (tail w e t m) := by
  induction m with
  | zero => exact .const _
  | succ m ih =>
    rw [tail]
    have h := (isHom_dot (w + t • e)).mul ih
    rw [Nat.add_comm 1 m] at h
    exact h.add ((isHom_dot_pow w).const_smul _)

lemma tail_expansion (w e : V 4) (t : ℝ) (m : ℕ) (y) :
    ((w + t • e) ⬝ᵥ y)^(m+2) =
      (w ⬝ᵥ y)^(m+2) +
      t * ((m+2:ℝ) * ((w ⬝ᵥ y)^(m+1) * (e ⬝ᵥ y))) +
      t^2 * ((e ⬝ᵥ y)^2 * tail w e t m y) := by
  induction m with
  | zero =>
    rw [tail, add_dotProduct, smul_dotProduct, smul_eq_mul, Nat.cast_zero]
    ring
  | succ m ih =>
    rw [pow_succ, ih, tail, Nat.cast_succ]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

def response (L : Grade 4 k →ₗ[ℝ] ℝ) (w : V 4) :=
  L (grade k (fun y => (w ⬝ᵥ y)^k))

lemma quadratic (hk : 2 ≤ k) (L : Grade 4 k →ₗ[ℝ] ℝ) (w e : V 4)
    (hq : 2 < k → ∀ q : V 4 → ℝ, IsHom (k-2) q →
      L (grade k (fun y => (e ⬝ᵥ y)^2 * q y)) = 0) :
    ∃ B C : ℝ, ∀ t : ℝ, response L (w + t • e) = response L w + t * B + t^2 * C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let b := fun y => (m+2:ℝ) * ((w ⬝ᵥ y)^(m+1) * (e ⬝ᵥ y))
  let c := fun t y => (e ⬝ᵥ y)^2 * tail w e t m y
  let G := grade (d := 4) (m+2)
  have hc (t) : IsHom (m+2) (c t) := by
    have h := (isHom_dot_pow (n := 2) e).mul (tail_hom w e t m)
    rw [Nat.add_comm 2 m] at h
    exact h
  have hb : IsHom (m+2) b := ((isHom_dot_pow w).mul (isHom_dot e)).const_smul _
  refine ⟨L (G b), L (G (c 0)), fun t => ?_⟩

  have he : L (G (c 0)) = L (G (c t)) := by
    by_cases e0 : m = 0
    · subst m
      simp only [c, tail]
    have h (u) : L (G (c u)) = 0 :=
      hq (by omega) _ (by simpa using tail_hom w e u m)
    rw [h, h]
  let a := fun y => (w ⬝ᵥ y)^(m+2)
  have ha := isHom_dot_pow (n := m+2) w
  unfold response
  rw [he, funext (tail_expansion w e t m)]
  change L (grade _ (fun y => a y + t * b y + t^2 * c t y)) = _
  have da : ContDiffAt ℝ ((m+2:ℕ) : ℕ∞ω) a 0 := ha.contDiff.contDiffAt
  have db : ContDiffAt ℝ ((m+2:ℕ) : ℕ∞ω) (fun y => t * b y) 0 :=
    (hb.const_smul t).contDiff.contDiffAt
  have dc : ContDiffAt ℝ ((m+2:ℕ) : ℕ∞ω) (fun y => t^2 * c t y) 0 :=
    ((hc t).const_smul _).contDiff.contDiffAt
  rw [grade_add (da.add db) dc, grade_add da db, grade_smul t b, grade_smul _ (c t),
    map_add, map_add, map_smul, map_smul]
  rfl

lemma three_roots {A B C : ℝ} {s t u : ℝ} (st : s < t) (tu : t < u)
    (hs : A + s * B + s^2 * C = 0)
    (ht : A + t * B + t^2 * C = 0)
    (hu : A + u * B + u^2 * C = 0) :
    A = 0 := by
  have f : B + (s+t)*C = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr st).ne'
    linear_combination ht - hs
  have g : B + (t+u)*C = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr tu).ne'
    linear_combination hu - ht
  have c : C = 0 := by
    apply mul_left_cancel₀ (sub_pos.mpr (st.trans tu)).ne'
    linear_combination g - f
  rw [c, mul_zero, add_zero] at f
  rwa [c, mul_zero, f, mul_zero, add_zero, add_zero] at hs

def root (e l w : V 4) : ℝ := -(w ⬝ᵥ l)/(e ⬝ᵥ l)

lemma root_eq {e l : V 4} (h : e ⬝ᵥ l < 0) (w) :
    (w + root e l w • e) ⬝ᵥ l = 0 := by
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, root, div_mul_cancel₀ _ h.ne,
    add_neg_cancel]

variable {l n : Fin 4 → V 4} {e : V 4}

lemma patch (hn : ∀ i, n i ⬝ᵥ l i = 0)
    (hsep : ∀ i j, i ≠ j → n i ⬝ᵥ l j < 0)
    (he : ∀ i, e ⬝ᵥ l i < 0) :
    ∃ w, ∀ᶠ v in 𝓝 w, root e (l 1) v < root e (l 2) v ∧
      root e (l 2) v < root e (l 0) v := by
  let b := (n 0 ⬝ᵥ l 2)/(n 1 ⬝ᵥ l 2)
  let w := n 0 - b • n 1
  have h12 := hsep 1 2 (by decide)
  have hb : 0 < b := div_pos_of_neg_of_neg (hsep _ _ (by decide)) h12
  have rw1 : root e (l 1) w < 0 := by
    apply div_neg_of_pos_of_neg _ (he 1)
    rw [neg_pos, sub_dotProduct, smul_dotProduct, hn, smul_zero, sub_zero]
    exact hsep _ _ (by decide)
  have rw0 : 0 < root e (l 0) w := by
    apply div_pos_of_neg_of_neg _ (he 0)
    rw [neg_neg_iff_pos, sub_dotProduct, smul_dotProduct, smul_eq_mul, hn, sub_pos]
    exact mul_neg_of_pos_of_neg hb (hsep _ _ (by decide))
  have rw2 : root e (l 2) w = 0 := by
    rw [root, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h12.ne,
      sub_self, neg_zero, zero_div]
  have hc (i) : ContinuousAt (root e (l i)) w :=
    ((continuous_id.dotProduct (continuous_const (y := l i))).neg.div_const _).continuousAt
  exact ⟨w, ((hc 1).eventually_lt (hc 2) (rw2.symm ▸ rw1)).and
    ((hc 2).eventually_lt (hc 0) (rw2.symm ▸ rw0))⟩

lemma span (hn : ∀ i, n i ⬝ᵥ l i = 0)
    (hsep : ∀ i j, i ≠ j → n i ⬝ᵥ l j < 0) (he : ∀ i, e ⬝ᵥ l i < 0)
    (hk : 2 ≤ k) (L : Grade 4 k →ₗ[ℝ] ℝ)
    (hq : 2 < k → ∀ q, IsHom (k-2) q → L (grade k (fun y => (e ⬝ᵥ y)^2 * q y)) = 0)
    (hp : ∀ i w, w ⬝ᵥ l i = 0 → L (grade k (fun y => (w ⬝ᵥ y)^k)) = 0) :
    ∀ r, L r = 0 := by
  obtain ⟨w,hw⟩ := patch hn hsep he
  apply power_span L w
  filter_upwards [hw] with v hv
  obtain ⟨B,C,h⟩ := quadratic hk L v e hq
  let t := fun i => root e (l i) v
  have p (i) : response L v + t i * B + (t i)^2 * C = 0 := by
    rw [← h]
    exact hp i _ (root_eq (he i) v)
  exact three_roots hv.1 hv.2 (p 1) (p 2) (p 0)

end Write

open Code

/-- Write grade span (Hb6.2, Md4.3). The quotient knob at degree zero
isn't needed, leaving full control of the order-two fold parameter. -/
public theorem write_span {d : Design} {c : Circuit} {Λ : ℝ} (h : d.Good c Λ)
    {b : Gate} (hb : b ∈ c.writes)
    (hk : 2 ≤ k) (L : Grade 4 k →ₗ[ℝ] ℝ)
    (quotient : 2 < k → ∀ q, IsHom (k-2) q →
      L (grade k (fun y => (red ⬝ᵥ y)^2 * q y)) = 0)
    (powers : ∀ i w, w ⬝ᵥ eta 4 *ᵥ d.phase b (some i) = 0 →
      L (grade k (fun y => (w ⬝ᵥ y)^k)) = 0) :
    ∀ r, L r = 0 := by
  have bg := (c.mem_writes.mp hb).1
  refine Write.span (n := fun i => d.phase b (some i)) ?_ ?_ ?_ hk L quotient powers
  · exact fun i => (h.null _ bg _ (b.uses_some i)).2
  · exact fun i j hn => h.sep _ bg _ _ (b.uses_some i) (b.uses_some j)
      (fun e => hn (Option.some.inj e))
  · intro i
    have e : (eta 4)ᵀ = eta 4 := by simp [eta]
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, e]
    exact (h.write _ hb).transverse i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot
