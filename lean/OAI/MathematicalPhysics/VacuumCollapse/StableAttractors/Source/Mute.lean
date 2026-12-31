module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Songline
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact

/-!
# Alignment cancellations [V] F3

Pure vv and mixed angular-v Taylor coefficients vanish at low
degrees. Direct consequence of Hamiltonian alignment and the
principal quadratic; these are exactly the terms besides indicial
that would not have strictly good gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Mute

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped EO Est

open Cyl ER Wave Filter Topology Kernel

variable {c : Config}

/-- Coefficient of the two spatial derivatives after substituting a
time derivative minus dilator contraction for each original time derivative. -/
def principal (q : WP) (v : Rates) (x : X 3) (i j : Fin 3) :=
  - q.a i j + (q.d i + dilator v x i)*(q.d j + dilator v x j)

private lemma row {m : Mat 4} (ht : Temporal m) (i j : Fin 3) (hv : i = 0 ∨ j = 0) :
    let q := wpOf m
    let a := Wedge.axialV m
    q.a i j = (q.d i + a i)*(q.d j + a j) := by
  intro q a
  have e (k : Fin 3) : q.a 0 k = (q.d 0 + a 0)*(q.d k + a k) := by
    have l : -q.c 0 k = a 0 * (-q.d k) + (-q.d 0 - a 0) * a k :=
      Wedge.ell_1succ ht k
    unfold WP.a
    linear_combination -l
  rcases hv with rfl|rfl
  · exact e _
  have : q.a i 0 = q.a 0 i := by rw [WP.a, WP.a, ht.wpOf_good.1, mul_comm]
  rw [this, e, mul_comm]

/-- Axial spatial velocity decoded from the contact Hamiltonian `h`. -/
def vector (h : Stage → ℝ) (j : Fin 3) (x : X 3) : ℝ :=
  Fin.cases (h (x, 0)) (fun i => pd (.inr i) h (x, 0)) j

section
variable {q : X 3 → WP} {v : Rates} {h σ : Stage → ℝ}

/-- Aligned germ of the principal part. -/
structure Setup (c : Config) (v : Rates) (q : X 3 → WP) (h σ : Stage → ℝ)
    : Prop extends Aligned c v h σ where
  smooth : CAt (c.N + 1) q focus
  ham : ∀ᶠ x in 𝓝 focus, ∃ m, Temporal m ∧ q x = wpOf m ∧
    (fun η => h (x, η)) = Wedge.contact m

/-- Critical substitution: a principal symbol entry with a vertical
slot becomes zero upon replacing the dilator by `vector h`. -/
lemma substitute (ha : Setup c v q h σ) (i j : Fin 3) (hv : i = 0 ∨ j = 0) :
    (fun x => (q x).a i j) =ᶠ[𝓝 focus]
      fun x => ((q x).d i + vector h i x)*((q x).d j + vector h j x) := by
  have he : Tendsto (fun x => (x, 0)) (𝓝 focus) (𝓝 pole) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ha.ham, he.eventually (ha.reg.ev (by simp))] with x hx hh
  obtain ⟨m, ht, eq, hc⟩ := hx
  have ev (k : Fin 3) : vector h k x = Wedge.axialV m k := by
    cases k using Fin.cases
    · exact congrFun hc _
    · rw [vector, Fin.cases_succ, pd_inr _ (hh.diff (by enat_omega)), hc, Wedge.axialV,
        X.cons_succ]
  rw [eq, ev, ev]
  exact row ht i j hv

lemma principal_reg {x : X 3} {k : ℕ∞} (hq : CAt k q x) (v : Rates) (i j : Fin 3) :
    CAt k (fun z => principal (q z) v z i j) x := by
  unfold principal WP.a WP.c WP.d dilator
  est

namespace Setup
open scoped PD
variable (ha : Setup c v q h σ)
include ha

omit ha in
lemma here_0 : here 0 0 = focus := by simp [here]

/-- Angular jets: this replacement agrees to the alignment order. -/
lemma angle (i : Fin 3) {n : ℕ} (hn : n ≤ c.N+1) (hi : i = 0 ∨ n ≤ c.N) :
    JEq 0 n (fun θ => vector h i (here 0 θ)) (fun θ => dilator v (here 0 θ) i) := by
  have hh : CAt (↑n+1) h (here 0 0, 0) := here_0.symm ▸ ha.reg.lower (by enat_omega)
  have he : CAt n (fun θ => (here 0 θ, (0:X 2))) 0 := by unfold here; est
  refine ⟨?_, by unfold dilator here; est, fun w hw => ?_⟩
  · cases i using Fin.cases
    · exact he.thenPost (hh.lower (by enat_omega))
    · rename_i i; exact he.thenPost (hh.pd (.inr i) le_rfl)
  · norm_cast at hw
    cases i using Fin.cases <;>
      simp only [dilator, here, add_sub_cancel_left, Pi.mul_apply, X.cons_zero, mul_zero,
        pds_zero, X.cons_succ]
    · exact congrFun ha.pure ⟨w, hw.trans hn⟩
    · exact congrFun (ha.angular _) ⟨w, hw.trans (hi.resolve_left (Fin.succ_ne_zero _))⟩

omit ha in
lemma pd_here (x : X 2) (i : Fin 2) : pd i (here 0) x = axis (X 3) i.succ := by
  unfold here; pdiff
  funext j; cases j using Fin.cases <;> simp [Ne.symm (Fin.succ_ne_zero i)]

/-- Also the vertical-vertical slot vanishes to first order
in the vertical direction, by the remaining alignment equation. -/
lemma vertical :
    pds [0] (fun z => principal (q z) v z 0 0) focus = 0 := by
  have value : h (focus, 0) = dilator v focus 0 := by
    simpa only [here_0] using! (ha.angle 0 (n := 0) (by omega) (.inl rfl)).value
  have hh : CAt 1 h (focus, 0) := ha.reg.lower (by enat_omega)
  have hd : CAt 1 (fun z => (q z).d 0) focus := by
    have hq := ha.smooth
    unfold WP.d; est
  have both : (fun z => principal (q z) v z 0 0) =ᶠ[𝓝 focus] fun z =>
      (dilator v z 0 - h (z, 0)) * (2 * (q z).d 0 + dilator v z 0 + h (z, 0)) := by
    filter_upwards [substitute ha 0 0 (.inl rfl)] with z hz
    rw [principal, hz, show vector h 0 z = h (z, 0) from rfl]
    ring
  rw [pds_congr _ both]
  have hdil : CAt 1 (fun z => dilator v z 0) focus := by unfold dilator; est
  have slice : CAt 1 (fun z => h (z, 0)) focus :=
    CAt.thenPost (contDiffAt_id.prodMk contDiffAt_const) hh
  rw [pds_cons, pds_nil, pd_mul _ (hdil.diff1.fun_sub slice.diff1) (by apply CAt.diff1; est),
    value, sub_self, zero_mul, add_zero]
  apply mul_eq_zero_of_left
  rw [pd_sub _ hdil.diff1 slice.diff1, ← pd_inl _ hh.diff1, ← pole, ha.vert]
  unfold dilator; pdiff; simp

omit ha in
lemma shift (w : List (Fin 3)) (hs : 0 ∉ w) : ∃ u : List (Fin 2), w = u.map Fin.succ := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons i w ih =>
    simp only [List.mem_cons, not_or] at hs
    cases i using Fin.cases
    · exact (hs.1 rfl).elim
    · rename_i i; obtain ⟨u, rfl⟩ := ih hs.2; exact ⟨i :: u, rfl⟩

lemma angular_zero (i j : Fin 3) (hv : i = 0 ∨ j = 0) (w : List (Fin 3)) (hs : 0 ∉ w)
    (hw : w.length ≤ c.N+1) (hi : i = 0 ∨ w.length ≤ c.N) (hj : j = 0 ∨ w.length ≤ c.N) :
    pds w (fun z => principal (q z) v z i j) focus = 0 := by
  obtain ⟨u, rfl⟩ := shift w hs
  simp only [List.length_map] at hw hi hj
  have a : CAt u.length q (here 0 0) := here_0.symm ▸ ha.smooth.lower (by enat_omega)
  have ha' (x) : CAt ⊤ (here 0) x := by unfold here; est
  rw [← here_0, ← pds_axes Fin.succ (fun x => (ha' x).diff (by simp)) pd_here u
    (principal_reg a _ _ _)]
  have hb := ((JEq.refl (((ha' 0).lower le_top).thenPost a)).prodMk
    ((ha.angle _ hw hi).prodMk (ha.angle _ hw hj))).post
    (p := fun p => -p.1.a i j + (p.1.d i + p.2.1)*(p.1.d j + p.2.2))
    (by unfold WP.a WP.c WP.d; est)
  refine (hb.jets u le_rfl).symm.trans ((pds_congr u (g := fun _ => 0) ?_).trans (by simp))
  have ht : Tendsto (here 0) (𝓝 0) (𝓝 focus) := here_0 ▸ (ha' 0).continuousAt
  filter_upwards [ht.eventually (substitute ha i j hv)] with y hy
  rw [hy, neg_add_cancel]

set_option backward.isDefEq.respectTransparency.types false in
lemma zero (i j : Fin 3) (w : TapeIdx (Fin 3) c.D)
    (he : ¬ Term.keep (c := c) (.space2 i j, w)) :
    pds w.val (fun z => principal (q z) v z i j) focus = 0 := by
  replace he := Bool.eq_false_iff.mpr he
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Term.keep, Term.vars, and_self, ite_true, Bool.not_eq_false',
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    rcases he with ⟨hs, hw⟩ | hw
    · exact ha.angular_zero 0 0 (.inl rfl) _ hs hw (.inl rfl) (.inl rfl)
    · rw [hw]
      exact ha.vertical
  · simp only [Term.keep, Term.vars, ite_eq_right h, Bool.not_eq_false',
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at he
    rcases he with ⟨⟨hv, hs⟩, hw⟩
    exact ha.angular_zero i j hv _ hs (by lia) (.inr hw) (.inr hw)

end Setup
end

variable {r : Scene c}

/-! ## Application to the scene; explicit indicial terms -/

abbrev Enough (r : Scene c) := Ok (↑(order c + 1)) r

lemma regD (hr : Enough r) : CAt c.D r.aligned focus :=
  (mimic_eq hr (by
    exact_mod_cast show c.D + 2 ≤ order c + 1 by unfold order beginOrder; omega)).left

lemma setup (hr : Enough r) :
    Setup c r.v (fun x => (r.aligned x).p)
      (r.z.h r.z1 (tensor r.g) r.t) (r.z.spin r.z1 (tensor r.g) r.t) := by
  have hle : (c.N : ℕ∞)+1+2 ≤ ↑(order c + 1) := by
    exact_mod_cast show c.N+1+2 ≤ order c + 1 by unfold order beginOrder; omega
  refine ⟨Frame.aligned hr.valid r.v ((hr.lower (by enat_omega)).temporal),
    (mimic_eq hr hle).left.fst, ?_⟩
  let p := r.stamp.quad r.t
  have hp : p r.t = r.z.1 := r.stamp.center _
  have hd : deriv p r.t = r.z1.1 := (r.stamp.hasDerivAt r.t).deriv
  have hv : (p r.t).Valid := hp.symm ▸ hr.valid
  have hq : CAt ⊤ p r.t := r.stamp.quad_reg _
  have hb (x) : Ray.ChartAt ⊤ (r.stamp.bridge r.t) (X.cons r.t x) :=
    chart_at (hq.lower le_top) hv x
  have he : Tendsto (fun x => r.stamp.bridge r.t (X.cons r.t x)) (𝓝 focus) (𝓝 r.base) := by
    have hx : CAt ⊤ (X.cons r.t) focus := by est
    have := (hb focus).reg.continuousAt.tendsto.comp hx.continuousAt
    rw [PoseStamp.bridge_pt] at this; exact this
  filter_upwards [he.eventually hr.temporal.eventually_temporal] with x hx
  refine ⟨_, (hb x).temporal hx, wp_align (L := r.lab) (hb x) hx rfl, funext fun η => ?_⟩
  unfold Frame.h; rw [← hp, ← hd]
  exact pose_h_eq (hq.lower le_top) hv (x, η) hx

def diagL : ℝ →L[ℝ] Mixer :=
  LinearMap.toContinuousLinearMap {
    toFun := diag
    map_add' := by intros; ext i j; simp [diag]; split <;> simp
    map_smul' := by intros; ext i j; simp [diag]
  }

lemma silent (hr : Enough r) (i j : Fin 3) (w : TapeIdx (Fin 3) c.D)
    (he : ¬ Term.keep (c := c) (.space2 i j, w)) :
    taylorMatrix r.aligned r.v (c := c) (.space2 i j, w) = 0 := by
  let f x := principal (r.aligned x).p r.v x i j
  have hf : CAt w.val.length f focus :=
    principal_reg ((regD hr).lower (Nat.cast_le.mpr w.property)).fst _ _ _
  have hw (x) : weightMatrix (r.aligned x) r.v x (.space2 i j) = diagL (f x) := by
    apply congrArg diag
    unfold principal WP.a; ring
  have hz : pds w.val f focus = 0 := (setup hr).zero _ _ _ he
  unfold taylorMatrix Term.vars; dsimp only
  rw [funext hw, pds_clm _ _ hf, hz, map_zero, smul_zero]

def head (c : Config) : Term c := (.mixed 0, ⟨[], Nat.zero_le _⟩)
def tail (c : Config) : Term c := (.space 0, ⟨[], Nat.zero_le _⟩)

lemma distinct : head c ≠ tail c := by simp [head, tail]
lemma drop_head : ¬(head c).keep := by norm_num [head, Term.keep, Term.vars]
lemma drop_tail : ¬(tail c).keep := by norm_num [tail, Term.keep, Term.vars]

lemma drop (hr : Enough r) (t : Term c) (he : ¬ t.keep)
    (hh : t ≠ head c) (ht : t ≠ tail c) :
    taylorMatrix r.aligned r.v t = 0 := by
  rcases t with ⟨op, ⟨w, hw⟩⟩
  cases op with
  | mixed i =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ w = [] := by simpa [Term.keep, Term.vars] using he
    exact (hh rfl).elim
  | space i =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ w = [] := by simpa [Term.keep, Term.vars] using he
    exact (ht rfl).elim
  | space2 _ _ => exact silent hr _ _ _ he
  | _ => exact (he rfl).elim

lemma d_ne (hr : Enough r) : r.d ≠ 0 :=
  (Scene.d_pos (hr.lower (by
    exact_mod_cast show c.N + 1 ≤ order c + 1 by unfold order beginOrder; omega))).ne'

lemma head_matrix (r : Scene c) :
    taylorMatrix r.aligned r.v (head c) = diag r.d := by
  simp [taylorMatrix, Term.vars, head, weightMatrix, dilator, Scene.d, crossCoeff]

lemma tail_matrix (hr : Enough r) :
    taylorMatrix r.aligned r.v (tail c) = -(r.d • r.R) := by
  have e : r.R = diag r.v.κ + r.d⁻¹ • (r.aligned focus).low (some (0:Fin 3).succ) := rfl
  rw [e, smul_add, smul_inv_smul₀ (d_ne hr)]
  simp only [taylorMatrix, tail, Term.vars, weightMatrix, dilator]
  ext i j
  simp [diag, Scene.d, crossCoeff]
  split <;> ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Mute
