module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Tensor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Calculus

/-! # Transporting radiative perturbations across a fixed bridge -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open SmoothBranching.NP (cyl)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

open Matrix

open SmoothBranching

/-- Point action from the marking. -/
def gather (B : Bridge) (u : Q) : Mat 3 3 →L[ℝ] ℂ :=
  let f : Mat 3 3 →ₗ[ℝ] ℂ := {
    toFun := fun m => pack u ((B.jac (n u))ᵀ * m * B.jac (n u)) / (B.R * B.ratio (n u) : ℝ)
    map_add' := fun _ _ => by rw [mul_add, add_mul, pack_add, add_div]
    map_smul' := fun r m => by
      simp only [mul_smul_comm, smul_mul_assoc, pack_smul, RingHom.id_apply, Complex.real_smul,
        mul_div_assoc]
  }
  ⟨f, f.continuous_of_finiteDimensional⟩

/-- Point action to the marking. -/
def post (B : Bridge) (N : V 3) (u : Q) : ℂ →L[ℝ] Mat 3 3 :=
  let f : ℂ →ₗ[ℝ] Mat 3 3 := {
    toFun := fun z => (B.R / B.ratio N ^ 3) • (B.jac N * unpack u z * (B.jac N)ᵀ)
    map_add' := fun _ _ => by rw [unpack_add, mul_add, add_mul, smul_add]
    map_smul' := fun r z => by rw [unpack_smul, mul_smul_comm, smul_mul_assoc, smul_comm]; rfl
  }
  ⟨f, f.continuous_of_finiteDimensional⟩

lemma via_eq (B : Bridge) (σ T p) : B.via σ T p = B.gather p.2 (σ (B.cast T p)) := rfl

lemma gather_eq (B : Bridge) (u m) :
    B.gather u m = pack u ((B.jac (n u))ᵀ * m * B.jac (n u)) / (B.R * B.ratio (n u) : ℝ) :=
  rfl

lemma post_eq (B : Bridge) (N u z) :
    B.post N u z = (B.R / B.ratio N ^ 3) • (B.jac N * unpack u z * (B.jac N)ᵀ) :=
  rfl

def pick (N : V 3) : Q := Classical.epsilon fun u => u ≠ 0 ∧ n u = N

variable {N : V 3} {u : Q} {p : V 4}

lemma pick_spec (hN : N ∈ News.sky) : pick N ≠ 0 ∧ n (pick N) = N :=
  Classical.epsilon_spec (exists_n hN)

lemma ship_eq (B : Bridge) (T S) (hp : sp p ≠ 0) :
    B.ship T S p =
      B.post (B.ray p) (pick (B.ray p)) (S (B.whenCut T p,pick (B.ray p))) := by
  rw [ship, ite_eq_right hp]
  rfl

lemma ship_axis (B : Bridge) (T S) (hp : sp p = 0) : B.ship T S p = 0 := by rw [ship, ite_eq_left hp]

section
variable (B : Bridge) (σ τ : News) (T : Tilt)

lemma via_add : B.via (σ + τ) T = B.via σ T + B.via τ T := funext fun p =>
  (B.gather p.2).map_add _ _

lemma via_sub : B.via (σ - τ) T = B.via σ T - B.via τ T := funext fun p =>
  (B.gather p.2).map_sub _ _

lemma via_smul (r : ℝ) : B.via (r • σ) T = r • B.via σ T := funext fun p =>
  (B.gather p.2).map_smul _ _

lemma aimed_add : B.aimed (σ + τ) T = B.aimed σ T + B.via τ T := by
  funext q
  rw [Pi.add_apply, aimed, via_add, Pi.add_apply, aimed, add_sub_right_comm]

lemma aimed_sub : B.aimed (σ - τ) T = B.aimed σ T - B.via τ T := by
  funext q
  rw [Pi.sub_apply, aimed, via_sub, Pi.sub_apply, aimed, sub_right_comm]

lemma as_straight (q) : B.aimed σ T q = B.aimed σ straight (tilt T q, q.2) := by
  simp only [aimed, via, cast, tilt_straight]

lemma ship_add (S S') : B.ship T (S + S') = B.ship T S + B.ship T S' := by
  funext p
  rw [Pi.add_apply]
  by_cases hp : sp p = 0
  · rw [ship_axis _ _ _ hp, ship_axis _ _ _ hp, ship_axis _ _ _ hp, add_zero]
  · simp only [ship_eq _ _ _ hp, Pi.add_apply, map_add]

lemma ship_smul (r : ℝ) (S) : B.ship T (r • S) = r • B.ship T S := by
  funext p
  rw [Pi.smul_apply]
  by_cases hp : sp p = 0
  · rw [ship_axis _ _ _ hp, ship_axis _ _ _ hp, smul_zero]
  · simp only [ship_eq _ _ _ hp, Pi.smul_apply, map_smul]

lemma weight_via : Weight 2 (B.via σ T) := by
  intro v c u hc hu
  simp only [via, cast, tilt, n_smul hc, pack_rot hu hc, mul_div_assoc]

lemma weight_aimed : Weight 2 (B.aimed σ T) :=
  (B.weight_via σ T).sub (by
    intro v c u hc hu
    simp only [cast, tilt, n_smul hc, pack_rot hu hc])

lemma ship_degree (S p) : B.ship T S p = B.ship T S (tx (p 0) (dir (sp p))) := by
  simp only [ship, whenCut, ray, sp_tx, dir_eq_zero, dir_dir]
  rfl

end

variable {T L : Tilt} {B : Bridge} {S : Beam}

lemma post_rot (B : Bridge) (N) (hu : u ≠ 0) {c : ℂ} (hc : c ≠ 0) (z) :
    B.post N (c • u) (rot c ^ (2:ℤ) * z) = B.post N u z := by
  rw [post_eq, post_eq, unpack_rot hu hc]

lemma post_spinZero (B : Bridge) (N) (hS : Weight 2 S) (v) :
    SpinZero (fun u => B.post N u (S (v,u))) := by
  intro c u hc hu
  dsimp only
  rw [hS.eq _ hc hu, post_rot _ _ hu hc]

lemma ship_spin (hS : Weight 2 S) (hp : sp p ≠ 0)
    (hu : u ≠ 0) (he : n u = B.ray p) :
    B.ship T S p = B.post (B.ray p) u (S (B.whenCut T p,u)) := by
  have hn : B.ray p ∈ News.sky := he ▸ n_sky hu
  obtain ⟨hpick,hnpick⟩ := pick_spec hn
  rw [ship_eq _ _ _ hp]
  exact (post_spinZero B _ hS _).congr_n hu hpick (hnpick.trans he.symm)

lemma post_symm (B : Bridge) (N u z) : (B.post N u z).IsSymm := by
  rw [post_eq]
  apply IsSymm.smul
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_transpose, transpose_mul, (symm_unpack ..).eq, mul_assoc]

namespace Good

variable (h : B.Good)
include h

lemma post_tangent (hN : N ∈ News.sky) (u z) : B.post N u z *ᵥ B.turn N = 0 := by
  rw [post_eq, smul_mulVec, ← mulVec_mulVec, h.jacT_null hN, mulVec_zero, smul_zero]

lemma post_trace (hu : u ≠ 0) (z) : (B.post (n u) u z).trace = 0 := by
  have ht : (unpack u z)ᵀ *ᵥ n u = 0 := by rw [(symm_unpack ..).eq, tangent_unpack hu]
  rw [post_eq, trace_smul, trace_mul_cycle, h.conformal (n_sky hu),
    smul_mul_assoc, screen_mul ht, trace_smul, trace_unpack hu, smul_zero, smul_zero]

lemma gather_post (hu : u ≠ 0) (z) : B.gather u (B.post (n u) u z) = z := by
  have hN := n_sky hu
  have ht := tangent_unpack hu z
  have ht' : (unpack u z)ᵀ *ᵥ n u = 0 := by rw [(symm_unpack ..).eq, ht]
  rw [gather_eq, post_eq, mul_smul_comm, smul_mul_assoc, sandwich (h.conformal hN) ht ht',
    pack_smul, pack_smul, pack_smul, pack_unpack hu, smul_smul, smul_smul]
  have aux (r k : ℝ) (hk : 0 < k) : r/k^3*k^2*k^2 = r*k := by
    rw [mul_assoc, ← pow_add, show 2+2 = (3:ℕ)+1 from rfl, pow_succ _ 3, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hk.ne')]
  rw [aux _ _ (h.pos hN), Complex.real_smul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (h.factor hN).ne')]

variable (hs : Sweep T L) {q : Sky}
include hs

lemma ship_cast (hS : Weight 2 S) (hu : q.2 ≠ 0) :
    B.ship T S (B.cast T q) = B.post (n q.2) q.2 (S q) := by
  rw [ship_spin hS (sky_ne (h.cyl_cast T hu)) hu (h.ray_cast T hu).symm,
    h.ray_cast T hu, h.when_cast hs hu]

lemma via_ship (hS : Weight 2 S) (hu : q.2 ≠ 0) : B.via (B.ship T S) T q = S q := by
  rw [via_eq, h.ship_cast hs hS hu, h.gather_post hu]

lemma ship_zero (hS : Weight 2 S) (hu : q.2 ≠ 0) (hz : S q = 0) :
    B.ship T S (B.cast T q) = 0 := by
  rw [h.ship_cast hs hS hu, hz, map_zero]

end Good

lemma dvS_via (hs : Sweep T L) {σ : News} {q : Sky}
    (hd : DifferentiableAt ℝ σ (B.cast T q)) :
    dvS (B.via σ T) q = -(B.R * B.ratio (n q.2) * tilt L q : ℝ) * B.via (pd 0 σ) T q := by
  let N := n q.2
  let t (v) := B.cast T (v,q.2) 0
  have dt : HasDerivAt t (-(B.R * B.ratio N * tilt L q)) q.1 :=
    (((hs.deriv_aim q.1 N).const_mul (B.R * B.ratio N)).const_sub (B.off N) : _)
  have dσ : HasDerivAt (fun v => σ (B.cast T (v,q.2)))
      ((-(B.R * B.ratio N * tilt L q)) • pd 0 σ (B.cast T q)) q.1 :=
    ((hasDerivAt_tx_left (t := t q.1) (x := B.turn N) (f := σ) hd).scomp q.1 dt : _)
  have e := ((B.gather q.2).hasFDerivAt.comp_hasDerivAt q.1 dσ).deriv
  rw [map_smul, Complex.real_smul, Complex.ofReal_neg] at e
  exact e

/-! ### Smooth transport -/

section
open SmoothBranching.Extensions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {x : P}
  {U : P → Q} (dU : ContDiffAt ℝ ∞ U x) (hu : U x ≠ 0)
include dU hu

private lemma cd_dyad (a : V 3) : ContDiffAt ℝ ∞ (fun y => dyad (U y) a) x :=
  (contDiffAt_dyad hu a).comp (f := fun y => (U y,a)) x (dU.prodMk contDiffAt_const)

lemma cd_pack {m : P → Mat 3 3} (dm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞ (fun y => pack (U y) (m y)) x := by
  unfold pack
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum fun j _ =>
    ((cd_ofReal (dm.matrix_elem i j)).mul (cd_dyad dU hu _)).mul (cd_dyad dU hu _))

lemma cd_unpack {s : P → ℂ} (ds : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => unpack (U y) (s y)) x := by
  refine contDiffAt_matrix.mpr (fun i j => ?_)
  simp only [unpack, of_apply]
  exact contDiffAt_const.mul (Complex.reCLM.contDiff.comp_contDiffAt x
    (ds.mul (cd_conj ((cd_dyad dU hu _).mul (cd_dyad dU hu _)))))

lemma cd_gather (h : B.Good) {m : P → Mat 3 3} (dm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞ (fun y => B.gather (U y) (m y)) x := by
  have dn := (contDiffAt_n hu).comp x dU
  have hn := n_sky hu
  have dj := (h.cd_jac hn).comp x dn
  exact (cd_div_real (cd_pack dU hu ((dj.matrix_transpose.matrix_mul dm).matrix_mul dj))
    (contDiffAt_const.mul ((h.cd_ratio hn).comp x dn)) (h.factor hn).ne' : _)

lemma cd_post (h : B.Good) {f : P → V 3} (df : ContDiffAt ℝ ∞ f x) (hf : f x ∈ News.sky)
    {s : P → ℂ} (ds : ContDiffAt ℝ ∞ s x) :
    ContDiffAt ℝ ∞ (fun y => B.post (f y) (U y) (s y)) x := by
  have dj := (h.cd_jac hf).comp x df
  have dr := (contDiffAt_const (c := B.R)).div (((h.cd_ratio hf).comp x df).pow 3)
    (pow_ne_zero _ (h.pos hf).ne')
  exact (dr.smul ((dj.matrix_mul (cd_unpack dU hu ds)).matrix_mul dj.matrix_transpose) : _)

end

namespace Good

variable (h : B.Good) (hs : Sweep T L)
include h hs

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P}

open Function (curry)

lemma cd_via {f : P × V 4 → Mat 3 3} {q : Sky} (hu : q.2 ≠ 0)
    (df : ContDiffAt ℝ ∞ f (z,B.cast T q)) :
    ContDiffAt ℝ ∞ (fun x => B.via (curry f x.1) T x.2) (z,q) := by
  simp only [via_eq, Function.curry]
  have dm := df.comp (f := fun x => (x.1,B.cast T x.2)) (z,q)
    (contDiffAt_fst.prodMk ((h.cd_cast hs hu).comp (z,q) contDiffAt_snd))
  exact cd_gather contDiffAt_snd.snd hu h dm

omit hs in
lemma exists_lift (hp : sp p ≠ 0) :
    ∃ U : V 4 → Q, ContDiffAt ℝ ∞ U p ∧ ∀ᶠ q in 𝓝 p, U q ≠ 0 ∧ n (U q) = B.ray q := by
  obtain ⟨f,cf,ef⟩ := exists_local_spinor (sky_ne (h.sky_ray hp))
  refine ⟨_, (cf.of_le le_top).comp p (h.cd_ray hp), ?_⟩
  filter_upwards [(h.cd_ray hp).continuousAt.eventually ef,
    continuous_sp.continuousAt.eventually_ne hp] with q e hq
  exact ⟨ne_zero_of_qsq e.1, e.2.trans (dir_eq (h.sky_ray hq))⟩

lemma cd_ship {f : P × Sky → ℂ} (hp : sp p ≠ 0)
    (hw : ∀ᶠ y in 𝓝 z, Weight 2 (curry f y))
    (df : ∀ q : Sky, q.2 ≠ 0 → ContDiffAt ℝ ∞ f (z,q)) :
    ContDiffAt ℝ ∞ (fun x => B.ship T (curry f x.1) x.2) (z,p) := by
  obtain ⟨U,dU,eU⟩ := h.exists_lift hp
  have du := dU.comp (z,p) contDiffAt_snd
  have hu := eU.self_of_nhds.1
  have d := (df (B.whenCut T p,U p) hu).comp (z,p) (contDiffAt_fst.prodMk
    (((h.cd_when hs hp).comp (z,p) contDiffAt_snd).prodMk du))
  have dr := (h.cd_ray hp).comp (z,p) contDiffAt_snd
  refine (cd_post du hu h dr
    (h.sky_ray hp) d).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hw, continuousAt_snd.eventually eU,
    continuousAt_snd.eventually (continuous_sp.continuousAt.eventually_ne hp)] with x w e hx
  exact ship_spin (T := T) (B := B) w hx e.1 e.2

lemma cd_ship_single (hp : sp p ≠ 0) (hl : Live L S univ) :
    ContDiffAt ℝ ∞ (B.ship T S) p := by
  have d := h.cd_ship hs (z := (0:ℝ)) (f := fun x => S x.2) hp (.of_forall (fun _ => hl.spin))
    (fun q hu => (hl.cd_S (mem_univ _) hu).comp (0,q) contDiffAt_snd)
  exact d.comp (f := fun p => (0,p)) p (contDiffAt_const.prodMk contDiffAt_id)

lemma smooth_ship (hl : Live L S univ) : News.Smooth (B.ship T S) where
  degree := B.ship_degree T S
  zero t := ship_axis _ _ _ (sp_tx ..)
  angular p hp := by
    obtain ⟨q,hu,rfl⟩ := h.cast_surj hs hp
    have hn := n_sky hu
    have e := h.ship_cast hs hl.spin hu
    refine ⟨h.cd_ship_single hs (sky_ne hp) hl, ?_, ?_, ?_⟩
    · rw [e]
      exact post_symm ..
    · rw [e, Bridge.cast, sp_send]
      exact h.post_tangent hn _ _
    · rw [e, h.post_trace hu]

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge
