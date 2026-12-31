module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve

/-!
# Joint system: basic calculus

Algebra and regularity facts for `res`, `lin`:
* covariance and cap support; linearity.
* continuity in the global classical cylinder gauges.
  This is useful e.g. for parameter continuity in the correction theorem.
* a compactness property on sets of fields with a fixed twist.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Render SmoothBranching.Cyl SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Ultra _root_.Filter _root_.Set
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-! ## Optional module-instance shortcuts

Cache instances on the common spaces, to save elaboration time.
As usual, an option for use with canonical structures; check signatures.
-/

namespace Quick

attribute [scoped instance 1001] AddCommGroup.toAddCommMonoid

@[reducible] scoped instance (priority := 1002) : AddCommGroup Tensor := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ Tensor := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate Tensor := by infer_instance
@[reducible] scoped instance (priority := 1002) : CdScale Tensor := by infer_instance

@[reducible] scoped instance (priority := 1002) : AddCommGroup VField := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ VField := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate VField := by infer_instance
@[reducible] scoped instance (priority := 1002) : CdScale VField := by infer_instance

@[reducible] scoped instance (priority := 1002) : AddCommGroup BlockField := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ BlockField := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate BlockField := by infer_instance
@[reducible] scoped instance (priority := 1002) : CdScale BlockField := by infer_instance

@[reducible] scoped instance (priority := 1002) : AddCommGroup Force := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ Force := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate Force := by infer_instance
@[reducible] scoped instance (priority := 1002) : CdScale Force := by infer_instance

@[reducible] scoped instance (priority := 1002) : AddCommGroup Pack := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ Pack := by infer_instance
@[reducible] scoped instance (priority := 1002) : Dilate Pack := by infer_instance
@[reducible] scoped instance (priority := 1002) : CdScale Pack := by infer_instance

end Quick

open scoped Quick

/-! ## Cylinder composition -/

section

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {n : ℕ} {f : V 4 → E} {g : V 4 → F} {a : ℝ}

lemma cd_pair (hf : cd n f a) (hg : cd n g a) :
    cd n (fun x => (f x, g x)) a := by
  replace hf : CdBall n f a := hf
  replace hg : CdBall n g a := hg
  have h : IsCd n (fun x => (f x, g x)) :=
    ⟨Prod.ext hf.isCd.at_zero hg.isCd.at_zero,
      fun hx => (hf.isCd.contDiffAt hx).prodMk (hg.isCd.contDiffAt hx)⟩
  exact ⟨h, hf.nonneg, fun hx =>
    (jnorm_prod (h.unit hx)).trans_le (max_le (hf.bound hx) (hg.bound hx))⟩

/-- Composition estimate from a jet bound along the range. -/
lemma cd_post (hf : CdBall n f a) {φ : E → F} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ x, x ≠ 0 → ContDiffAt ℝ n φ (f x) ∧ jnorm n φ (f x) ≤ b) :
    cd n (puncture (φ ∘ f)) (n.factorial * b * max 1 a ^ n) := by
  have he {x : V 4} (hx : x ≠ 0) : puncture (φ ∘ f) =ᶠ[𝓝 x] φ ∘ f :=
    (eventually_ne_nhds hx).mono fun _ hy => puncture_eq _ hy
  refine ⟨⟨puncture_at_zero _, fun hx =>
    ((hp _ hx).1.comp _ (hf.isCd.contDiffAt hx)).congr_of_eventuallyEq (he hx)⟩,
    by positivity, ?_⟩
  intro x hx
  let g : V 4 → E := fun y => f (rad x • y)
  have ge : g (dir x) = f x := congrArg f (rad_smul_dir x)
  have e : Tendsto (fun y => rad x • y) (𝓝 (dir x)) (𝓝 x) := by
    simpa only [rad_smul_dir] using
      (tendsto_const_nhds (x := rad x)).smul
        (show Tendsto (fun y => y) (𝓝 (dir x)) _ from tendsto_id)
  calc
    _ = jnorm n (φ ∘ g) (dir x) := jnorm_congr ((he hx).comp_tendsto e)
    _ ≤ _ := jnorm_comp (ge.symm ▸ (hp _ hx).1) (hf.isCd.unit hx)
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (ge.symm ▸ (hp _ hx).2) (by positivity))
      (pow_le_pow_left₀ (by positivity) (max_le_max_left _ (hf.bound hx)) _)
      (by positivity) (by positivity)

/-- Uniformly small jet for the rescaled increment, on compact sets. -/
private lemma exists_rescale {φ : E → F} {K : Set (E × E)} (hK : IsCompact K)
    (hp : ∀ z ∈ K, ContDiffAt ℝ n φ z.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z ∈ K,
      let ψ : E × E → F := fun z => φ (z.1 + δ • z.2) - φ z.1
      ContDiffAt ℝ n ψ z ∧ jnorm n ψ z ≤ ε := by
  let ψ (δ : ℝ) (z : E × E) := φ (z.1 + δ • z.2) - φ z.1
  suffices h : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K,
      ContDiffAt ℝ n (ψ δ) z ∧ jnorm n (ψ δ) z ≤ ε from
    ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  refine hK.eventually_all fun z hz => ?_
  have h₁ : TendsCAt n (𝓝 (0 : ℝ)) (fun _ => Prod.fst) Prod.fst z :=
    contDiffAt_fst.tendsCAt
  have h₂ : TendsCAt n (𝓝 (0 : ℝ)) (fun δ z => z.1 + δ • z.2) Prod.fst z := by
    simpa only [zero_smul, add_zero, id_eq] using
      h₁.add ((tendsCAt_const tendsto_id).smul contDiffAt_snd.tendsCAt)
  have h : TendsCAt n (𝓝 (0 : ℝ)) ψ (fun _ => 0) z := by
    simpa only [sub_self] using
      (h₂.andThen (hp z hz).tendsCAt).sub (h₁.andThen (hp z hz).tendsCAt)
  exact (h.eventually_contDiffAt le_rfl (by simp)).and
    ((h.tendsto_jnorm (k := n) le_rfl).eventually_le_const (by rwa [jnorm_const, norm_zero]))

variable {ι : Type*} {l : Filter ι} {u : ι → V 4 → E} {v : ι → V 4 → F}

namespace GTends

lemma pair (hf : GTends (cd n) u l f) (hg : GTends (cd n) v l g) :
    GTends (cd n) (fun i x => (u i x, v i x)) l (fun x => (f x, g x)) := by
  obtain ⟨a, ha⟩ := hf.mem
  obtain ⟨c, hc⟩ := hg.mem
  exact ⟨⟨_, cd_pair (cd_valid.mono ha (le_max_left _ c))
      (cd_valid.mono hc (le_max_right a _))⟩,
    fun _ h => ((hf.tendsto _ h).and (hg.tendsto _ h)).mono fun _ e => cd_pair e.1 e.2⟩

/-- Smooth postcomposition with puncture convention, continuous
in the cylinder gauge. -/
lemma post [FiniteDimensional ℝ E] (hf : GTends (cd n) u l f)
    (φ : E → F) (hp : ∀ z ∈ closure (f '' Cyl.X), ContDiffAt ℝ n φ z) :
    GTends (cd n) (fun i => puncture (φ ∘ u i)) l (puncture (φ ∘ f)) := by
  obtain ⟨a, ha⟩ := hf.mem
  have hk := (isCompact_closedBall (0 : E) a).closure_of_subset
    (show f '' Cyl.X ⊆ Metric.closedBall 0 a from
      image_subset_iff.mpr fun x _ => mem_closedBall_zero_iff.mpr (CdBall.eval ha x))
  have hm {x : V 4} (hx : x ≠ 0) : f x ∈ closure (f '' Cyl.X) :=
    subset_closure ⟨x, hx, rfl⟩
  constructor
  · obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn fun _ hz =>
      (hp _ hz).continuousAt_jnorm.continuousWithinAt
    exact ⟨_, cd_post ha (le_max_left 0 C) fun _ hx =>
      ⟨hp _ (hm hx), (le_abs_self _).trans ((hC _ (hm hx)).trans (le_max_right ..))⟩⟩
  intro ε hε
  let c := max 1 a
  let e := ε / (n.factorial * c^n : ℝ)
  have hc : 0 < c := one_pos.trans_le (le_max_left ..)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ, hd, hp'⟩ := exists_rescale (hk.prod (isCompact_closedBall (0 : E) 1))
    (fun _ hz => hp _ hz.1) he
  filter_upwards [hf.tendsto δ hd] with i hi
  let v := δ⁻¹ • (u i - f)
  have hv : cd n v 1 := cd_valid.mono (cd_valid.smul _ hi)
    (by rw [abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne'])
  let ψ (z : E × E) := φ (z.1 + δ • z.2) - φ z.1
  have eq : puncture (φ ∘ u i) - puncture (φ ∘ f) = puncture (ψ ∘ fun x => (f x, v x)) := by
    funext x
    by_cases hx : x = 0
    · rw [hx, Pi.sub_apply, puncture_at_zero, puncture_at_zero, puncture_at_zero, sub_self]
    simp only [Pi.sub_apply, puncture_eq _ hx, Function.comp_apply, v, Pi.smul_apply, ψ,
      smul_inv_smul₀ hd.ne', add_sub_cancel]
  rw [eq]
  have hm' : cd n (fun x => (f x, v x)) c :=
    cd_pair (cd_valid.mono ha (le_max_right ..)) (cd_valid.mono hv (le_max_left ..))
  refine cd_valid.mono (cd_post hm' he.le fun x hx => hp' _
    ⟨hm hx, mem_closedBall_zero_iff.mpr (CdBall.eval hv x)⟩) ?_
  rw [max_eq_right (show 1 ≤ c from le_max_left ..)]
  unfold e
  apply le_of_eq
  field_simp

lemma mapSmooth [FiniteDimensional ℝ E] (hf : GTends (cd n) u l f)
    (φ : E → F) (hp : ContDiff ℝ n φ) (hz : φ 0 = 0) :
    GTends (cd n) (fun i x => φ (u i x)) l (fun x => φ (f x)) := by
  have eq (g : V 4 → E) (h : (cd n).mem g) :
      puncture (φ ∘ g) = fun x => φ (g x) := by
    funext x
    by_cases hx : x = 0
    · rw [hx, puncture_at_zero, (regular h).at_zero, hz]
    exact puncture_eq _ hx
  rw [← eq f hf.mem]
  exact (hf.post φ (fun _ _ => hp.contDiffAt)).congr
    ((hf.eventually_mem cd_valid).mono fun _ => eq _)

lemma pi {κ : Type} [Fintype κ] {u : ι → V 4 → κ → E} {f : V 4 → κ → E}
    (h : ∀ j, GTends (cd n) (fun i x => u i x j) l (fun x => f x j)) :
    GTends (cd n) u l f := by
  constructor
  · obtain ⟨a, ha⟩ := (finite_range fun j => (h j).mem.choose).bddAbove
    exact ⟨_, (cdBall_pi (le_max_left 0 a)).mpr fun j =>
      cd_valid.mono (h j).mem.choose_spec ((ha (mem_range_self j)).trans (le_max_right ..))⟩
  intro ε hε
  exact (eventually_all.mpr fun j => (h j).tendsto ε hε).mono fun _ hi =>
    (cdBall_pi hε.le).mpr hi

protected lemma dir : GTends (cd n) (fun _ => SmoothBranching.dir) l (SmoothBranching.dir (n := 4)) :=
  const cd_valid <| Echo.cd_mem
    (fun x => dir_smul (by positivity) x) (p := 1) zero_lt_one
    ⟨dir_zero, fun hx => contDiffAt_dir hx⟩

/-- Normalized coordinate derivative. -/
protected lemma rpd (hf : GTends (cd (n+1)) u l f) (j : Fin 4) :
    GTends (cd n) (fun i => rpd j (u i)) l (rpd j f) := by
  obtain ⟨C, hc, hj⟩ := exists_cd_rpd_bound (n := 4) (E := E) n
  refine ⟨⟨_, hj j _ _ hf.mem.choose_spec⟩, fun ε he => ?_⟩
  filter_upwards [hf.tendsto (ε / (C+1)) (by positivity), hf.eventually_mem cd_valid]
    with i hi h
  have hn : 1 ≤ ((n+1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  rw [← rpd_sub j ((regular h).of_le hn) ((regular hf.mem).of_le hn)]
  exact cd_valid.mono (hj j _ _ hi)
    (by rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_add, mul_one,
          mul_comm ε C]; exact le_add_of_nonneg_right he.le)

protected lemma jet1 (hf : GTends (cd (n+1)) u l f) :
    GTends (cd n) (fun i => rj1 (u i)) l (rj1 f) :=
  (hf.lower (Nat.le_succ _)).pair (pi fun j => hf.rpd j)

protected lemma jet2 [FiniteDimensional ℝ E] (hf : GTends (cd (n+2)) u l f) :
    GTends (cd n) (fun i => rj2 (u i)) l (rj2 f) := by
  let q (f : V 4 → E) (x : V 4) :=
    (rj1 f x, fun i j => rpd i (rpd j f) x - SmoothBranching.dir x i • rpd j f x)
  have h : GTends (cd n) (fun i => q (u i)) l (q f) :=
    (hf.lower (Nat.le_succ _)).jet1.pair (pi fun i => pi fun j =>
      ((hf.rpd j).rpd i).sub cd_valid
        ((GTends.dir.pair ((hf.rpd j).lower (Nat.le_succ _))).mapSmooth
          (fun y => y.1 i • y.2) (by fun_prop) (smul_zero _)))
  have hn : 2 ≤ ((n+2 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_add_left 2 n
  rw [show rj2 f = q f from funext (rj2_eq ((regular hf.mem).of_le hn))]
  exact h.congr ((hf.eventually_mem cd_valid).mono fun _ e =>
    (funext (rj2_eq ((regular e).of_le hn))).symm)

end GTends

end

/-! ## Gravity -/

open SmoothBranching.EAlg

lemma range_echo {E : Type} {p : ℕ} {f : V 4 → E} (hp : 0 < p) (hf : Echo p f) :
    f '' Cyl.X = f '' band 0 (shift p) := by
  refine le_antisymm ?_ (image_mono (band_subset_X ..))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨j, hj⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
  rw [zero_add] at hj
  exact ⟨_, hj, hf.int_mul j x⟩

/-- Invertibility on the closed range away from the puncture. -/
def Stable (g : Tensor) : Prop :=
  ∀ z ∈ closure (g '' Cyl.X), (mat z).det ≠ 0

lemma Stable.det_ne {g : Tensor} (hg : Stable g) {x : V 4} (hx : x ≠ 0) :
    (mat (g x)).det ≠ 0 :=
  hg _ (subset_closure ⟨x, hx, rfl⟩)

lemma Stable.project {g : Tensor} (hg : Stable g)
    {E : Type} [TopologicalSpace E] {f : V 4 → E}
    {z : E} (hz : z ∈ closure (f '' Cyl.X)) (π : E → Ten ℝ)
    (hc : Continuous π) (hq : ∀ x, π (f x) = g x) :
    (mat (π z)).det ≠ 0 := by
  have hm : MapsTo π (f '' Cyl.X) (g '' Cyl.X) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hq x).symm⟩
  exact hg _ (hm.closure hc hz)

lemma stable_loops {g : Tensor} {p : ℕ} {n : ℕ∞ω} (hp : 0 < p)
    (he : Echo p g) (hg : IsCd n g) (hd : Good g) : Stable g := by
  have h : IsCompact (g '' Cyl.X) := by
    rw [range_echo hp he]
    exact (isCompact_band ..).image_of_continuousOn fun _ hx =>
      (hg.contDiffAt hx.1).continuousAt.continuousWithinAt
  rw [Stable, h.isClosed.closure_eq]
  rintro _ ⟨x, hx, rfl⟩
  exact det_ne_of_good hd hx

namespace GTends

open SmoothBranching.Render.Gravity
variable {ι : Type*} {l : Filter ι} {n : ℕ}
  {g h s : Tensor} {g' h' s' : ι → Tensor}
  {B : BlockField} {B' : ι → BlockField}
  {u : VField} {u' : ι → VField}

protected lemma grav (hg : GTends (cd (n+2)) g' l g) (hd : Stable g) :
    GTends (cd n) (fun i => grav (g' i)) l (grav g) := by
  unfold Render.grav
  exact hg.jet2.post _ fun z hz => ein_cd contDiffAt_const contDiffAt_id
    (hd.project hz (fun y => y.1.1) continuous_fst.fst (fun _ => rfl))

protected lemma gravLin (hg : GTends (cd (n+2)) g' l g)
    (hh : GTends (cd (n+2)) h' l h) (hd : Stable g) :
    GTends (cd n) (fun i => gravLin (g' i) (h' i)) l (gravLin g h) := by
  unfold Render.gravLin
  exact (hg.jet2.pair hh.jet2).post (fun y => fderiv ℝ (ein 0) y.1 y.2) fun z hz =>
    (ein_fderiv_cd contDiffAt_fst
      (hd.project hz (fun y => y.1.1.1) continuous_fst.fst.fst (fun _ => rfl))).clm_apply
      contDiffAt_snd

protected lemma divert (hg : GTends (cd (n+1)) g' l g)
    (hs : GTends (cd (n+1)) s' l s) (hd : Stable g) :
    GTends (cd n) (fun i => divert (g' i) (s' i)) l (divert g s) := by
  unfold Render.divert
  exact (GTends.dir.pair (hg.jet1.pair hs.jet1)).post
    (fun y => dJet y.1 y.2.1 y.2.2) fun z hz =>
    dJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd
      (hd.project hz (fun y => y.2.1.1) continuous_snd.fst.fst (fun _ => rfl))

protected lemma divertLin (hg : GTends (cd (n+1)) g' l g)
    (hh : GTends (cd (n+1)) h' l h) (hs : GTends (cd n) s' l s) (hd : Stable g) :
    GTends (cd n) (fun i => divertLin (g' i) (h' i) (s' i)) l (divertLin g h s) := by
  unfold Render.divertLin
  exact (hg.jet1.pair (hh.jet1.pair hs)).post
    (fun y => fderiv ℝ chr y.1 y.2.1 *ᵥ y.2.2) fun z hz =>
    ((chr_fderiv_cd contDiffAt_fst
      (hd.project hz (fun y => y.1.1) continuous_fst.fst
        (fun _ => rfl))).clm_apply contDiffAt_snd.fst).matrix_mulVec contDiffAt_snd.snd

protected lemma gaugeC (hB : GTends (cd (n+1)) B' l B)
    (hh : GTends (cd (n+1)) h' l h) :
    GTends (cd n) (fun i => gaugeC (B' i) (h' i)) l (gaugeC B h) := by
  unfold Render.gaugeC
  exact (hB.jet1.pair hh.jet1).post (fun y => cJet y.1 y.2)
    (fun _ _ => cJet_cd contDiffAt_fst contDiffAt_snd)

protected lemma gaugeZ (hB : GTends (cd n) B' l B) (hu : GTends (cd (n+1)) u' l u) :
    GTends (cd n) (fun i => gaugeZ (B' i) (u' i)) l (gaugeZ B u) := by
  unfold Render.gaugeZ
  exact (GTends.dir.pair (hB.pair hu.jet1)).post (fun y => zJet y.1 y.2.1 y.2.2)
    (fun _ _ => zJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd)

variable {x v : Pack} {x' v' : ι → Pack}

protected lemma whole (hB : GTends (cd (n+2)) B' l B)
    (hg : GTends (cd (n+2)) g' l g) (hd : Stable g) :
    GTends (cd n) (fun i => whole (B' i) (g' i)) l (whole B g) :=
  cd_tends_prod.mpr ⟨hg.lower (by omega), cd_tends_prod.mpr
    ⟨hg.grav hd, (hB.lower (Nat.le_succ _)).gaugeC (hg.lower (Nat.le_succ _))⟩⟩

protected lemma res (hB : GTends (cd (n+2)) B' l B)
    (hx : GTends (cd (n+2)) x' l x) (hd : Stable x.1) :
    GTends (cd n) (fun i => res (B' i) (x' i)) l (res B x) := by
  have h₁ := hx.lower (Nat.le_succ (n+1))
  have hz := (hB.lower (Nat.le_add_right n _)).gaugeZ
    ((hB.gaugeC hx.fst).sub cd_valid h₁.snd.snd)
  exact cd_tends_prod.mpr
    ⟨((hx.fst.grav hd).add cd_valid hz).sub cd_valid (h₁.lower (Nat.le_succ n)).snd.fst,
      h₁.fst.divert h₁.snd.fst hd⟩

protected lemma lin (hB : GTends (cd (n+2)) B' l B)
    (hx : GTends (cd (n+2)) x' l x) (hv : GTends (cd (n+2)) v' l v) (hd : Stable x.1) :
    GTends (cd n) (fun i => lin (B' i) (x' i) (v' i)) l (lin B x v) := by
  have h₁ := hx.lower (Nat.le_succ (n+1))
  have h₂ := hv.lower (Nat.le_succ (n+1))
  have hz := (hB.lower (Nat.le_add_right n _)).gaugeZ
    ((hB.gaugeC hv.fst).sub cd_valid h₂.snd.snd)
  exact cd_tends_prod.mpr
    ⟨((hx.fst.gravLin hv.fst hd).add cd_valid hz).sub cd_valid
      (h₂.lower (Nat.le_succ n)).snd.fst,
      (h₁.fst.divert h₂.snd.fst hd).add cd_valid
        (h₁.fst.divertLin h₂.fst (h₁.lower (Nat.le_succ n)).snd.fst hd)⟩

end GTends

/-! ## Through standard orders -/

lemma cd_const {E : Type} [AddCommGroup E] [Module ℝ E] [CdScale E]
    {n : ℕ} {x : E} (h : (cd n).mem x) :
    GTends (cd n) (fun _ : Unit => x) ⊤ x :=
  GTends.const cd_valid h

namespace Slick

lemma post {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (V 4 → E)} (hf : Slick f)
    (φ : Hy (E → F))
    (hp : ∀ n : ℕ, Ev (∀ z ∈ closure (f '' Cyl.X), ContDiffAt ℝ n φ z)) :
    Slick (puncture (φ ∘ f)) :=
  fun n => filter_all _ => ((cd_const ¡(hf n)).post φ ¡(hp n)).mem

variable {g h s : Hy Tensor} {B : Hy BlockField} {u : Hy VField} {x v : Hy Pack}

protected lemma grav (hg : Slick g)
    (hd : Ev (Stable g)) :
    Slick (grav g) :=
  fun n => filter_all _ =>
    (GTends.grav (cd_const ¡(hg (n+2))) ¡hd).mem

protected lemma gravLin (hg : Slick g) (hh : Slick h)
    (hd : Ev (Stable g)) :
    Slick (gravLin g h) :=
  fun n => filter_all _ =>
    (GTends.gravLin (cd_const ¡(hg (n+2))) (cd_const ¡(hh (n+2))) ¡hd).mem

protected lemma divert (hg : Slick g) (hs : Slick s)
    (hd : Ev (Stable g)) :
    Slick (divert g s) :=
  fun n => filter_all _ =>
    (GTends.divert (cd_const ¡(hg (n+1))) (cd_const ¡(hs (n+1))) ¡hd).mem

protected lemma divertLin (hg : Slick g) (hh : Slick h) (hs : Slick s)
    (hd : Ev (Stable g)) :
    Slick (divertLin g h s) :=
  fun n => filter_all _ =>
    (GTends.divertLin (cd_const ¡(hg (n+1))) (cd_const ¡(hh (n+1)))
      (cd_const ¡(hs n)) ¡hd).mem

protected lemma gaugeC (hB : Slick B) (hh : Slick h) :
    Slick (gaugeC B h) :=
  fun n => filter_all _ =>
    (GTends.gaugeC (cd_const ¡(hB (n+1))) (cd_const ¡(hh (n+1)))).mem

protected lemma gaugeZ (hB : Slick B) (hu : Slick u) :
    Slick (gaugeZ B u) :=
  fun n => filter_all _ =>
    (GTends.gaugeZ (cd_const ¡(hB n)) (cd_const ¡(hu (n+1)))).mem

protected lemma whole (hB : Slick B) (hg : Slick g)
    (hd : Ev (Stable g)) :
    Slick (whole B g) :=
  fun n => filter_all _ =>
    (GTends.whole (cd_const ¡(hB (n+2))) (cd_const ¡(hg (n+2))) ¡hd).mem

protected lemma res (hB : Slick B) (hx : Slick x)
    (hd : Ev (Stable x.1)) :
    Slick (res B x) :=
  fun n => filter_all _ =>
    (GTends.res (cd_const ¡(hB (n+2))) (cd_const ¡(hx (n+2))) ¡hd).mem

protected lemma lin (hB : Slick B) (hx : Slick x) (hv : Slick v)
    (hd : Ev (Stable x.1)) :
    Slick (lin B x v) :=
  fun n => filter_all _ =>
    (GTends.lin (cd_const ¡(hB (n+2))) (cd_const ¡(hx (n+2))) (cd_const ¡(hv (n+2))) ¡hd).mem

end Slick

namespace SlickOn

variable {ι : Type} [TopologicalSpace ι] {K : Hy (Set ι)}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (ι → V 4 → E)}

lemma post [FiniteDimensional ℝ E] (hf : SlickOn K f)
    (φ : Hy (E → F))
    (hp : ∀ n : ℕ, Ev (∀ t ∈ K, ∀ z ∈ closure (f t '' Cyl.X), ContDiffAt ℝ n φ z)) :
    SlickOn K (fun t => puncture (φ ∘ f t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.post ((¡(hf n)) _ ht) φ ((¡(hp n)) _ ht)

lemma pair {g : Hy (ι → V 4 → F)} (hf : SlickOn K f) (hg : SlickOn K g) :
    SlickOn K (fun t x => (f t x, g t x)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.pair ((¡(hf n)) _ ht) ((¡(hg n)) _ ht)

protected lemma rpd (hf : SlickOn K f) (j : Hy (Fin 4)) :
    SlickOn K (fun t => rpd j (f t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.rpd ((¡(hf (n+1))) _ ht) j

lemma mapSmooth [FiniteDimensional ℝ E] (hf : SlickOn K f)
    (φ : Hy (E → F)) (hp : ∀ n : ℕ, Ev (ContDiff ℝ n φ)) (hz : Ev (φ 0 = 0)) :
    SlickOn K (fun t x => φ (f t x)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.mapSmooth ((¡(hf n)) _ ht) φ ¡(hp n) ¡hz

end

variable {g h s : Hy (ι → Tensor)} {B : Hy (ι → BlockField)}
  {u : Hy (ι → VField)} {x v : Hy (ι → Pack)}

protected lemma grav (hg : SlickOn K g)
    (hd : Ev (∀ t ∈ K, Stable (g t))) :
    SlickOn K (fun t => grav (g t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.grav ((¡(hg (n+2))) _ ht) ((¡hd) _ ht)

protected lemma gravLin (hg : SlickOn K g) (hh : SlickOn K h)
    (hd : Ev (∀ t ∈ K, Stable (g t))) :
    SlickOn K (fun t => gravLin (g t) (h t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.gravLin ((¡(hg (n+2))) _ ht) ((¡(hh (n+2))) _ ht) ((¡hd) _ ht)

protected lemma divert (hg : SlickOn K g) (hs : SlickOn K s)
    (hd : Ev (∀ t ∈ K, Stable (g t))) :
    SlickOn K (fun t => divert (g t) (s t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.divert ((¡(hg (n+1))) _ ht) ((¡(hs (n+1))) _ ht) ((¡hd) _ ht)

protected lemma divertLin (hg : SlickOn K g) (hh : SlickOn K h) (hs : SlickOn K s)
    (hd : Ev (∀ t ∈ K, Stable (g t))) :
    SlickOn K (fun t => divertLin (g t) (h t) (s t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.divertLin ((¡(hg (n+1))) _ ht) ((¡(hh (n+1))) _ ht) ((¡(hs n)) _ ht) ((¡hd) _ ht)

protected lemma gaugeC (hB : SlickOn K B) (hh : SlickOn K h) :
    SlickOn K (fun t => gaugeC (B t) (h t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.gaugeC ((¡(hB (n+1))) _ ht) ((¡(hh (n+1))) _ ht)

protected lemma gaugeZ (hB : SlickOn K B) (hu : SlickOn K u) :
    SlickOn K (fun t => gaugeZ (B t) (u t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.gaugeZ ((¡(hB n)) _ ht) ((¡(hu (n+1))) _ ht)

protected lemma whole (hB : SlickOn K B) (hg : SlickOn K g)
    (hd : Ev (∀ t ∈ K, Stable (g t))) :
    SlickOn K (fun t => whole (B t) (g t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.whole ((¡(hB (n+2))) _ ht) ((¡(hg (n+2))) _ ht) ((¡hd) _ ht)

protected lemma res (hB : SlickOn K B) (hx : SlickOn K x)
    (hd : Ev (∀ t ∈ K, Stable (x t).1)) :
    SlickOn K (fun t => res (B t) (x t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.res ((¡(hB (n+2))) _ ht) ((¡(hx (n+2))) _ ht) ((¡hd) _ ht)

protected lemma lin (hB : SlickOn K B) (hx : SlickOn K x) (hv : SlickOn K v)
    (hd : Ev (∀ t ∈ K, Stable (x t).1)) :
    SlickOn K (fun t => lin (B t) (x t) (v t)) :=
  fun n => filter_all _ => fun _ ht =>
    GTends.lin ((¡(hB (n+2))) _ ht) ((¡(hx (n+2))) _ ht) ((¡(hv (n+2))) _ ht) ((¡hd) _ ht)

end SlickOn

/-! ## Algebra -/

section

variable {α : ℝ} {p : ℕ} {B : BlockField} {g : Tensor} {x v w : Pack}

lemma res_whole [Gravity.API] (hd : Good g) (hg : IsCd 3 g) :
    res B (whole B g) = 0 := by
  unfold whole res
  rw [sub_self, (gaugeZ_linear B).zero, add_zero, sub_self, Gravity.API.bianchi hd hg]
  rfl

lemma divert_cap {s : Tensor} (hs : Cap α s) : Cap α (divert g s) := by
  intro y hy
  rw [divert_congr (.refl _ _) (hs.eventuallyEq hy), (divert_linear g).zero]
  rfl

lemma divertLin_cap {h s : Tensor} (hs : Cap α s) : Cap α (divertLin g h s) := by
  intro y hy
  rw [divertLin_congr (.refl _ _) (.refl _ _) (hs.eventuallyEq hy),
    (divertLin_linear_right g h).map_zero]
  rfl

lemma res_cap (hx : Cap α x.2.1) : Cap α (res B x).2 := divert_cap hx

lemma lin_cap (hx : Cap α x.2.1) (hv : Cap α v.2.1) : Cap α (lin B x v).2 :=
  (divert_cap hv).add (divertLin_cap hx)

/-! ### Linearity -/

/-- The variation space for linearity. -/
structure CanAdd (v : Pack) : Prop where
  metric : IsCd 2 v.1
  stress : IsCd 1 v.2.1
  command : IsCd 1 v.2.2

namespace CanAdd

lemma of_mem (hv : (cd 2).mem v) : CanAdd v :=
  ⟨regular (mem_fst hv), (regular (mem_fst (mem_snd hv))).of_le (by decide),
    (regular (mem_snd (mem_snd hv))).of_le (by decide)⟩

lemma one (hv : CanAdd v) : IsCd 1 v.1 :=
  hv.metric.of_le (by decide)

lemma c (hv : CanAdd v) (hb : IsCd 2 B) : IsCd 1 (gaugeC B v.1) :=
  gaugeC_isCd hb hv.metric

protected lemma zero : CanAdd 0 := of_mem cd_valid.zero_mem

protected lemma add (hv : CanAdd v) (hw : CanAdd w) : CanAdd (v+w) :=
  ⟨hv.metric.add hw.metric, hv.stress.add hw.stress, hv.command.add hw.command⟩

protected lemma neg (hv : CanAdd v) : CanAdd (-v) :=
  ⟨hv.metric.neg, hv.stress.neg, hv.command.neg⟩

protected lemma sub (hv : CanAdd v) (hw : CanAdd w) : CanAdd (v-w) := by
  rw [sub_eq_add_neg]
  exact hv.add hw.neg

protected lemma smul (hv : CanAdd v) (r : ℝ) : CanAdd (r • v) :=
  ⟨hv.metric.const_smul _, hv.stress.const_smul _, hv.command.const_smul _⟩

protected lemma sum {ι : Type*} {s : Finset ι} {f : ι → Pack} (h : ∀ i ∈ s, CanAdd (f i)) :
    CanAdd (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CanAdd.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))

end CanAdd

lemma Slick.canAdd {v : Hy Pack} (hv : Slick v) : Ev (CanAdd v) :=
  filter_all _ => CanAdd.of_mem ¡(hv 2)

/-- Gauge block of the operator. -/
def gaugeRow (B : BlockField) (v : Pack) : Tensor :=
  gaugeZ B (gaugeC B v.1 - v.2.2)

lemma res_first : (res B x).1 = grav x.1 + gaugeRow B x - x.2.1 := rfl

lemma lin_first : (lin B x v).1 = gravLin x.1 v.1 + gaugeRow B v - v.2.1 := rfl

lemma lin_second : (lin B x v).2 = divert x.1 v.2.1 + divertLin x.1 v.1 x.2.1 := rfl

lemma gaugeRow_eq (hb : IsCd 2 B) (hv : CanAdd v) :
    gaugeRow B v = gaugeZ B (gaugeC B v.1) - gaugeZ B v.2.2 :=
  (gaugeZ_linear B).sub (hv.c hb) hv.command

lemma gaugeRow_smul (B : BlockField) (r : ℝ) (v : Pack) :
    gaugeRow B (r • v) = r • gaugeRow B v := by
  rw [gaugeRow, gaugeRow, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
    (gaugeC_linear B).smul, ← smul_sub, (gaugeZ_linear B).smul]

lemma gaugeRow_sub (hb : IsCd 2 B) (hv : CanAdd v) (hw : CanAdd w) :
    gaugeRow B (v-w) = gaugeRow B v - gaugeRow B w := by
  rw [gaugeRow_eq hb (hv.sub hw), gaugeRow_eq hb hv, gaugeRow_eq hb hw,
    Prod.fst_sub, Prod.snd_sub, Prod.snd_sub, (gaugeC_linear B).sub hv.one hw.one,
    (gaugeZ_linear B).sub (hv.c hb) (hw.c hb), (gaugeZ_linear B).sub hv.command hw.command,
    sub_sub_sub_comm]

lemma lin_sub (hb : IsCd 2 B) (hv : CanAdd v) (hw : CanAdd w) :
    lin B x (v-w) = lin B x v - lin B x w := by
  apply Prod.ext
  · simp only [lin_first, Prod.fst_sub, Prod.snd_sub]
    rw [gaugeRow_sub hb hv hw, (gravLin_linear x.1).sub hv.metric hw.metric,
      sub_add_sub_comm, sub_sub_sub_comm]
  · simp only [lin_second, Prod.fst_sub, Prod.snd_sub]
    rw [(divert_linear x.1).sub hv.stress hw.stress,
      (divertLin_linear x.1 x.2.1).sub hv.one hw.one, sub_add_sub_comm]

lemma lin_smul (B : BlockField) (x : Pack) (r : ℝ) (v : Pack) :
    lin B x (r • v) = r • lin B x v := by
  apply Prod.ext
  · simp only [lin_first, Prod.smul_fst, Prod.smul_snd]
    rw [gaugeRow_smul, (gravLin_linear x.1).smul, smul_sub, smul_add]
  · simp only [lin_second, Prod.smul_fst, Prod.smul_snd]
    rw [(divert_linear x.1).smul, (divertLin_linear x.1 x.2.1).smul, smul_add]

lemma lin_zero (B : BlockField) (x : Pack) : lin B x 0 = 0 := by
  simpa only [zero_smul] using lin_smul B x 0 0

lemma lin_neg (B : BlockField) (x v : Pack) : lin B x (-v) = -lin B x v := by
  simpa only [neg_one_smul] using lin_smul B x (-1) v

lemma lin_add (hb : IsCd 2 B) (hv : CanAdd v) (hw : CanAdd w) :
    lin B x (v+w) = lin B x v + lin B x w := by
  rw [← sub_neg_eq_add, lin_sub hb hv hw.neg, lin_neg, sub_neg_eq_add]

lemma lin_sum {ι : Type*} {s : Finset ι} {f : ι → Pack} (hb : IsCd 2 B)
    (h : ∀ i ∈ s, CanAdd (f i)) :
    lin B x (∑ i ∈ s, f i) = ∑ i ∈ s, lin B x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, lin_zero]
  | @insert a s ha ih =>
    have hs := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      lin_add hb (h a (Finset.mem_insert_self ..)) (CanAdd.sum hs), ih hs]

lemma lin_cscale {v : Fin 2 → Pack} (hb : IsCd 2 B) (hv : ∀ i, CanAdd (v i)) (z : ℂ) (i) :
    lin B x (cscale z v i) = cscale z (fun j => lin B x (v j)) i := by
  rw [cscale_apply, cscale_apply, lin_sum hb (fun j _ => (hv j).smul _)]
  simp only [lin_smul]

/-! ### Cancellation of gauge terms -/

lemma secant_first {x' : Pack} :
    (lin B x v - lin B x' v).1 = gravLin x.1 v.1 - gravLin x'.1 v.1 := by
  rw [Prod.fst_sub, lin_first, lin_first, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

lemma remainder_first {x' : Pack} (hb : IsCd 2 B) (hx : CanAdd x) (hy : CanAdd x') :
    (res B x - res B x' - lin B x' (x-x')).1 =
      grav x.1 - grav x'.1 - gravLin x'.1 (x.1-x'.1) := by
  simp only [Prod.fst_sub, Prod.snd_sub, res_first, lin_first, gaugeRow_sub hb hx hy]
  abel

/-! ## Dilation -/

section

variable {r : ℝ} (hr : 0 < r) (B : BlockField) (x v : Pack)
include hr

lemma whole_dilate (g : Tensor) :
    whole (dilate r B) (dilate r g) = dilate r (whole B g) := by
  rw [whole, grav_dilate hr, gaugeC_dilate hr]
  rfl

lemma gaugeRow_dilate :
    gaugeRow (dilate r B) (dilate r v) = dilate r (gaugeRow B v) := by
  simp only [gaugeRow, dilate_fst, dilate_snd, gaugeC_dilate hr]
  rw [← map_sub, gaugeZ_dilate hr]

lemma res_dilate :
    res (dilate r B) (dilate r x) = dilate r (res B x) := by
  apply Prod.ext
  · simp only [dilate_fst, dilate_snd, res_first, gaugeRow_dilate hr, grav_dilate hr,
      map_sub, map_add]
  · exact divert_dilate hr x.1 x.2.1

lemma lin_dilate :
    lin (dilate r B) (dilate r x) (dilate r v) = dilate r (lin B x v) := by
  apply Prod.ext
  · simp only [dilate_fst, dilate_snd, lin_first, gaugeRow_dilate hr, gravLin_dilate hr,
      map_sub, map_add]
  · simp only [dilate_fst, dilate_snd, lin_second, divert_dilate hr, divertLin_dilate hr,
      map_add]

end

lemma lin_scroll (B : BlockField) (x v : Pack) (j : ℤ) :
    lin (scroll j B) (scroll j x) (scroll j v) = scroll j (lin B x v) :=
  lin_dilate (by positivity) ..

lemma lin_loops (hb : Loops p B) (hx : Loops p x) (hv : Loops p v) :
    Loops p (lin B x v) := by
  rw [Loops, ← lin_scroll, hb.eq, hx.eq, hv.eq]

variable {h s : Tensor} {u : VField}

lemma res_loops (hB : Loops p B) (hx : Loops p x) :
    Loops p (res B x) := by
  have e : res (scroll p B) (scroll p x) = scroll p (res B x) :=
    res_dilate (by positivity) ..
  rw [Loops, ← e, hB.eq, hx.eq]

lemma whole_loops (hB : Loops p B) (hg : Loops p g) :
    Loops p (whole B g) := by
  have e : whole (scroll p B) (scroll p g) = scroll p (whole B g) :=
    whole_dilate (by positivity) ..
  rw [Loops, ← e, hB.eq, hg.eq]

lemma grav_loops (hg : Loops p g) :
    Loops p (grav g) := by
  have e : grav (scroll p g) = scroll p (grav g) :=
    grav_dilate (by positivity) ..
  rw [Loops, ← e, hg.eq]

lemma gravLin_loops (hg : Loops p g) (hh : Loops p h) :
    Loops p (gravLin g h) := by
  have e : gravLin (scroll p g) (scroll p h) = scroll p (gravLin g h) :=
    gravLin_dilate (by positivity) ..
  rw [Loops, ← e, hg.eq, hh.eq]

lemma divert_loops (hg : Loops p g) (hs : Loops p s) :
    Loops p (divert g s) := by
  have e : divert (scroll p g) (scroll p s) = scroll p (divert g s) :=
    divert_dilate (by positivity) ..
  rw [Loops, ← e, hg.eq, hs.eq]

lemma divertLin_loops (hg : Loops p g) (hh : Loops p h) (hs : Loops p s) :
    Loops p (divertLin g h s) := by
  have e : divertLin (scroll p g) (scroll p h) (scroll p s) = scroll p (divertLin g h s) :=
    divertLin_dilate (by positivity) ..
  rw [Loops, ← e, hg.eq, hh.eq, hs.eq]

lemma gaugeC_loops (hB : Loops p B) (hh : Loops p h) :
    Loops p (gaugeC B h) := by
  have e : gaugeC (scroll p B) (scroll p h) = scroll p (gaugeC B h) :=
    gaugeC_dilate (by positivity) ..
  rw [Loops, ← e, hB.eq, hh.eq]

lemma gaugeZ_loops (hB : Loops p B) (hu : Loops p u) :
    Loops p (gaugeZ B u) := by
  have e : gaugeZ (scroll p B) (scroll p u) = scroll p (gaugeZ B u) :=
    gaugeZ_dilate (by positivity) ..
  rw [Loops, ← e, hB.eq, hu.eq]

lemma lin_twist (hb : IsCd 2 B) (hl : Loops p B) (hx : Loops p x)
    {v : Fin 2 → Pack} {z : Circle} (hv : ∀ i, CanAdd (v i)) (ht : LoopTwist p z v) :
    LoopTwist p z (fun i => lin B x (v i)) := by
  intro i
  rw [← lin_scroll, hl.eq, hx.eq, ht.eq, lin_cscale hb hv]

end

/-! ## Compactness with fixed twist -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p n : ℕ} {z : Circle} {ι : Type} {l : Filter ι}

lemma twists_test_band (hp : 0 < p) {f : Fin 2 → V 4 → E}
    (ht : Twists p z f) (hc : ∀ i, IsCd n (f i))
    {ε : ℝ} (he : 0 ≤ ε)
    (hb : ∀ i, ∀ x ∈ band 0 (0 + shift p), cnorm n (f i) x ≤ ε/2) :
    cd n f ε := by
  intro i
  refine cdBall_of_band (a := 0) (Int.natCast_pos.mpr hp) (hc i).at_zero he
    (fun j x hx => ⟨((hc i).recenter _).contDiffAt hx.1, ?_⟩)
  rw [ht.int_mul j i]
  refine (cnorm_cscale_circle hc hx.1 _ i).trans
    ((Finset.sum_le_sum fun i _ => hb i x hx).trans ?_)
  rw [Fin.sum_univ_two, add_halves]

lemma tends_twists (hp : 0 < p)
    {f : ι → Fin 2 → V 4 → E} {g : Fin 2 → V 4 → E}
    (hf : ∀ᶠ t in l, Twists p z (f t) ∧ ∀ i, IsCd n (f t i))
    (hg : Twists p z g) (hz : ∀ i, g i 0 = 0)
    (hc : ∀ i, TendsCOn n l (fun t => f t i) (g i) Cyl.X) :
    GTends (cd n) f l g := by
  have hd (i) : IsCd n (g i) :=
    ⟨hz i, fun hx => (hc i _ hx).contDiffAt⟩
  refine ⟨cd_mem_two.mpr (hg.cd_mem hp hd), fun ε he => ?_⟩
  have hh : ∀ᶠ t in l, ∀ i, ∀ x ∈ band 0 (0 + shift p),
      cnorm n (f t i - g i) x ≤ ε/2 := by
    refine eventually_all.mpr fun i => (isCompact_band ..).eventually_all fun x hx => ?_
    have h : TendsCAt n l (fun t => f t i - g i) 0 x := by
      rw [← sub_self (g i)]
      exact (hc i x hx.1).sub ((hd i).contDiffAt hx.1).tendsCAt
    exact (tendsto_cnorm hx.1 tendsto_snd (h.reindex tendsto_fst)).eventually_le_const
      (by rw [cnorm_zero_fun]; exact half_pos he)
  filter_upwards [hf, hh] with t ht hb
  exact twists_test_band hp (ht.1.sub hg) (fun i => (ht.2 i).sub (hd i)) he.le hb

end

/-- Rellich property on twisted fields. -/
class Rellich (E : Type) [AddCommGroup E] [Module ℝ E] [CdScale E] [Dilate E] : Prop where
  extract_twist {p n : ℕ} (hp : 0 < p) {z : Circle}
    {ι : Type} {l : Ultrafilter ι} {f : ι → Fin 2 → E} {r : ℝ}
    (hf : ∀ᶠ t in l, LoopTwist p z (f t)) (hb : ∀ᶠ t in l, cd (n+1) (f t) r) :
    ∃ x, LoopTwist p z x ∧ GTends (cd n) f l x

export Rellich (extract_twist)

instance rellich_field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Rellich (V 4 → E) where
  extract_twist {p n} hp {z ι l f r} hf hb := by
    have h (i x) : ∃ y, Tendsto (fun t => f t i x) l (𝓝 y) :=
      let ⟨y, _, hy⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
        (isCompact_closedBall (0 : E) r) (l.map fun t => f t i x)
        (hb.mono fun _ h => mem_closedBall_zero_iff.mpr (CdBall.eval (h i) x))
      ⟨y, hy⟩
    choose g hg using h
    have ht : Tendsto f l (𝓝 g) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hg i)
    have he := twists_of_tendsto tendsto_const_nhds ht hf
    have hc := hb.mono fun _ h i =>
      (CdBall.lower (h i) (Nat.le_succ n)).isCd
    exact ⟨g, he, tends_twists hp (hf.and hc) he
      (fun i => tendsto_nhds_unique_of_eventuallyEq (hg i 0) tendsto_const_nhds
        (hc.mono fun _ h => (h i).at_zero))
      (fun i => cd_ascoli (tendsto_pi_nhds.mp ht i) (hb.mono fun _ h => h i))⟩

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] [Dilate E]

lemma twist_one {p : ℕ} {x : Fin 2 → E} :
    LoopTwist p 1 x ↔ ∀ i, Loops p (x i) := by
  simp only [LoopTwist, Twisted, Circle.coe_one, cscale_one, Loops]

variable [CdScale E] [Rellich E]

instance rellich_prod {F : Type} [AddCommGroup F] [Module ℝ F] [Dilate F]
    [CdScale F] [Rellich F] : Rellich (E × F) where
  extract_twist {p n} hp {z ι l f r} hf hb := by
    obtain ⟨x, hx, ht⟩ := extract_twist (n := n) hp (hf.mono fun _ h => h.fst)
      (hb.mono fun _ h i => (h i).1)
    obtain ⟨y, hy, hs⟩ := extract_twist (n := n) hp (hf.mono fun _ h => h.snd)
      (hb.mono fun _ h i => (h i).2)
    exact ⟨_, hx.prod hy,
      GTends.two_mk cd_valid (fun i => cd_tends_prod.mpr ⟨ht.two_apply i, hs.two_apply i⟩)⟩

lemma extract_loops {p n : ℕ} (hp : 0 < p)
    {ι : Type} {l : Ultrafilter ι} {f : ι → E} {r : ℝ}
    (hf : ∀ᶠ t in l, Loops p (f t)) (hb : ∀ᶠ t in l, cd (n+1) (f t) r) :
    ∃ x, Loops p x ∧ GTends (cd n) f l x := by
  obtain ⟨x, hx, ht⟩ := extract_twist (n := n) (f := fun t _ => f t) hp
    (hf.mono fun _ h => twist_one.mpr fun _ => h) (hb.mono fun _ h _ => h)
  exact ⟨x 0, twist_one.mp hx 0, ht.two_apply 0⟩

end

lemma limit_cap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → V 4 → E} {g : V 4 → E}
    {α : ℝ} {n : ℕ} (h : GTends (cd n) f l g) (hc : ∀ᶠ i in l, Cap α (f i)) :
    Cap α g :=
  fun x hx => tendsto_nhds_unique_of_eventuallyEq (h.eval x) tendsto_const_nhds
    (hc.mono fun _ h => h x hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve
