module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ScreenWall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraDominated

/-!
# Smooth angular approximation, and shooting at the screen

1. Approximate smooth data by fields band-limited in angles. Use
   central angular convolution; check smoothness, band/symmetry
   preservation (including Wick partner in the bolt case),
   convergence, bounds on the approximations.
2. For the screen, pack boundary data into slices, including boundary
   response of a solution. Here we also choose grids that see the
   special finite-dimensional columns.
3. Shoot in each such band to get a truncated solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ax Filter Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

section

open MeasureTheory

section
open SmoothBranching.Extensions

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Motion (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  mv : G → X →L[ℝ] X
  continuous : Continuous mv
  one (x : X) : mv 1 x = x
  mul (g h : G) (x : X) : mv (g*h) x = mv g (mv h x)

structure Spin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : G → E →L[ℝ] E
  continuous : Continuous act
  one (u : E) : act 1 u = u
  mul (g h : G) (u : E) : act (g*h) u = act h (act g u)

variable (T : Motion X) (P : Spin E)

def orbit (f : X → E) (x : X) (g : G) : E := P.act g (f (T.mv g x))

def smooth (N : ℕ) (f : X → E) (x : X) : E := avg N (orbit T P f x)

variable {T} {f : X → E} {x : X}

lemma orbit_cont (h : ∀ g, ContinuousAt f (T.mv g x)) : Continuous (orbit T P f x) :=
  P.continuous.clm_apply (continuous_iff_continuousAt.mpr fun g =>
    (h g).comp (f := fun y => T.mv y x) (T.continuous.clm_apply continuous_const).continuousAt)

lemma smooth_lim [CompleteSpace E] (h : ∀ g, ContinuousAt f (T.mv g x)) :
    Tendsto (fun N => smooth T P N f x) atTop (𝓝 (f x)) := by
  have e : orbit T P f x 1 = f x := by rw [orbit, T.one, P.one]
  rw [← e]; exact avg_lim (orbit_cont P h)

lemma smooth_mode [CompleteSpace E] {b : Band} {N : ℕ}
    (h : ∀ g, ContinuousAt f (T.mv g x))
    (fix : ∀ h ∈ b.symmetries, ∀ g, orbit T P f (T.mv g x) h = f (T.mv g x))
    (hd : GoodFor N b.grid) : Mode b (orbit T P (smooth T P N f) x) := by
  have e : orbit T P (smooth T P N f) x =
      fun g => avg N (fun y => orbit T P f x (y*g)) := by
    funext g
    rw [orbit, smooth, avg_map]
    · simp only [orbit, P.mul, T.mul]
    · exact orbit_cont P (fun y => T.mul y g x ▸ h (y*g))
  rw [e]
  refine ⟨hd.avg (orbit_cont P h), fun g hg => ?_⟩
  rw [avg_central]
  apply congrArg (avg N)
  funext y
  rw [orbit, T.mul, P.mul, mul_one]
  exact congrArg (P.act y) (fix g hg y)

lemma Motion.near {Q : X → Prop} (h : ∀ g, ∀ᶠ y in 𝓝 (T.mv g x), Q y) :
    ∀ᶠ y in 𝓝 x, ∀ g, Q (T.mv g y) := by
  have c : Continuous (fun z : X × G => T.mv z.2 z.1) :=
    (T.continuous.comp continuous_snd).clm_apply continuous_fst
  simpa only [mem_univ, true_implies] using isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun y g => Q (T.mv g y)) (x₀ := x)
    (fun g _ => c.continuousAt.eventually (h g))

variable [FiniteDimensional ℝ X]

private lemma smooth_local {k : ℕ} (h : ∀ g, ContDiffAt ℝ k f (T.mv g x)) :
    ∃ C, ∀ᶠ y in 𝓝 x, ∀ N, ContDiffAt ℝ k (smooth T P N f) y ∧
      jnorm k (smooth T P N f) y ≤ C := by
  let A (z : X × G) :=
    ‖P.act z.2‖ * (max 1 ‖T.mv z.2‖ ^ k * jnorm k f (T.mv z.2 z.1))
  have ca (g : G) : ContinuousAt A (x, g) :=
    (P.continuous.comp continuous_snd).norm.continuousAt.mul
      (((continuous_const.max (T.continuous.comp continuous_snd).norm).pow k).continuousAt.mul
        ((h g).continuousAt_jnorm.comp (f := fun z : X × G => T.mv z.2 z.1)
          ((T.continuous.comp continuous_snd).clm_apply continuous_fst).continuousAt))
  have cx : Continuous (fun g => A (x, g)) :=
    continuous_iff_continuousAt.mpr fun g => (ca g).comp (f := fun g => (x, g))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨C, hC⟩ := isCompact_range cx |>.bddAbove
  have bd : ∀ᶠ y in 𝓝 x, ∀ g ∈ (univ : Set G), A (y, g) ≤ C+1 :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun g _ =>
      ca g (ge_mem_nhds ((hC (mem_range_self g)).trans_lt (lt_add_one C))))
  let S := {y | (∀ g ∈ (univ : Set G), A (y, g) ≤ C+1) ∧
    ∀ g, ContDiffAt ℝ k f (T.mv g y)}
  have s : S ∈ 𝓝 x := bd.and (Motion.near (fun g => (h g).eventually (by simp)))
  refine ⟨C+1, (eventually_mem_nhds_iff.mpr s).mono fun y hy N => ?_⟩
  let I := fun g z => kernel N g • orbit T P f z g
  let B := fun g => kernel N g * (C+1)
  have iB : Integrable B vol := integrable_vol ((kernel_continuous N).mul continuous_const)
  have t z (hz : z ∈ S) (g : G) :
      ContDiffAt ℝ k (I g) z ∧ jnorm k (I g) z ≤ B g := by
    have hL := hz.2 g
    have hT := hL.comp z (T.mv g).contDiff.contDiffAt
    have hP := (P.act g).contDiff.contDiffAt.comp z hT
    refine ⟨hP.const_smul _, (jnorm_const_smul _ hP).le.trans ?_⟩
    rw [Real.norm_of_nonneg (kernel_nonneg _ _)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hz.1 g trivial)) (kernel_nonneg _ _)
    exact (jnorm_clm_comp (P.act g) hT).trans
      (mul_le_mul_of_nonneg_left (jnorm_comp_clm (T.mv g) hL) (norm_nonneg _))
  have hj : JetDominated vol k I y := by
    refine ⟨?_, S, hy, B, iB, Eventually.of_forall fun g z hz => t z hz g⟩
    filter_upwards [hy] with z hz
    exact ((kernel_continuous N).smul (orbit_cont P
      (fun g => (hz.2 g).continuousAt))).aestronglyMeasurable
  refine ⟨hj.contDiffAt, hj.jnorm_le.trans ?_⟩
  have b : ∫ g, B g ∂vol = C+1 := by
    unfold B; rw [integral_mul_const, kernel_integral, one_mul]
  rw [← b]
  exact integral_mono hj.integrable_jnorm iB fun g => (t _ (mem_of_mem_nhds hy) g).2

lemma smooth_cd (N : ℕ) (h : ∀ g, ContDiffAt ℝ ∞ f (T.mv g x)) :
    ContDiffAt ℝ ∞ (smooth T P N f) x := by
  refine contDiffAt_infty.mpr fun k => ?_
  obtain ⟨_, hb⟩ := smooth_local P fun g => contDiffAt_infty.mp (h g) k
  exact (hb.self_of_nhds N).1

def move4 : Motion (V 4) where
  mv g := g.mat.mulVecLin.toContinuousLinearMap
  continuous := continuous_clm_apply.mpr fun _ => G.continuous_mat.matrix_mulVec continuous_const
  one x := Matrix.one_mulVec x
  mul g h x := (Matrix.mulVec_mulVec x g.mat h.mat).symm

lemma move4_apply (g : G) (x : V 4) : move4.mv g x = g.mat *ᵥ x := rfl

def move3 : Motion (V 3) where
  mv g := g.space
  continuous := continuous_clm_apply.mpr fun _ => continuous_sp.comp
    (G.continuous_mat.matrix_mulVec continuous_const)
  one x := by rw [G.space_apply, G.mat_one, Matrix.one_mulVec, sp_tx]
  mul g h x := by
    rw [G.space_apply, G.mat_mul, ← Matrix.mulVec_mulVec, g.spatial]
    rfl

lemma move3_apply (g : G) (x : V 3) : move3.mv g x = g.space x := rfl

def plain : Spin ℝ where
  act _ := .id ℝ ℝ
  continuous := continuous_const
  one _ := rfl
  mul _ _ _ := rfl

def real (k : Rank) : Spin k.R where
  act g := (k.pullL g.mat).toContinuousLinearMap
  continuous := continuous_clm_apply.mpr fun _ =>
    (k.contDiff_pull (n := ∞)).continuous.comp (G.continuous_mat.prodMk continuous_const)
  one u := k.pull_one u
  mul _ _ _ := k.pull_mul ..

lemma real_act (k : Rank) (g : G) (v : k.R) : (real k).act g v = k.pull g.mat v := rfl

def cplx (k : Rank) : Spin k.C where
  act g := (k.pullL (g.mat.map Complex.ofRealHom)).toContinuousLinearMap.restrictScalars ℝ
  continuous := continuous_clm_apply.mpr fun _ =>
    (k.contDiff_pull (n := ∞)).continuous.comp
      ((G.continuous_mat.matrix_map Complex.continuous_ofReal).prodMk continuous_const)
  one u := by
    change k.pull (G.mat 1 |>.map Complex.ofRealHom) u = u
    rw [G.mat_one, Matrix.map_one _ (map_zero _) (map_one _), Rank.pull_one]
  mul g h u := by
    change k.pull ((g.mat*h.mat).map Complex.ofRealHom) u = _
    rw [Matrix.map_mul, k.pull_mul]; rfl

lemma cplx_act (k : Rank) (g : G) (v : k.C) :
    (cplx k).act g v = k.pull (g.mat.map Complex.ofReal) v := rfl

end

open Engine Chart

/-! ### Invariance and the link -/

variable {k : Rank}

lemma avg_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Submodule ℝ E) (N : ℕ) {f : G → E} (hf : Continuous f) (hp : ∀ g, f g ∈ p) :
    avg N f ∈ p := by
  let u : G → p := fun g => ⟨_, hp g⟩
  have e : p.subtypeL (avg N u) = avg N f := avg_map N _ (hf.subtype_mk hp)
  rw [← e]; exact (avg N u).2

lemma avg_symm {𝕜 : Type} [RCLike 𝕜] (N : ℕ) {f : G → k.Ten 𝕜} (hf : Continuous f)
    (hp : ∀ g, k.Symm (f g)) : k.Symm (avg N f) :=
  avg_mem ((k.symSub 𝕜).restrictScalars ℝ) N hf hp

def realApprox (k : Rank) (N : ℕ) := smooth move4 (real k) N

lemma angular_real {b : Band} {f : V 4 → k.R} {x : V 4} {N : ℕ}
    (hs : ∀ g : G, ∀ᶠ y in 𝓝 (g.mat *ᵥ x), k.Symm (f y))
    (hc : ∀ g : G, ∀ᶠ y in 𝓝 (g.mat *ᵥ x), ContDiffAt ℝ ∞ f y)
    (ht : ∀ g : G, StationaryAt f (g.mat *ᵥ x))
    (fix : ∀ h ∈ b.symmetries, ∀ g : G, rotate k h f (g.mat *ᵥ x) = f (g.mat *ᵥ x))
    (hd : GoodFor N b.grid) :
    Angular k b (realApprox k N f) x where
  near := (Motion.near (T := move4) hc).mono fun _ hy => smooth_cd _ _ hy
  symm := by
    filter_upwards [Motion.near (T := move4) hs, Motion.near (T := move4) hc] with y hys hyc
    exact avg_symm N (orbit_cont _ (fun g => (hyc g).continuousAt))
      (fun g => (hys g).pull _)
  time t := by
    apply congrArg (avg N)
    funext g
    rw [orbit, move4_apply, g.shift, ht g]; rfl
  mode := smooth_mode (T := move4) (real k)
    (fun g => (hc g).self_of_nhds.continuousAt) fix hd

lemma angular_screen {d : Grid} {N : ℕ} {f : V 4 → k.R}
    (hf : SOK k 0 f) (hd : GoodFor N d) (x : V 4) (hx : 3 ≤ srad x) :
    Angular k (screen d) (realApprox k N f) x := by
  have t (g : G) : g.mat *ᵥ x ∈ screenDom 0 := g.maps_screen ⟨hx, .inl rfl⟩
  exact angular_real (fun g => hf.symm _ (t g)) (fun g => hf.near_cd _ (t g))
    (fun g => hf.time _ (t g)) (by rintro _ rfl g; exact hf.parity _ (t g)) hd

def approxBolt (N : ℕ) (f : Pair k) : Pair k :=
  (realApprox k N f.1, smooth move4 (cplx k) N f.2)

namespace G

variable (g : G) {x : V 4}

lemma plane (x : V 4) : rho (g.mat *ᵥ x) = rho x := by
  rw [rho, time, radius, mul_pow, sign_sq, one_mul]; rfl

lemma maps_wick (hx : x ∈ wickDom) : g.mat *ᵥ x ∈ wickDom := by simpa [wickDom, plane]

lemma maps_overlap (hx : x ∈ overlap) : g.mat *ᵥ x ∈ overlap := by simpa [overlap, radius]

lemma on_whirl (x : V 4) : g.mat *ᵥ whirl x = whirl (g.mat *ᵥ x) := by
  simp only [whirl, on_tx, dir, map_smul, time, spatial, radius, rad_space]
  rcases g.sign_or with h|h <;> simp [h, neg_div]

lemma on_jac (hx : x ∈ overlap) :
    g.mat * jacmat whirl x = jacmat whirl (g.mat *ᵥ x) * g.mat := by
  have d y (hy : y ∈ overlap) := (cd_whirl hy.1).differentiableAt (by simp)
  have l y : DifferentiableAt ℝ g.mat.mulVec y := g.rot.differentiableAt
  have e := congrArg (fun f => jacmat f x) (show g.mat.mulVec ∘ whirl = whirl ∘ g.mat.mulVec
    from funext g.on_whirl)
  rwa [jacmat_comp (l _) (d x hx), jacmat_comp (d _ (g.maps_overlap hx)) (l x), jac, jac] at e

lemma row {i : Fin 4} (h : i ≠ 0) : g.mat 0 i = 0 := by
  simpa [Pi.single_eq_of_ne h.symm] using g.time (Pi.single i 1)

lemma imag_mul : imag * g.mat.map Complex.ofReal = g.mat.map Complex.ofReal * imag := by
  ext i j
  rw [imag, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, mul_comm]
  have E (l : Fin 4) : vec4 Complex.I 1 1 1 l = if l = 0 then Complex.I else 1 := by
    fin_cases l <;> rfl
  rw [E, E]
  split_ifs with hi hj hj
  · rfl
  · simp [hi, g.row hj]
  · simp [hj, show g.mat i 0 = 0 from g⁻¹.row hi]
  · rfl

lemma link {f : Pair k} (hf : Linked f) (hx : x ∈ overlap) :
    k.pull ((jacmat whirl x).map Complex.ofReal) (orbit move4 (cplx k) f.2 (whirl x) g)
      = k.pull imag (k.cast (orbit move4 (real k) f.1 x g)) := by
  have e := congrArg (fun a => a.map Complex.ofRealHom) (g.on_jac hx)
  rw [Matrix.map_mul, Matrix.map_mul, show ⇑Complex.ofRealHom = Complex.ofReal from rfl] at e
  rw [orbit, orbit, move4_apply, move4_apply, on_whirl, cplx_act, real_act, k.cast_pull, ← k.pull_mul, e,
    k.pull_mul, hf _ (g.maps_overlap hx), ← k.pull_mul, imag_mul, k.pull_mul]

end G

variable {f : Pair k}

lemma angular_bolt {d : Grid} {N : ℕ} (hf : BOK k 0 f) (hd : GoodFor N d)
    (x : V 4) (hx : 2 < srad x) :
    Angular k (bolt d) (approxBolt N f).1 x := by
  have t (g : G) : g.mat *ᵥ x ∈ boltDom 0 := ⟨g.maps_ext hx, .inl rfl⟩
  refine angular_real (fun g => hf.symm _ (t g)) (fun g => hf.near_cd _ (t g))
    (fun g => (hf.both _ (t g)).time) ?_ hd
  rintro _ (rfl|⟨z, rfl⟩) g
  · simpa only [rotate, show G.flip.mat = revM from rfl, revM_mulVec]
      using (hf.both _ (t g)).reverse
  · simpa only [rotate, show (G.axis z).mat = rotM z from rfl, rotM_mulVec]
      using (hf.both _ (t g)).axial z

lemma bolt_cont (hf : BOK k 0 f) (x : V 4) (hx : 2 < srad x) (g : G) :
    ContinuousAt f.1 (move4.mv g x) :=
  (hf.near_cd _ ⟨g.maps_ext hx, .inl rfl⟩).self_of_nhds.continuousAt

lemma wick_cont (hf : BOK k 0 f) (x : V 4) (hx : x ∈ wickDom) (g : G) :
    ContinuousAt f.2 (move4.mv g x) :=
  (hf.wick_cd _ (g.maps_wick hx)).continuousAt

lemma approx_ok (hf : BOK k 0 f) (N : ℕ) : BOK k 0 (approxBolt N f) := by
  obtain ⟨d, hd⟩ := (fine_good N).exists
  exact {
    symm := fun x hx => (angular_bolt hf hd x hx.1).symm
    near_cd := fun x hx => (angular_bolt hf hd x hx.1).near
    both := fun x hx => (angular_bolt hf hd x hx.1).both
    wick_cd := fun _ hx => smooth_cd _ _ (fun g => hf.wick_cd _ (g.maps_wick hx))
    wick_symm := fun x hx => avg_symm N (orbit_cont _ (wick_cont hf x hx))
      (fun g => (hf.wick_symm _ (g.maps_wick hx)).pull _)
    linked := fun x hx => by
      let p (a : CM₄) := (k.pullL a).toContinuousLinearMap.restrictScalars ℝ
      refine (avg_map N (p _) (orbit_cont _ (wick_cont hf _ (whirl_mem hx)))).trans
        (Eq.trans ?_ (avg_map N ((p imag).comp k.cast) (orbit_cont _ (bolt_cont hf x hx.1))).symm)
      exact congrArg (avg N) (funext fun g => g.link hf.linked hx)
  }

/-! ### Bounds of the interior forcings -/

section

structure Keeps (Z : Zone) : Prop where
  mem (g : G) : MapsTo (move4.mv g) Z.set Z.set
  r (g x) : Z.r (move4.mv g x) = Z.r x
  l (g x) : Z.l (move4.mv g x) = Z.l x

variable {Z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {α p C : ℝ}

lemma Keeps.top (h : Keeps Z) (g x) : Z.top (move4.mv g x) = Z.top x := by
  simp only [Zone.top, Zone.w, Zone.σ, h.r, h.l]

lemma smooth_bd (P : Spin E) {u : V 4 → E} (z : Z.OK) (hz : Keeps Z)
    (c : ∀ x ∈ Z.set, ∀ g, ContinuousAt u (move4.mv g x))
    (ha : Goodα α) (b : Z.BdY α C u) :
    ∃ D, ∀ N, Z.BdY α D (smooth move4 P N u) := by
  obtain ⟨K, hK, pk⟩ : ∃ K : ℝ, (∀ g, ‖move4.mv g‖ ≤ K ∧ ‖P.act g‖ ≤ K) ∧ 1 ≤ K := by
    have h := move4.continuous.norm.max P.continuous.norm
    obtain ⟨k, hk⟩ := (isCompact_range h).bddAbove
    exact ⟨max k 1, fun g => max_le_iff.mp ((hk (mem_range_self g)).trans (le_max_left ..)),
      le_max_right ..⟩
  have kp : 0 < K := one_pos.trans_le pk
  let C' := K * C * K ^ α
  let r := (1/64)/K
  have rp : 0 < r := by unfold r; positivity
  refine ⟨(1 + 9/r^α) * C', fun N => ?_⟩
  let Q x y g := Z.top x • orbit move4 P u y g
  have cq x y hy : Continuous (Q x y) := continuous_const.smul (orbit_cont P (c y hy))
  have e x y hy : Z.yQty (smooth move4 P N u) x y = avg N (Q x y) :=
    avg_map N (Z.top x • ContinuousLinearMap.id ℝ E) (orbit_cont P (c y hy))
  have q x y g : Q x y g = P.act g (Z.yQty u (move4.mv g x) (move4.mv g y)) := by
    rw [Zone.yQty, hz.top, map_smul]; rfl
  apply Zone.amplify rp ha.1.le z (Zone.coherent_yQty _)
  · intro x hx
    rw [e _ _ hx]
    refine norm_avg N (fun g => ?_)
    rw [q]
    refine ((P.act g).le_of_opNorm_le (hK g).2 _).trans
      ((mul_le_mul_of_nonneg_left (b.bound _ (hz.mem g hx)) kp.le).trans ?_)
    exact le_mul_of_one_le_right (mul_nonneg kp.le (b.nonneg ⟨x, hx⟩))
      (Real.one_le_rpow pk ha.1.le)
  · intro x hx y hy h
    rw [e _ _ hy, e _ _ hx, avg_sub _ (cq _ _ hy) (cq _ _ hx)]
    refine norm_avg N (fun g => ?_)
    rw [q, q, ← map_sub]
    have lip : dist (move4.mv g y) (move4.mv g x) / Z.l (move4.mv g x) ≤
        K * (dist y x / Z.l x) := by
      rw [hz.l, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (z.pos hx).le
      rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
      exact (move4.mv g).le_of_opNorm_le (hK g).1 _
    have l := z.pos (hz.mem g hx)
    have d : dist (move4.mv g y) (move4.mv g x) ≤ Z.l (move4.mv g x) / 64 := by
      have back := lip.trans ((le_div_iff₀' kp).mp h.le)
      linarith only [(div_le_iff₀ l).mp back]
    have t := (b.holder _ (hz.mem g hx) _ (hz.mem g hy) d).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) lip ha.1.le)
        (b.nonneg ⟨x, hx⟩))
    rw [Real.mul_rpow kp.le (div_nonneg dist_nonneg (z.pos hx).le)] at t
    exact ((P.act g).le_of_opNorm_le (hK g).2 _).trans
      ((mul_le_mul_of_nonneg_left t kp.le).trans (by unfold C'; rw [mul_assoc, mul_assoc]))

lemma approx_bd_bolt (hf : BOK k 0 f) (ha : Goodα α) (b : BBdY α 1 0 C f) :
    ∃ D, ∀ N, BBdY α 1 0 D (approxBolt N f) := by
  have one : Keeps (boltZ 1 0) := {
    mem g x hx := by simpa only [boltZ, boltTrim, mem_ofPred_eq, move4_apply, G.radius] using hx
    r := G.radius
    l g x := by simp [boltZ, boltLen_one, move4_apply, G.radius]
  }

  have two : Keeps wickZ := {
    mem g x hx := by simpa only [wickZ, wickTrim, mem_ofPred_eq, move4_apply, G.plane]
    r _ _ := rfl
    l _ _ := rfl
  }

  obtain ⟨D, hD⟩ := smooth_bd (real k) (boltZ_ok one_pos) one
    (fun x hx => bolt_cont hf x (lt_of_lt_of_le (by norm_num) hx.1)) ha b.fst
  obtain ⟨D', hD'⟩ := smooth_bd (cplx k) wickZ_ok two
    (fun x hx => wick_cont hf x (lt_of_le_of_lt (show rho x ≤ 0.15 from hx) (by norm_num : (0.15:ℝ) < 0.2))) ha b.snd
  exact ⟨max D D', fun N => ⟨(hD N).mono (le_max_left ..), (hD' N).mono (le_max_right ..)⟩⟩

lemma screen_cont {f : V 4 → k.R} (hf : SOK k 0 f) (x : V 4) (hx : x ∈ screenDom 0) (g : G) :
    ContinuousAt f (move4.mv g x) :=
  (hf.near_cd _ (g.maps_screen hx)).self_of_nhds.continuousAt

lemma approx_bd_screen {f : V 4 → k.R} (hf : SOK k 0 f) (ha : Goodα α) (hp : GoodP p)
    (b : SBdY α p 0 C f) :
    ∃ D, ∀ N, SBdY α p 0 D (realApprox k N f) :=
  smooth_bd (real k) (screenZ_ok hp) ⟨fun g _ => g.maps_screen, G.radius, G.radius⟩
    (screen_cont hf) ha b

end

/-! ### Approximation on the sphere -/
open sph Face
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P : Spin E) {u : S2 → E}

lemma nice_of_smooth (h : Smooth u) : Nice u := by
  intro x hx
  have c : ContDiffAt ℝ ∞ (incl ∘ toSph) x :=
    (contDiffAt_dir hx).congr_of_eventuallyEq (eventually_incl_toSph hx)
  refine ((h (toSph x)).comp x c).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, toSph_incl]

lemma Nice.smooth (h : Nice u) : Smooth u := fun n => h _ (incl_ne_zero n)

def sweep (N : ℕ) (u : S2 → E) (n : S2) : E := avg N (fun g => P.act g (u (g.onS n)))

lemma sweep_germ (N : ℕ) {x : V 3} (hx : x ≠ 0) :
    sweep P N u ∘ toSph =ᶠ[𝓝 x] smooth move3 P N (u ∘ toSph) := by
  filter_upwards [eventually_ne_nhds hx] with y hy
  apply congrArg (avg N)
  funext g
  rw [orbit, Function.comp_apply, move3_apply, g.on_toSph hy]

lemma nice_sweep (N : ℕ) (h : Nice u) : Nice (sweep P N u) := fun _ hx =>
  (smooth_cd P N (T := move3) (fun g => h _ (g.nonzero hx))).congr_of_eventuallyEq (sweep_germ P N hx)

lemma onS_cont (n : S2) : Continuous (fun g : G => g.onS n) :=
  (move3.continuous.clm_apply (continuous_const (y := n.1))).subtype_mk _

lemma sweep_cont (h : Nice u) (n : S2) :
    Continuous (fun g => P.act g (u (g.onS n))) :=
  P.continuous.clm_apply (h.continuous.comp (onS_cont n))

lemma sweep_lim [CompleteSpace E] (h : Smooth u) (n : S2) :
    Tendsto (fun N => sweep P N u n) atTop (𝓝 (u n)) := by
  simpa only [sweep, P.one, G.one_onS] using avg_lim (sweep_cont P (nice_of_smooth h) n)

lemma sweep_zero (N : ℕ) : sweep P N 0 = 0 := by
  funext n; simp only [sweep, Pi.zero_apply, map_zero, avg_zero]

/-- The band condition on the sphere. -/
def Ribbon (d : Grid) (u : S2 → E) : Prop :=
  ∀ n, Mode (screen d) (fun g => P.act g (u (g.onS n)))

def Stable (u : S2 → E) : Prop :=
  ∀ n, P.act G.parity (u (G.parity.onS n)) = u n

lemma Ribbon.stable {P : Spin E} {d : Grid} (h : Ribbon P d u) : Stable P u := by
  intro n
  rw [(h n).fixed G.parity rfl, G.one_onS, P.one]

lemma sweep_ribbon [CompleteSpace E] {N : ℕ} {d : Grid} (hd : GoodFor N d)
    (h : Nice u) (fix : Stable P u) : Ribbon P d (sweep P N u) := by
  intro n
  have a := incl_ne_zero n
  have t (g : G) : ContinuousAt (u ∘ toSph) (move3.mv g (incl n)) :=
    (h _ (g.nonzero a)).continuousAt
  apply Mode.cong (smooth_mode P t ?_ hd)
  · intro g
    rw [orbit, move3_apply, ← (sweep_germ P N (g.nonzero a)).self_of_nhds,
      Function.comp_apply, g.on_toSph a, toSph_incl]
  · rintro _ rfl g
    rw [orbit, move3_apply, move3_apply, Function.comp_apply, G.on_toSph _ (g.nonzero a)]
    exact fix _

lemma sweep_bound {α : ℝ} (ha : Goodα α) (hu : Smooth u) (j : ℕ) :
    ∀ᶠ C in atTop, ∀ N, NormLE j α C (sweep P N u) := by
  let K := range (incl : S2 → V 3)
  have k : IsCompact K := isCompact_range continuous_subtype_val
  have h := nice_of_smooth hu
  let v N := sweep P N u ∘ toSph
  have local_bd : ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, z.2 ≠ 0 ∧ ∀ N, jnorm (j+1) (v N) z.2 ≤ z.1 := by
    apply k.mem_prod_nhdsSet_of_forall
    rintro _ ⟨n, rfl⟩
    obtain ⟨A, b⟩ := smooth_local (k := j+1) P (T := move3) (fun g =>
      contDiffAt_infty.mp (h _ (g.nonzero (incl_ne_zero n))) (j+1))
    exact ((eventually_ge_atTop A).prod_mk ((eventually_ne_nhds (incl_ne_zero n)).and b)).mono
      fun z hz => ⟨hz.2.1, fun N => (jnorm_congr (sweep_germ P N hz.2.1)).le.trans
        ((hz.2.2 N).2.trans hz.1)⟩
  obtain ⟨A, pos, bd⟩ := ((eventually_ge_atTop 0).and local_bd.curry).exists
  obtain ⟨δ, hδ, b⟩ := (Metric.hasBasis_nhdsSet_thickening k).eventually_iff.mp bd
  let r := min δ 1
  have rp : 0 < r := lt_min hδ one_pos
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop ((A+A)/r^α)] with C c1 c2 N i hi
  let d := iteratedFDeriv ℝ i (v N)
  have bb (n : S2) : ‖d n.1‖ ≤ A :=
    (iteratedFDeriv_le_jnorm (hi.trans (Nat.le_succ _))).trans
      ((b (Metric.self_subset_thickening hδ K ⟨n, rfl⟩)).2 N)
  refine fun n => ⟨(bb n).trans c1, fun m => ?_⟩
  rcases lt_or_ge ‖n.1 - m.1‖ r with l|l
  · have mn : n.1 ∈ Metric.ball m.1 δ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm_sub]; exact l.trans_le (min_le_left ..))
    have sub : Metric.ball m.1 δ ⊆ Metric.thickening δ K :=
      Metric.ball_subset_thickening (show m.1 ∈ K from ⟨m, rfl⟩) δ
    have diff x (hx : x ∈ Metric.ball m.1 δ) : DifferentiableAt ℝ d x :=
      (nice_sweep P N h x (b (sub hx)).1).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.mpr (by simp))
    have bd' x (hx : x ∈ Metric.ball m.1 δ) : ‖fderiv ℝ d x‖ ≤ A :=
      norm_fderiv_iteratedFDeriv.le.trans
        ((iteratedFDeriv_le_jnorm (Nat.succ_le_succ hi)).trans ((b (sub hx)).2 N))
    refine ((convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le diff bd'
      (Metric.mem_ball_self hδ) mn).trans ?_
    exact mul_le_mul c1 (Real.self_le_rpow_of_le_one (norm_nonneg _) (l.le.trans (min_le_right ..))
      (ha.2.trans (by norm_num))) (norm_nonneg _) (pos.trans c1)
  · exact (norm_sub_le ..).trans ((add_le_add (bb n) (bb m)).trans
      (((div_le_iff₀ (Real.rpow_pos_of_pos rp α)).mp c2).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow rp.le l ha.1.le) (pos.trans c1))))

end

/-! ### Boundary data -/

def trL (n : S2) : M →ₗ[ℝ] ℝ := pairL (gamUp n)

def tfL (n : S2) : M →ₗ[ℝ] M where
  toFun := tf n
  map_add' x y := by
    have e : tr n (x+y) = tr n x + tr n y := map_add (trL n) ..
    rw [tf, e, Face.cut, mul_add, add_mul, add_div, add_smul, add_sub_add_comm]; rfl
  map_smul' c x := by
    have e : tr n (c • x) = c * tr n x := map_smul (trL n) ..
    rw [tf, e, Face.cut, Matrix.mul_smul, Matrix.smul_mul, mul_div_assoc, mul_smul, ← smul_sub]; rfl

/-- Algebraic restrictions. -/
def Compatible : (k : Rank) → Door k → Prop
  | .v, p => p.2.1 = 0 ∧ p.2.2.1 = 0
  | .m, p => ∀ n, (p.1 n).IsSymm ∧ tf n (p.1 n) = p.1 n

structure BandDoor (k : Rank) (d : Grid) (p : Door k) : Prop where
  compatible : Compatible k p
  nice : Nice p.1
  niceR : Nice p.2.1
  niceY : Nice p.2.2.1
  ribbon : Ribbon (real k) d p.1
  ribbonR : Ribbon plain d p.2.1
  ribbonY : Ribbon (real .v) d p.2.2.1

lemma parity_on (n : S2) : G.parity.onS n = -n := Subtype.ext (G.parity_onS n)

lemma stable_real (u : S2 → k.R) :
    Stable (real k) u ↔ ∀ n, u (-n) = k.pull parityM (u n) := by
  have neg (n : S2) : - -n = n := Subtype.ext (neg_neg n.1)
  simp only [Stable, real_act, parity_on, show G.parity.mat = parityM from rfl]
  exact ⟨fun h n => by simpa only [neg] using (h (-n)).symm,
    fun h n => by simpa only [neg] using (h (-n)).symm⟩

lemma stable_plain (u : S2 → ℝ) : Stable plain u ↔ ∀ n, u (-n) = u n := by
  simp only [Stable, parity_on]; rfl

lemma plausible_iff (p : Door k) :
    Plausible k p ↔ Compatible k p ∧ Stable (real k) p.1 ∧
      Stable plain p.2.1 ∧ Stable (real .v) p.2.2.1 := by
  rw [stable_plain, stable_real, stable_real]
  have e : parityMᵀ = parityM := Matrix.diagonal_transpose _
  cases k with
  | m =>
    simp only [Rank.pull_v, Rank.pull_m, e]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  | v =>
    simp only [Rank.pull_v, e]
    exact ⟨fun h => ⟨h.2, h.1, by rw [h.2.1, h.2.2]; simp⟩, fun h => ⟨h.2.1, h.1⟩⟩

variable {p : Door k} {d : Grid}

lemma BandDoor.ok (h : BandDoor k d p) : OK k p :=
  ⟨h.nice.smooth, h.niceR.smooth, h.niceY.smooth, (plausible_iff _).mpr
    ⟨h.compatible, h.ribbon.stable, h.ribbonR.stable, h.ribbonY.stable⟩⟩

def approxDoor (N : ℕ) (p : Door k) : Door k :=
  (sweep (real k) N p.1, sweep plain N p.2.1, sweep (real .v) N p.2.2.1, p.2.2.2)

lemma approx_compatible (N : ℕ) (hs : Nice p.1) (hp : Compatible k p) :
    Compatible k (approxDoor N p) := by
  cases k with
  | v =>
    simp only [Compatible, approxDoor, hp.1, hp.2, sweep_zero, and_self]
  | m =>
    intro n
    have c := sweep_cont (real .m) hs n
    have s (n : S2) : Rank.m.Symm (p.1 n) := (hp n).1
    refine ⟨avg_symm N c (fun g => (s _).pull _), ?_⟩
    refine (avg_map N (tfL n).toContinuousLinearMap c).trans (congrArg (avg N) (funext fun g => ?_))
    exact (g.tf_conj _ _).trans (congrArg (g.conj) (hp _).2)

lemma approx_band {N : ℕ} (hp : OK k p) (hd : GoodFor N d) :
    BandDoor k d (approxDoor N p) := by
  obtain ⟨t, r, y, z⟩ := (plausible_iff _).mp hp.2.2.2
  have h1 := nice_of_smooth hp.1
  have h2 := nice_of_smooth hp.2.1
  have h3 := nice_of_smooth hp.2.2.1
  exact ⟨approx_compatible N h1 t, nice_sweep _ _ h1, nice_sweep _ _ h2, nice_sweep _ _ h3,
    sweep_ribbon _ hd h1 r, sweep_ribbon _ hd h2 y, sweep_ribbon _ hd h3 z⟩

lemma approx_door_bound {α : ℝ} (ha : Goodα α) (hp : OK k p) :
    ∀ᶠ C in atTop, ∀ N, Bound k α C (approxDoor N p) := by
  filter_upwards [sweep_bound (real k) ha hp.1 2, sweep_bound plain ha hp.2.1 1,
    sweep_bound (real .v) ha hp.2.2.1 1, eventually_ge_atTop ‖p.2.2.2‖]
    with C t r y z N using ⟨t N, r N, y N, z⟩

lemma approx_door_lim (hp : OK k p) :
    Tendsto (fun N => approxDoor N p) atTop (𝓝 p) :=
  (tendsto_pi_nhds.mpr (sweep_lim _ hp.1)).prodMk_nhds <|
  (tendsto_pi_nhds.mpr (sweep_lim _ hp.2.1)).prodMk_nhds <|
  (tendsto_pi_nhds.mpr (sweep_lim _ hp.2.2.1)).prodMk_nhds tendsto_const_nhds

end

open Engine Face

/-!
# Screen shooting

At fixed angular resolution pack all boundary data into a slice plus
scalar rows. Shoot from inner Cauchy data to inner boundary and
outer Dirichlet data; kernel trivial by a priori estimates.
-/

/-! ### Capturing the auxiliary columns -/

def duo (a : V 4) : V 4 →ₗ[ℝ] M where
  toFun b := Matrix.vecMulVec a b + Matrix.vecMulVec b a
  map_add' x y := by rw [Matrix.vecMulVec_add, Matrix.add_vecMulVec, add_add_add_comm]
  map_smul' r x := by rw [Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, ← smul_add]; rfl

namespace Capture

lemma vector {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : G → E) : ∀ᶠ d in fine, Interp d f := by
  let b := Module.finBasis ℝ E
  have h i : ∀ᶠ d in fine, Interp d (fun g => b.coord i (f g)) :=
    (Low.left (X := Unit) _).interp.mono fun _ t => t ()
  filter_upwards [eventually_all.mpr h] with d hd g
  apply b.repr.injective
  ext i
  change b.coord i (f g) = b.coord i _
  rw [map_sum]
  simp only [map_smul]
  exact hd i g

abbrev Aff (k : Rank) := ℝ × V 4 →ₗ[ℝ] k.R

def action (k : Rank) (g : G) : Aff k →ₗ[ℝ] Aff k where
  toFun f := (k.pullL g.mat).comp (f.comp (.prodMap .id g.mat.mulVecLin))
  map_add' _ _ := LinearMap.ext fun _ => k.pull_add ..
  map_smul' _ _ := LinearMap.ext fun _ => k.pull_smul ..

variable {d : Grid}

lemma captured (k : Rank) (h : Interp d (action k)) (f : S2 → k.R)
    (a : Aff k) (ev : ∀ n, a (1, pt n) = f n)
    (fix : ∀ n, k.pull G.parity.mat (f (G.parity.onS n)) = f n) :
    Ribbon (real k) d f := by
  intro n
  simp only [real_act]
  constructor
  · have t := (h.map (LinearMap.applyₗ a)).map (LinearMap.applyₗ (1, pt n))
    change Interp d (fun g => k.pull g.mat (a (1, g.mat *ᵥ pt n))) at t
    simp only [G.on_pt, ev] at t
    exact t
  · rintro _ rfl
    rw [fix, G.one_onS, G.mat_one, Rank.pull_one]

def axisL : V 4 →ₗ[ℝ] V 4 where
  toFun := axis
  map_add' x y := by apply ext4 <;> simp [axis, add_comm]
  map_smul' c x := by apply ext4 <;> simp [axis]

lemma inv_dt : G.parity.mat *ᵥ dt = dt := by
  change inversion *ᵥ dt = dt
  apply ext4 <;> simp [inversion, Matrix.mulVec_diagonal, dt]

lemma inv_axis (x : V 4) :
    axis (G.parity.mat *ᵥ x) = G.parity.mat *ᵥ axis x := by
  change axis (inversion *ᵥ x) = inversion *ᵥ axis x
  apply ext4 <;> simp [axis, inversion, Matrix.mulVec_diagonal]

lemma adjust_mode (h : Interp d (action .m)) (l v : ℝ) :
    Ribbon (real .m) d (fun n => adjust n l v) := by
  refine captured _ h _ ((duo dt).comp (.coprod
    (.toSpanSingleton ℝ (V 4) ((-l/3) • dt)) (v • axisL))) ?_ ?_
  · intro n
    change duo dt ((1:ℝ) • _ + _) = _
    rw [one_smul]; rfl
  · intro n
    change G.parity.conj _ = _
    simp only [adjust, G.conj_add, G.conj_vec, Matrix.mulVec_add, Matrix.mulVec_smul,
      ← G.parity.on_pt, inv_axis, G.cancel, G.dt_transpose, inv_dt]

def killA (v : V 4) : Aff .v where
  toFun p := tx (p.1 * v 0) (cross3 (sp v) (sp p.2))
  map_add' _ _ := by rw [Prod.fst_add, Prod.snd_add, add_mul, sp_add, cross3_add, tx_add]
  map_smul' _ _ := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, sp_smul, cross3_smul, tx_smul]; rfl

lemma inv_kill (v x : V 4) :
    kill v (inversion *ᵥ x) = inversion *ᵥ kill v x := by
  rw [← tx_sp (inversion *ᵥ kill v x), inversion_time, inversion_sp,
    kill, kill, sp_tx, inversion_sp, cross3_neg]
  rfl

lemma post_mode (h : Interp d (action .v)) (v : V 4) : Ribbon (real .v) d (post v) := by
  have t : Ribbon (real .v) d (fun n => kill v (pt n)) := by
    refine captured _ h _ (killA v) (fun n => ?_) (fun n => ?_)
    · change tx (1*_) _ = _
      rw [one_mul]; rfl
    · rw [Rank.pull_v, ← G.parity.on_pt, show G.parity.mat = inversion from rfl, inv_kill]
      exact G.parity.cancel _
  intro n
  refine ((t n).map (gam n).mulVecLin).cong fun g => ?_
  change _ = gam n *ᵥ (g.matᵀ *ᵥ kill v _)
  rw [real_act, Rank.pull_v, post, ← g.conj_gam n, G.conj, Rank.pull_m, ← Matrix.mulVec_mulVec,
    g.cancel', Matrix.mulVec_mulVec]

end Capture

structure Captures (d : Grid) : Prop where
  adjust_mode (l v : ℝ) : Ribbon (real .m) d (fun n => adjust n l v)
  post_mode (v : V 4) : Ribbon (real .v) d (post v)

lemma fine_captures : ∀ᶠ d in fine, Captures d := by
  filter_upwards [Capture.vector (Capture.action .m), Capture.vector (Capture.action .v)]
    with d h t using ⟨Capture.adjust_mode h, Capture.post_mode t⟩

/-! ### Packing -/

lemma duo_symm (a b : V 4) : (duo a b).IsSymm := by
  change (Matrix.vecMulVec a b + _)ᵀ = _
  rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]; rfl

lemma duo_conj (g : G) (a b : V 4) :
    g.conj (duo a b) = duo (g.matᵀ *ᵥ a) (g.matᵀ *ᵥ b) := by
  change g.conj (_ + _) = _
  rw [g.conj_add, g.conj_vec, g.conj_vec]; rfl

def combine (n : S2) : M × ℝ × V 4 →ₗ[ℝ] M :=
  LinearMap.coprod .id (.coprod (.toSpanSingleton ℝ _ (gam n)) (duo (radV n)))

abbrev parts (n : S2) : Door .m →ₗ[ℝ] M × ℝ × V 4 where
  toFun p := (p.1 n, p.2.1 n, p.2.2.1 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack : (k : Rank) → Door k →ₗ[ℝ] S2 → k.R
  | .v => .fst ..
  | .m => LinearMap.pi fun n => (combine n).comp (parts n)

lemma pack_m (p : Door .m) (n : S2) :
    pack .m p n = p.1 n + (p.2.1 n • gam n + duo (radV n) (p.2.2.1 n)) := rfl

lemma gam_symm (n : S2) : (gam n).IsSymm := by
  simp [gam, tang, Matrix.IsSymm]

lemma nice_rad : Nice radV := by
  have e : radV = ray 1 := by funext; rw [ray, one_smul, radV]
  exact e.symm ▸ nice_ray 1

lemma vmv_cd {a b : V 3 → V 4} {x} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun y => Matrix.vecMulVec (a y) (b y)) x :=
  (contDiffAt_pi (Φ := fun y i j => a y i * b y j)).mpr fun i =>
    contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp ha i).mul (contDiffAt_pi.mp hb j)

lemma nice_gam : Nice gam := by
  intro x hx
  have r := nice_rad x hx
  exact (contDiffAt_const.sub (vmv_cd r r)).sub contDiffAt_const

variable {k : Rank} {d : Grid}

lemma BandDoor.admissible {p : Door k} (h : BandDoor k d p) :
    Admissible k (screen d) (pack k p) := by
  cases k with
  | v => exact ⟨h.nice, fun _ => trivial, h.ribbon⟩
  | m =>
    constructor
    · intro x hx
      have r := nice_rad x hx
      have y := h.niceY x hx
      exact (h.nice x hx).add (((h.niceR x hx).smul (nice_gam x hx)).add
        ((vmv_cd r y).add (vmv_cd y r)))
    · intro n
      rw [pack_m]
      exact (h.compatible n).1.add (((gam_symm n).smul (p.2.1 n)).add (duo_symm ..))
    · intro n
      refine (((h.ribbon n).pair ((h.ribbonR n).pair (h.ribbonY n))).map (combine n)).cong fun g => ?_
      change g.conj _ = _
      rw [pack_m, g.conj_add, g.conj_add, g.conj_smul, g.conj_gam, duo_conj, ← g.on_radV, g.cancel]
      rfl

lemma rad_dot (n : S2) : radV n ⬝ᵥ radV n = 1 := by
  rw [radV, G.dot_tx]; exact n.2

lemma tang_rad (n : S2) : tang n *ᵥ radV n = 0 := by
  rw [tang, Matrix.sub_mulVec, Matrix.one_mulVec, G.vmv, rad_dot, one_smul, sub_self]

lemma cut_duo (n : S2) (y : V 4) : cut n (duo (radV n) y) = 0 := by
  have e : radV n ᵥ* tang n = 0 := by
    rw [← Matrix.mulVec_transpose, show (tang n)ᵀ = tang n by simp [tang], tang_rad]
  rw [cut]
  change tang n * (_ + _) * tang n = _
  rw [mul_add, add_mul, Matrix.mul_vecMulVec, tang_rad, mul_assoc (tang n), Matrix.vecMulVec_mul y, e]
  simp

lemma duo_inj (n : S2) : Function.Injective (duo (radV n)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨i, hi⟩ : ∃ i, radV n i ≠ 0 := by
    by_contra! h
    simpa [show radV n = 0 from funext h] using rad_dot n
  have t j : radV n i * y j + y i * radV n j = 0 := congrArg (fun a => a i j) hy
  have yi := (mul_eq_zero.mp (show radV n i * y i = 0 from by linarith [t i])).resolve_left hi
  funext j
  exact (mul_eq_zero.mp (by simpa [yi] using t j)).resolve_left hi

section

variable [BoundaryAlgebra]

lemma Compatible.cut_pack {p : Door .m} (h : Compatible .m p) (n : S2) :
    cut n (pack .m p n) = p.1 n + p.2.1 n • gam n := by
  have a := Face.proj n
  have t : cut n (p.1 n) = _ := (h n).2 ▸ a.cut_tf (p.1 n)
  rw [pack_m, a.cut_add, a.cut_add, t, a.cut_smul, a.cut_gam, cut_duo, add_zero]

lemma Compatible.tr_pack {p : Door .m} (h : Compatible .m p) (n : S2) :
    tr n (pack .m p n) = p.2.1 n * 3 := by
  have a := Face.proj n
  have t : tr n (p.1 n) = 0 := (h n).2 ▸ a.tr_tf _
  rw [← a.tr_cut, h.cut_pack, a.tr_add, t, zero_add, a.tr_smul, a.tr_gam]

lemma compatible_eq {p q : Door k} (hp : Compatible k p) (hq : Compatible k q)
    (h : pack k p = pack k q) (ha : p.2.2.2 = q.2.2.2) : p = q := by
  cases k with
  | v => exact Prod.ext h (Prod.ext (hp.1.trans hq.1.symm) (Prod.ext (hp.2.trans hq.2.symm) ha))
  | m =>
    have r (n) : p.2.1 n = q.2.1 n := by
      apply mul_right_cancel₀ (show (3:ℝ) ≠ 0 by norm_num)
      rw [← hp.tr_pack, ← hq.tr_pack, h]
    have t (n) : p.1 n = q.1 n := by
      apply add_right_cancel (b := p.2.1 n • gam n)
      rw [← hp.cut_pack, r, ← hq.cut_pack, h]
    refine Prod.ext (funext t) (Prod.ext (funext r) (Prod.ext (funext fun n => ?_) ha))
    have e := congrFun h n
    rw [pack_m, pack_m, t, r] at e
    exact duo_inj n (add_left_cancel (add_left_cancel e))

lemma compatible_bc {u : V 4 → k.R} (hu : SOK k 0 u) (a : Aux) :
    Compatible k (bc k u a) := by
  cases k with
  | v => exact ⟨rfl, rfl⟩
  | m =>
    intro n
    have t : (u (pt n)).IsSymm :=
      hu.symm _ ⟨(rad_pt _).ge, .inl rfl⟩ |>.self_of_nhds
    exact ⟨(Face.proj n).tf_symm (t.sub (duo_symm ..)), (Face.proj n).tf_idem _⟩

end

/-! ### Boundary response of a solution in the band -/

namespace Screen

def Stage (k : Rank) (d : Grid) (u : V 4 → k.R) : Prop :=
  ∀ x, 3 ≤ srad x → Angular k (screen d) u x

variable {u : V 4 → k.R}

lemma Stage.ok (h : Stage k d u) : SOK k 0 u where
  symm x hx := (h x hx.1).symm
  near_cd x hx := (h x hx.1).near
  time x hx := (h x hx.1).time
  parity x hx := (h x hx.1).fixed G.parity rfl

lemma Stage.pt_ribbon (h : Stage k d u) : Ribbon (real k) d (u ∘ pt) := fun n =>
  (h _ (rad_pt n).ge).mode.cong fun _ => (rotate_pt ..).symm

lemma kin_ribbon {u : V 4 → M} (h : Stage .m d u) (c : Captures d) (l v : ℝ) :
    Ribbon (real .m) d (kin u l v) := fun n =>
  (((h.pt_ribbon n).sub (c.adjust_mode l v n)).map (tfL n)).cong fun g => by
    change g.conj _ = tf n (g.conj _ - g.conj _)
    rw [kin, ← g.conj_sub, g.tf_conj]; rfl

lemma stage {r : ℝ} (h : Above k (screen d) r u) (hr : r < 3) :
    Stage k d u := fun x hx => h x (hr.trans_le hx)

section

variable [BoundaryAlgebra] [Kerr.BLTheory]

lemma response {u : V 4 → M} {r : ℝ} (h : Above .m (screen d) r u) (hr : r < 3) (n : S2) :
    Mode (screen d) (fun g =>
      (g.conj (bend u (g.onS n)), g.matᵀ *ᵥ B u (pt (g.onS n)))) := by
  have p (n) : r < srad (pt n) := hr.trans_eq (rad_pt n).symm
  let w (g : G) := rotate .m g u
  have cd g : DifferentiableAt ℝ (w g) (pt n) :=
    (cd_rotate g (h _ (by rw [g.radius]; exact p n)).cd).differentiableAt (by decide)
  have b : ∀ᶠ y in 𝓝 (pt n), Mode (screen d) (fun g => w g y) :=
    (continuous_srad.continuousAt.eventually (lt_mem_nhds (p n))).mono fun y hy => (h y hy).mode
  have slots : Mode (screen d) (fun g i => pd i (w g) (pt n)) :=
    Mode.pi fun i => (Mode.diff b cd).map ((ContinuousLinearMap.apply ℝ M (Pi.single i 1)).toLinearMap)
  obtain ⟨T, _, e⟩ := BoundaryAlgebra.trace_exists
  refine ((b.self_of_nhds.pair slots).map (T n).toLinearMap).cong fun g => ?_
  have t := (h _ (p (g.onS n))).cd.differentiableAt (by decide)
  rw [← bend_rotate g n t, ← B_pt_rotate g n t]
  exact (e n _ (cd g)).symm

lemma band_bc {r : ℝ} (c : Captures d) (h : Above k (screen d) r u) (hr : r < 3)
    (a : Aux) : BandDoor k d (bc k u a) := by
  have s := stage h hr
  obtain ⟨t, r', y⟩ := bc_polished (.inl rfl) s.ok a
  refine ⟨compatible_bc s.ok a, nice_of_smooth t, nice_of_smooth r', nice_of_smooth y, ?_, ?_, ?_⟩
  · cases k
    · exact s.pt_ribbon
    · exact kin_ribbon s c _ _
  · intro n
    cases k
    · exact Mode.zero
    · exact (((response h hr n).map (.fst ..)).map (trL n)).cong fun g => (g.tr_conj ..).symm
  · intro n
    cases k
    · exact Mode.zero.cong fun g => map_zero _
    · exact (((response h hr n).map (.snd ..)).sub (c.post_mode a.2.2 n)).cong
        fun g => map_sub ((real .v).act g) ..

end

/-! ### Shooting -/

/-- Cauchy data + auxiliary coefficients. Also the format of
outer value + packed inner data. -/
abbrev Tests (k : Rank) (d : Grid) :=
  Slice k (screen d) × Slice k (screen d) × Aux

abbrev Target (k : Rank) := (S2 → k.R) × Aux

def target (k : Rank) : Door k →ₗ[ℝ] Target k where
  toFun p := (pack k p, p.2.2.2)
  map_add' _ _ := Prod.ext (map_add ..) rfl
  map_smul' _ _ := Prod.ext (map_smul ..) rfl

def inner : Tests k d →ₗ[ℝ] Target k where
  toFun y := (y.2.1.val, y.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Runs (R : ℝ) (f : V 4 → k.R) (p : Door k)
    (z : ℝ × Tests k d) (y : Tests k d) : Prop :=
  ∃ u, SOK k 0 u ∧ SEq k 0 u (z.1 • f) ∧ Cauchy 3 u z.2.1 z.2.2.1 ∧
    slice u R = y.1.val ∧ target k (bc k u z.2.2.2 - z.1 • p) = inner y

variable {R : ℝ} {f : V 4 → k.R} {p : Door k}
variable {z w : ℝ × Tests k d} {s t : Tests k d}

section

variable [BoundaryAlgebra]

lemma Runs.add (h : Runs R f p z s) (j : Runs R f p w t) : Runs R f p (z+w) (s+t) := by
  obtain ⟨u, hu, eu, cu, su, tu⟩ := h
  obtain ⟨v, hv, ev, cv, sv, tv⟩ := j
  use u+v, hu.add hv
  simp only [Prod.fst_add, Prod.snd_add, add_smul]
  refine ⟨eu.add ev hu.weak hv.weak, ⟨congrArg₂ (· + ·) cu.pos cv.pos, fun n =>
    (cu.vel n).add (cv.vel n)⟩, congrArg₂ (· + ·) su sv, ?_⟩
  rw [bc_add (.inl rfl) hu.weak hv.weak, add_sub_add_comm, map_add, tu, tv, map_add]

lemma Runs.smul (h : Runs R f p z s) (c : ℝ) : Runs R f p (c • z) (c • s) := by
  obtain ⟨u, hu, eu, cu, su, tu⟩ := h
  use c • u, hu.smul c
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul]
  refine ⟨eu.smul c, ⟨congrArg (c • ·) cu.pos, fun n =>
    (cu.vel n).const_smul c⟩, congrArg (c • ·) su, ?_⟩
  rw [bc_smul (.inl rfl) hu.weak, ← smul_sub, map_smul, tu, map_smul]

lemma total [Kerr.BLTheory] [ReductionTheory] (c : Captures d) (hR : 3 ≤ R)
    (hf : Stage k d f) (hp : BandDoor k d p) (z : ℝ × Tests k d) :
    ∃ y, Runs R f p z y := by
  have g : Stage k d (z.1 • f) := fun x hx =>
    (hf x hx).smul (lt_of_lt_of_le (by norm_num) hx) (contDiff_const (c := z.1))
  obtain ⟨u, r, _, hr, h, cu, eu⟩ := propagate_screen g z.2.1 z.2.2.1
  have st := stage h hr
  let q := bc k u z.2.2.2
  let a := Slice.mk (slice_ok (lt_of_lt_of_le (by norm_num) hR)
    (fun x e => st x (e.symm ▸ hR)))
  let b := Slice.mk (band_bc c h hr z.2.2.2).admissible - z.1 • Slice.mk hp.admissible
  refine ⟨(a, b, q.2.2.2 - z.1 • p.2.2.2), u, st.ok, eu, cu, rfl, ?_⟩
  rw [map_sub, map_smul]; rfl

lemma result (hR : 3 ≤ R) (hp : OK k p) (h : Runs R f p z 0) :
    ∃ u, SOK k 0 u ∧ SEq k 0 u (z.1 • f) ∧ Outer R u ∧
      bc k u z.2.2.2 = z.1 • p ∧ Cauchy 3 u z.2.1 z.2.2.1 := by
  obtain ⟨u, hu, eu, cu, su, tu⟩ := h
  rw [map_sub, map_zero, sub_eq_zero] at tu
  refine ⟨u, hu, eu, ?_, compatible_eq (compatible_bc hu _)
    ((plausible_iff _).mp (hp.smul z.1).2.2.2).1
    (congrArg Prod.fst tu) (congrArg (fun y : Target k => y.2) tu), cu⟩
  intro _ x e
  rw [← slice_dirn (hu.time x ⟨e.symm ▸ hR, .inl rfl⟩), e, su]; rfl

end

def NoKernel (k : Rank) (R : ℝ) : Prop :=
  ∀ (u : V 4 → k.R) a, SOK k 0 u → SEq k 0 u 0 → Outer R u → bc k u a = 0 →
    (∀ x, srad x ∈ Icc 3 4 → u x = 0) ∧ a = 0

lemma kernel [BoundaryAlgebra] (hR : 3 ≤ R) (hk : NoKernel k R) (hp : OK k p)
    (z : Tests k d) (h : Runs R f p (0, z) 0) : z = 0 := by
  obtain ⟨u, hu, eu, ou, bu, cu⟩ := result hR hp h
  simp only [zero_smul] at eu bu
  obtain ⟨h0, a0⟩ := hk u _ hu eu ou bu
  have e r (hr : r ∈ Icc 3 4) (n) : slice u r n = 0 :=
    h0 _ (by rwa [rad_ray (lt_of_lt_of_le (by norm_num) hr.1)])
  have lt : (3:ℝ) < 4 := by norm_num
  have m := left_mem_Icc.mpr lt.le
  refine Prod.ext (Slice.ext fun n => (congrFun cu.pos n).symm.trans (e 3 m n))
    (Prod.ext (Slice.ext fun n => ?_) a0)
  have d0 := (hasDerivWithinAt_const 3 (Icc 3 4) (0 : k.R)).congr_of_mem
    (f₁ := fun r => slice u r n) (fun r hr => e r hr n) m
  have uq := uniqueDiffOn_Icc lt _ m
  exact ((cu.vel n).hasDerivWithinAt.derivWithin uq).symm.trans (d0.derivWithin uq)

lemma truncated [BoundaryAlgebra] [Kerr.BLTheory] [ReductionTheory]
    (hR : 3 ≤ R) (hk : NoKernel k R)
    (c : Captures d) (hf : Stage k d f) (hp : BandDoor k d p) :
    ∃ u a, SOK k 0 u ∧ SEq k 0 u f ∧ Outer R u ∧ bc k u a = p := by
  obtain ⟨t, h⟩ := shoot_exact (Runs R f p) Runs.add (fun c _ _ ht => ht.smul c)
    (total c hR hf hp) (kernel hR hk hp.ok)
  obtain ⟨u, hu, eu, ou, bu, _⟩ := result hR hp.ok h
  simp only [one_smul] at eu bu
  exact ⟨u, _, hu, eu, ou, bu⟩

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot
