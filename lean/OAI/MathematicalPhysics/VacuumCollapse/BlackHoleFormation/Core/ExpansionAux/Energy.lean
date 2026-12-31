module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WPProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Slice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Additional regularity from additional stability

See `higher_limit`. We return to the finite-start smooth solutions for
the auxiliary equation. Low derivatives are uniformly small; the forcing
and prescribed parameters have high derivative bounds, not necessarily
small. Induct to control high derivatives via strict damping of the
prolonged equations:

* use the *actual* top-order drift (the coefficient multiplying the
  prolonged gradient), so error terms depend only on the previous jet;
* `CommAPI` means a slice L² bound of errors only needs that same L²
  bound on the previous jet (and its consequences by Sobolev);
* stability thus gets us control of one more derivative in L²;
* finish by compactness, passing to the ancient limit.

Compare the energy induction for the gate in SB. Here on the whole
torus we have true strict damping through all the required orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.Energy

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Gate SmoothBranching.Gate.Auxiliary SmoothBranching.Gate.Auxiliary.Tame SmoothBranching.Gate.Tame SmoothBranching.Gate.Auxiliary.WPProof SmoothBranching.PDE _root_.Set _root_.Filter MeasureTheory Metric
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

local notation "X" => V 4

lemma finite (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-! ## Slice bounds -/

structure Sq (f : ℕ → X → ℝ) : Prop where
  continuous (i) : Continuous (f i)
  bound : ∃ C, ∀ i t, avg (fun x => f i x ^ 2) t ≤ C

lemma Sq.pointwise {f} {B : ℝ} (hc : ∀ i, Continuous (f i)) (h : ∀ i x, |f i x| ≤ B) :
    Sq f := by
  refine ⟨hc, B^2, fun i t => ?_⟩
  refine (integral_mono (integrable_vol
    (((hc i).comp (continuous_const.tx continuous_id)).pow 2))
    (integrable_const _) (fun _ => sq_le_sq' (abs_le.mp (h i _)).1 (abs_le.mp (h i _)).2)).trans ?_
  simp

lemma Sq.pair {f g} (hf : Sq f) (hg : Sq g) {v : ℕ → X → ℝ} {C : ℝ}
    (hc : ∀ i, Continuous (v i)) (h : ∀ i x, |v i x| ≤ C * (f i x + g i x)) : Sq v := by
  obtain ⟨F, bf⟩ := hf.bound
  obtain ⟨G, bg⟩ := hg.bound
  refine ⟨hc, C^2 * 2 * (F+G), fun i t => ?_⟩
  have int {y : X → ℝ} (hy : Continuous y) : Integrable (fun x => y (tx t x) ^ 2) vol :=
    integrable_vol ((hy.comp (continuous_const.tx continuous_id)).pow 2)
  calc
    _ ≤ ∫ x, (C^2 * 2) * (f i (tx t x)^2 + g i (tx t x)^2) ∂vol := by
      refine integral_mono (int (hc i))
        (((int (hf.continuous i)).add (int (hg.continuous i))).const_mul _) fun x => ?_
      refine (sq_le_sq.mpr ((h i _).trans (le_abs_self _))).trans ?_
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      linarith only [sq_nonneg (f i (tx t x) - g i (tx t x))]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (int (hf.continuous i)) (int (hg.continuous i))]
      exact mul_le_mul_of_nonneg_left (add_le_add (bf i t) (bg i t)) (by positivity)

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {u : ℕ → X → E}

lemma sup_bound (cd : ∀ i, ContDiff ℝ ∞ (u i)) (per : ∀ i, PerOn univ (u i))
    (h : Sq (fun i => jnorm (m+3) (u i))) :
    ∃ C, ∀ i x, jnorm m (u i) x ≤ C := by
  obtain ⟨C, hC, sob⟩ := slice_sobolev E m
  obtain ⟨B, b⟩ := h.bound
  exact ⟨Real.sqrt (C*B), fun i x => Real.le_sqrt_of_sq_le
    ((sob _ _ isOpen_univ (cd i).contDiffOn (per i) x trivial).trans
      (mul_le_mul_of_nonneg_left (b i _) hC.le))⟩

/-! ## The equation and coefficients -/

variable (W : Wave P E)

def op (p : X → P) (z : X × E) := principal W (p z.1, z.2)
def rhs (p : X → P) (r : X → E) (z : X × Jet1 E) :=
  source W (p z.1, z.2) + r z.1

/-- Derivative in both value and gradient of the unknown.
At the zero jet this is `stateDrift`. -/
def lin (z : P × Jet1 E) := fderiv ℝ (fun v => source W (z.1, v)) z.2

lemma smooth_lin {z} (hd : (z.1, z.2.1) ∈ W.dom) : ContDiffAt ℝ ∞ (lin W) z :=
  ContDiffAt.fderiv (f := fun x v => source W (x.1, v))
    ((smooth_source W hd).comp (z, z.2)
      (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)) contDiffAt_id.snd le_rfl

lemma drift_eq {p : X → P} {r : X → E} (x v)
    (h : DifferentiableAt ℝ (rhs W p r) (x, v)) (a) :
    drift (rhs W p r) (x, v) a = lin W (p x, v) (0, a) := by
  have eq := (h.hasFDerivAt.comp v
    ((hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id v))).fderiv
  change fderiv ℝ (fun z => source W (p x, z) + r x) v = _ at eq
  rw [fderiv_add_const] at eq
  unfold lin
  rw [eq]; rfl

variable {K : Set P} {c : X → Coeff E} {B ε : ℝ}

lemma tower_bound {p : X → P} {r v : X → E} {x : X}
    (h : DifferentiableAt ℝ (rhs W p r) (x, jet v x))
    (hu : ContDiffAt ℝ ∞ v x) :
    let g y := op W p (y, v y)
    let A := lin W (p x, jet v x)
    ‖towerErr (m := m) g A (fun I => prolong I v) x‖ ≤
      ‖commError (m := m) g (drift (rhs W p r) (x, jet v x)) v x‖ +
        ‖A‖ * jnorm m v x := by
  intro g A
  let low (I : Word m) := A (prolong I v x, 0)
  have eq : towerErr g A (fun I => prolong I v) x =
      commError g (drift (rhs W p r) (x, jet v x)) v x - low := by
    funext I
    rw [towerErr, towerJet, Pi.sub_apply, commError, drift_eq W _ _ h]
    dsimp only [low, A]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_sub, ← map_add,
      Prod.mk_add_mk, zero_add, add_zero]
  rw [eq]
  refine (norm_sub_le ..).trans (add_le_add le_rfl
    ((pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (jnorm_nonneg ..))).mpr fun I => ?_))
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  exact norm_pds_le_jnorm (hu.of_le (finite _)) (by simp)

def coeff (z : Jet1 P) (w : Jet1 E) : Coeff E :=
  (principal W (z.1, w.1), principalGrad W (z.1, w.1) z.2 w.2, lin W (z.1, w))

lemma near [FiniteDimensional ℝ P] (hK : IsCompact K) (hd : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (B : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, (∀ z ∈ K ×ˢ closedBall 0 ε, z ∈ W.dom) ∧
      ∀ z : Jet1 P, z.1 ∈ K → ‖z‖ ≤ B → ∀ w, ‖w‖ ≤ ε →
      ∀ c, dist (background W z.1 z.2) c ≤ ε → dist (coeff W z w) c < θ := by
  have dom : ∀ᶠ e in 𝓝 0, ∀ p ∈ K, (p, e) ∈ W.dom :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      (continuousAt_snd.prodMk continuousAt_fst).eventually (W.open_dom.mem_nhds (hd p hp))
  have near : ∀ᶠ w in 𝓝 0, ∀ z : Jet1 P, z ∈ K ×ˢ closedBall 0 B →
      dist (coeff W z w) (background W z.1 z.2) < θ/2 := by
    refine (hK.prod (isCompact_closedBall ..)).eventually_forall_of_forall_eventually
      fun z hz => ?_
    have h := hd _ hz.1
    have cd : ContDiffAt ℝ ∞ (fun x : Jet1 E × Jet1 P => coeff W x.2 x.1) (0, z) := by
      have v := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := ((0 : Jet1 E), z))
      have s := v.snd.fst.prodMk v.fst.fst
      refine ((smooth_principal W ?_).comp _ s).prodMk
        ((smooth_principalGrad W ?_ s v.snd.snd v.fst.snd).prodMk
          ((smooth_lin W ?_).comp _ (v.snd.fst.prodMk v.fst))) <;> exact h
    have c := cd.continuousAt.dist ((smooth_background W h z.2).continuousAt.comp
      (x := ((0 : Jet1 E), z)) continuousAt_snd)
    exact c.eventually (gt_mem_nhds ((dist_self _).trans_lt (half_pos hθ)))
  obtain ⟨a, ha, ha'⟩ := nhds_basis_closedBall.mem_iff.mp dom
  obtain ⟨b, hb, hb'⟩ := nhds_basis_closedBall.mem_iff.mp near
  refine ⟨min (θ/2) (min a b), by positivity,
    fun _ hz => ha' (closedBall_subset_closedBall (min_le_of_right_le (min_le_left ..)) hz.2)
      _ hz.1, fun z hz h w hw c hc => ?_⟩
  rw [← add_halves θ]
  exact (dist_triangle ..).trans_lt (add_lt_add_of_lt_of_le
    (hb' (mem_closedBall_zero_iff.mpr (hw.trans (min_le_of_right_le (min_le_right ..))))
      z ⟨hz, mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans h)⟩) (hc.trans (min_le_left ..)))

lemma lift_bound {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : X → P} {s : Set F} {f : P × F → G} {C : ℝ}
    (hp : CBall m univ p C) (pk : ∀ x, p x ∈ K)
    (hK : IsCompact K) (hs : IsCompact s)
    (hd : ∀ z ∈ K ×ˢ s, ContDiffAt ℝ ∞ f z) :
    ∃ D, CBall m (univ ×ˢ s) (fun z => f (p z.1, z.2)) D := by
  obtain ⟨_, b⟩ := exists_cBall (hK.prod hs) fun z hz => (hd z hz).of_le (finite m)
  obtain ⟨_, i⟩ := exists_cBall (k := m) hs fun _ _ => contDiffAt_id
  have l := hp.comp_clm (ContinuousLinearMap.fst ℝ X F)
  have r := i.comp_clm (ContinuousLinearMap.snd ℝ X F)
  exact ⟨_, b.comp ((l.restrict fun _ h => h.1).prodMk (r.restrict fun _ h => h.2))
    (fun _ h => ⟨pk _, h.2⟩)⟩

/-! ## One more derivative -/

/-- A sequence of smooth approximants and their forcings.
`B` is the low parameter bound fixed in advance;
`n` is the top regularity used on parameters and forcing;
`ε` sets the low smallness and proximity to the target `c`. -/
public structure Series (K : Set P) (c : X → Coeff E) (B : ℝ) (n : ℕ) (ε : ℝ)
    (p : X → P) (r u : ℕ → X → E) : Prop where
  ps : ContDiff ℝ ∞ p
  pp : PerOn univ p
  pk : ∀ x, p x ∈ K
  low : ∀ x, jnorm 1 p x ≤ B
  pb : ∃ C, CBall n univ p C
  close : ∀ x, dist (background W (p x) (grad p x)) (c x) ≤ ε
  rs (i) : ContDiff ℝ ∞ (r i)
  rb : ∃ C, ∀ i, CBall n univ (r i) C
  cd (i) : ContDiff ℝ ∞ (u i)
  per (i) : PerOn univ (u i)
  start (i) : ∃ T, ∀ x, x 0 < T → u i x = 0
  small : ∀ i x, jnorm 12 (u i) x ≤ ε
  eqn (i) : W.resid p (u i) = r i

variable {W} {p : X → P} {r : ℕ → X → E}

lemma Series.relax {n : ℕ} {ε' : ℝ} (h : Series W K c B n ε p r u)
    (hε : ε ≤ ε') (le : m ≤ n) : Series W K c B m ε' p r u := { h with
  pb := h.pb.imp fun _ g => g.lower le
  close := fun x => (h.close x).trans hε
  rb := h.rb.imp fun _ g i => (g i).lower le
  small := fun i x => (h.small i x).trans hε }

def g (W : Wave P E) (p : X → P) (v : X → E) (x : X) := op W p (x, v x)
def A (W : Wave P E) (p : X → P) (v : X → E) (x : X) := lin W (p x, jet v x)

def tower (m : ℕ) (v : X → E) := fun I : Word m => prolong I v
def level (m : ℕ) (v : X → E) (x : X) := ‖towerJet (tower m v) x‖

structure Step (W : Wave P E) (p : X → P) (r v : X → E)
    (m : ℕ) (C : ℝ) (d : ℕ) (L : ℝ) (x : X) : Prop
    extends ProlongBounds m C d (op W p) (rhs W p r) v x where
  error : ‖towerErr (g W p v) (A W p v x) (tower m v) x‖ ≤ L * (1 + jnorm m v x)

lemma Series.jet_le (h : Series W K c B m ε p r u) (i x) :
    ‖jet (u i) x‖ ≤ ε :=
  (jet_norm (by decide)).trans (h.small i x)

lemma Series.val_mem (h : Series W K c B m ε p r u) (i x) :
    u i x ∈ closedBall 0 ε :=
  mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans (h.small i x))

variable [FiniteDimensional ℝ E] [CommAPI]

lemma Series.bounds (hm : 12 ≤ m) (hK : IsCompact K)
    (dom : ∀ z ∈ K ×ˢ closedBall 0 ε, z ∈ W.dom)
    (h : Series W K c B m ε p r u)
    (sq : Sq (fun i => jnorm m (u i))) :
    ∃ C d L, ∀ i x, Step W p (r i) (u i) m C d L x := by
  obtain ⟨C, d, hC, comm⟩ := CommAPI.bounds E hm
  obtain ⟨S, sup⟩ := sup_bound (m := m-3) h.cd h.per (by rwa [Nat.sub_add_cancel (by omega)])
  obtain ⟨_, bp⟩ := h.pb
  obtain ⟨_, br⟩ := h.rb
  let s : Set (Jet1 E) := closedBall 0 ε
  have hs : IsCompact s := isCompact_closedBall ..
  have dm (z : P × Jet1 E) (hz : z ∈ K ×ˢ s) : (z.1, z.2.1) ∈ W.dom :=
    dom _ ⟨hz.1, mem_closedBall_zero_iff.mpr
      ((norm_fst_le _).trans (mem_closedBall_zero_iff.mp hz.2))⟩
  obtain ⟨D, bd⟩ := exists_cBall (k := 0) (hK.prod hs)
    (fun _ hz => (smooth_lin W (dm _ hz)).of_le (finite _))
  obtain ⟨G, bg⟩ := lift_bound bp h.pk hK (isCompact_closedBall 0 ε)
    (fun _ hz => smooth_principal W (dom _ hz))
  obtain ⟨F, bf⟩ : ∃ F, ∀ i, CBall m (univ ×ˢ s) (rhs W p (r i)) F := by
    obtain ⟨_, b⟩ := lift_bound bp h.pk hK hs (fun _ hz => smooth_source W (dm _ hz))
    exact ⟨_, fun i =>
      b.add (((br i).comp_clm (ContinuousLinearMap.fst ℝ X (Jet1 E))).restrict fun _ hz => hz.1)⟩

  refine ⟨C, d, C * (2 + G + F + S)^d + D, fun i x => ?_⟩
  have hu := (h.cd i).contDiffAt (x := x)
  have hd := dom (p x, u i x) ⟨h.pk x, h.val_mem i x⟩
  have hg : ContDiffAt ℝ ∞ (op W p) (x, u i x) := by
    refine (smooth_principal W ?_).comp _
      ((h.ps.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact hd
  have hf : ContDiffAt ℝ ∞ (rhs W p (r i)) (x, jet (u i) x) := by
    refine ((smooth_source W ?_).comp _
      ((h.ps.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).add
        ((h.rs i).comp contDiff_fst).contDiffAt
    exact hd
  have l := comm hu hg hf (.of_forall fun y => sub_eq_iff_eq_add'.mp (congrFun (h.eqn i) y))
  refine ⟨l, (tower_bound W (hf.differentiableAt (by simp)) hu).trans ?_⟩
  have jm : jet (u i) x ∈ s := mem_closedBall_zero_iff.mpr (h.jet_le i x)
  have j := jnorm_nonneg m (u i) x
  rw [add_mul]
  refine add_le_add (l.err.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) hC.le)
    (add_nonneg zero_le_one j))) ?_
  · exact add_nonneg (add_nonneg (add_nonneg (by norm_num) (jnorm_nonneg ..))
      (jnorm_nonneg ..)) (jnorm_nonneg ..)
  · exact add_le_add (add_le_add (add_le_add le_rfl (bg.bound _ ⟨trivial, h.val_mem i x⟩))
      ((bf i).bound _ ⟨trivial, jm⟩)) (sup i x)
  · exact mul_le_mul (bd.norm_le ⟨h.pk x, jm⟩)
      (le_add_of_nonneg_left zero_le_one) j bd.nonneg

variable [FiniteDimensional ℝ P]

lemma advance (W : Wave P E) (hK : IsCompact K) (hd : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (hm : 12 ≤ m) (stable : Stable c m) (B : ℝ) :
    ∃ ε > 0, ∀ {p r u}, Series W K c B m ε p r u →
      Sq (fun i => jnorm m (u i)) → Sq (fun i => jnorm (m+1) (u i)) := by
  obtain ⟨M, δ, θ, j, hM, hδ, hθ, pj, current⟩ := stable
  obtain ⟨ε, hε, dom, near⟩ := near W hK hd B hθ
  refine ⟨ε, hε, ?_⟩
  intro p r u h sq
  obtain ⟨C, d, L, b⟩ := h.bounds hm hK dom sq

  suffices y : Sq (fun i => level m (u i)) from sq.pair y
    (fun i => ((h.cd i).of_le (finite _)).continuous_jnorm)
    (fun i x => (abs_of_nonneg (jnorm_nonneg ..)).trans_le (b i x).jnorm_le)
  let e i (x : X) := L * (1 + jnorm m (u i) x)
  have err : Sq e :=
    (Sq.pointwise (f := fun _ _ => 1) (fun _ => continuous_const) (fun _ _ => le_refl _)).pair sq
      (fun i => continuous_const.mul (continuous_const.add (sq.continuous i)))
      (fun i x => (abs_of_nonneg ((norm_nonneg _).trans (b i x).error)).le)
  have cl i : Continuous (level m (u i)) :=
    (continuous_pi fun I => continuous_iff_continuousAt.mpr fun x =>
      ((b i x).smooth I).continuousAt.prodMk
        (continuousAt_pi.mpr fun k => (((b i x).smooth I).pd (m := ∞) k le_rfl).continuousAt)).norm

  obtain ⟨D, eb⟩ := err.bound
  refine ⟨cl, (M * (M/δ)) * D, fun i t => ?_⟩
  let J x := j x (g W p (u i) x) (towerJet (tower m (u i)) x)
  obtain ⟨T, hT⟩ := h.start i
  refine integrated_stable (J := J) (T := T) hM hδ (cl i)
    (err.continuous i) ?_ ?_ ?_ (eb i) t
  · intro x hx
    have eq : u i =ᶠ[𝓝 x] 0 :=
      ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => hT _ hy
    exact le_antisymm ((b i x).norm_le.trans (by rw [jnorm_congr eq, jnorm_zero_fun]))
      (norm_nonneg _)
  · have pg : PerOn univ (g W p (u i)) := (h.pp.prodMk (h.per i)).comp (principal W)
    have pt : PerOn univ (towerJet (tower m (u i))) :=
      per_towerJet isOpen_univ fun _ => (h.per i).pds isOpen_univ _
    exact pj.comp₂ (pg.prodMk pt) (fun j z => j z.1 z.2)
  · intro x
    have hd := dom (p x, u i x) ⟨h.pk x, h.val_mem i x⟩
    have hg : ContDiffAt ℝ ∞ (g W p (u i)) x := by
      refine (smooth_principal W ?_).comp x (h.ps.prodMk (h.cd i)).contDiffAt
      exact hd
    refine (current (A := A W p (u i) x) (g := g W p (u i))
      (U := tower m (u i))
      (good_principal W hd) ?_ (hg.of_le (by decide))
      (fun I => ((b i x).smooth I).of_le (by decide)) (b i x).stencil).monoErr hM.le
        ((abs_norm _).trans_le (b i x).error)
    unfold g op
    rw [← principalGrad_eq W hd (h.ps.differentiable (by simp) _)
      ((h.cd i).differentiable (by simp) _)]
    exact near (jet p x) (h.pk x) ((jet_norm le_rfl).trans (h.low x)) (jet (u i) x)
      (h.jet_le i x) _ (h.close x)

/-! ## Iteration and compactness -/

lemma estimates (W : Wave P E) (hK : IsCompact K) (hd : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (hm : 12 ≤ m) (stable : ∀ n ≤ m, Stable c n) (B : ℝ) :
    ∃ ε > 0, ∀ {p r u}, Series W K c B m ε p r u → Sq (fun i => jnorm m (u i)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨1, zero_lt_one, fun h => .pointwise
      (fun i => ((h.cd i).of_le (finite _)).continuous_jnorm)
      (fun i x => (abs_of_nonneg (jnorm_nonneg ..)).trans_le (h.small i x))⟩
  | succ m hm ih =>
    obtain ⟨a, ha, low⟩ := ih (fun n h => stable n (Nat.le_succ_of_le h))
    obtain ⟨b, hb, up⟩ := advance W hK hd hm (stable m (Nat.le_succ _)) B
    exact ⟨min a b, lt_min ha hb, fun h =>
      up (h.relax (min_le_right ..) (Nat.le_succ _))
        (low (h.relax (min_le_left ..) (Nat.le_succ _)))⟩

/-- Transfer the extra stability to the pointwise limit.
The smallness threshold only uses low bounds, not high ones. -/
public theorem higher_limit (W : Wave P E) (hK : IsCompact K)
    (hd : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (hm : 12 ≤ m) (stable : ∀ n ≤ m+4, Stable c n) (B : ℝ) :
    ∃ ε > 0, ∀ {p r u v}, Series W K c B (m+4) ε p r u →
      (∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x))) →
      ContDiff ℝ m v := by
  obtain ⟨ε, hε, est⟩ := estimates W hK hd (le_trans hm (Nat.le_add_right _ _)) stable B
  refine ⟨ε, hε, fun h lim => contDiff_iff_contDiffAt.mpr fun x => ?_⟩
  obtain ⟨_, b⟩ := sup_bound (m := m+1) h.cd h.per (est h)
  exact (TendsCAt.ascoli_of_pointwise
    (.of_forall fun z =>
      ⟨(h.cd z.1).contDiffAt.of_le (by simp), b ..⟩)
    (.of_forall lim)).contDiffAt

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.ExpansionAux.Energy
