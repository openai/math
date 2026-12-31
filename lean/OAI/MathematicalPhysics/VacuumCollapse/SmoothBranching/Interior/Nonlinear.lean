module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InteriorNorms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid

/-!
# Nonlinear interior evolution and launch

Proof of `PlantAPI`. This is the nonlinear stability step of Vu
(see Vl, discussion of Vu2–3).

We compare nonlinear plant residuals to a linearization allowing the
actual principal coefficients. For a perturbation of lower-order size δ,
the parameter signal admits a quadratic Taylor error, and the wave
nonlinearity has a tame quadratic error at top order.

These estimates will be used in two different regimes:

* Given **finite** high precision stability criteria (including a
  contraction on blocks), we solve for the nonlinear trajectories.
* Earlier, to prove those criteria, we use a nonlinear impulse response
  in prototype variables. Its finite difference gives an approximate
  solution for the linear wave.

On one cycle we have a nonlinear solution and bootstrap:

* Use ordinary low-order small-data evolution with parameter signals frozen,
  recalculating a finite number of times due to delay.
* Upgrade successively through the major order, using linear stability
  and the Taylor estimate.

We construct actual smooth solutions after any sufficiently late launch.
We stitch together cycles, discarding outer data at each seam. The linear
block estimate, with actual perturbed principal coefficient and nonlinear
residual, prevents accumulation of small errors even over the infinite
evolution. At any finite time ordinary continuous dependence suffices;
we get it here by compactness and uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Nonlinear

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions
open PDE Plant

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10
local notation "M4" => Mat 4 4

section

@[expose] public section

/-! ## Pointwise tame Taylor estimate on jets

U = actual, V = baseline, H = linear increment (U − V up to second order).
The top-order perturbation need not be small.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth division twice, on compacta. -/
private lemma expansion [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) :
    ∃ G : E × E × E × ℝ → F × F, ContDiff ℝ ∞ G ∧
      ∀ u ∈ K, ∀ v ∈ K, ∀ h d p z, u - v = d • p → u - v - h = d^2 • z →
        f u - f v = d • (G (v, p, z, d)).1 ∧
        f u - f v - fderiv ℝ f v h = d^2 • (G (v, p, z, d)).2 := by
  obtain ⟨S, hS, dif, dg⟩ := exists_smooth_secant hK hΩ hKΩ hf
  obtain ⟨R, hR, sec, _⟩ := exists_smooth_secant (hK.prod hK)
    isOpen_univ (subset_univ _) hS.contDiffOn
  let u (b : E × E × E × ℝ) := b.2.2.2 • b.2.1 + b.1
  refine ⟨fun b =>
    (S (u b, b.1) b.2.1,
      R ((u b, b.1), (b.1, b.1)) (b.2.1, 0) b.2.1 + S (b.1, b.1) b.2.2.1),
    ?_, fun a ha v hv h d p z had hhz => ?_⟩
  · have hu : ContDiff ℝ ∞ u :=
      (contDiff_snd.snd.snd.smul contDiff_snd.fst).add contDiff_fst
    exact ((hS.comp (hu.prodMk contDiff_fst)).clm_apply contDiff_snd.fst).prodMk
      ((((hR.comp ((hu.prodMk contDiff_fst).prodMk (contDiff_fst.prodMk contDiff_fst))).clm_apply
        (contDiff_snd.fst.prodMk contDiff_const)).clm_apply contDiff_snd.fst).add
        ((hS.comp (contDiff_fst.prodMk contDiff_fst)).clm_apply contDiff_snd.snd.fst))
  · dsimp only
    have ae : u (v, p, z, d) = a := (sub_eq_iff_eq_add.mp had).symm
    rw [ae, dif a ha v hv, ← dg v hv]
    refine ⟨by rw [had, map_smul], ?_⟩
    have pair : (a, v) - (v, v) = d • (p, (0:E)) := Prod.ext had (by simp)
    have hs := sec (a, v) ⟨ha, hv⟩ (v, v) ⟨hv, hv⟩
    rw [pair, map_smul] at hs
    calc
      _ = (S (a, v) - S (v, v)) (a-v) + S (v, v) (a-v-h) := by
        rw [sub_apply, map_sub (S (v, v)) (a-v)]
        abel
      _ = _ := by
        rw [hs, hhz, had, map_smul, smul_apply, map_smul, smul_add,
          pow_two, smul_smul]

private lemma cost {m : ℕ} {C L B b d q a : ℝ}
    (hC : 0 < C) (hL : 1 ≤ L) (hb : 1 ≤ b) (hB : b^(m+1) ≤ B)
    (hd : 0 < d) (hq : 0 ≤ q) (ha : a ≤ L*b + d⁻¹*q) :
    d * (C * (L*b)^m * (1+a)) ≤ 2 * C * L^(m+1) * B * (d+q) := by
  have one := one_le_mul_of_one_le_of_one_le hL hb
  have aux : d * (1+a) ≤ 2 * (L*b) * (d+q) := by
    calc
      _ ≤ d * (L*b + (L*b + d⁻¹*q)) := mul_le_mul_of_nonneg_left (add_le_add one ha) hd.le
      _ = 2*(L*b)*d + q := by field_simp; ring
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add_right (le_mul_of_one_le_left hq (by linarith only [one])) _
  have L0 := zero_lt_one.trans_le hL
  have b0 := zero_lt_one.trans_le hb
  rw [mul_left_comm]
  calc
    _ ≤ C * (L*b)^m * (2*(L*b)*(d+q)) := mul_le_mul_of_nonneg_left aux (by positivity)
    _ = 2 * C * L^(m+1) * b^(m+1) * (d+q) := by rw [mul_pow, pow_succ, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity))
      (by positivity)

/-- Jet bound for smooth finite-dimensional maps. -/
def RemainderEst (f : E → F) (K Ω : Set E) (m : ℕ) (c r A : ℝ) : Prop :=
  ∀ {u v h : X → E} {x : X} {d q B : ℝ},
    ContDiffAt ℝ m u x → ContDiffAt ℝ m v x → ContDiffAt ℝ m h x → v x ∈ K →
    (1+jnorm m v x)^(m+1) ≤ B → 0 < d → d ≤ r → 0 ≤ q →
    jnorm (m/2) (u-v) x ≤ c*d → jnorm m (u-v) x ≤ c*d + q →
    jnorm m (u-v-h) x ≤ c*d^2 →
    u x ∈ Ω ∧
      jnorm m (f ∘ u - f ∘ v) x ≤ A * B * (d+q) ∧
      jnorm m ((f ∘ u - f ∘ v) - fun y => fderiv ℝ f (v y) (h y)) x ≤ d * (A * B * (d+q))

lemma remainder_est [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K Ω : Set E} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω) (m : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ r > 0, ∃ A > 0, RemainderEst f K Ω m c r A := by
  obtain ⟨r, hr, sub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  obtain ⟨G, hG, expand⟩ := expansion hK.cthickening hΩ sub hf
  have gm : ContDiff ℝ m G := hG.of_le toInfty
  have ball := isCompact_closedBall (0:E) c
  obtain ⟨C, hC, bound⟩ := outer_bound
    (hK.prod (ball.prod (ball.prod (isCompact_Icc (a := 0) (b := 1)))))
    (fun _ _ => gm.contDiffAt)
  have c0 := zero_lt_one.trans_le hc
  have cost0 := mul_pos (mult_pos m) hC
  refine ⟨min 1 (r/2/c), by positivity, 2 * (mult m*C) * c^(m+1), by positivity, ?_⟩
  intro u v h x d q B hu hv hh vx hB hd dr hq lo hi err
  obtain ⟨d1, dr'⟩ := le_min_iff.mp dr

  have near {w : X → E} (hw : ContDiffAt ℝ m w x) (dist : dist (w x) (v x) < r) :
      ∀ᶠ y in 𝓝 x, w y ∈ Metric.cthickening r K :=
    (hw.continuousAt.eventually (Metric.isOpen_thickening.mem_nhds
      (Metric.mem_thickening_iff.mpr ⟨_, vx, dist⟩))).mono
      fun y hy => Metric.thickening_subset_cthickening _ _ hy
  have dist : dist (u x) (v x) < r := by
    rw [dist_eq_norm]
    exact ((norm_le_jnorm _ (u-v) x).trans lo).trans_lt (by
      rw [mul_comm]
      exact ((le_div_iff₀ c0).mp dr').trans_lt (half_lt_self hr))
  refine ⟨sub (near hu dist).self_of_nhds, ?_⟩

  let p := d⁻¹ • (u-v)
  let z := (d^2)⁻¹ • (u-v-h)
  let a (y : X) := (v y, p y, z y, d)
  let b := 1 + jnorm m v x
  have hp : ContDiffAt ℝ m p x := (hu.sub hv).const_smul _
  have hz : ContDiffAt ℝ m z x := ((hu.sub hv).sub hh).const_smul _
  have ha : ContDiffAt ℝ m a x := hv.prodMk (hp.prodMk (hz.prodMk contDiffAt_const))
  have hcomp : ContDiffAt ℝ m (G ∘ a) x := gm.contDiffAt.comp x ha

  have pbound (k : ℕ) (hk : k ≤ m) {Q : ℝ} (h : jnorm k (u-v) x ≤ c*d + Q) :
      jnorm k p x ≤ c + d⁻¹ * Q := by
    rw [jnorm_const_smul (f := u-v) _ ((hu.sub hv).of_le (Nat.cast_le.mpr hk)), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)]
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)).trans ?_
    rw [mul_add, mul_comm c, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  have plo : jnorm (m/2) p x ≤ c := by
    simpa only [mul_zero, add_zero] using pbound (m/2) (Nat.div_le_self ..)
      ((add_zero (c*d)).symm ▸ lo : jnorm _ _ _ ≤ c*d + 0)
  have zbound : jnorm m z x ≤ c := by
    rw [jnorm_const_smul (f := u-v-h) _ ((hu.sub hv).sub hh), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hd 2)), inv_mul_le_iff₀ (pow_pos hd 2)]
    rwa [mul_comm]

  have b1 : 1 ≤ b := le_add_of_nonneg_right (jnorm_nonneg ..)
  have cb := one_le_mul_of_one_le_of_one_le hc b1
  have ccb := le_mul_of_one_le_right c0.le b1
  have abound {k : ℕ} (hk : k ≤ m) {R : ℝ} (hR : c*b ≤ R) (pb : jnorm k p x ≤ R) :
      jnorm k a x ≤ R := by
    have hak := ha.of_le (Nat.cast_le.mpr hk)
    rw [jnorm_prod hak, jnorm_prod hak.snd, jnorm_prod hak.snd.snd]
    refine max_le (?_ : jnorm k v x ≤ R)
      (max_le pb (max_le ((jnorm_mono hk).trans (zbound.trans (ccb.trans hR))) ?_))
    · exact (jnorm_mono hk).trans ((show _ ≤ b from le_add_of_nonneg_left zero_le_one).trans
        ((le_mul_of_one_le_left (zero_le_one.trans b1) hc).trans hR))
    · change jnorm k (fun _ => d) x ≤ R
      rw [jnorm_const, Real.norm_eq_abs, abs_of_pos hd]
      exact d1.trans (cb.trans hR)

  have est : d * jnorm m (G ∘ a) x ≤ 2 * (mult m*C) * c^(m+1) * B * (d+q) := by
    have px : p x ∈ Metric.closedBall 0 c := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_jnorm ..).trans plo
    have zx : z x ∈ Metric.closedBall 0 c := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_jnorm ..).trans zbound
    exact (mul_le_mul_of_nonneg_left (jnorm_comp_tame gm.contDiffAt ha
      (bound _ ⟨vx, px, zx, hd.le, d1⟩) cb
      (abound (Nat.div_le_self ..) le_rfl (plo.trans ccb))) hd.le).trans
        (cost cost0 hc b1 hB hd hq
          (abound le_rfl (le_add_of_nonneg_right (by positivity))
            ((pbound _ le_rfl hi).trans (add_le_add_left ccb _))))

  have eqns := ((near hu dist).and (near hv (by rwa [dist_self]))).mono fun y hy =>
    expand _ hy.1 _ hy.2 (h y) d (p y) (z y) (smul_inv_smul₀ hd.ne' _).symm
      (smul_inv_smul₀ (pow_pos hd 2).ne' _).symm
  rw [jnorm_prod hcomp] at est
  constructor
  · have eq : f ∘ u - f ∘ v =ᶠ[𝓝 x] d • fun y => ((G ∘ a) y).1 := eqns.mono fun _ => And.left
    rw [jnorm_congr eq, jnorm_const_smul _ hcomp.fst, Real.norm_eq_abs, abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) hd.le).trans est
  · have eq : ((f ∘ u - f ∘ v) - fun y => fderiv ℝ f (v y) (h y)) =ᶠ[𝓝 x]
        d^2 • fun y => ((G ∘ a) y).2 := eqns.mono fun _ => And.right
    rw [jnorm_congr eq, jnorm_const_smul _ hcomp.snd, Real.norm_eq_abs,
      abs_of_pos (pow_pos hd 2), pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_max_right ..) hd.le).trans est)
      hd.le

lemma RemainderEst.diff {f : E → F} {K Ω : Set E} {m : ℕ} {c r A : ℝ}
    (est : RemainderEst f K Ω m c r A)
    {u v : X → E} {x : X} {d q B : ℝ}
    (hu : ContDiffAt ℝ m u x) (hv : ContDiffAt ℝ m v x) (vx : v x ∈ K)
    (hB : (1+jnorm m v x)^(m+1) ≤ B) (hd : 0 < d) (dr : d ≤ r) (hq : 0 ≤ q)
    (lo : jnorm (m/2) (u-v) x ≤ c*d) (hi : jnorm m (u-v) x ≤ c*d + q) :
    jnorm m (f ∘ u - f ∘ v) x ≤ A * B * (d+q) := by
  have zero : jnorm m (u-v-(u-v)) x ≤ c*d^2 := by
    rw [sub_self, jnorm_zero_fun, pow_two, ← mul_assoc]
    exact mul_nonneg ((jnorm_nonneg ..).trans lo) hd.le
  exact (est hu hv (hu.sub hv) vx hB hd dr hq lo hi zero).2.1

end

/-! ## Delay and parameter Taylor error -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : Plant P} {r r' C l l' δ : ℝ} {w w' : X → Z} {k m i : ℕ}

lemma small_zero (hr : 0 ≤ r) : s.Small r 0 0 :=
  ⟨.zero, fun _ _ => (jnorm_zero_fun).trans_le hr, (abs_zero).trans_le hr⟩

lemma small_mono (hw : s.Small r l w) (h : r ≤ r') : s.Small r' l w :=
  ⟨hw.reg, fun _ hx => (hw.jet _ hx).trans h, hw.lam.trans h⟩

lemma small_drop (hw : s.Small r l w) : s.Small r 0 w :=
  ⟨hw.reg, hw.jet, abs_zero.trans_le ((abs_nonneg _).trans hw.lam)⟩

lemma delay_end (ho : 0 < s.o) (hT : 4*s.o < s.T)
    (read : s.ReadingEst r k C i)
    (hw : s.Small r l w) (hw' : s.Small r l' w')
    (hl : |l-l'| ≤ δ) (diff : ∀ x ∈ slab s.J, jnorm 1 (w-w') x ≤ δ) :
    ∀ x ∈ slab s.I, jnorm k (s.param i l w - s.param i l' w') x ≤ C * δ := by
  intro x hx
  have past : Ioo 0 s.T ⊆ s.J := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (neg_nonpos.mpr ho.le) (le_add_of_nonneg_right ho.le))
  refine (read.delay hw hw' s.T ⟨by linarith only [ho, hT], le_rfl⟩ δ hl
    (fun _ hy => diff _ (slab_mono past hy))).1 x hx ?_
  have h := (show x 0 ∈ s.I from hx).2
  linarith only [ho, h]

lemma param_diff (ho : 0 < s.o) (hT : 4*s.o < s.T)
    (read : s.ReadingEst r k C i)
    (hw : s.Small δ l w) (dr : δ ≤ r) :
    ∀ x ∈ slab s.I, jnorm k (s.param i l w - s.base i) x ≤ C * δ :=
  delay_end ho hT read (small_mono hw dr) (small_zero ((abs_nonneg _).trans (hw.lam.trans dr)))
    (by rw [sub_zero]; exact hw.lam) (by rw [sub_zero]; exact hw.jet)

lemma param_quad (ho : 0 < s.o) (hT : 4*s.o < s.T)
    (reg : s.ParamRegular r i) (read : s.ReadingEst r k C i)
    (hw : s.Small δ l w) (dr : δ ≤ r) (hl : |l| ≤ δ^2) :
    ∀ x ∈ slab s.I, jnorm k (s.param i l w - s.base i - s.push i w) x ≤ 2*C * δ^2 := by
  intro x hx
  have hr : 0 ≤ r := (abs_nonneg _).trans (hw.lam.trans dr)
  have hw' := small_mono hw dr
  have hw0 := small_drop hw'
  have a := delay_end ho hT read hw' hw0 (by rwa [sub_zero] : _ ≤ δ^2)
    (by rw [sub_self]; exact fun _ _ => jnorm_zero_fun.trans_le (sq_nonneg _)) x hx
  have b := read.quadratic dr (small_drop hw) x hx
  have hv := reg.param hw0
  have hu := (reg.param hw').sub hv
  have base : Regular s.I (s.base i) := reg.param (small_zero hr)
  have he := (hv.sub base).sub (reg.push hw.reg)
  rw [show s.param i l w - s.base i - s.push i w = (s.param i l w - s.param i 0 w) +
    (s.param i 0 w - s.base i - s.push i w) by abel, two_mul, add_mul]
  exact (jnorm_add (hu.cd s.isOpen_I hx) (he.cd s.isOpen_I hx)).trans (add_le_add a b)

/-! ## Comparison with linear operator -/

/-- Perturbation to match the principal symbol exactly. -/
def pert (s : Plant P) (i : ℕ) (l : ℝ) (w : X → Z) (x : X) : M4 :=
  (s.W.metric (s.param i l w) w x)⁻¹ - s.a i x

lemma pert_reg (base : Regular s.I (s.base i))
    (dom0 : ∀ x ∈ slab s.I, (s.base i x, 0) ∈ s.W.dom)
    (hw : Regular s.I w) (hp : Regular s.I (s.param i l w))
    (dom : ∀ x ∈ slab s.I, (s.param i l w x, w x) ∈ s.W.dom) :
    Regular s.I (pert s i l w) ∧ ∀ x ∈ slab s.I, (pert s i l w x).IsSymm := by
  have hg := s.W.smooth_g.matrix_inv (fun _ hz => (s.W.sliced _ hz).det_ne)
  have hg' := fun z hz => hg.contDiffAt (s.W.open_dom.mem_nhds (x := z) hz)
  exact ⟨((hp.prodMk hw).comp (fun _ hx => hg' _ (dom _ hx))).sub
      ((base.prodMk .zero).comp (fun _ hx => hg' _ (dom0 _ hx))),
    fun x hx => (s.W.sliced _ (dom x hx)).isSymm.inv.sub
      (s.W.sliced _ (dom0 x hx)).isSymm.inv⟩

/-- Quadratic part. -/
def remainder (s : Plant P) (i : ℕ) (l : ℝ) (w : X → Z) (x : X) : Z :=
  s.W.F ((s.param i l w x, w x), grad w x) - s.defect i x - s.lin i w x

lemma L_with_pert :
    s.L i (pert s i l w) w =
      s.W.resid (s.param i l w) w + s.defect i + remainder s i l w := by
  funext x
  rw [L, pert, add_sub_cancel, Pi.add_apply, Pi.add_apply, Wave.resid, remainder]
  abel

lemma defect_regular (base : Regular s.I (s.base i))
    (dom0 : ∀ x ∈ slab s.I, (s.base i x, 0) ∈ s.W.dom) :
    Regular s.I (s.defect i) :=
  ((base.prodMk .zero).prodMk .zero).comp fun x hx =>
    s.W.smooth_F.contDiffAt ((s.W.open_dom.prod isOpen_univ).mem_nhds ⟨dom0 x hx, trivial⟩)

lemma remainder_regular (base : Regular s.I (s.base i))
    (dom0 : ∀ x ∈ slab s.I, (s.base i x, 0) ∈ s.W.dom)
    (hw : Regular s.I w) (hp : Regular s.I (s.param i l w)) (hq : Regular s.I (s.push i w))
    (dom : ∀ x ∈ slab s.I, (s.param i l w x, w x) ∈ s.W.dom) :
    Regular s.I (remainder s i l w) := by
  have grad := hw.grad s.isOpen_I
  have cd := fun z hz => s.W.smooth_F.contDiffAt
    ((s.W.open_dom.prod isOpen_univ).mem_nhds (x := z) hz)
  have force := ((hp.prodMk hw).prodMk grad).comp (fun _ hx => cd _ ⟨dom _ hx, trivial⟩)
  have df := ((base.prodMk .zero).prodMk .zero).comp (fun _ hx =>
    (cd _ ⟨dom0 _ hx, trivial⟩).fderiv_right (m := ∞) le_rfl)
  exact (force.sub (defect_regular base dom0)).sub
    (df.bilinear ((hq.prodMk hw).prodMk grad) (ContinuousLinearMap.id ℝ _))

/-- Uniform Taylor estimate at a cycle. -/
def Taylor (W : Wave P Z) (K : Set P) (m : ℕ) (C ρ A : ℝ) : Prop :=
  ∀ {s : Plant P} {r i}, 0 < s.o → 4*s.o < s.T → s.W = W →
    s.ParamRegular r i → s.ReadingEst r (m-1) C i →
  ∀ {δ l w}, 0 < δ → δ ≤ r → δ ≤ ρ → |l| ≤ δ^2 →
    Regular s.I w → (∀ x ∈ slab s.J, jnorm (m-3) w x ≤ δ) →
  ∀ {x B}, x ∈ slab s.I → jnorm (m-3) w x ≤ δ →
    s.base i x ∈ K → (1 + jnorm (m-1) (s.base i) x)^m ≤ B →
    (s.param i l w x, w x) ∈ W.dom ∧
    jnorm (m-1) (pert s i l w) x ≤ A * B * (δ + jnorm (m-1) w x) ∧
    jnorm (m-1) (remainder s i l w) x ≤ δ * (A * B * (δ + jnorm m w x))

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private structure Jet (k : ℕ) (x : X) (u v h : X → E) (B c d q : ℝ) : Prop where
  uCD : ContDiffAt ℝ k u x
  vCD : ContDiffAt ℝ k v x
  hCD : ContDiffAt ℝ k h x
  bound : (1+jnorm k v x)^(k+1) ≤ B
  lo : jnorm (k/2) (u-v) x ≤ c*d
  hi : jnorm k (u-v) x ≤ c*d+q
  err : jnorm k (u-v-h) x ≤ c*d^2

private lemma Jet.extend {x : X} {u v h : X → E} {B c d q q' : ℝ}
    (j : Jet k x u v h B c d q)
    (hc : 1 ≤ c) (hd : 0 < d) (qq' : q ≤ q')
    {f : X → F} (hf : ContDiffAt ℝ k f x)
    (lo : jnorm (k/2) f x ≤ d) (hi : jnorm k f x ≤ q') :
    Jet k x (fun y => (u y, f y)) (fun y => (v y, 0)) (fun y => (h y, f y)) B c d q' := by
  have hf₀ : ContDiffAt ℝ k (0 : X → F) x := contDiffAt_const
  have cd : d ≤ c*d := le_mul_of_one_le_left hd.le hc
  have sub : (fun y => (u y, f y)) - (fun y => (v y, 0)) =
      fun y => (u y - v y, f y) := funext fun _ => Prod.ext rfl (sub_zero _)
  refine ⟨j.uCD.prodMk hf, j.vCD.prodMk hf₀, j.hCD.prodMk hf, ?_, ?_, ?_, ?_⟩
  · change (1+jnorm k (fun y => (v y, (0 : X → F) y)) x)^(k+1) ≤ B
    rw [jnorm_prodMk j.vCD hf₀, jnorm_zero_fun, max_eq_left (jnorm_nonneg ..)]
    exact j.bound
  · have hk : (↑(k/2 : ℕ) : ℕ∞ω) ≤ k := Nat.cast_le.mpr (Nat.div_le_self ..)
    rw [sub, jnorm_prodMk ((j.uCD.sub j.vCD).of_le hk) (hf.of_le hk)]
    exact max_le j.lo (lo.trans cd)
  · rw [sub, jnorm_prodMk (j.uCD.sub j.vCD) hf]
    exact max_le (j.hi.trans (add_le_add_right qq' _))
      (le_add_of_nonneg_of_le (hd.le.trans cd) hi)
  · have sub' : (fun y => (u y - v y, f y)) - (fun y => (h y, f y)) =
        fun y => (u y - v y - h y, (0 : X → F) y) :=
      funext fun _ => Prod.ext rfl (sub_self _)
    rw [sub, sub', jnorm_prodMk ((j.uCD.sub j.vCD).sub j.hCD) hf₀,
      jnorm_zero_fun, max_eq_left (jnorm_nonneg ..)]
    exact j.err

end

lemma taylor [FiniteDimensional ℝ P] (W : Wave P Z)
    {K : Set P} (hK : IsCompact K) (dom : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (hm : 10 ≤ m) (hC : 0 < C) :
    ∃ ρ > 0, ∃ A > 0, Taylor W K m C ρ A := by
  let c := max 1 (2*C)
  have hc : 1 ≤ c := le_max_left ..
  have comp : IsCompact (K ×ˢ {(0 : Z)}) := hK.prod isCompact_singleton
  have sub : K ×ˢ {0} ⊆ W.dom := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    change x = 0 at hx
    subst x
    exact dom z hz
  obtain ⟨r1, hr1, A1, hA1, est1⟩ := remainder_est comp W.open_dom sub
    (W.smooth_g.matrix_inv fun _ hz => (W.sliced _ hz).det_ne) (m-1) hc
  obtain ⟨r2, hr2, A2, hA2, est2⟩ := remainder_est (comp.prod isCompact_singleton)
    (W.open_dom.prod isOpen_univ) (Set.prod_mono sub (subset_univ {0})) W.smooth_F (m-1) hc

  refine ⟨min 1 (min r1 r2), by positivity, max A1 A2, by positivity, ?_⟩
  intro s r i ho hT hW reg read δ l w hd dr small hl hw low x B hx lowx kx hB
  subst W
  obtain ⟨d1, dr12⟩ := le_min_iff.mp small
  obtain ⟨dr1, dr2⟩ := le_min_iff.mp dr12
  have sm : s.Small δ l w :=
    ⟨hw, fun _ hy => (jnorm_mono (by omega : 1 ≤ m-3)).trans (low _ hy),
      hl.trans (by rw [pow_two]; exact mul_le_of_le_one_right hd.le d1)⟩
  have Cc : C ≤ c := (show C ≤ 2*C by linarith only [hC]).trans (le_max_right ..)
  have diff := (param_diff ho hT read sm dr x hx).trans (mul_le_mul_of_nonneg_right Cc hd.le)
  have add : (m-1)+1 = m := by omega
  have jp : Jet (m-1) x (s.param i l w) (s.base i) (s.push i w) B c δ 0 :=
    ⟨(reg.param (small_mono sm dr)).cd s.isOpen_I hx,
      (reg.param (small_zero (hd.le.trans dr))).cd s.isOpen_I hx,
      (reg.push hw).cd s.isOpen_I hx, by rwa [add],
      (jnorm_mono (Nat.div_le_self ..)).trans diff, by rwa [add_zero],
      (param_quad ho hT reg read sm dr hl x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩
  have jw := jp.extend hc hd (jnorm_nonneg (m-1) w x) (hw.cd s.isOpen_I hx)
    ((jnorm_mono (by omega : (m-1)/2 ≤ m-3)).trans lowx) le_rfl
  have gradle (n k : ℕ) (h : n+1 ≤ k) : jnorm n (grad w) x ≤ jnorm k w x :=
    (jnorm_grad (hw.cd_succ s.isOpen_I hx)).trans (jnorm_mono h)
  have jg := jw.extend hc hd (jnorm_mono (Nat.sub_le ..))
    ((hw.grad s.isOpen_I).cd s.isOpen_I hx)
    ((gradle _ (m-3) (by omega)).trans lowx) (gradle _ m add.le)

  have e1 := est1 jw.uCD jw.vCD jw.hCD ⟨kx, rfl⟩ jw.bound hd dr1
    (jnorm_nonneg ..) jw.lo jw.hi jw.err
  have e2 := est2 jg.uCD jg.vCD jg.hCD ⟨⟨kx, rfl⟩, rfl⟩ jg.bound hd dr2
    (jnorm_nonneg ..) jg.lo jg.hi jg.err
  have B0 : 0 ≤ B := (pow_nonneg (add_nonneg zero_le_one (jnorm_nonneg ..)) _).trans hB
  have mono (k : ℕ) {a : ℝ} (ha : a ≤ max A1 A2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha B0)
      (add_nonneg hd.le (jnorm_nonneg k w x))
  exact ⟨e1.1, e1.2.1.trans (mono _ (le_max_left ..)),
    e2.2.2.trans (mul_le_mul_of_nonneg_left (mono _ (le_max_right ..)) hd.le)⟩

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : Plant P} {r C l : ℝ} {w w' : X → Z} {k m i : ℕ}

/-! ## Upgrade a low-regularity estimate, one cycle -/

lemma zero_mem_I {o T : ℝ} (margin : 0 < o) (period : 4*o < T) :
    0 ∈ Ioo (-2*o) (T + 2*o) :=
  ⟨by linarith, by linarith⟩

lemma end_mem_I (ok : s.Sound) : s.T ∈ s.I :=
  s.J_sub ok.margin (s.T_mem_J ok.margin ok.period)

lemma good_reset (ok : s.Sound) (hw : Regular s.I w) : GoodState (s.reset w) :=
  hw.reset (end_mem_I ok) ⟨ok.cutoff.2, ok.cutoff.1⟩

lemma scales : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id

section
variable {α : Type} {F : Filter α} {ε : α → ℝ} (ok : Tendsto ε F (𝓝[>] 0))
include ok

lemma eps_pos : ∀ᶠ i in F, 0 < ε i :=
  ok.eventually self_mem_nhdsWithin

lemma eps_pow (hm : 0 < m) : Tendsto (fun i => ε i ^ m) F (𝓝 0) :=
  by simpa only [zero_pow hm.ne'] using (ok.mono_right nhdsWithin_le_nhds).pow m

lemma eps_bound {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in F, ε i ≤ c :=
  (ok.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hc)

lemma eps_le : ∀ᶠ i in F, ε i ≤ 1 :=
  eps_bound ok zero_lt_one

lemma eps_extra (c : ℝ) {a : ℝ} (ha : 0 < a) (h : k < m) :
    ∀ᶠ i in F, c * ε i^m ≤ a * ε i^k := by
  have ev := (tendsto_const_nhds (x := c)).mul (eps_pow ok (show 0 < m-k by omega))
  rw [mul_zero] at ev
  filter_upwards [eps_pos ok, ev.eventually (ge_mem_nhds ha)] with i hi he
  rw [← Nat.sub_add_cancel h.le, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg hi.le _)

lemma eps_extra_one (c : ℝ) (h : k < m) :
    ∀ᶠ i in F, c * ε i^m ≤ ε i^k := by
  simpa only [one_mul] using eps_extra ok c zero_lt_one h

lemma eps_times (c : ℝ) (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in F, c * ε i^m ≤ a := by
  simpa only [pow_zero, mul_one] using eps_extra ok c ha hm

end

/-- Bounds and properties needed from a solution. -/
public structure Controlled (s : Plant P) (i m : ℕ) (l : ℝ) (w : X → Z) : Prop where
  sol : s.Solves i l w
  lam : |l| ≤ s.ε i ^ 20
  param : Regular s.I (s.param i l w)
  nine : full s.J m w ≤ 6 * s.ε i ^ 9
  bound : full s.J m w ≤ s.ε i ^ 8
  jet : ∀ x ∈ slab s.J, jnorm (m-3) w x ≤ s.ε i ^ 8
  reg : Regular s.I (pert s i l w)
  symm : ∀ x ∈ slab s.I, (pert s i l w x).IsSymm
  perturbation : full s.J (m-1) (pert s i l w) ≤ s.ε i
  err : s.err i m (pert s i l w) w ≤ s.ε i ^ 13

variable {H : Hardware P} {j : ℕ} {K : Set P}

/-- Fixed parameters for the one-cycle nonlinear theorem. -/
public structure Batch (H : Hardware P) (j : ℕ) (K : Set P) (r C : ℝ) : Prop where
  order : 50 ≤ j
  margin : 0 < H.o
  period : 4 * H.o < H.T
  compact : IsCompact K
  dom : ∀ z ∈ K, (z, 0) ∈ H.W.dom
  radius : 0 < r
  cost : 0 < C

/-- Short stability at a cycle. -/
@[expose] public def Brief (s : Plant P) (i : ℕ) : Prop :=
  ∀ m ∈ Icc 10 s.j, ∀ p w,
    Regular s.I p → Regular s.I w → full s.J (m-1) p ≤ s.ε i →
    (∀ x ∈ slab s.I, (p x).IsSymm) →
    s.ε i * full s.J m w ≤ energy m (state w 0) + s.err i m p w

public structure CycleTests (s : Plant P) (K : Set P) (M r C : ℝ) (i : ℕ) : Prop where
  compact : MapsTo (s.base i) (slab s.I) K
  low : ∀ x ∈ slab s.I, jnorm 24 (s.base i) x ≤ M
  bound : ∀ x ∈ slab s.I, (1 + jnorm s.j (s.base i) x) ^ s.j ≤ (s.ε i)⁻¹
  residual : ∀ x ∈ slab s.I, jnorm s.j (s.defect i) x ≤ s.ε i ^ 20
  regular : s.ParamRegular r i
  readings : s.ReadingEst r s.j C i
  short : Brief s i

/-- Uniformity of a conclusion for small ε over individual cycles
passing the tests. There is no requirement to know the rest of
the plant or neighboring precision scales. -/
@[expose] public def Uniform (H : Hardware P) (j : ℕ) (K : Set P) (M r C : ℝ)
    (q : Plant P → ℕ → Prop) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (s : Plant P) i, s.toHardware = H → s.j = j → s.ε i = ε →
    CycleTests s K M r C i → q s i

lemma reading_smaller (h : s.ReadingEst r s.j C i) (le : k ≤ s.j) :
    s.ReadingEst r k C i where
  delay hw hv t ht d ha hs := by
    obtain ⟨b, g⟩ := h.delay hw hv t ht d ha hs
    exact ⟨fun _ hx e => (jnorm_mono le).trans (b _ hx e), g⟩
  quadratic hd hw _ hx := (jnorm_mono le).trans (h.quadratic hd hw _ hx)

lemma full_tame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} (hw : Regular s.I w) (ran : Range s.I s.J)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ x ∈ slab s.J, jnorm m u x ≤ a * (b + jnorm k w x)) :
    full s.J m u ≤ a * (b + full s.J k w) :=
  full_le ran.ne fun _ ht =>
    atNorm_le_of (((vol_const hb).ladd (hw.full_ball ran ht k)).lcmul ha)
      (fun _ => le _ ht)

lemma pow_le {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h : k ≤ m) : x^m ≤ x^k :=
  pow_le_pow_of_le_one hx.le hx1 h

lemma absorb {e x r : ℝ}
    (e0 : 0 < e) (e1 : e ≤ 1)
    (small6 : 6 * e^6 ≤ e) (small9 : 6 * e^9 ≤ e^8) (small14 : 3 * e^14 ≤ e^13)
    (hx : 0 ≤ x) (eqn : e*x ≤ e^10 + r) (err : r ≤ e^20 + e^6 * (e^8 + x)) :
    x ≤ 6 * e^9 ∧ r ≤ e^13 := by
  have mx := mul_le_mul_of_nonneg_right small6 hx
  have x9 : x ≤ 6 * e^9 := by
    apply le_of_mul_le_mul_left _ e0
    linarith only [eqn, err, mx, pow_le e0 e1 (by decide : 10 ≤ 14),
      pow_le e0 e1 (by decide : 10 ≤ 20), show 0 ≤ e^10 by positivity]
  refine ⟨x9, le_trans ?_ small14⟩
  linarith only [err, mul_le_mul_of_nonneg_left (x9.trans small9) (pow_nonneg e0.le 6),
    pow_le e0 e1 (by decide : 14 ≤ 20)]

lemma upgrade [FiniteDimensional ℝ P] (ok : Batch H j K r C) (M : ℝ)
    (hm : 10 ≤ m) (mj : m ≤ j) :
    Uniform H j K M r C fun s i => ∀ l w,
      s.Solves i l w → |l| ≤ s.ε i ^ 20 → energy s.j (state w 0) ≤ s.ε i ^ 10 →
      full s.J (m-1) w ≤ 6 * s.ε i ^ 9 →
      Controlled s i m l w := by
  have dom := ok.dom
  have hr := ok.radius
  obtain ⟨ρ, hρ, A, hA, est⟩ := taylor H.W ok.compact dom hm ok.cost
  have dsmall := eps_pow scales (by decide : 0 < 8)
  have sk : m-1 ≤ j := by omega
  unfold Uniform
  have small6 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 6 * x ^ 6 ≤ x := by
    simpa only [pow_one] using eps_extra_one scales 6 (by decide : 1 < 6)
  filter_upwards [eps_pos scales, eps_le scales, dsmall.eventually (ge_mem_nhds hr),
    dsmall.eventually (ge_mem_nhds hρ),
    small6, eps_extra_one scales 6 (by decide : 8 < 9),
    eps_extra_one scales 3 (by decide : 13 < 14),
    eps_extra_one scales (emb * 6) (by decide : 8 < 9),
    eps_bound scales (inv_pos.mpr hA)]
    with ε e0 e1 dr dρ sm6 sm9 sm14 ec ea s i hH hj hε pass l w sol lam data prev
  subst ε H j
  obtain ⟨bx, _, basebound, residual, reg, read, step⟩ := pass
  have reading := reading_smaller read sk
  have ran := s.range ok.margin ok.period
  have hw := sol.regular
  have e8 := pow_pos e0 8
  have lam16 : |l| ≤ (s.ε i ^ 8)^2 := by
    rw [← pow_mul]
    exact lam.trans (pow_le e0 e1 (by decide))
  have low (x) (hx : x ∈ slab s.J) : jnorm (m-3) w x ≤ s.ε i ^ 8 := calc
    _ ≤ emb * full s.J (m-1) w := hw.jnorm_le ran hx (by omega)
    _ ≤ emb * (6 * s.ε i ^ 9) := mul_le_mul_of_nonneg_left prev emb_pos.le
    _ ≤ _ := by rwa [← mul_assoc]
  have small : s.Small (s.ε i ^ 8) l w :=
    ⟨hw, fun x hx => (jnorm_mono (by omega : 1 ≤ m-3)).trans (low x hx),
      lam.trans (pow_le e0 e1 (by decide))⟩
  have hp := reg.param (small_mono small dr)
  have base : Regular s.I (s.base i) := reg.param (small_zero hr.le)
  have dom0 := fun x hx => dom (s.base i x) (bx hx)
  have preg := pert_reg base dom0 hw hp sol.dom
  have b (x) (hx : x ∈ slab s.I) : (1 + jnorm (m-1) (s.base i) x)^m ≤ (s.ε i)⁻¹ := by
    have one : 1 ≤ 1 + jnorm (m-1) (s.base i) x := le_add_of_nonneg_right (jnorm_nonneg ..)
    exact (pow_le_pow_right₀ one mj).trans
      ((pow_le_pow_left₀ (zero_le_one.trans one)
        (add_le_add_right (jnorm_mono sk) _) _).trans (basebound x hx))
  have jet := fun x hx =>
    (est ok.margin ok.period rfl reg reading e8 dr dρ lam16 hw low
      (ran.slab hx) (low x hx) (bx (ran.slab hx)) (b x (ran.slab hx))).2
  have pay : s.ε i ^ 8 * (A * (s.ε i)⁻¹) ≤ s.ε i ^ 6 := calc
    _ = s.ε i ^ 6 * (s.ε i * A) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((le_div_iff₀ hA).mp (by rwa [one_div]))
  have cost := mul_pos hA (inv_pos.mpr e0)

  have perturb : full s.J (m-1) (pert s i l w) ≤ s.ε i := calc
    _ ≤ A * (s.ε i)⁻¹ * (s.ε i ^ 8 + full s.J (m-1) w) :=
      full_tame hw ran cost.le e8.le (fun x hx => (jet x hx).1)
    _ ≤ A * (s.ε i)⁻¹ * (s.ε i ^ 8 + s.ε i ^ 8) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (prev.trans sm9) _) cost.le
    _ ≤ _ := by linarith only [pay, sm6, e0]

  have err : s.err i m (pert s i l w) w ≤ s.ε i ^ 20 +
      s.ε i ^ 6 * (s.ε i ^ 8 + full s.J m w) := by
    have defect := defect_regular base dom0
    have rem := remainder_regular base dom0 hw hp (reg.push hw) sol.dom
    have agree : EqOn (s.L i (pert s i l w) w) (s.defect i + remainder s i l w) (slab s.I) := by
      rw [L_with_pert]
      intro x hx
      rw [Pi.add_apply, Pi.add_apply, sol.equation x hx, zero_add, Pi.add_apply]
    rw [Plant.err, full_congr (fun x hx => agree.eventuallyEq_of_mem
      ((isOpen_slab s.isOpen_I).mem_nhds (ran.slab hx)))]
    refine (defect.full_add rem ran _).trans (add_le_add
      (full_le_bound ran.ne fun x hx => (jnorm_mono sk).trans (residual x (ran.slab hx))) ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right pay (add_nonneg e8.le (full_nonneg ..)))
    exact full_tame hw ran (mul_nonneg e8.le cost.le) e8.le
      (fun x hx => by rw [mul_assoc]; exact (jet x hx).2)

  have wave := step m ⟨hm, mj⟩ _ _ preg.1 hw perturb preg.2
  have input := ((hw.state s.isOpen_I (zero_mem_I ok.margin ok.period)).energy_mono mj).trans data
  have out := absorb e0 e1 sm6 sm9 sm14 (full_nonneg ..)
    (wave.trans (add_le_add_left input _)) err
  exact ⟨sol, lam, hp, out.1, out.1.trans sm9, low, preg.1, preg.2, perturb, out.2⟩

lemma upgrade_to [FiniteDimensional ℝ P] (ok : Batch H j K r C) (M : ℝ)
    (hm : 10 ≤ m) (mj : m ≤ j) :
    Uniform H j K M r C fun s i => ∀ l w,
      s.Solves i l w → |l| ≤ s.ε i ^ 20 → energy s.j (state w 0) ≤ s.ε i ^ 10 →
      full s.J 9 w ≤ 6 * s.ε i ^ 9 →
      Controlled s i m l w := by
  induction m, hm using Nat.le_induction with
  | base =>
      have h := upgrade ok M le_rfl mj
      rw [show 10 - 1 = 9 from rfl] at h
      exact h
  | succ m hm ih =>
    unfold Uniform
    filter_upwards [ih (Nat.le_of_succ_le mj), upgrade ok M (by omega) mj]
      with ε prev up s i h hj e t l w sol lam data low
    exact up s i h hj e t l w sol lam data (prev s i h hj e t l w sol lam data low).nine

/-! ## Frozen signal, low regularity existence -/

def zeroForce (W : Wave P Z) (p : P) := W.F ((p, 0), 0)

def zeroDom (W : Wave P Z) := {p : P | (p, 0) ∈ W.dom}

lemma open_zero (W : Wave P Z) : IsOpen (zeroDom W) :=
  W.open_dom.preimage (continuous_id.prodMk continuous_const)

lemma smooth_zero (W : Wave P Z) :
    ContDiffOn ℝ ∞ (zeroForce W) (zeroDom W) :=
  W.smooth_F.comp ((contDiffOn_id.prodMk contDiffOn_const).prodMk contDiffOn_const)
    (fun _ hp => ⟨hp, trivial⟩)

def center (W : Wave P Z) : Wave P Z where
  dom := W.dom ∩ (Prod.fst ⁻¹' zeroDom W)
  g := W.g
  F := fun z => W.F z - zeroForce W z.1.1
  open_dom := W.open_dom.inter ((open_zero W).preimage continuous_fst)
  smooth_g := W.smooth_g.mono inter_subset_left
  sliced := fun z hz => W.sliced z hz.1
  smooth_F := (W.smooth_F.mono (fun _ hz => ⟨hz.1.1, hz.2⟩)).sub
    ((smooth_zero W).comp (contDiffOn_fst.fst) (fun _ hz => hz.1.2))

lemma resid_param {W : Wave P Z} {p q : X → P} {x : X} (h : p x = q x) :
    W.resid p w x = W.resid q w x := by
  unfold Wave.resid Wave.metric
  rw [h]

/-- Input size condition for an individual cycle (looser than at launch). -/
public structure Start (s : Plant P) (i : ℕ) (d : State Z) (l : ℝ) : Prop where
  good : GoodState d
  data : energy s.j d ≤ s.ε i ^ 10
  lam : |l| ≤ s.ε i ^ 20

structure Low (s : Plant P) (i : ℕ) (A : ℝ) (w : X → Z) : Prop where
  reg : Regular s.I w
  bound : ∀ x ∈ slab s.I, jnorm 9 w x ≤ A * s.ε i ^ 10

def Satisfies (s : Plant P) (p : X → P) (w : X → Z) (x : X) : Prop :=
  (p x, w x) ∈ s.W.dom ∧ s.W.resid p w x = 0

lemma jtri {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : X → E} (hu : Regular s.I u) (hv : Regular s.I v)
    {x : X} (hx : x ∈ slab s.I) :
    jnorm m u x ≤ jnorm m (u-v) x + jnorm m v x := by
  nth_rw 1 [← sub_add_cancel u v]
  exact jnorm_add ((hu.sub hv).cd s.isOpen_I hx) (hv.cd s.isOpen_I hx)

lemma freeze [FiniteDimensional ℝ P] [WaveAPI]
    (ok : Batch H j K r C) (M : ℝ) {A : ℝ} (ha : 1 ≤ A) :
    ∃ B ≥ (1 : ℝ), Uniform H j K M r C fun s i => ∀ d l w,
      Start s i d l → s.Small (A * s.ε i ^ 10) l w →
      ∃ v, Low s i B v ∧ state v 0 = d ∧
        ∀ x ∈ slab s.I, Satisfies s (s.param i l w) v x := by
  have a0 := zero_lt_one.trans_le ha
  have order := ok.order
  have hK := ok.compact
  have dom := ok.dom
  have sub : K ⊆ zeroDom H.W := fun _ hp => dom _ hp
  have hr := ok.radius
  let M' := max 0 M
  have m0 : 0 ≤ M' := le_max_left ..
  have m' : M ≤ M' := le_max_right ..
  obtain ⟨ρ, hρ, D, hD, est⟩ := remainder_est hK (open_zero H.W) sub (smooth_zero H.W)
    24 (le_max_left 1 C)
  obtain ⟨σ, hσ, thick⟩ := hK.exists_cthickening_subset_open (open_zero H.W) sub
  let fee := 1 + D * (1+M')^25 * A
  let N := max fee emb
  have en : emb ≤ N := le_max_right ..
  have n0 := emb_pos.trans_le en
  obtain ⟨μ, hμ, R, _, solve⟩ := (center H.W).solve_small hK.cthickening
    (fun _ hp => ⟨⟨thick hp, thick hp⟩, sub_self _⟩)
    (1+M') (zero_mem_I ok.margin ok.period)
  refine ⟨max 1 (R*N), le_max_left .., ?_⟩
  have ten : 0 < (10:ℕ) := by decide
  unfold Uniform
  filter_upwards [eps_pos scales, eps_le scales,
    eps_times scales A ten hr, eps_times scales A ten hρ,
    eps_times scales (C*A) ten (half_pos hσ), eps_times scales (C*A) ten zero_lt_one,
    eps_times scales N ten hμ]
    with ε e0 e1 dr dρ dc dc1 size s i hH hj hε pass d l w start sm
  subst ε H j
  obtain ⟨bx, base24, _, defect, reg, read, _⟩ := pass
  have reading := reading_smaller read (by omega : 24 ≤ s.j)

  let p := s.param i l w
  let force := zeroForce s.W ∘ p
  have hp : Regular s.I p := reg.param (small_mono sm dr)
  have base : Regular s.I (s.base i) := reg.param (small_zero hr.le)
  have defect_reg := defect_regular base (fun _ hx => dom _ (bx hx))
  have e10 := pow_pos e0 10
  have dpos := mul_pos a0 e10
  have diff (x) (hx : x ∈ slab s.I) : jnorm 24 (p - s.base i) x ≤ C * (A * s.ε i ^ 10) :=
    param_diff ok.margin ok.period reading sm dr x hx
  rw [mul_assoc] at dc dc1
  have pk : MapsTo p (slab s.I) (Metric.cthickening σ K) := by
    intro x hx
    refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr
      ⟨_, bx hx, ?_⟩)
    rw [dist_eq_norm]
    exact ((norm_le_jnorm ..).trans (diff x hx)).trans_lt (dc.trans_lt (half_lt_self hσ))

  have hf : Regular s.I force :=
    hp.comp (fun _ hx => (smooth_zero _).contDiffAt
      ((open_zero _).mem_nhds (thick (pk hx))))
  have npos := mul_pos n0 e10
  have pslab : SmoothSlab 24 s.I p (1+M') :=
    ⟨hp.per, hp.smooth, by positivity, fun _ hx => hp.cd s.isOpen_I hx,
      fun x hx => (jtri hp base hx).trans (add_le_add ((diff x hx).trans dc1)
        ((base24 x hx).trans m'))⟩
  have fslab : SmoothSlab 24 s.I force (N * s.ε i ^ 10) := by
    refine ⟨hf.per, hf.smooth, npos.le, fun _ hx => hf.cd s.isOpen_I hx, fun x hx => ?_⟩
    have cx := (diff x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) dpos.le)
    have b : (1+jnorm 24 (s.base i) x)^25 ≤ (1+M')^25 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (jnorm_nonneg ..))
        (add_le_add_right ((base24 x hx).trans m') _) _
    have val := est.diff (hp.cd s.isOpen_I hx) (base.cd s.isOpen_I hx) (bx hx)
      b dpos dρ (le_refl 0) ((jnorm_mono (by decide : 24/2 ≤ 24)).trans cx)
      (by rwa [add_zero])
    rw [add_zero] at val
    have err := (jnorm_mono (by omega : 24 ≤ s.j)).trans
      ((defect x hx).trans (pow_le e0 e1 (by decide : 10 ≤ 20)))
    refine (jtri hf defect_reg hx).trans ((add_le_add val err).trans ?_)
    rw [← mul_assoc, add_comm, ← one_add_mul]
    exact mul_le_mul_of_nonneg_right (show fee ≤ N from le_max_left ..) e10.le

  have data (k : ℕ) (hk : 24+2 ≤ k) {f} (good : Reg f)
      (bound : spNorm k f ≤ energy s.j d) :
      SmoothData 24 (f : Y → Z) (N * s.ε i ^ 10) :=
    ⟨good.per, good.smooth, npos.le, fun _ _ => good.cd _,
      fun y _ => (good.jnorm_le y hk).trans
        ((mul_le_mul_of_nonneg_left (bound.trans start.data) emb_pos.le).trans
          (mul_le_mul_of_nonneg_right en e10.le))⟩

  obtain ⟨v, smooth, domv, disp, vel, eqn⟩ := solve size pk pslab fslab
    (data s.j (by omega) start.good.fst (fst_le_energy ..))
    (data (s.j-1) (by omega) start.good.snd (snd_le_energy ..))
  refine ⟨v, ⟨⟨smooth.per, smooth.smooth⟩, ?_⟩, Prod.ext disp vel,
    fun x hx => ⟨(domv x hx).1, ?_⟩⟩
  · intro x hx
    refine (jnorm_mono (by decide : 9 ≤ 10)).trans ((smooth.bound.bound x hx).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) e10.le
  · have e := eqn hx
    change wavePrincipal (s.W.metric p v x)⁻¹ v x -
      (s.W.F ((p x, v x), grad v x) - force x) = force x at e
    have eq := sub_eq_iff_eq_add.mp e
    rw [add_sub_cancel] at eq
    exact sub_eq_zero.mpr eq

lemma unique [FiniteDimensional ℝ P] [FinitePropagation]
    {I : Set ℝ} (conn : I.OrdConnected) (zero : 0 ∈ I) (sub : I ⊆ s.I)
    {p : X → P} (hp : Regular s.I p)
    (hw : Regular s.I w) (hv : ∀ x ∈ slab I, ContDiffAt ℝ 2 w' x)
    (sol : ∀ x ∈ slab I, Satisfies s p w x) (sol' : ∀ x ∈ slab I, Satisfies s p w' x)
    (data : state w 0 = state w' 0) :
    EqOn w w' (slab I) := by
  have h := Wave.slab_unique s.W conn zero
    (fun _ hx => (hp.cdAt s.isOpen_I (slab_mono sub hx)).of_le (by decide))
    (fun _ hx => (hw.cdAt s.isOpen_I (slab_mono sub hx)).of_le (by decide))
    hv (fun _ hx => (sol _ hx).1) (fun _ hx => (sol' _ hx).1)
    (hp.per.mono sub) (hw.per.mono sub)
    (fun _ hx => (sol _ hx).2.trans (sol' _ hx).2.symm)
    (congrArg Prod.fst data) (congrArg Prod.snd data)
  exact fun _ hx => (h _ hx).1

/-! ## Finite delay iteration -/

/-- Given agreement up to times n·o, the delay condition at `cap`
lets us advance by at least o. -/
def cap (s : Plant P) (n : ℕ) := min s.T (n * s.o)

lemma cap_mem (s : Plant P) (margin : 0 < s.o) (period : 4*s.o < s.T) (n : ℕ) :
    cap s n ∈ Icc 0 s.T :=
  ⟨le_min (by linarith only [period, margin])
    (mul_nonneg (Nat.cast_nonneg n) margin.le), min_le_left ..⟩

lemma advance (s : Plant P) (margin : 0 < s.o) {n : ℕ} {t : ℝ}
    (ht : t ∈ s.I) (ht' : t < (n+1 : ℕ)*s.o) :
    t < cap s n + 3*s.o := by
  rw [Nat.cast_add, Nat.cast_one] at ht'
  rcases le_total s.T (n*s.o) with h|h
  · rw [cap, min_eq_left h]
    linarith only [ht.2, margin]
  · rw [cap, min_eq_right h]
    linarith only [ht', margin]

lemma enough {o T : ℝ} (margin : 0 < o) (period : 4*o < T) :
    ∃ n > 0, Ioo (-2*o) (T+2*o) ⊆ Iio ((n : ℕ)*o) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((T+2*o) / o)
  have pos : 0 < (T+2*o) / o :=
    div_pos (by linarith only [period, margin]) margin
  exact ⟨n, Nat.cast_pos.mp (pos.trans hn),
    fun _ ht => ht.2.trans ((div_lt_iff₀ margin).mp hn)⟩

def Through (s : Plant P) (i n : ℕ) (d : State Z) (l : ℝ) (w : X → Z) : Prop :=
  0 < n → state w 0 = d ∧ ∀ x ∈ slab s.I, x 0 < n*s.o →
    Satisfies s (s.param i l w) w x

lemma iteration [FiniteDimensional ℝ P] [FinitePropagation]
    (margin : 0 < s.o) (period : 4*s.o < s.T)
    (reg : s.ParamRegular r i) (read : s.ReadingEst r k C i)
    (hw : s.Small r l w) (hv : s.Small r l w')
    {n : ℕ} {d : State Z} (old : Through s i n d l w)
    (data : state w' 0 = d)
    (sol : ∀ x ∈ slab s.I, Satisfies s (s.param i l w) w' x) :
    Through s i (n+1) d l w' := by
  have agree : EqOn w w' (slab (Ioo 0 (cap s n))) := by
    intro x hx
    obtain ⟨a, b⟩ := (show x 0 ∈ Ioo 0 (cap s n) from hx)
    obtain ⟨b1, b2⟩ := lt_min_iff.mp b
    have prod := a.trans b2
    have npos : 0 < n := Nat.cast_pos.mp (pos_of_mul_pos_left prod margin.le)
    let I := s.I ∩ Iio (n*s.o)
    have sub : I ⊆ s.I := inter_subset_left
    obtain ⟨disp, solves⟩ := old npos
    have eq : EqOn w w' (slab I) :=
      unique (ordConnected_Ioo.inter ordConnected_Iio)
        ⟨zero_mem_I margin period, prod⟩ sub (reg.param hw) hw.reg
        (fun _ hz => (hv.reg.cdAt s.isOpen_I hz.1).of_le (by decide))
        (fun _ hz => solves _ hz.1 hz.2) (fun _ hz => sol _ hz.1) (disp.trans data.symm)
    change x 0 < s.T at b1
    have xi : x 0 ∈ s.I :=
      ⟨by linarith only [margin, a], by linarith only [margin, b1]⟩
    exact eq (show x ∈ slab I from ⟨xi, b2⟩)
  have sig : ∀ x ∈ slab (Ioo 0 (cap s n)), jnorm 1 (w-w') x ≤ 0 := by
    intro x hx
    have germ : w-w' =ᶠ[𝓝 x] 0 :=
      ((isOpen_slab isOpen_Ioo).eventually_mem hx).mono fun _ hy => sub_eq_zero.mpr (agree hy)
    rw [jnorm_congr germ, jnorm_zero_fun]

  refine fun _ => ⟨data, fun x hx htime => ?_⟩
  have b := (read.delay hw hv _ (cap_mem s margin period n) 0 (by simp) sig).1 x hx
    (advance s margin hx htime)
  rw [mul_zero] at b
  have eq : s.param i l w x = s.param i l w' x :=
    sub_eq_zero.mp (norm_le_zero_iff.mp
      ((norm_le_jnorm k (s.param i l w - s.param i l w') x).trans b))
  constructor
  · rw [← eq]
    exact (sol x hx).1
  · rw [← resid_param eq]
    exact (sol x hx).2

lemma low_small (margin : 0 < s.o) {A : ℝ} (ha : 1 ≤ A) {d : State Z}
    (h : Low s i A w) (start : Start s i d l) (e0 : 0 < s.ε i) (e1 : s.ε i ≤ 1) :
    s.Small (A*s.ε i^10) l w :=
  ⟨h.reg, fun _ hx => (jnorm_mono (by decide : 1 ≤ 9)).trans
    (h.bound _ (slab_mono (s.J_sub margin) hx)),
    start.lam.trans ((pow_le e0 e1 (by decide : 10 ≤ 20)).trans
      (le_mul_of_one_le_left (pow_nonneg e0.le _) ha))⟩

variable [FiniteDimensional ℝ P] [WaveAPI] [FinitePropagation]

lemma low_through (ok : Batch H j K r C) (M : ℝ) (n : ℕ) :
    ∃ A ≥ 1, Uniform H j K M r C fun s i => ∀ d l, Start s i d l →
      ∃ w, Low s i A w ∧ Through s i n d l w := by
  unfold Uniform
  induction n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    filter_upwards [eps_pos scales] with ε e0 s i _ _ he _ d l _
    subst ε
    exact ⟨0, ⟨.zero, fun _ _ => jnorm_zero_fun.trans_le (by positivity)⟩,
      fun hn => (lt_irrefl _ hn).elim⟩
  | succ n ih =>
    obtain ⟨A, a, prev⟩ := ih
    obtain ⟨B, b, rhs⟩ := freeze ok M a
    have hr := ok.radius
    have ten : 0 < (10:ℕ) := by decide
    refine ⟨B, b, ?_⟩
    filter_upwards [prev, rhs, eps_pos scales, eps_le scales,
      eps_times scales A ten hr, eps_times scales B ten hr]
      with ε prev solve e0 e1 ar br s i hH hj hε pass d l start
    subst ε H j
    obtain ⟨w, low, old⟩ := prev s i rfl rfl rfl pass d l start
    have hw := low_small ok.margin a low start e0 e1
    obtain ⟨v, low', data, sol⟩ := solve s i rfl rfl rfl pass d l w start hw
    exact ⟨v, low', iteration ok.margin ok.period pass.regular pass.readings (small_mono hw ar)
      (small_mono (low_small ok.margin b low' start e0 e1) br) old data sol⟩

/-- Existence with estimates on a cycle. -/
public theorem cycle_uniform (ok : Batch H j K r C) (M : ℝ) :
    Uniform H j K M r C fun s i => ∀ d l, Start s i d l →
      ∃ w, Controlled s i s.j l w ∧ state w 0 = d := by
  obtain ⟨n, hn, time⟩ := enough ok.margin ok.period
  obtain ⟨A, _, through⟩ := low_through ok M n
  have order : 10 ≤ j := le_trans (by decide) ok.order
  unfold Uniform
  filter_upwards [through, upgrade_to ok M order le_rfl,
    eps_extra scales A (by norm_num : (0:ℝ) < 6) (by decide : 9 < 10)]
    with ε existence up small s i hH hj hε pass d l start
  subst ε H j
  obtain ⟨w, low, th⟩ := existence s i rfl rfl rfl pass d l start
  obtain ⟨data, sol⟩ := th hn
  have ran := s.range ok.margin ok.period
  exact ⟨w, up s i rfl rfl rfl pass l w ⟨low.reg, fun _ hx => (sol _ hx (time hx)).1,
    fun _ hx => (sol _ hx (time hx)).2⟩ start.lam (by rw [data]; exact start.data)
    (full_le_bound ran.ne fun _ hx => (low.bound _ (ran.slab hx)).trans small), data⟩

lemma cycle (ok : s.Sound) (short : s.OneCycle) :
    ∀ᶠ i in atTop, ∀ d l, Start s i d l →
      ∃ w, Controlled s i s.j l w ∧ state w 0 = d := by
  obtain ⟨r, hr, sensor⟩ := ok.sensor
  obtain ⟨C, hC, readings⟩ := sensor.estimates s.j
  obtain ⟨K, hK, dom, compact⟩ := ok.baseline.compact
  obtain ⟨M, low⟩ := ok.baseline.low
  have b : Batch s.toHardware s.j K r C :=
    ⟨ok.order, ok.margin, ok.period, hK, dom, hr, hC⟩
  filter_upwards [ok.scale.eventually (cycle_uniform b M), compact, low, ok.baseline.bound,
    ok.baseline.residual, sensor.regular, readings, short]
    with i run k l a r g c step
  exact run s i rfl rfl rfl ⟨k, l, a, r, g, c, step⟩

end

/-! ## Basic observations and stitching -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {s : Plant P} {r : ℝ} {i n : ℕ}

lemma late {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, ∀ i, n ≤ i → p i := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨m, fun n hn i hi => hm i (hn.trans hi)⟩

lemma tiny (ok : s.Sound) :
    ∀ᶠ i in atTop, ∀ l w, Controlled s i s.j l w → s.Small (s.ε i ^ 8) l w := by
  filter_upwards [eps_pos ok.scale, eps_le ok.scale] with i e0 e1 l w ctl
  have h : 1 ≤ s.j - 3 := by have := ok.order; omega
  exact ⟨ctl.sol.regular, fun _ hx => (jnorm_mono h).trans (ctl.jet _ hx),
    ctl.lam.trans (pow_le_pow_of_le_one e0.le e1 (by decide))⟩

lemma small (ok : s.Sound) (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ l w, Controlled s i s.j l w → s.Small r l w := by
  filter_upwards [tiny ok, (eps_pow ok.scale (by decide : 0 < 8)).eventually (ge_mem_nhds hr)]
    with i base e l w ctl
  exact small_mono (base l w ctl) e

public lemma glue_now [FiniteDimensional ℝ P] [FinitePropagation]
    (margin : 0 < s.o) (period : 4*s.o < s.T) {l l' u v}
    (hu : Controlled s i s.j l u) (hv : Controlled s (i+1) s.j l' v)
    (el : l' = l * s.gain i u) (reset : state v 0 = s.reset u)
    (seam : s.Matches i l u v) (zero : s.Matches i 0 0 0) :
    s.Join u v ∧ s.Join (pert s i l u) (pert s (i+1) l' v) := by
  subst l'
  let q := s.param (i+1) (l * s.gain i u) v
  let D := slab (Ioo (-s.o) s.o)
  let F (x : X) := x + tx s.T 0
  have left : MapsTo F D (slab s.I) := by
    intro x hx
    obtain ⟨a, b⟩ := (show x 0 ∈ Ioo (-s.o) s.o from hx)
    change x 0 + s.T ∈ s.I
    constructor <;> linarith only [margin, period, a, b]
  have right : D ⊆ slab s.I := slab_mono (Ioo_subset_Ioo
    (by linarith only [margin]) (by linarith only [margin, period]))
  have matchq : EqOn (s.param i l u ∘ F) q D := seam
  have mem (y : Y) : tx 0 y ∈ D :=
    ⟨neg_neg_of_pos margin, margin⟩
  have near (y : Y) : ∀ᶠ x in 𝓝 (tx 0 y), x ∈ D :=
    (isOpen_slab isOpen_Ioo).mem_nhds (mem y)
  have shift (z : Y) : F (tx 0 z) = tx s.T z := by
    unfold F; rw [← tx_add, zero_add, add_zero]
  have join : s.Join u v := by
    intro y hy
    let w := fun x => u (F x)
    have smooth : ContDiffAt ℝ 2 w (tx 0 y) :=
      (((hu.sol.regular.cdAt s.isOpen_I (left (mem y))).of_le (by decide)).comp _
        (contDiffAt_id.add contDiffAt_const))
    have du : (q (tx 0 y), w (tx 0 y)) ∈ s.W.dom := by
      rw [← matchq (mem y)]
      exact hu.sol.dom _ (left (mem y))
    refine Wave.local_unique s.W (p := q)
      ((hv.param.cdAt s.isOpen_I (right (mem y))).of_le (by decide))
      ((hv.sol.regular.cdAt s.isOpen_I (right (mem y))).of_le (by decide))
      smooth (hv.sol.dom _ (right (mem y))) du ?_ ?_ ?_
    · filter_upwards [near y] with x hx
      have zero : s.W.resid q w x = 0 :=
        (resid_param (matchq hx).symm).trans
          ((s.W.resid_translate _ u (tx s.T 0) x).trans (hu.sol.equation _ (left hx)))
      exact (hv.sol.equation _ (right hx)).trans zero.symm
    · rw [sp_tx]
      filter_upwards [hy] with z hz
      change (state v 0).1 z = u (F (tx 0 z))
      rw [reset, shift]
      change s.χ z • u (tx s.T z) = _
      rw [hz, one_smul]
    · rw [sp_tx]
      filter_upwards [hy] with z hz
      have eq : pd 0 w (tx 0 z) = pd 0 u (F (tx 0 z)) :=
        congrFun (grad_translate u _ (tx 0 z)) 0
      change (state v 0).2 z = pd 0 w (tx 0 z)
      rw [reset, eq, shift]
      change s.χ z • pd 0 u (tx s.T z) = _
      rw [hz, one_smul]

  unfold Matches at zero
  rw [zero_mul] at zero
  refine ⟨join, fun y hy => ?_⟩
  filter_upwards [near y, join y hy] with x hx hv
  have base : s.base i (F x) = s.base (i+1) x := zero hx
  change v x = u (F x) at hv
  have eq : s.param i l u (F x) = s.param (i+1) (l * s.gain i u) v x := matchq hx
  change _ = pert s i l u (F x)
  unfold pert Wave.metric a
  rw [hv, base, eq]

lemma glue [FiniteDimensional ℝ P] [FinitePropagation] (ok : s.Sound) :
    ∀ᶠ i in atTop, ∀ l l' u v, Controlled s i s.j l u → Controlled s (i+1) s.j l' v →
      l' = l * s.gain i u → state v 0 = s.reset u →
      s.Join u v ∧ s.Join (pert s i l u) (pert s (i+1) l' v) := by
  obtain ⟨r, hr, sensor⟩ := ok.sensor
  filter_upwards [sensor.seam, late (small ok hr)] with i seam sm l l' u v hu hv el reset
  subst l'
  have su : s.Small r 0 0 := small_zero hr.le
  have su' : s.Small r (0 * s.gain i 0) 0 := by rwa [zero_mul]
  exact glue_now ok.margin ok.period hu hv rfl reset
    (seam l u v (sm i le_rfl _ _ hu) (sm _ (Nat.le_succ i) _ _ hv)) (seam 0 0 0 su su')

/-! ## Restoring the input bound -/

lemma slow (ok : s.Sound) {b} (sched : s.Schedule b)
    (k : ℕ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ t in atTop, ∀ i ∈ Icc (b t) (t+1),
      s.ε i ^ k ≤ 2 * s.ε t ^ k ∧ c * s.ε t ^ k ≤ s.ε i ^ k := by
  have h : ContinuousAt (fun x : ℝ => x^k) 1 := continuousAt_id.pow k
  have mem : (1:ℝ)^k ∈ Ioo c 2 := by rw [one_pow]; exact ⟨hc, by norm_num⟩
  obtain ⟨δ, hd, pow⟩ := Metric.mem_nhds_iff.mp (h.eventually (isOpen_Ioo.mem_nhds mem))
  filter_upwards [eps_pos ok.scale, sched.slow (δ/2) (half_pos hd)] with t e0 near i hi
  have d : s.ε i / s.ε t ∈ Metric.ball 1 δ :=
    Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact (near i hi).trans_lt (half_lt_self hd))
  have p : (s.ε i / s.ε t)^k ∈ Ioo c 2 := pow d
  rw [div_pow] at p
  exact ⟨(div_le_iff₀ (pow_pos e0 k)).mp p.2.le, (le_div_iff₀ (pow_pos e0 k)).mp p.1.le⟩

/-- The start condition survives arbitrarily long. On a full block
this uses contraction. On any shorter block starting at launch, we
use stability and the tighter launch data. -/
lemma can_continue [FiniteDimensional ℝ P] [FinitePropagation]
    (ok : s.Sound) (stable : s.Stable) :
    ∀ᶠ t in atTop, ∀ n ≤ t, ∀ (l : ℕ → ℝ) (w : ℕ → X → Z),
      energy s.j (state (w n) 0) ≤ s.ε n ^ 20 →
      (∀ i ∈ Icc n t, Controlled s i s.j (l i) (w i) ∧
        energy s.j (state (w i) 0) ≤ s.ε i ^ 10) →
      (∀ i ∈ Ico n t, l (i+1) = l i * s.gain i (w i) ∧
        state (w (i+1)) 0 = s.reset (w i)) →
      Start s (t+1) (s.reset (w t)) (l t * s.gain t (w t)) := by
  obtain ⟨b, sched, blocks⟩ := stable.long
  obtain ⟨r, hr, sensor⟩ := ok.sensor
  obtain ⟨c, hc, decay⟩ := sensor.decay
  filter_upwards [sched.le, blocks, decay, eps_pos ok.scale, small ok hr,
    slow ok sched 10 (by norm_num : (3/4:ℝ) < 1),
    slow ok sched 13 hc, slow ok sched 20 hc,
    eps_extra ok.scale 2 (by norm_num : (0:ℝ) < 1/2) (by decide : 11 < 20),
    eps_extra ok.scale 2 (by norm_num : (0:ℝ) < 1/4) (by decide : 11 < 13),
    sched.late.eventually (late (glue ok))]
    with t bt block gain e0 sm slow10 slow13 slow20 start20 err13 stitch
      n nt l w initial ctl step
  have last := (ctl t ⟨nt, le_rfl⟩).1
  have next : t+1 ∈ Icc (b t) (t+1) := ⟨bt.trans (Nat.le_succ t), le_rfl⟩
  have lambda : |l t * s.gain t (w t)| ≤ s.ε (t+1) ^ 20 := by
    rw [abs_mul, mul_comm]
    have gc := gain _ (small_drop (sm _ _ last))
    exact (mul_le_mul gc last.lam (abs_nonneg _) ((abs_nonneg _).trans gc)).trans
      (slow20 _ next).2
  refine ⟨good_reset ok last.sol.regular, ?_, lambda⟩
  let k := max n (b t)
  have nk : n ≤ k := le_max_left ..
  have bk : b t ≤ k := le_max_right ..
  have kt : k ≤ t := max_le nt bt
  have kbt : k ∈ Icc (b t) (t+1) := ⟨bk, kt.trans (Nat.le_succ t)⟩

  have start : (if k = b t then s.ε t / 4 else 1) * energy s.j (state (w k) 0) ≤
      (1/2) * s.ε t ^ 11 := by
    split_ifs with h
    · refine (mul_le_mul_of_nonneg_left
        ((ctl k ⟨nk, kt⟩).2.trans (slow10 _ kbt).1) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    · have kn : k = n := (max_choice _ _).resolve_right h
      rw [one_mul, kn]
      exact initial.trans ((slow20 _ (kn ▸ kbt)).1.trans start20)

  refine le_trans ?_ (slow10 _ next).2
  refine le_of_mul_le_mul_left ?_ e0
  refine (block k ⟨bk, kt⟩ (fun i => pert s i (l i) (w i)) w
    (2 * s.ε t ^ 13) ?_ ?_ ?_).trans ((add_le_add start err13).trans (le_of_eq (by ring)))
  · intro i hi
    have good := (ctl i ⟨nk.trans hi.1, hi.2⟩).1
    exact ⟨good.reg, good.sol.regular, good.symm, good.perturbation, good.err.trans
      (slow13 _ ⟨bk.trans hi.1, hi.2.trans (Nat.le_succ t)⟩).1⟩
  · intro i hi hj
    exact (step i ⟨nk.trans hi.1, hj.2⟩).2
  · intro i hi
    have ni := nk.trans hi.1
    obtain ⟨lam, reset⟩ := step i ⟨ni, hi.2⟩
    exact (stitch i (bk.trans hi.1) _ _ _ _
      (ctl i ⟨ni, hi.2.le⟩).1 (ctl (i+1) ⟨ni.trans (Nat.le_succ i), hi.2⟩).1 lam reset).2

/-! ## Infinite trajectory -/

lemma high (ok : s.Sound) (stable : s.Stable) (u : Plant.Path)
    (path : ∀ᶠ i in atTop, Controlled s i s.j (u.lam i) (u.w i) ∧
      state (u.w (i+1)) 0 = s.reset (u.w i) ∧ s.Join (u.w i) (u.w (i+1)) ∧
      u.lam (i+1) = u.lam i * s.gain i (u.w i)) (k : ℕ) :
    ∃ d : ℕ, ∀ᶠ i in atTop, ∀ x ∈ slab s.J, jnorm k (u.w i) x ≤ (s.ε i ^ d)⁻¹ := by
  have poly (m) (hm : s.j ≤ m) : s.Poly (fun i => full s.J m (u.w i)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      refine ⟨0, ?_⟩
      filter_upwards [path, eps_pos ok.scale, eps_le ok.scale] with i p e0 e1
      rw [pow_zero, inv_one]
      exact p.1.bound.trans (pow_le_one₀ e0.le e1)
    | succ m hm ih =>
      refine stable.high _ (Nat.lt_succ_of_le hm) u ?_ ih
      filter_upwards [path] with i p
      obtain ⟨ctl, reset, join, upd⟩ := p
      exact ⟨ctl.sol, reset, join, upd, ctl.lam, ctl.bound⟩
  obtain ⟨d, bd⟩ := poly _ (le_max_left s.j (k+2))
  refine ⟨d+1, ?_⟩
  filter_upwards [path, bd, eps_pos ok.scale, eps_bound ok.scale (inv_pos.mpr emb_pos)]
    with i p b e0 eb x hx
  rw [pow_succ, mul_inv_rev]
  exact (p.1.sol.regular.jnorm_le (s.range ok.margin ok.period) hx (le_max_right ..)).trans
    (mul_le_mul ((le_inv_comm₀ emb_pos e0).mpr eb) b (full_nonneg ..) (by positivity))

lemma trajectory [FiniteDimensional ℝ P] [WaveAPI] [FinitePropagation]
    (ok : s.Sound) (stable : s.Stable) :
    ∀ᶠ n in atTop, ∀ z, ∃ u, s.Admits n z →
      s.Launched n z u ∧ ∀ i, n ≤ i → Controlled s i s.j (u.lam i) (u.w i) := by
  filter_upwards [late (can_continue ok stable), late (cycle ok stable.short), late (glue ok),
    eps_pos ok.scale, eps_le ok.scale] with n cont solve stitch e0 e1 z

  -- Choose potential solutions on each cycle.
  have choices (i) (d : Input) : ∃ w, n ≤ i → Start s i d.data d.lam →
      Controlled s i s.j d.lam w ∧ state w 0 = d.data := by
    by_cases h : n ≤ i ∧ Start s i d.data d.lam
    · obtain ⟨w, hw⟩ := solve i h.1 _ _ h.2
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose f usef using choices

  let step (i) (d : Input) : Input :=
    ⟨s.reset (f i d), d.lam * s.gain i (f i d)⟩
  obtain ⟨d, dn, next⟩ : ∃ d : ℕ → Input, d n = z ∧ ∀ i, n ≤ i → d (i+1) = step i (d i) := by
    let g := fun i a => if n ≤ i then step i a else z
    let d := Nat.rec (motive := fun _ => Input) z g
    have h (i) : d (i+1) = if n ≤ i then step i (d i) else z := rfl
    refine ⟨d, ?_, fun i hi => (h i).trans (ite_eq_left hi)⟩
    have early (i) (hi : i ≤ n) : d i = z := by
      cases i with
      | zero => exact rfl
      | succ i => exact (h i).trans (ite_eq_right (by omega))
    exact early n le_rfl

  let w i := f i (d i)
  let l i := (d i).lam
  refine ⟨⟨w, l⟩, fun adm => ?_⟩
  have upd (i) (hi : n ≤ i) : l (i+1) = l i * s.gain i (w i) :=
    congrArg Input.lam (next i hi)
  have seam (i) (hi : n ≤ i) : (d (i+1)).data = s.reset (w i) :=
    congrArg Input.data (next i hi)
  have start : Start s n (d n).data (d n).lam := by
    rw [dn]
    exact ⟨adm.good, adm.tiny.trans (pow_le_pow_of_le_one e0.le e1 (by decide)), adm.lam⟩
  have initial : state (w n) 0 = z.data :=
    (usef n _ le_rfl start).2.trans (congrArg Input.data dn)

  have all (i) (hi : n ≤ i) : Start s i (d i).data (d i).lam := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      rcases hi.eq_or_lt with eq|lt
      · subst i; exact start
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt lt)
      have nt := Nat.le_of_lt_succ lt
      have solved := fun j (a : n ≤ j) (b : j < t+1) =>
        usef j _ a (ih j b a)
      rw [next _ nt]
      refine cont t nt n nt l w (by rw [initial]; exact adm.tiny) ?_ ?_
      · rintro j ⟨a, b⟩
        have lt := Nat.lt_succ_of_le b
        obtain ⟨ctl, data⟩ := solved j a lt
        exact ⟨ctl, data.symm ▸ (ih j lt a).data⟩
      · rintro j ⟨a, b⟩
        exact ⟨upd j a, (solved (j+1) (a.trans (Nat.le_succ j))
          (Nat.succ_lt_succ b)).2.trans (seam j a)⟩

  have ctl (i) (hi : n ≤ i) : Controlled s i s.j (l i) (w i) :=
    (usef i _ hi (all i hi)).1
  have reset (i) (hi : n ≤ i) : state (w (i+1)) 0 = s.reset (w i) := by
    have le := hi.trans (Nat.le_succ i)
    exact (usef _ _ le (all _ le)).2.trans (seam i hi)
  have join (i) (hi : n ≤ i) : s.Join (w i) (w (i+1)) :=
    (stitch i hi _ _ _ _ (ctl i hi) (ctl _ (hi.trans (Nat.le_succ i)))
      (upd i hi) (reset i hi)).1
  refine ⟨⟨initial, congrArg Input.lam dn, fun i hi => (ctl i hi).sol,
    upd, fun i hi _ => reset i hi, join, fun i hi => (ctl i hi).lam,
    fun i hi => (ctl i hi).jet, high ok stable _ ?_⟩, ctl⟩
  filter_upwards [eventually_ge_atTop n] with i hi
  exact ⟨ctl i hi, reset i hi, join i hi, upd i hi⟩

/-! ## Continuity on a fixed cycle -/

section

variable {ι : Type} {l : Filter ι} {u : X → Z} {v : ι → X → Z} {x : X}

lemma tends_pd {m k : ℕ∞ω}
    (h : TendsCAt m l v u x) (le : k+1 ≤ m) (j : Fin 4) :
    TendsCAt k l (fun a => pd j (v a)) (pd j u) x :=
  (h.fderiv_right le).clm_apply
    (tendsCAt_fixed (c := (Pi.single j 1 : X)))

lemma tends_state {t : ℝ}
    (h : ∀ y, TendsCAt 2 l v u (tx t y)) :
    Tendsto (fun a => state (v a) t) l (𝓝 (state u t)) :=
  Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun y => (h y).tendsto_apply tendsto_const_nhds)
    (tendsto_pi_nhds.mpr fun y =>
      (tends_pd (k := 1) (h y) (by decide) 0).tendsto_apply tendsto_const_nhds)

lemma tends_resid {W : Wave P Z}
    {p : X → P} {q : ι → X → P} (dom : (p x, u x) ∈ W.dom)
    (hu : TendsCAt 2 l v u x)
    (hp : Tendsto (fun a => q a x) l (𝓝 (p x))) :
    Tendsto (fun a => W.resid (q a) (v a) x) l (𝓝 (W.resid p u x)) := by
  have first := tends_pd hu (by decide : (1 : ℕ∞ω)+1 ≤ 2)
  have base := hp.prodMk_nhds (hu.tendsto_apply tendsto_const_nhds)
  have gradlim : Tendsto (fun a => grad (v a) x) l (𝓝 (grad u x)) :=
    tendsto_pi_nhds.mpr fun j => (first j).tendsto_apply tendsto_const_nhds
  have gi := ((W.smooth_g.contDiffAt (W.open_dom.mem_nhds dom)).matrix_inv
    (W.sliced _ dom).det_ne)
  unfold Wave.resid wavePrincipal
  refine Tendsto.sub (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_) ?_
  · exact (((gi.matrix_elem j k).continuousAt.tendsto).comp base).smul
      ((tends_pd (k := 0) (first k) (by decide) j).tendsto_apply tendsto_const_nhds)
  · exact (W.smooth_F.contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds ⟨dom, trivial⟩)).continuousAt.tendsto.comp
        (base.prodMk_nhds gradlim)

lemma past {I : Set ℝ} (hI : IsOpen I)
    (hu : Regular I u) (hv : ∀ᶠ a in l, Regular I (v a))
    {t : ℝ} (sub : Icc 0 t ⊆ I) (conv : TendsCOn 2 l v u (slab (Icc 0 t)))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ a in l, ∀ x ∈ slab (Ioo 0 t), jnorm 1 (v a - u) x ≤ δ := by
  have time : TendsCOn 2 l v u (slabReps (Icc 0 t)) := fun _ hx => conv _ hx.1
  have bound := (time.tendsto_jnorm_sub (k := 1) (isCompact_slabReps isCompact_Icc)
    (by decide)).eventually (ge_mem_nhds hd)
  filter_upwards [hv, bound.curry] with a reg ha x hx
  have xc : x ∈ slab (Icc 0 t) := slab_mono Ioo_subset_Icc_self hx
  rw [← ((reg.sub hu).per_jnorm hI).reduce4 (slab_mono sub xc)]
  exact (ha.filter_mono (nhds_le_nhdsSet (reduce4_mem_slabReps xc))).self_of_nhds

end

lemma zero_int (ok : s.Sound) : 0 ∈ interior s.J := by
  rw [Plant.J, interior_Icc]
  constructor <;> linarith only [ok.margin, ok.period]

lemma end_int (ok : s.Sound) : s.T ∈ interior s.J := by
  rw [Plant.J, interior_Icc]
  constructor <;> linarith only [ok.margin, ok.period]

lemma sub_int (ok : s.Sound) : interior s.J ⊆ s.I :=
  interior_subset.trans (s.J_sub ok.margin)

lemma order2 (ok : s.Sound) : (2 : ℕ∞ω) ≤ ↑(s.j-20 : ℕ) := by
  have := ok.order
  exact_mod_cast (by omega : 2 ≤ s.j - 20)

/-- A closed range inside the wave domain; and delayed Lipschitz readings. -/
def Window (s : Plant P) (i : ℕ) : Prop :=
  ∃ K, IsClosed K ∧ K ⊆ s.W.dom ∧
    (∀ b w, Controlled s i s.j b w →
      ∀ x ∈ slab s.J, (s.param i b w x, w x) ∈ K) ∧
    ∃ r C, 0 < C ∧ s.ReadingEst r 0 C i ∧
      ∀ b w, Controlled s i s.j b w → s.Small r b w

lemma window (ok : s.Sound) : ∀ᶠ i in atTop, Window s i := by
  obtain ⟨K, hK, dom, base⟩ := ok.baseline.compact
  have sub : K ×ˢ {0} ⊆ s.W.dom := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    change x = 0 at hx
    subst x
    exact dom z hz
  obtain ⟨d, hd, thick⟩ :=
    (hK.prod isCompact_singleton).exists_cthickening_subset_open s.W.open_dom sub
  obtain ⟨r, hr, sensor⟩ := ok.sensor
  obtain ⟨C, hC, read⟩ := sensor.estimates 0
  have ev := eps_pow ok.scale (by decide : 0 < 8)
  filter_upwards [read, base, tiny ok, small ok hr, ev.eventually (ge_mem_nhds hr),
    ev.eventually (gt_mem_nhds hd), eps_times ok.scale C (by decide : 0 < 8) (half_pos hd)]
    with i reading bk sm sml er ed ec
  refine ⟨_, Metric.isClosed_cthickening, thick, ?_, r, C, hC, reading, sml⟩
  intro b w ctl x hx
  have xi := slab_mono (s.J_sub ok.margin) hx
  have tiny := sm b w ctl
  refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr
    ⟨(s.base i x, 0), ⟨bk xi, rfl⟩, ?_⟩)
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_eq_norm]
  constructor
  · have val := param_diff ok.margin ok.period reading tiny er x xi
    rw [jnorm_zero] at val
    exact (val.trans ec).trans_lt (half_lt_self hd)
  · exact ((norm_le_jnorm ..).trans (tiny.jet _ hx)).trans_lt ed

section

variable {ι : Type} {l : Filter ι} {b : ℝ} {u : X → Z}
  {c : ι → ℝ} {v : ι → X → Z}

/-- Treating signals as frozen parameters on a subinterval. A limit
solves the wave equation with limiting signal; thus uniqueness
identifies it there. We use ultrafilter compactness. -/
lemma frozen_limit [FiniteDimensional ℝ P] [FinitePropagation]
    (ok : s.Sound) (win : Window s i)
    (hu : Controlled s i s.j b u)
    (hv : ∀ᶠ a in l, Controlled s i s.j (c a) (v a))
    (data : Tendsto (fun a => state (v a) 0) l (𝓝 (state u 0)))
    {I : Set ℝ} (openI : IsOpen I) (conn : I.OrdConnected) (zero : 0 ∈ I)
    (sub : I ⊆ interior s.J)
    (param : ∀ x ∈ slab I,
      Tendsto (fun a => s.param i (c a) (v a) x) l (𝓝 (s.param i b u x))) :
    TendsCOn (s.j-20 : ℕ) l v u (slab I) := by
  obtain ⟨K, hK, dom, range, _⟩ := win
  have sub' := sub.trans (sub_int ok)
  intro x hx
  rcases l.eq_or_neBot with rfl|ne
  · have cd := hu.sol.regular.cd s.isOpen_I (slab_mono sub' hx) (m := s.j-20)
    have h : TendsCAt (s.j-20 : ℕ) (⊥ : Filter ι) (fun _ => u) u x := cd.tendsCAt
    exact h.congr (by simp) (Eventually.of_forall fun _ => rfl)
  refine TendsCAt.of_ultrafilter ?_
  intro p hp

  let w (y : X) := limUnder (p : Filter ι) (fun a => v a y)
  have lim : TendsCOn (s.j-20 : ℕ) p v w (slab I) := by
    intro y hy
    refine TendsCAt.ascoli (B := s.ε i ^ 8) ?_
    filter_upwards [tendsto_fst.eventually (hv.filter_mono hp),
      tendsto_snd.eventually ((isOpen_slab openI).eventually_mem hy)]
      with z good hz
    have le : s.j-20+1 ≤ s.j-3 := by have := ok.order; omega
    exact ⟨good.sol.regular.cd_succ s.isOpen_I (slab_mono sub' hz),
      (jnorm_mono le).trans (good.jet _ (slab_mono (sub.trans interior_subset) hz))⟩
  have low (y) (hy : y ∈ slab I) : TendsCAt 2 p v w y :=
    (lim y hy).of_le (order2 ok)

  have satisfies (y) (hy : y ∈ slab I) :
      Satisfies s (s.param i b u) w y := by
    have value := (low y hy).tendsto_apply tendsto_const_nhds
    have q := (param y hy).mono_left hp
    have dw := dom (hK.mem_of_tendsto (q.prodMk_nhds value)
      ((hv.filter_mono hp).mono fun _ good =>
        range _ _ good y (slab_mono (sub.trans interior_subset) hy)))
    refine ⟨dw, ?_⟩
    have res := tends_resid (q := fun a => s.param i (c a) (v a)) dw (low y hy) q
    exact tendsto_nhds_unique res (tendsto_const_nhds.congr'
      ((hv.filter_mono hp).mono fun _ good => (good.sol.equation _ (slab_mono sub' hy)).symm))

  have equal : EqOn u w (slab I) :=
    unique conn zero sub' hu.param hu.sol.regular (fun y hy => (low y hy).contDiffAt)
      (fun _ hy => ⟨hu.sol.dom _ (slab_mono sub' hy), hu.sol.equation _ (slab_mono sub' hy)⟩)
      satisfies (tendsto_nhds_unique (data.mono_left hp) (tends_state (fun _ => low _ zero)))
  exact (lim x hx).congr (Eventually.of_forall fun _ => rfl)
    (equal.symm.eventuallyEq_of_mem ((isOpen_slab openI).mem_nhds hx))

def Read (l : Filter ι) (u : X → Z) (v : ι → X → Z) (t : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∀ᶠ a in l, ∀ x ∈ slab (Ioo 0 t), jnorm 1 (v a - u) x ≤ δ

lemma signals (win : Window s i)
    (hu : Controlled s i s.j b u)
    (hv : ∀ᶠ a in l, Controlled s i s.j (c a) (v a))
    (lam : Tendsto c l (𝓝 b))
    {t : ℝ} (ht : t ∈ Icc 0 s.T) (read : Read l u v t) :
    (∀ x ∈ slab s.I, x 0 < t + 3*s.o →
      Tendsto (fun a => s.param i (c a) (v a) x) l (𝓝 (s.param i b u x))) ∧
    (t = s.T → Tendsto (fun a => s.gain i (v a)) l (𝓝 (s.gain i u))) := by
  obtain ⟨_, _, _, _, r, C, hC, est, sm⟩ := win
  have near (δ : ℝ) (hd : 0 < δ) : ∀ᶠ a in l,
      (∀ x ∈ slab s.I, x 0 < t + 3*s.o →
        dist (s.param i (c a) (v a) x) (s.param i b u x) < δ) ∧
      (t = s.T → dist (s.gain i (v a)) (s.gain i u) < δ) := by
    have pos : 0 < δ/2/C := by positivity
    have lt : C * (δ/2/C) < δ := by
      rw [mul_comm, div_mul_cancel₀ _ hC.ne']
      exact half_lt_self hd
    filter_upwards [hv, Metric.tendsto_nhds.mp lam _ pos, read _ pos] with a good lc diff
    rw [Real.dist_eq] at lc
    obtain ⟨bound, gain⟩ := est.delay (sm _ _ good) (sm _ _ hu) t ht _ lc.le diff
    refine ⟨fun x hx xt => ?_, fun eq => ?_⟩
    · rw [dist_eq_norm]
      have val := bound x hx xt
      rw [jnorm_zero] at val
      exact val.trans_lt lt
    · rw [Real.dist_eq]
      exact (gain eq).trans_lt lt
  exact ⟨fun x hx xt => Metric.tendsto_nhds.mpr fun δ hd =>
      (near δ hd).mono fun _ h => h.1 x hx xt,
    fun eq => Metric.tendsto_nhds.mpr fun δ hd => (near δ hd).mono fun _ h => h.2 eq⟩

lemma limit [FiniteDimensional ℝ P] [FinitePropagation]
    (ok : s.Sound) (win : Window s i)
    (hu : Controlled s i s.j b u)
    (hv : ∀ᶠ a in l, Controlled s i s.j (c a) (v a))
    (lam : Tendsto c l (𝓝 b))
    (data : Tendsto (fun a => state (v a) 0) l (𝓝 (state u 0))) :
    TendsCOn (s.j-20 : ℕ) l v u (slab (interior s.J)) ∧
    Tendsto (fun a => s.gain i (v a)) l (𝓝 (s.gain i u)) := by
  have conn : (interior s.J).OrdConnected := by rw [Plant.J, interior_Icc]; exact ordConnected_Ioo
  have tpos : 0 ≤ s.T := by linarith only [ok.margin, ok.period]
  have read (k : ℕ) : Read l u v (cap s k) := by
    induction k with
    | zero =>
      have eq : cap s 0 = 0 := by
        rw [cap, Nat.cast_zero, zero_mul, min_eq_right tpos]
      rw [eq]
      exact fun _ _ => Eventually.of_forall fun _ x hx =>
        False.elim ((lt_asymm (show 0 < x 0 from hx.1)) hx.2)
    | succ k ih =>
      have conv := (signals win hu hv lam (cap_mem s ok.margin ok.period k) ih).1
      have cap0 := (cap_mem s ok.margin ok.period k).1
      let I := interior s.J ∩ Iio (cap s k + 3*s.o)
      have zero : 0 ∈ I :=
        ⟨zero_int ok, show 0 < cap s k + 3*s.o by linarith only [cap0, ok.margin]⟩
      have tend : TendsCOn (s.j-20 : ℕ) l v u (slab I) :=
        frozen_limit ok win hu hv data (isOpen_interior.inter isOpen_Iio)
          (conn.inter ordConnected_Iio) zero inter_subset_left
          (fun _ hx => conv _ (sub_int ok hx.1) hx.2)
      have sub : Icc 0 (cap s (k+1)) ⊆ I := by
        intro t ht
        obtain ⟨a, b⟩ := le_min_iff.mp ht.2
        refine ⟨?_, show t < min s.T (k*s.o) + 3*s.o from ?_⟩
        · rw [Plant.J, interior_Icc]
          constructor <;> linarith only [a, ht.1, ok.margin]
        · rw [Nat.cast_add, Nat.cast_one] at b
          rw [← sub_lt_iff_lt_add, lt_min_iff]
          constructor <;> linarith only [a, b, ok.margin]
      exact fun _ hd =>
        past s.isOpen_I hu.sol.regular (hv.mono fun _ h => h.sol.regular)
          (fun _ ht => sub_int ok (sub ht).1)
          (fun _ hx => (tend _ (slab_mono sub hx)).of_le (order2 ok)) hd
  obtain ⟨k, _, bound⟩ := enough ok.margin ok.period
  have eq : cap s k = s.T := min_eq_left (le_of_lt (bound (end_mem_I ok)))
  have rd := read k
  rw [eq] at rd
  obtain ⟨param, gain⟩ := signals win hu hv lam ⟨tpos, le_rfl⟩ rd
  refine ⟨frozen_limit ok win hu hv data isOpen_interior conn (zero_int ok) subset_rfl ?_,
    gain rfl⟩
  intro x hx
  have xi : x 0 ∈ s.I := sub_int ok hx
  exact param x xi (by linarith only [xi.2, ok.margin])

lemma tends_reset (ok : s.Sound)
    (conv : TendsCOn (s.j-20 : ℕ) l v u (slab (interior s.J))) :
    Tendsto (fun a => s.reset (v a)) l (𝓝 (s.reset u)) := by
  have cont : Continuous (cut (E := Z) s.χ) := by
    refine Continuous.prodMk (continuous_pi ?_) (continuous_pi ?_)
    · exact fun y => continuous_const.smul ((continuous_apply y).comp continuous_fst)
    · exact fun y => continuous_const.smul ((continuous_apply y).comp continuous_snd)
  exact (cont.tendsto _).comp (tends_state
    (fun _ => (conv _ (end_int ok)).of_le (order2 ok)))

end

/-! ## Putting it together -/

lemma launch [FiniteDimensional ℝ P] [WaveAPI] [FinitePropagation]
    (ok : s.Sound) (stable : s.Stable) :
    ∀ᶠ n in atTop, ∃ run, s.Solver n run := by
  filter_upwards [trajectory ok stable, late (window ok)] with n solve win
  choose run spec using solve
  refine ⟨run, fun z h => (spec z h).1, ?_⟩
  intro ι l z y hy hz data lam
  have good := hz.mono fun _ h => spec _ h
  obtain ⟨fixed, ctl⟩ := spec y hy
  have current (i) (hi : n ≤ i) :
      Tendsto (fun a => (run (z a)).lam i) l (𝓝 ((run y).lam i)) ∧
      Tendsto (fun a => state ((run (z a)).w i) 0) l (𝓝 (state ((run y).w i) 0)) := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [fixed.lam, fixed.data]
      exact ⟨lam.congr' (good.mono fun _ h => h.1.lam.symm),
        data.congr' (good.mono fun _ h => h.1.data.symm)⟩
    | succ i hi ih =>
      have hv := good.mono fun _ h => h.2 i hi
      obtain ⟨conv, gain⟩ := limit ok (win i hi) (ctl i hi) hv ih.1 ih.2
      have hj : i+1 ∈ Ici n := hi.trans (Nat.le_succ i)
      rw [fixed.update i hi, fixed.reset i hi hj]
      exact ⟨(ih.1.mul gain).congr' (good.mono fun _ h => (h.1.update i hi).symm),
        (tends_reset ok conv).congr' (good.mono fun _ h => (h.1.reset i hi hj).symm)⟩
  intro i hi
  obtain ⟨c, d⟩ := current i hi
  exact ⟨c, (limit ok (win i hi) (ctl i hi) (good.mono fun _ h => h.2 i hi) c d).1⟩

public theorem makePlantAPI [WaveAPI] [FinitePropagation] : PlantAPI :=
  ⟨fun _ => launch⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Nonlinear.makePlantAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Nonlinear
