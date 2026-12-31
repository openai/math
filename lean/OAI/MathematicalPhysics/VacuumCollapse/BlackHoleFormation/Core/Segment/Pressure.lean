module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment.Plan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.VICoreSegmentCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet

/-!
# The difference residual

Two controlled solutions at the same cycle, compared at the lower order.
Take the linearized operator with the actual principal coefficient of
the first solution. On the difference, we bound its error by a small factor
times a coarse distance (including scalar weight) plus a small factor times
the full energy norm of the difference.

To handle the principal term: both calls to the residual jet function will
use the Hessian of the *second* solution. Thus there is no need to estimate
a difference of Hessians. Apply a crossed Taylor estimate.

Main result: `pressure`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set SmoothBranching.PDE SmoothBranching.Interior SmoothBranching.Interior.Nonlinear
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "X" => V 4
local notation "Z" => V 10
local notation "Field" => X → Z

open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix
open SmoothBranching.WJ
open SmoothBranching.Interior.Console (Hit Secant)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Secant for the residual function -/

abbrev Args (P : Type) := ((P × Z) × (Fin 4 → Z)) × Hess Z

def force (W : Wave P Z) (u : Args P) : Z :=
  W.F u.1 - boxJetL Z (W.g u.1.1)⁻¹ u.2

def baseImage (K : Set P) : Set (Args P) :=
  (fun p => (((p, 0), 0), 0)) '' K

lemma force_cd (W : Wave P Z) {x : Args P} (hx : x.1.1 ∈ W.dom) :
    ContDiffAt ℝ ∞ (force W) x := by
  have g := (W.smooth_g.matrix_inv (fun _ hz => (W.sliced _ hz).det_ne)).contDiffAt
    (W.open_dom.mem_nhds hx)
  have f := W.smooth_F.contDiffAt
    ((W.open_dom.prod isOpen_univ).mem_nhds (x := x.1) ⟨hx, trivial⟩)
  have g' : ContDiffAt ℝ ∞ (fun y => (W.g y.1.1)⁻¹) x :=
    g.comp (f := fun y => y.1.1) x contDiffAt_fst.fst
  unfold force
  have b := ((boxJetL Z).contDiff.contDiffAt.comp x g').clm_apply contDiffAt_snd
  exact (f.comp x contDiffAt_fst).sub b

lemma force_secant [FiniteDimensional ℝ P]
    (W : Wave P Z) {K : Set P} (hc : IsCompact K) (dom : ∀ z ∈ K, (z, 0) ∈ W.dom)
    (k : ℕ) :
    ∃ C > 0, ∃ ρ > 0, Secant k (baseImage K) (force W) C ρ := by
  have he : IsCompact (baseImage K) :=
    hc.image (((continuous_id.prodMk continuous_const).prodMk continuous_const).prodMk
      continuous_const)
  apply Console.exists_secant he (W.open_dom.preimage continuous_fst.fst) _ _ k
  · rintro _ ⟨_, hx, rfl⟩
    exact dom _ hx
  · exact fun _ hx => (force_cd W hx).contDiffWithinAt

lemma along {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E × F → Z} {f : E → Z} (eq : ∀ y, g (y, 0) = f y)
    {x} (h : ContDiffAt ℝ ∞ g (x, 0)) (d) :
    fderiv ℝ g (x, 0) (d, 0) = fderiv ℝ f x d := by
  let L : E →L[ℝ] E × F := (ContinuousLinearMap.id ℝ E).prod 0
  have h' : DifferentiableAt ℝ g (L x) := h.differentiableAt (by decide)
  rw [← show g ∘ L = f from funext eq, (h'.hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  rfl

variable {K : Set P} {k : ℕ}

section
variable {s : Plant P} {i : ℕ} {l m : ℝ} {w v : Field} {x : X}

lemma identity (hw : s.Solves i l w) (hv : s.Solves i m v)
    (hx : x ∈ slab s.I) (hx₀ : (s.base i x, 0) ∈ s.W.dom) :
    s.L i (pert s i l w) (w-v) x =
      force s.W (((s.param i l w x, w x), grad w x), grad (grad v) x) -
      force s.W (((s.param i m v x, v x), grad v x), grad (grad v) x) -
      fderiv ℝ (force s.W) (((s.base i x, 0), 0), 0)
        (((s.push i (w-v) x, (w-v) x), grad (w-v) x), 0) := by
  have eq (y) : force s.W (y, 0) = s.W.F y := by simp [force]
  have cdw : ContDiffAt ℝ 2 w x := (hw.regular.cdAt s.isOpen_I hx).of_le (by decide)
  have cdv : ContDiffAt ℝ 2 v x := (hv.regular.cdAt s.isOpen_I hx).of_le (by decide)
  rw [along eq (force_cd s.W hx₀), Plant.L]
  congr 1
  have ew := sub_eq_zero.mp (hw.equation x hx)
  have ev := sub_eq_zero.mp (hv.equation x hx)
  rw [pert, add_sub_cancel, ← hess_grad cdv, force, force]
  let a := (s.W.metric (s.param i l w) w x)⁻¹
  let b := (s.W.metric (s.param i m v) v x)⁻¹
  change wavePrincipal a (fun y => w y - v y) x =
    _ - wavePrincipal a v x - (_ - wavePrincipal b v x)
  rw [wavePrincipal_sub a cdw cdv, ew, ev, sub_self, sub_zero]

/-! ### Pointwise estimate -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ingredients for the secant estimate. -/
structure Pack (k : ℕ) (x : X) (A η δ σ : ℝ) (a u v z : X → E) : Prop where
  base : Hit k x a A
  one : Hit k x (u-a) η
  two : Hit k x (v-a) η
  diff : Hit k x (u-v) δ
  err : Hit k x (u-v-z) σ

lemma Pack.extend {A η δ σ} {a u v z : X → E} {p q r : X → F}
    (h : Pack k x A η δ σ a u v z)
    (hp : Hit k x p η) (hq : Hit k x q η) (hr : Hit k x r δ)
    (he : p - q =ᶠ[𝓝 x] r) :
    Pack k x A η δ σ (fun y => (a y, 0)) (fun y => (u y, p y))
        (fun y => (v y, q y)) (fun y => (z y, r y)) := by
  have e : p-q-r =ᶠ[𝓝 x] 0 := he.mono fun _ hy => sub_eq_zero.mpr hy
  have p' : Hit k x (p-0) η := by rwa [sub_zero]
  have q' : Hit k x (q-0) η := by rwa [sub_zero]
  exact ⟨h.base.pair (.zero h.base.nonneg), h.one.pair p', h.two.pair q',
    h.diff.pair (hr.congr he), h.err.pair ((Hit.zero h.err.nonneg).congr e)⟩

lemma lower {p : X → E} {b} (h : Hit (k+1) x p b) : Hit k x (grad p) b := by
  have cd : ContDiffAt ℝ (k+1) p x := by simpa using h.1
  exact ⟨cd.grad le_rfl, (jnorm_grad cd).trans h.2⟩
end

lemma point {A η δ σ C ρ}
    (dom : ∀ y ∈ slab s.I, (s.base i y, 0) ∈ s.W.dom)
    (sec : Secant k (baseImage K) (force s.W) C ρ)
    (hw : s.Solves i l w) (hv : s.Solves i m v)
    (hx : x ∈ slab s.I) (hxk : s.base i x ∈ K) (small : η ≤ ρ)
    (h : Pack k x A η δ σ (s.base i) (s.param i l w) (s.param i m v) (s.push i (w-v)))
    (w' : Hit (k+2) x w η) (v' : Hit (k+2) x v η) (z' : Hit (k+1) x (w-v) δ) :
    jnorm k (s.L i (pert s i l w) (w-v)) x ≤
      C * (1 + A)^k * (η * δ + σ) := by
  have near := (isOpen_slab s.isOpen_I).mem_nhds hx
  have gz : grad w - grad v =ᶠ[𝓝 x] grad (w-v) := by
    filter_upwards [near] with y hy
    have e : grad ((w-v)+v) y = grad (w-v) y + grad v y :=
      grad_add ((hw.regular.sub hv.regular).diff s.isOpen_I hy) (hv.regular.diff s.isOpen_I hy)
    rw [sub_add_cancel] at e
    exact sub_eq_of_eq_add e
  have a := Nat.le_succ k
  have b : k ≤ k+2 := Nat.le_add_right ..
  have h₁ := h.extend (w'.of_le b) (v'.of_le b) (z'.of_le a) (EventuallyEq.refl ..)
  have h₂ := h₁.extend ((lower w').of_le a) ((lower v').of_le a) (lower z') gz
  have j := lower (lower v')
  have p := h₂.extend j j (.zero z'.nonneg) (by rw [sub_self])
  have est := sec (by exact ⟨_, hxk, rfl⟩) p.base small p.one p.two p.diff p.err
  exact (est.congr (Eventually.mono near (fun y hy => identity hw hv hy (dom y hy)))).2

end

/-! ### Uniform estimate -/

/-- One-cycle error in differences, with one factor of smallness to spare.
Here `δ` covers coarse distance on the slab and scalar weight. -/
public structure Pressure (s : Plant P) (i k : ℕ) (C : ℝ) : Prop where
  gain {l w} : Controlled s i s.j l w → |s.gain i w| ≤ rate s
  compare {l m w v δ} : Controlled s i s.j l w → Controlled s i s.j m v →
    0 ≤ δ → (∀ x ∈ slab s.J, jnorm 1 (w-v) x ≤ δ) → |l-m| ≤ s.ε i ^ 8 * δ →
    |s.gain i w - s.gain i v| ≤ C*δ ∧
      s.err i k (pert s i l w) (w-v) ≤ s.ε i ^ 6 * (δ + full s.J k (w-v))

lemma coeff {L A B N ε δ : ℝ} (lp : 0 < L) (bp : 0 < B) (np : 0 < N)
    (ep : 0 < ε) (hp : 0 ≤ δ)
    (sm : L * (B^2 + N) * ε ≤ 1) (hu : A ≤ ε⁻¹) :
    L * A * (B*ε^8 * (B*δ) + N*ε^8*δ) ≤ ε^6*δ := by
  calc
    _ ≤ L * ε⁻¹ * (B*ε^8 * (B*δ) + N*ε^8*δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu lp.le) (by positivity)
    _ = ε⁻¹ * ε * (L * (B^2 + N) * ε) * (ε^6*δ) := by ring
    _ ≤ _ := by
      rw [inv_mul_cancel₀ ep.ne', one_mul]
      exact mul_le_of_le_one_left (by positivity) sm

public lemma tiny {f : ℝ → ℝ} {r} (hf : ContinuousAt f 0) (hr : f 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ r :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hr)

public theorem pressure [FiniteDimensional ℝ P]
    {H : Hardware P} {j : ℕ} {r C N : ℝ} (ok : Batch H j K r C)
    (M : ℝ) (hk : 10 ≤ k) (gap : k + 20 ≤ j) (np : 0 < N) :
    Uniform H j K M r C fun s i => Feedback s i r N → Pressure s i k C := by
  obtain ⟨L, lp, ρ, hp, sec⟩ := force_secant H.W ok.compact ok.dom (k-1)
  let B := max 1 C
  have bc : C ≤ B := le_max_right ..
  have b1 : 1 ≤ B := le_max_left ..
  have bp := zero_lt_one.trans_le b1
  unfold Uniform
  filter_upwards [self_mem_nhdsWithin, tiny continuousAt_id (show (0 : ℝ) < 1 from zero_lt_one),
    tiny (f := fun e => 2*e^8) (r := r) (by fun_prop) (by simpa using ok.radius),
    tiny (f := fun e => B*e^8) (r := ρ) (by fun_prop) (by simpa using hp),
    tiny (f := fun e => L * (B^2 + N) * e) (r := 1) (by fun_prop) (by simp)]
    with ε (ep : 0 < ε) (e1 : ε ≤ 1) dr' rho sm s i hH hj hε test feed
  subst H j ε

  let d := s.ε i ^ 8
  have dp : 0 < d := pow_pos ep _
  have d1 : d ≤ 1 := pow_le_one₀ ep.le e1
  have dr : d ≤ r := (le_mul_of_one_le_left dp.le (by norm_num : (1:ℝ) ≤ 2)).trans dr'
  have small {l w} (hw : Controlled s i s.j l w) : s.Small d l w :=
    ⟨hw.sol.regular, fun _ hx => (jnorm_mono (by omega : 1 ≤ s.j-3)).trans (hw.jet _ hx),
      hw.lam.trans (pow_le_pow_of_le_one ep.le e1 (by decide))⟩
  refine ⟨fun hw => feed.gain (small_drop (small_mono (small hw) dr)), ?_⟩
  intro l m w v δ hw hv pos diff lam
  have w' := small_mono (small hw) dr
  have v' := small_mono (small hv) dr
  have hz := hw.sol.regular.sub hv.sol.regular
  have coarse := lam.trans (mul_le_of_le_one_left pos d1)
  have ho := ok.margin
  have ran := s.range ho ok.period
  constructor
  · have past : Ioo 0 s.T ⊆ s.J := Ioo_subset_Icc_self.trans (Icc_subset_Icc
      (neg_nonpos.mpr ho.le) (le_add_of_nonneg_right ho.le))
    have t := (mul_pos (by norm_num) ho).trans ok.period
    exact (test.readings.delay w' v' s.T ⟨t.le, le_rfl⟩ δ coarse
      (fun _ hx => diff _ (slab_mono past hx))).2 rfl

  -- Reduce to pointwise: the L² norm needs to cover (jnorm k) on the difference.
  have ep6 : 0 ≤ s.ε i ^ 6 := pow_nonneg ep.le _
  suffices pointwise : ∀ x ∈ slab s.J,
      jnorm (k-1) (s.L i (pert s i l w) (w-v)) x ≤ s.ε i ^ 6 * (δ + jnorm k (w-v) x) from
    full_le ran.ne (fun _ ht =>
      atNorm_le_of (((vol_const pos).ladd (hz.full_ball ran ht k)).lcmul ep6)
        (fun _ => pointwise _ ht))
  intro x hx
  have hx' := ran.slab hx

  -- Allow positive slack D.
  apply ge_of_tendsto (x := 𝓝[>] (δ + jnorm k (w-v) x))
    (tendsto_const_nhds.mul nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with D (hD : _ < D)
  have dj := (le_add_of_nonneg_right (jnorm_nonneg ..)).trans_lt hD
  have Dp := pos.trans_lt dj

  -- Prepare the parameter pack.
  let A := jnorm s.j (s.base i) x
  have kj : k-1 ≤ s.j := by omega
  have hit {u : X → P} {b} (hu : Regular s.I u) (h : jnorm s.j u x ≤ b) :
      Hit (k-1) x u b :=
    ⟨hu.cd s.isOpen_I hx', (jnorm_mono kj).trans h⟩
  have base : Regular s.I (s.base i) := test.regular.param (small_zero ok.radius.le)
  have close {l w} (h : Controlled s i s.j l w) :
      Hit (k-1) x (s.param i l w - s.base i) (B*d) :=
    hit (h.param.sub base) ((param_diff ho ok.period test.readings (small h) dr x hx').trans
      (mul_le_mul_of_nonneg_right bc dp.le))
  have reg := hw.param.sub hv.param
  have pack : Pack (k-1) x A (B*d) (B*D) (N*d*D) (s.base i)
      (s.param i l w) (s.param i m v) (s.push i (w-v)) :=
    ⟨hit base le_rfl, close hw, close hv,
      hit reg ((delay_end ho ok.period test.readings w' v' coarse diff x hx').trans
        (mul_le_mul bc dj.le pos bp.le)),
      hit (reg.sub (test.regular.push hz)) (feed.cross (small hw) (small hv) dp dr' Dp
        (fun _ hy => (diff _ hy).trans dj.le)
        (lam.trans (mul_le_mul_of_nonneg_left dj.le dp.le)) x hx')⟩

  have fields {l w} (h : Controlled s i s.j l w) : Hit (k-1+2) x w (B*d) :=
    ⟨h.sol.regular.cd s.isOpen_I hx',
      ((jnorm_mono (by omega : k-1+2 ≤ s.j-3)).trans (h.jet x hx)).trans
        (le_mul_of_one_le_left dp.le b1)⟩
  have z : Hit (k-1+1) x (w-v) (B*D) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact ⟨hz.cd s.isOpen_I hx', ((le_add_of_nonneg_left pos).trans hD.le).trans
      (le_mul_of_one_le_left Dp.le b1)⟩
  have loss : (1+A)^(k-1) ≤ (s.ε i)⁻¹ :=
    (pow_le_pow_right₀ (le_add_of_nonneg_right (jnorm_nonneg ..)) kj).trans (test.bound x hx')
  exact (point (fun _ hy => ok.dom _ (test.compact hy)) sec hw.sol hv.sol hx'
    (test.compact hx') rho pack (fields hw) (fields hv) z).trans
      (coeff lp bp np ep Dp.le sm loss)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Segment
