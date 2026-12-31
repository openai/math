module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.SmallnessEstimate
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory

/-!
# Geometric inputs and coefficient estimates

We need data in flat labels as functions of graph proxies. See Operator.Path
for sampling positions (`arg`, `path`). Here we estimate along these paths,
in paired spectral gauges. This applies to the far velocity as well.

We bound `C` and frame derivatives using the chart estimates in physical
units (axes) and the fact that the diagonal converting frame units to these
has norm ≤ 1. To exploit slow variation of `C`, we use a segment estimate
in the gauge.

Then we apply the abstract coefficient estimate:
* `Ready.op_small` is the key paired spectral bound, relative to the
  leading vertical diffusion coefficient bundle;
* `Ready.spatial` measures the action of the coefficients, given
  arbitrary velocity inputs, with only local (pointwise) data.

We also record a local pair estimate for the input velocity
`Ready.velocity_point`.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped FastVector

namespace VorticityPreparation.VortexLayer.Graph

open Spec

namespace Setup

/-! ### Velocity inputs and coefficients -/

/-- Relative velocity data for a proxy. -/
def velocity (p : Setup) (m : Input) (t : ℝ) (i : Bool) (u : R3 → GS) (x : R3) : Vel :=
  m.far t i (p.arg t x (u x)) + p.near p.ρ p.E t u x

/-- Coefficients for the solver. -/
def field (p : Setup) (m : Input) (t : ℝ) (i : Bool) (f : R3 → GS) (x : R3) :=
  (p.slice t).coeff (m.root t i) (p.arg t x (f x)) (f x) (p.velocity m t i f x)

/-- The solver's operator. -/
def op (p : Setup) (v : Bool) (m : Input) : GraphOp where
  toWindow := p.toWindow
  vis := v
  t₀ := p.t₀
  t₁ := p.t₁
  C := p.field m
  s := p.s

/-- Spatial part for an arbitrary root-viscosity parameter and arbitrary input velocity.
The exact equation also has damping term (and source). -/
def spatial (p : Setup) (t : ℝ) (r : ℝ) (β : Vel) (f : R3 → GS) (x : R3) :=
  ((p.slice t).coeff r (p.arg t x (f x)) (f x) β).act (p.d t) f x

lemma spatial_add (p : Setup) (t r : ℝ) (β γ : Vel) (f : R3 → GS) (x : R3) :
    p.spatial t r (β + γ) f x = p.spatial t r β f x + p.spatial t 0 γ f x :=
  Slice.act_add ..

open VortexLayer.Window

variable {p : Setup}

namespace Good

variable {σ : ℝ} {v : Bool} {m : Input}
  (h : p.Good σ v m) (hp : p.Basic) {t : ℝ} (ht : t ∈ p.I)

include h hp ht

lemma root_near :
    Both p.s (fun i => m.root t i - if v then 1 else 0)
      ((p.M ^ 100)⁻¹) ((p.M ^ 100)⁻¹) := by
  cases v
  · have hz : ‖(0 : ℝ)‖ ≤ (p.M ^ 100)⁻¹ := by pay [hp.M_two]
    simpa [h.inviscid rfl t ht] using (Both.const (s := p.s) hz)
  · exact h.viscous rfl t ht

lemma root_pair : Both p.s (m.root t) 2 2 := by
  have hb : ‖if v then (1 : ℝ) else 0‖ ≤ 1 := by cases v <;> simp
  have h₁ := (h.root_near hp ht).add (Both.const hb)
  have he : (p.M ^ 100)⁻¹ + 1 ≤ 2 := by pay [hp.M_two]
  exact (h₁.mono he he).congr fun _ => sub_add_cancel ..

end Good

/-! ### Geometry -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Gevrey accuracy sufficient to evaluate this field at the path arguments. -/
def Geo (p : Setup) (σ t : ℝ) (f : R3 → F) (A : ℝ) : Prop :=
  ∀ x ∈ p.win 8, ∀ k,
    JetBoundAt k (max 2 σ) ((p.Z ^ 20)⁻¹)
      (fun y => f (x + vertScale (p.span t) y)) 0 A

/-- Bounds on geometry in physical units. -/
def Axes (p : Setup) (t : ℝ) (f : R3 → F) (r A : ℝ) :=
  ∀ x ∈ p.win 8, ∀ k, JetBoundAt k 2 r (fun y => f (x + p.ax t y)) 0 A

def axisD (p : Setup) (t : ℝ) (f : R3 → F) (x : R3) :=
  (fderiv ℝ f x).comp (p.ax t)

lemma axis_span {t : ℝ} (hR : 0 < p.R t) (v : R3) :
    p.ax t ((p.R t)⁻¹ • v) = vertScale (p.span t) v := by
  rw [Chart.ax, smul_apply, map_smul, smul_inv_smul₀ hR.ne']
  rfl

namespace Basic

variable (hp : p.Basic) {t : ℝ} (ht : t ∈ p.I)

include hp ht

lemma shift_bound {ι : Type} {g : Gauge ι} {u : ι → GS} (hu : g.Bounds u (p.M ^ 2)) :
    g.Bounds (fun j => p.shift t (u j)) p.fee⁻¹ := by
  simp only [shift, factor]
  cases hf : p.fast
  · exact ((hu.map_one GS.s GS.norm_s_le).csmul (-(p.c t)⁻¹)).mono (by
      rw [abs_neg]
      pay [hp.purse, (hp.scales _ ht).c_large hf])
  · simp only [↓reduceIte, neg_zero, zero_mul]
    exact g.zero.mono (by pay [hp.two])

lemma arg_mem (x : R3) {u : GS} (hu : ‖u‖ ≤ p.M ^ 2) :
    p.arg t x u ∈ p.win 8 := by
  have hz := (hp.shift_bound ht (((Vert Weight.trivial 1 0).const u).mono hu)).norm_le 0
  exact hp.path_mem ht (right_mem_Icc.mpr zero_le_one) x (hz.trans (by pay [hp.two]))

lemma geo_eval {σ d θ A : ℝ} {f : R3 → F}
    (hd : 0 < d) (hs : d ≤ p.span t) (hθ : θ ∈ Icc 0 1) (hf : p.Geo σ t f A) :
    EvalData (max 2 σ) (p.Z ^ 100) d (fun x z => f (p.path t θ x z)) A where
  per z _ := (p.path_per t θ z).post f
  jet k x z hz := by
    have hy := hp.path_mem ht hθ x (z := z) (hz.le.trans (by pay [hp.Z_two]))
    have hm := (motion_jet hd (hs.trans (hp.B_large _ ht)) hs hθ k x).mono
      le_rfl (le_max_left 2 σ) le_rfl
    have hf' : JetBoundAt k (max 2 σ) ((p.Z ^ 20)⁻¹)
        (fun y => f (p.path t θ x z + vertScale (p.span t) y))
        (p.motion t d θ x 0) A := by
      rw [motion_zero]; exact hf _ hy k
    simp_rw [p.path_add (hp.span_pos ht)]
    apply hf'.comp' (f := p.motion t d θ x) (x := 0) hm.smooth
    exact (hm.taper (by pay [hp.Z_big]) (by pay [hp.Z_big])).trans (by pay [hp.Z_big])

variable {f : R3 → F} {r A : ℝ}

lemma axes_D (hf : p.Axes t f r A) (hr : 0 < r) :
    p.Axes t (p.axisD t f) (r / 4) (4 * A / r) := by
  intro x hx k
  have h := (hf x hx (k + 1)).fderiv_quarter hr
  rw [funext (fderiv_on_axis (hp.inv_ax ht) f x)] at h
  exact h

lemma axes_frame (hf : p.Axes t f r A) (hr : 0 < r) :
    p.Axes t ((p.slice t).D f) (r / 4) (4 * A / r) := by
  intro x hx k
  have hg := hp.axes_D ht hf hr x hx k
  have hd := (JetBoundAt.const (p.down t)).weaken (hp.scales _ ht).norm_down_one
    (k := k) (σ := 2) (r := r / 4) (x := (0 : R3))
  exact ((hg.clm_comp hd).weaken (mul_one _).le).congr
    (Eventually.of_forall fun _ => by
      dsimp only [axisD]
      rw [ContinuousLinearMap.comp_assoc, p.ax_down (hp.R_pos ht).ne']
      rfl)

lemma axes_geo {σ : ℝ} (hf : p.Axes t f r A)
    (hr : (p.Z ^ 20)⁻¹ ≤ r) (hA : A ≤ p.fee) :
    p.Geo σ t f p.fee := by
  intro x hx k
  have h := Chart.jet_vertScale (hp.R_pos ht) (by pay [hr, hp.Z_two]) (hp.span_pos ht).le
    le_rfl (hf x hx k)
  exact (h.mono le_rfl (le_max_left ..) (by pay [hp.R_one t ht, hr, hp.Z_two])).weaken hA

lemma axes_C :
    p.Axes t (p.slice t).C ((p.Z ^ 2)⁻¹) (p.Z ^ 5) := by
  intro x hx k
  have h := hp.jet_inverse_L ht (hp.sub hx) k
  exact (h.shrink (by pay [hp.GZ, hp.Z_big])).weaken (by pay [hp.GZ, hp.Z_big])

lemma axes_ray (i : Fin 3) :
    p.Axes t ((p.slice t).ray i) ((p.Z ^ 2)⁻¹) (p.Z ^ 5) := by
  intro x hx k
  have h := hp.axes_C ht x hx k
  exact (h.clm_apply (JetBoundAt.const (unitVec i))).weaken (by rw [norm_unitVec, mul_one])

end Basic

/-! ### Sampling in paired gauge -/

open scoped Principal.Fast

/-- Context at a fixed time, for one candidate state. -/
structure Probe (p : Setup) (σ : ℝ) (w : Weight) (d : ℝ) (q : ℕ)
    (a t : ℝ) (u : Twice → GS) : Prop extends p.Ready σ w q where
  mem : t ∈ p.I
  pos : 0 < d
  span : d ≤ p.span t
  state : (p.spec w d q a).Bounds u (p.M ^ 2)

namespace Probe

variable {σ : ℝ} {w : Weight} {d : ℝ} {q : ℕ} {a t : ℝ} {u : Twice → GS}
  (h : p.Probe σ w d q a t u)

include h

local notation "g" => p.spec w d q a

lemma loss_bound : (g).loss ≤ p.fee := h.spec_loss d a

lemma params : (g).Bounds (fun j => p.shift t (u j)) p.fee⁻¹ :=
  h.shift_bound h.mem h.state

lemma path_geo [CompleteSpace F] {f : R3 → F} {A θ : ℝ}
    (hf : p.Geo σ t f A) (hθ : θ ∈ Icc 0 1) :
    (g).Bounds (fun j => f (p.path t θ j.2.2 (p.shift t (u j)))) (p.fee * A) := by
  have hA := (hf _ (h.path_mem h.mem hθ 0 (z := 0) (by simp)) 0).nonneg
  obtain ⟨_, crit, sep, cheap⟩ := h.evaluation
  exact (crit.pp sep h.pos (h.geo_eval h.mem h.pos h.span hθ hf) (h.params.mono (inv_anti₀
    (pow_pos (pow_pos (by pay [h.Z_two]) _) _) cheap))).mono
    (mul_le_mul_of_nonneg_right cheap hA)

lemma delta_bound :
    (g).Bounds (fun j => p.delta j.2.2 (p.shift t (u j))) (p.fee ^ 4) := by
  obtain ⟨_, crit, sep, cheap⟩ := h.evaluation
  have hh : (Vert w d q).Bounds p.horiz (p.fee * 256) :=
    (crit.vert sep h.pos p.horiz_per
      (fun k x => (p.horiz_jet d k x).mono
        le_rfl (le_max_left ..) (by pay [h.Z_big]))).mono
      (mul_le_mul_of_nonneg_right cheap (by norm_num))
  have hb : (g).Bounds (fun j => p.horiz j.2.2) (p.fee * 256) :=
    (hh.pair _).pair _
  exact (hb.add (h.params.smul ((g).const ez))).mono
    (by pay [norm_ez, h.fee_big, h.loss_bound, (g).one_le_loss])

/-! ### Velocity estimate -/

lemma far_single {f : R3 → Vel} (hf : p.FarJet σ t f) :
    (g).Bounds (fun j => f (p.arg t j.2.2 (u j))) ((p.c t * p.M ^ 90)⁻¹) := by
  have hb : p.Geo σ t f ((p.c t ^ 3 * p.M ^ 100)⁻¹) :=
    fun x hx k => (hf x hx k).mono le_rfl (le_max_right ..) (by pay [h.Z_two])
  exact (h.path_geo hb (right_mem_Icc.mpr zero_le_one)).mono
    (by pay [h.purse, (h.scales _ h.mem).c_one])

lemma far_pair {v : Bool} {m : Input} (hm : p.Good σ v m) :
    (g).Bounds (fun j => m.far t j.2.1 (p.arg t j.2.2 (u j))) ((p.c t * p.M ^ 80)⁻¹) := by
  have hf := spec_switch (fun i => h.far_single (hm.far _ h.mem i))
    (h.far_single (hm.delta _ h.mem))
  exact hf.mono (by pay [h.M_two, (h.scales _ h.mem).c_one])

lemma near_pair (hu : ∀ i j, Continuous (fun x => u (i, j, x))) :
    (g).Bounds (fun j =>
      p.near p.ρ p.E t (fun y => u (j.1, j.2.1, y)) j.2.2) ((p.c t * p.M ^ 80)⁻¹) := by
  have hs := h.scales _ h.mem
  obtain ⟨n, kernel, allow, cheap⟩ := h.kernel
  have hz : 0 ≤ p.Z ^ n := pow_nonneg (by pay [h.Z_two]) _
  have hm : p.fast = false → p.Z ^ n * p.M ^ 2 ≤ p.c t := by
    intro hf
    pay [h.purse, cheap, hz, hs.c_large hf]
  have hn := kernel
    ⟨p.toWindow, p.I, p.G, p.M, p.E, p.ρ, p.Z, p.Z ^ n, t, d, w, p.s, a, p.M ^ 2, u,
     h.toWinBounds, h.ρ_ok, h.mem, h.Z_G, h.Z_E, h.Z_ρ, h.pos, h.span, h.cap,
     allow, hu, hm, h.state⟩ le_rfl
  change (g).Bounds _ (p.Z ^ n * (p.m t * p.unit t / p.b t) * p.M ^ 2) at hn
  refine hn.mono ?_
  pay [hs.b_pos, hs.c_one, hs.m_pos, hs.unit_pos, hs.kernel, h.purse, cheap, hz]

lemma velocity_bound {v : Bool} {m : Input} (hm : p.Good σ v m)
    (hu : ∀ i j, Continuous (fun x => u (i, j, x))) :
    (g).Bounds
      (fun j => p.velocity m t j.2.1 (fun y => u (j.1, j.2.1, y)) j.2.2)
      ((p.M ^ 60)⁻¹ / p.c t) :=
  ((h.far_pair hm).add (h.near_pair hu)).mono
    (by pay [h.M_two, (h.scales _ h.mem).c_one])

/-! ### Coefficient estimates -/

local notation "K" => p.fee

lemma axes_probe [CompleteSpace F] {f : R3 → F} {r A : ℝ} (hf : p.Axes t f r A)
    (hr : (p.Z ^ 20)⁻¹ ≤ r) (hA : A ≤ K) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (g).Bounds (fun j => f (p.path t θ j.2.2 (p.shift t (u j)))) (K ^ 4) :=
  (h.path_geo (h.axes_geo h.mem hf hr hA) hθ).mono (by pay [h.two])

/-- Small variation of axes-smooth geometry: use increments along the path,
gaining inverse depth from the direction `v` in axes units. -/
lemma path_close [CompleteSpace F] {f : R3 → F}
    (hf : p.Axes t f ((p.Z ^ 2)⁻¹) (p.Z ^ 5))
    (hs : ∀ y ∈ p.dom, DifferentiableAt ℝ f y) :
    (g).Bounds (fun j =>
      f (p.arg t j.2.2 (u j)) - f (p.pole (j.2.2 2))) ((p.M ^ 80)⁻¹) := by
  let path (j : Twice) (θ : ℝ) := p.path t θ j.2.2 (p.shift t (u j))
  let v (j : Twice) := (p.R t)⁻¹ • p.delta j.2.2 (p.shift t (u j))
  have dv (j : Twice) (θ : ℝ) : HasDerivAt (path j) (p.ax t (v j)) θ := by
    rw [axis_span (h.R_pos h.mem)]
    exact ((hasDerivAt_id' θ).smul_const _).const_add _ |>.congr_deriv (one_smul ℝ _)
  let df (θ : ℝ) (j : Twice) := p.axisD t f (path j θ) (v j)
  have hd (θ : ℝ) (hθ : θ ∈ Icc 0 1) (j : Twice) :
      HasDerivAt (fun r => f (path j r)) (df θ j) θ := by
    have m : path j θ ∈ p.dom :=
      h.sub (h.path_mem h.mem hθ _ ((h.params.norm_le j).trans (by pay [h.two])))
    exact (hs _ m).hasFDerivAt.comp_hasDerivAt θ (dv j θ)
  have hb (θ : ℝ) (hθ : θ ∈ Icc 0 1) : (g).Bounds (df θ) ((p.M ^ 80)⁻¹) := by
    have hD := h.axes_probe (h.axes_D h.mem hf (by pay [h.Z_two]))
      (by pay [h.Z_two]) (by pay [h.Z_allow, h.Z_two]) hθ
    exact (hD.clm_apply (h.delta_bound.csmul (p.R t)⁻¹)).mono
      (by pay [h.purse, h.loss_bound, (g).one_le_loss, (h.scales _ h.mem).R_large])
  exact ((g).ftc («g» := fun θ j => f (path j θ)) hd hb).congr
    (fun _ => by dsimp only [path, Window.arg]; rw [Window.path_zero])

lemma axis_first [CompleteSpace F] {f : R3 → F}
    (hf : p.Axes t f ((p.Z ^ 2)⁻¹) (p.Z ^ 5)) :
    (g).Bounds (fun j => (p.slice t).D f (p.arg t j.2.2 (u j))) (K ^ 4) :=
  h.axes_probe (h.axes_frame h.mem hf (by pay [h.Z_two]))
    (by pay [h.Z_two]) (by pay [h.Z_allow, h.Z_two]) (right_mem_Icc.mpr zero_le_one)

lemma gear : p.Gear t g (fun j => j.2.2) (fun j => p.arg t j.2.2 (u j)) where
  C := h.axes_probe (h.axes_C h.mem) (by pay [h.Z_two])
    (by pay [h.Z_allow, h.Z_two]) (right_mem_Icc.mpr zero_le_one)
  C_close := h.path_close (h.axes_C h.mem) (fun y hy =>
    (h.cx_inverse_L.smooth ⟨h.mem, hy⟩).differentiableAt (by simp))
  DC := h.axis_first (h.axes_C h.mem)
  ray₁ i := h.axis_first (h.axes_ray h.mem i)
  ray₂ i := h.axes_probe
    (h.axes_frame h.mem (h.axes_frame h.mem (h.axes_ray h.mem i) (by pay [h.Z_two]))
      (by pay [h.Z_two]))
    (by pay [h.Z_two]) (by pay [h.Z_allow, h.Z_two]) (right_mem_Icc.mpr zero_le_one)

end Probe

/-! ### Coefficient bound in spectral gauge -/

namespace Ready

variable {σ : ℝ}

theorem op_small {w : Weight} {q : ℕ} {v : Bool} {m : Input} (hp : p.Ready σ w q)
    (he : ∀ t ∈ p.I, EulerScales p.toFrame v t p.M) (hm : p.Good σ v m) :
    (p.op v m).Small w q p.M := by
  intro t ht a _ u hu hb
  have h : p.Probe σ w (p.vert v t) q a t u :=
    ⟨hp, ht, (hp.scales _ ht).vert_pos v, (hp.scales _ ht).vert_le (he t ht), hb⟩
  have htest : p.Test t _ _ _ (fun j : Twice => m.root t j.2.1) u _ v 1 2 ((p.M ^ 60)⁻¹) :=
    ⟨h.toBasic, h.gear, h.mem, h.loss_bound, h.state, h.velocity_bound hm hu,
     by simp, (hm.root_pair h.toBasic h.mem).spec, le_rfl,
     by pay [h.M_two, h.τ_range h.mem, (h.scales _ h.mem).c_one],
     by pay [h.M_two], by pay [h.M_two],
     by
       simp_rw [one_mul]
       exact (hm.root_near h.toBasic h.mem).spec.mono (by pay [h.M_two]),
     fun _ => le_rfl⟩
  have hc := htest.coeff_est
  simp_rw [rescale_one] at hc
  refine (hc.mono (by pay [h.M_two])).congr ?_
  rintro ⟨_, _, _⟩
  simp only [op, field]

/-! ### Pointwise estimates -/

variable (hp : p.Ready σ Weight.trivial 0)
  {t : ℝ} (ht : t ∈ p.I)

include hp ht

lemma probe (f : Bool × R3 → GS) (hf : ∀ x, Both p.s (fun i => f (i, x)) p.M p.M) :
    p.Probe σ Weight.trivial (p.d t) 0 1 t (fun j => f j.2) :=
  ⟨hp, ht, (hp.scales _ ht).d_pos, hp.d_le ht,
    ((trivial_pair hf).pair 1).mono (by pay [hp.M_two])⟩

/-- Local coefficient-action estimate for an arbitrary pair of velocity inputs
(not necessarily produced by the global operator). Sample the geometry at the
given point by running a gauge test on a constant pair of states and velocity data.
Used also with no viscosity (`n = 0`). Sample derivatives with stronger
vertical length `e`. -/
theorem spatial
    {n e η A : ℝ} {x : R3} {r : Bool → ℝ} {β : Bool → Vel} {f : Bool → R3 → GS}
    (he : p.d t ≤ e)
    (hu : Both p.s (fun i => f i x) p.M p.M)
    (hr : Both p.s r n n) (hn : n ≤ 2)
    (hv : (p.d t / e) * n ≤ η) (hk : n * p.τ t ≤ η / p.c t)
    (hb : Both p.s β (η / p.c t) (η / p.c t))
    (hη : η ≤ (p.M ^ 4)⁻¹)
    (hs : Both p.s (fun i => Principal.sample 1 e (f i) x) A A) :
    Both p.s (fun i => p.spatial t (r i) (β i) (f i) x)
      (p.M ^ 5 * η * A) (p.M ^ 5 * η * A) := by
  have hd := (hp.scales _ ht).d_pos
  have he' := hd.trans_le he
  have hv' : |p.d t / e| * n ≤ η := by rwa [abs_of_pos (div_pos hd he')]
  have h := hp.probe ht (fun j => f j.1 x) (fun _ => hu)
  have hn0 : 0 ≤ n := (norm_nonneg _).trans (hr.1 true)
  have hη0 := (mul_nonneg (abs_nonneg _) hn0).trans hv'
  have htest : p.Test t _ _ _ _ _ _ false (p.d t / e) n η :=
    ⟨hp.toBasic, h.gear, ht, h.loss_bound, h.state, hb.spec,
     by pay [hd, he], hr.spec, hn, hk, hη0, by pay [hη0, hη, hp.M_two],
     by
       simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
       exact (hr.spec.csmul (p.d t / e)).mono hv',
     by simp⟩
  have hc := htest.coeff_est
  simp_rw [leading_false, sub_zero] at hc
  have hb' := hp.act (spec_both hc x) (by pay [hp.M_two, hη0, hη]) hs
  rw [show p.M ^ 5 * η = p.M * (p.M ^ 4 * η) by ring]
  refine hb'.congr (fun _ => ?_)
  rw [Principal.rescale_act, div_mul_cancel₀ _ he'.ne']
  rfl

lemma spatial_norm {n e η A : ℝ} {x : R3} {r : ℝ} {β : Vel} {f : R3 → GS}
    (he : p.d t ≤ e) (hu : ‖f x‖ ≤ p.M) (hr : ‖r‖ ≤ n) (hn : n ≤ 2)
    (hv : (p.d t / e) * n ≤ η) (hk : n * p.τ t ≤ η / p.c t)
    (hb : ‖β‖ ≤ η / p.c t) (hη : η ≤ (p.M ^ 4)⁻¹)
    (hs : ‖Principal.sample 1 e f x‖ ≤ A) :
    ‖p.spatial t r β f x‖ ≤ p.M ^ 5 * η * A :=
  (hp.spatial ht (f := fun _ => f) he (Both.const hu) (Both.const hr) hn hv hk
    (Both.const hb) hη (Both.const hs)).1 true

end Ready

/-! ### Locality -/

namespace Basic

variable (hp : p.Basic) {t : ℝ} (ht : t ∈ p.I)
  (m : Input) (i : Bool) {u v : R3 → GS} {x : R3}

include hp

private lemma center : x ∈ box x p.B ((p.E ^ 10)⁻¹) :=
  center_mem_box.mpr (by pay [hp.E_big])

include ht

lemma velocity_local (h : EqOn u v (box x p.B ((p.E ^ 10)⁻¹))) :
    p.velocity m t i u x = p.velocity m t i v x := by
  rw [velocity, velocity, Near.local_eq hp.toWinBounds hp.ρ_ok ht h, h hp.center]

lemma field_local (h : EqOn u v (box x p.B ((p.E ^ 10)⁻¹))) :
    p.field m t i u x = p.field m t i v x := by
  rw [field, field, hp.velocity_local ht m i h, h hp.center]

end Basic

theorem Ready.velocity_point {σ : ℝ} (hp : p.Ready σ Weight.trivial 0)
    {t : ℝ} (ht : t ∈ p.I) {v : Bool} {m : Input} (hm : p.Good σ v m)
    {f : Bool → R3 → GS} (hc : ∀ i, ContinuousOn (f i) (p.win 3))
    (hb : ∀ y ∈ p.win 3, Both p.s (fun i => f i y) p.M p.M)
    {x : R3} (hx : x ∈ p.win 2.5) :
    Both p.s (fun i => p.velocity m t i (f i) x)
      ((p.M ^ 60)⁻¹ / p.c t) ((p.M ^ 60)⁻¹ / p.c t) := by
  obtain ⟨R, hR, hmem, he⟩ := GraphOp.retract_box p.w p.B (by norm_num : (0 : ℝ) < 3)
  have h := hp.probe ht (fun j => f j.1 (R j.2)) (fun y => hb (R y) (hmem y))
  have h₂ := spec_both (h.velocity_bound hm (fun _ i =>
    (hc i).comp_continuous hR hmem)) x
  refine h₂.congr fun i => hp.velocity_local ht m i (fun y hy => congrArg (f i) (he y ?_))
  refine box_mono ?_ (box_trans hx hy)
  have hE : (p.E ^ 10)⁻¹ ≤ 0.25 := by pay [hp.E_big]
  exact (add_le_add le_rfl hE).trans (by norm_num)

end Setup
end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
