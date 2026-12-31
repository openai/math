module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Bounds
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj

open scoped Names

open_stabilization_methods

/-!
# Working on the wedge

Geometry and estimates for the completion of Hj5.2. We work
at a station with the largest wedge `D`, containing all of the heart.
We can extend fields from there using `dress`.

On D, smooth fields with at most power growth of derivatives
in inverse distance from the tip act on those with rapid decay.
We need the growth property for station coefficients.
-/

set_option genSizeOf false
set_option genInjectivity false

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open scoped _root_.ContDiff _root_.Matrix

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "M" => V 4

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

variable [Cal.SiteCore]

structure Canopy (b : Scope e n) extends Stock b where
  mold : Mold
  ε : ℝ
  fit : mold.Fit b.s.ref b.τ.view ε
  away : Away .base b.τ mold 1 b.τ.u.uncurry
  slots_cd : ContDiff ℝ ∞ b.τ.slots

lemma canopy [Cusp.Engine] [Gear.Climate] [Tracks] [RegularityAPI] [MoldAPI]
    (h : Stock b) {m : Mold} (v : Vocal b.s b.τ m) :
    ∃ c : Canopy b, c.mold = m := by
  obtain ⟨ε, _, he⟩ := v.built.fit
  exact ⟨⟨h, m, ε, he, v.sounds.away, v.sounds.smooth_slots⟩, rfl⟩

namespace Canopy

variable (c : Canopy b) {x : M}

def D := c.mold.D b.τ.view 2 2

/-- Centered displacement. -/
def r (_ : Canopy b) (x : M) := x - b.τ.tip.tip (x 0)

def d (x : M) := ‖c.r x‖

lemma r_zero (x : M) : c.r x 0 = 0 := sub_self _

lemma r_eq (x : M) : c.r x = x - tx (x 0) ((b.τ.slots (x 0)).frame.X 0) := rfl

lemma r_periodic : Function.Periodic c.r (tx b.P 0) := by
  intro x
  simp only [c.r_eq, Pi.add_apply, tx_zero]
  have e := c.hut.align.periodic (x 0)
  beta_reduce at e
  rw [e, show ∀ z : V 3, tx (x 0 + b.P) z = tx (x 0) z + tx b.P 0 by
    intro; rw [← tx_add, add_zero], add_sub_add_right_eq_sub]

lemma r_cd : ContDiff ℝ ∞ c.r := by
  have ht : ContDiff ℝ ∞ (fun x : M => x 0) := contDiff_apply ..
  exact contDiff_id.sub (ht.tx
    ((Frame.Slot.lin_X 0).mk' _ |>.toContinuousLinearMap.contDiff.comp
      (c.slots_cd.comp ht).fst))

lemma continuous_d : Continuous c.d := c.r_cd.continuous.norm

lemma d_pos : 0 < c.d x ↔ x ∈ b.punctured := by
  rw [d, norm_pos_iff, c.r_eq, sub_ne_zero]
  change _ ↔ sp x ≠ _
  rw [c.hut.red]
  exact not_congr ⟨fun he => (congrArg sp he).trans (sp_tx ..),
    fun he => by rw [← he, tx_sp]⟩

include c in
lemma punctured_periodic : x + tx b.P 0 ∈ b.punctured ↔ x ∈ b.punctured := by
  simp only [← c.d_pos, d, c.r_periodic x]

include c in
lemma punctured_iff : x ∈ b.punctured ↔ b.τ.view.coord x ≠ 0 := by
  change sp x ≠ _ ↔ (b.τ.slots (x 0)).frame.inv (sp x) ≠ 0
  rw [c.hut.red]
  have h := c.hut.slot_ok (x 0)
  exact not_congr ⟨fun he => by rw [he, h.inv_X], fun he => by rw [← he, h.X_inv]⟩

lemma pos : 0 < c.ε := c.fit.pos

lemma roomy : Roomy c.ε c.D :=
  c.fit.roomy_D (by norm_num) (by norm_num)

lemma isOpen : IsOpen c.D := c.roomy.isOpen

lemma punctured (hx : x ∈ c.D) : x ∈ b.punctured := by
  rw [c.punctured_iff]
  intro he
  have hh := ((c.mold.mem_D ..).mp hx).2 (by rw [he, norm_zero]; exact c.fit.built.rad_pos.le)
  rw [View.v, View.ρ, he, sp_zero, Frame.Rates.rho_zero, zero_mul] at hh
  exact lt_irrefl _ hh

lemma kernel_cl (hx : x ∈ closure c.D) : x ∈ kernel :=
  c.fit.built.inside _
    (((c.fit.closed_D (by norm_num) (by norm_num) _).mp hx).1)

lemma core (hx : x ∈ c.D) : x ∈ kernel :=
  c.kernel_cl (subset_closure hx)

lemma heart (hx : x ∈ b.heart) : x ∈ c.D :=
  c.fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (subset_closure (c.fit.built.covers x hx.1 (c.punctured_iff.mp hx.2)))
    (c.punctured_iff.mp hx.2)

lemma covers (hx : x ∈ b.closedInside) : x ∈ closure c.D := by
  by_cases he : b.τ.view.coord x = 0
  · obtain ⟨ε, hp, hg⟩ := c.fit.built.margin
    refine ((c.fit.closed_D (by norm_num) (by norm_num) _).mpr
      ⟨(hg x (le_trans hx hp.le)).le.trans (by norm_num), fun _ => ?_⟩)
    rw [View.v, View.ρ, he, sp_zero, Frame.Rates.rho_zero, zero_mul]; exact le_rfl
  · exact subset_closure (c.heart ⟨hx, c.punctured_iff.mpr he⟩)

lemma periodic (x : M) : x + tx b.P 0 ∈ c.D ↔ x ∈ c.D := by
  have he : b.τ.view.coord (x + tx b.P 0) = b.τ.view.coord x := by
    have he := c.hut.align.periodic (x 0)
    beta_reduce at he
    simp only [Take.view, View.slot, Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, he]
  have hf : c.mold.f (x + tx b.P 0) = _ := c.fit.built.periodic x
  simp only [D, Mold.mem_D, Mold.cap, mem_ofPred, View.v, View.ρ, he, hf]

end Canopy

section
omit [Cal.SiteCore]

/-- A positive bounded scale (not necessarily infinitesimal). -/
structure Size (d : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  bound : d ≲ 1

/-- Allow power losses in the inverse scale. -/
abbrev losses (d : Hy ℝ) : Budget := .poly 0 d⁻¹

variable {d e' : Hy ℝ}

lemma max_bound {x y z : Hy ℝ} (hx : x ≲ z) (hy : y ≲ z) : max x y ≲ z := by
  by_cases h : Ev (x ≤ y)
  · exact (Bound.of_ev_eq (h.mono fun h => max_eq_right h)).trans hy
  · exact (Bound.of_ev_eq ((ev_not.mpr h).mono fun h => max_eq_left (le_of_not_ge h))).trans hx

lemma Size.one_inv (hd : Size d) : 1 ≲ d⁻¹ :=
  calc
    _ ≲ d * d⁻¹ := .of_ev_eq (hd.pos.mono fun h => (mul_inv_cancel₀ h.ne').symm)
    _ ≲ _ := by simpa only [one_mul] using hd.bound.mul (Bound.refl d⁻¹)

lemma Size.inv (hd : Size d) : d⁻¹ ≲[losses d] 1 :=
  (Budget.bound_one _).mpr ⟨1, .const _, hd.pos.mono fun h => by
    rw [Real.rpow_one, abs_of_pos (inv_pos.mpr h)]
    exact le_max_right ..⟩

lemma Size.power (hd : Size d) {x : Hy ℝ} (hx : x ≲[losses d] 1) :
    ∃ N : ℕ, x ≲ d⁻¹ ^ N := by
  obtain ⟨a, ha, hb⟩ := (Budget.bound_one _).mp hx
  obtain ⟨r, hr⟩ := std_zero_iff.mp ha
  have hm : max 2 d⁻¹ ≲ d⁻¹ := max_bound ((Bound.const _).trans hd.one_inv) .rfl
  refine ⟨_, (Bound.of_abs_le ?_).trans (hm.pow ⌈r⌉₊)⟩
  filter_upwards [hr, hb] with i h he
  refine he.trans ((Real.rpow_le_rpow_of_exponent_le
    (le_max_of_le_left one_le_two) (h.trans_le (Nat.le_ceil r))).trans ?_)
  rw [Real.rpow_natCast]
  exact le_abs_self _

lemma Size.losses_le (hd : Size d) (he : Size e') (h : e' ≲ d) : losses d ≤ losses e' := by
  have hi : d⁻¹ ≲ e'⁻¹ :=
    calc
      _ ≲ d⁻¹ * e' * e'⁻¹ := .of_ev_eq (he.pos.mono fun h => by rw [mul_inv_cancel_right₀ h.ne'])
      _ ≲ d⁻¹ * d * e'⁻¹ := (Bound.rfl.mul h).mul .rfl
      _ ≲ _ := .of_ev_eq (hd.pos.mono fun h => by rw [inv_mul_cancel₀ h.ne', one_mul])
  intro x hx
  obtain ⟨N, hb⟩ := hd.power ((Budget.bound_one _).mpr hx)
  apply (Budget.bound_one _).mp
  exact (Budget.of_bound _ (hb.trans (hi.pow N))).trans
    (by simpa only [one_pow] using he.inv.pow N)

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Rapid jets at a scale. -/
def Rapid (d : Hy ℝ) (f : Hy (M → E)) (x : Hy M) :=
  ∀ p : ℕ, AllJetAt .base (d ^ p) f x

namespace Rapid

variable {f g : Hy (M → E)} {x : Hy M}

lemma bounded (hf : Rapid d f x) : AllJetAt .base 1 f x := by
  simpa only [pow_zero] using hf 0

lemma mono (hf : Rapid d f x) (h : d ≲ e') : Rapid e' f x :=
  fun _ => (hf _).mono (Budget.of_bound _ (h.pow _))

lemma congr (hf : Rapid d f x) (h : Ev (g =ᶠ[𝓝 x] f)) : Rapid d g x :=
  fun _ => (hf _).congr h

lemma zero : Rapid (E := E) d 0 x := fun _ => .zero

lemma add (hf : Rapid d f x) (hg : Rapid d g x) : Rapid d (f + g) x :=
  fun _ => (hf _).add (hg _)

lemma sub (hf : Rapid d f x) (hg : Rapid d g x) : Rapid d (f - g) x :=
  fun _ => (hf _).sub (hg _)

lemma apply (hf : Rapid d f x) (hd : Size d)
    {L : Hy (M → E →L[ℝ] F)} (hL : AllJetAt (losses d) 1 L x) :
    Rapid d (fun y => L y (f y)) x := by
  intro p k
  obtain ⟨N, hb⟩ := hd.power (hL k).bound
  have hi : JetAt .base k (d⁻¹ ^ N) L x := ⟨(hL k).cd, Budget.of_bound _ hb⟩
  refine (hi.clm_apply (hf (N+p) k) (.const _)).mono (.of_ev_eq ?_)
  filter_upwards [hd.pos] with i h
  rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, one_mul]

lemma smul (hf : Rapid d f x) (hd : Size d)
    {u : Hy (M → ℝ)} (hu : AllJetAt (losses d) 1 u x) :
    Rapid d (fun y => u y • f y) x :=
  hf.apply hd (hu.map (ContinuousLinearMap.lsmul ℝ ℝ))

end Rapid

end

namespace Canopy

variable {c : Canopy b}

structure Point (c : Canopy b) (x : Hy M) (z : M) : Prop where
  mem : Ev (x ∈ c.D)
  near : Near (𝓝 z) x

variable {x : Hy M} {z : M}

lemma Point.std (hz : z ∈ c.D) : c.Point z z := ⟨.of_forall hz, .const _⟩

lemma Point.cl (hx : c.Point x z) : z ∈ closure c.D :=
  isClosed_closure.mem_of_tendsto hx.near.tendsto (hx.mem.mono fun h => subset_closure h)

lemma Point.time (hx : c.Point x z) : x 0 ≲ 1 :=
  bound_near (hx.near.map (continuous_apply _).continuousAt)

lemma Point.size (hx : c.Point x z) : Size (c.d x) :=
  ⟨hx.mem.mono fun h => c.d_pos.mpr (c.punctured h),
   bound_near (hx.near.map c.continuous_d.continuousAt)⟩

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In the wedge, field continuous through the closure
and with all derivatives allowed power losses. -/
structure Mild (c : Canopy b) (f : M → E) : Prop where
  cont {z : M} : z ∈ closure c.D → ContinuousAt f z
  jet {x : Hy M} {z : M} : c.Point x z → AllJetAt (losses (c.d x)) 1 f x

variable {f g : M → E}

lemma Mild.prod {h : M → F} (hf : c.Mild f) (hh : c.Mild h) :
    c.Mild (fun y => (f y, h y)) :=
  ⟨fun hz => (hf.cont hz).prodMk (hh.cont hz),
    fun hx => (hf.jet hx).prodMk (hh.jet hx)⟩

lemma Mild.map (hf : c.Mild f) (g : E → F)
    (hg : ∀ z ∈ closure c.D, ContDiffAt ℝ ∞ g (f z)) :
    c.Mild (fun y => g (f y)) :=
  ⟨fun hz => (hg _ hz).continuousAt.comp (hf.cont hz),
   fun hx => (hf.jet hx).comp_left (.of_near (hg _ hx.cl) (hx.near.map (hf.cont hx.cl)))⟩

lemma Mild.smooth (hf : ContDiff ℝ ∞ f) : c.Mild f :=
  ⟨fun _ => hf.continuous.continuousAt, fun hx => .of_near hf.contDiffAt hx.near⟩

lemma mild_u (c : Canopy b) : c.Mild b.τ.u.uncurry := by
  refine ⟨fun _ => c.cd.continuous.continuousAt, fun hx k =>
    ((c.away.phys k _ hx.mem).mono_budget (Budget.base_le _)).mono ?_⟩
  simp only [Pi.one_apply, one_div, ← inv_pow]
  simpa only [one_pow] using! hx.size.inv.pow ((e.θ.a + 1) * k)

lemma Mild.cd (hf : c.Mild f) (hz : z ∈ c.D) : ContDiffAt ℝ ∞ f z :=
  contDiffAt_infty.mpr fun k => ev_const.mp (hf.jet (.std hz) k).cd

lemma Mild.j2 (hf : c.Mild f) (h : ∀ z ∈ closure c.D, ContDiffAt ℝ 3 f z) :
    c.Mild (WJ.j2 f) :=
  ⟨fun hz => (WJ.j2_cd (m := 1) (h _ hz) le_rfl).continuousAt,
   fun hx => ((hf.jet hx).prodMk (.pi fun (i : Fin 4) => (hf.jet hx).pd i)).prodMk
     (.pi fun (i : Fin 4) => .pi fun (j : Fin 4) => ((hf.jet hx).pd j).pd i)⟩

section
variable (c : Canopy b)

lemma mild_N : c.Mild (matrixN b) :=
  c.mild_u.map Reduced.normE fun _ hz => Reduced.normE_cd contDiffAt_id (c.good (c.kernel_cl hz))

lemma det_N (hz : z ∈ closure c.D) : (matrixN b z).det ≠ 0 :=
  (c.good (c.kernel_cl hz)).normE_det

lemma mild_Ninv : c.Mild (fun x => (matrixN b x)⁻¹) :=
  c.mild_N.map _ fun _ hz => contDiffAt_id.matrix_inv (c.det_N hz)

lemma phys_d3 (hz : z ∈ closure c.D) : ContDiffAt ℝ 3 (Beat.phys b.g) z :=
  (Ha.gland_cd .i c.cd.contDiffAt).congr_of_eventuallyEq (c.phys_ev (c.kernel_cl hz))

lemma det_phys (hz : z ∈ closure c.D) : (mat (Beat.phys b.g z)).det ≠ 0 := by
  rw [c.phys (c.kernel_cl hz)]
  exact Ha.gland_det _ (c.good (c.kernel_cl hz))

lemma mild_phys : c.Mild (Beat.phys b.g) := by
  have s : c.Mild (Ha.seam .i) := .smooth (contDiff_iff_contDiffAt.mpr fun _ => Ha.seam_cd _)
  have g : c.Mild (Ha.gland .i b.τ.u) :=
    (s.prod c.mild_u).map (fun p => Reduced.phys p.1 p.2) fun _ _ =>
      Reduced.phys_cd contDiffAt_id.fst contDiffAt_id.snd
  exact ⟨fun hz => (c.phys_d3 hz).continuousAt,
    fun hx => (g.jet hx).congr (hx.mem.mono fun h => c.phys_ev (c.core h))⟩

lemma mild_j2 : c.Mild (WJ.j2 (Beat.phys b.g)) :=
  c.mild_phys.j2 fun _ => c.phys_d3

end

/-! ## Rapid decay on D -/

def Fading (c : Canopy b) (f : M → E) :=
  ∀ ⦃x : Hy M⦄ ⦃z⦄, c.Point x z → Rapid (c.d x) f x

namespace Fading

lemma of_faded (h : Play.Ray.Faded b.τ c.mold f) : c.Fading f :=
  fun _ _ hx => h.jet hx.mem hx.time

lemma congr (hf : c.Fading f) (h : EqOn g f c.D) : c.Fading g :=
  fun _ _ hx => (hf hx).congr (hx.mem.mono fun hm => h.eventuallyEq_of_mem (c.isOpen.mem_nhds hm))

lemma add (hf : c.Fading f) (hg : c.Fading g) : c.Fading (f + g) :=
  fun _ _ hx => (hf hx).add (hg hx)

lemma sub (hf : c.Fading f) (hg : c.Fading g) : c.Fading (f - g) :=
  fun _ _ hx => (hf hx).sub (hg hx)

lemma apply (hf : c.Fading f) {L : M → E →L[ℝ] F} (hL : c.Mild L) :
    c.Fading (fun x => L x (f x)) :=
  fun _ _ hx => (hf hx).apply hx.size (hL.jet hx)

lemma smul (hf : c.Fading f) {u : M → ℝ} (hu : c.Mild u) :
    c.Fading (fun x => u x • f x) :=
  fun _ _ hx => (hf hx).smul hx.size (hu.jet hx)

lemma j1 (hf : c.Fading f) : c.Fading (WJ.j1 f) :=
  fun _ _ hx p => (hf hx p).prodMk (.pi fun (i : Fin 4) => (hf hx p).pd i)

lemma vanish (hf : c.Fading f) (hz : z ∈ closure c.D) (hd : c.d z = 0)
    (hc : ContinuousAt f z) : f z = 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  refine tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
    (show Tendsto f (𝓝[c.D] z) _ from tendsto_iff_near.mpr fun x hx => ?_)
  have q : c.Point x z := ⟨hx.mem self_mem_nhdsWithin, hx.mono nhdsWithin_le_nhds⟩
  have h : Near (𝓝 0) (c.d x) := hd ▸ q.near.map c.continuous_d.continuousAt
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_iff.mpr ?_)
  have he := Budget.bound_base.mp (hf q 1).val
  simp only [pow_one] at he
  exact he.trans_strict (near_zero_iff.mp h)

end Fading

/-! ## Dressing -/

variable [FiniteDimensional ℝ E]

def wrap (c : Canopy b) : (M → E) →ₗ[ℝ] (M → E) :=
  dress c.ε b.P c.D

variable [MoldStencilAPI]

lemma stats (c : Canopy b) : dresser.Stats c.ε b.P c.D E :=
  c.roomy.dress_stats c.pos c.hut.pos

lemma wrap_eq (c : Canopy b) (f : M → E) : EqOn (c.wrap f) f c.D :=
  c.stats.eqOn _

lemma wrap_echo (h : ∀ y ∈ c.D, f (y + tx b.P 0) = g y) (x : M) :
    c.wrap f (x + tx b.P 0) = c.wrap g x :=
  (c.stats.echo (fun _ => propext (c.periodic _)) _ x).trans
    (c.stats.localize fun y hy _ => h y hy)

lemma wrap_jet {B : Budget} {A : Hy ℝ} {f : Hy (M → E)}
    (hf : ∀ {y : Hy M} {w}, c.Point y w → AllJetAt B A f y)
    (hx : Near (𝓝 z) x) : AllJetAt B A (c.wrap f) x := by
  refine fun k => jet_dress c.pos c.hut.pos (.of_forall le_rfl) (.of_forall c.roomy)
    (fun y hy => ?_)
  obtain ⟨C, _, he⟩ := (hx.map (continuous_apply 0).continuousAt).bounded
  have hb : Ev (‖y‖ ≤ max (1+C) 0.133) := by
    filter_upwards [he, hy] with i he hy
    rw [← tx_sp y, norm_tx]
    exact max_le_max
      ((norm_le_norm_sub_add _ (x 0)).trans (add_le_add hy.2.le he.le))
      ((norm_le_rad _).trans (le_of_lt (c.core hy.1)))
  obtain ⟨w, hw⟩ := exists_near_of_norm_le hb
  exact hf ⟨hy.mono (fun h => h.1), hw⟩ _

lemma wrap_cd {B : Budget} {A : Hy ℝ}
    (hf : ∀ {y : Hy M} {w}, c.Point y w → AllJetAt B A f y) :
    ContDiff ℝ ∞ (c.wrap f) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_infty.mpr fun k => ev_const.mp (wrap_jet hf (.const x) k).cd

lemma Fading.wrap (hf : c.Fading f) : c.Fading (c.wrap f) :=
  hf.congr (c.wrap_eq f)

lemma Fading.wrap_cd (hf : c.Fading f) : ContDiff ℝ ∞ (c.wrap f) :=
  Canopy.wrap_cd fun hx => (hf hx).bounded

lemma eq_faded (hf : Play.Ray.Faded b.τ c.mold f) :
    EqOn (c.wrap f) f b.closedInside := by
  intro z hz
  by_cases h : z ∈ b.punctured
  · exact c.wrap_eq _ (c.heart ⟨hz, h⟩)
  have hd : c.d z = 0 := le_antisymm (not_lt.mp (mt c.d_pos.mp h)) (norm_nonneg _)
  have h := Fading.of_faded hf
  have he : z = b.τ.tip.tip (z 0) := sub_eq_zero.mp (norm_eq_zero.mp hd)
  rw [h.wrap.vanish (c.covers hz) hd h.wrap_cd.continuous.continuousAt, he, hf.tip]

end Canopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Adj
