module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global.Shape
public import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegFlow
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Virial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

open Euler Triple Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

abbrev State := RPt 2

variable (E : PFrame)

abbrev model := sys E.m 2
abbrev OK (x : State) := (model E).Good 0 x

def world := {x | OK E x}

def config (x : State) := E.pull ((model E).phys x).1
def vel (x : State) := E.pull ((model E).phys x).2
def ρ (x) := √√(inertia (config E x))
def site (x) := ρ E x ^ 3
def shape (x) := (ρ E x ^ 2)⁻¹ • config E x
def speed (x) := ρ E x • vel E x
def v (x) := dot (shape E x) (speed E x)
def w (x) := speed E x - v E x • shape E x

variable {E} {x y : State}

namespace Frame

variable (h : Frame E)
include h

lemma valid : (model E).Valid := sys_valid h.pos 2

lemma cart_sep_config (x i) : cart (sep E i (config E x)) =
    (model E).q i ((model E).phys x) := by
  rw [cart_sep, config, h.un.push_pull]
  rfl

lemma contact (hx : OK E x) (i) :
    x.Contact i ↔ sep E i (config E x) = 0 := by
  rw [hx.contact_iff h.valid, ← h.cart_sep_config, EmbeddingLike.map_eq_zero_iff]

lemma config_ne (hx : OK E x) : config E x ≠ 0 := by
  intro he
  have hcontact (i) : x.Contact i :=
    (h.contact hx i).mpr (by rw [he, map_zero])
  cases hx.has_of_contact h.valid (hcontact .A) (hcontact .B).1

lemma ρ_pos (hx : OK E x) : 0 < ρ E x :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (inertia_pos (h.config_ne hx)))

lemma site_pos (hx : OK E x) : 0 < site E x := pow_pos (h.ρ_pos hx) _

lemma free_shape (hx : OK E x) : Free E (shape E x) ↔ x.Ordinary := by
  simp only [Free, shape, map_smul, ne_eq, smul_eq_zero,
    inv_ne_zero (pow_ne_zero 2 (h.ρ_pos hx).ne'), false_or, ← h.contact hx]
  constructor
  · exact fun hn => (hx.ordinary_or_contact h.valid).resolve_right (not_exists.mpr hn)
  · exact fun ho _ hc => hc.2 ho

lemma unit_shape (hx : OK E x) : inertia (shape E x) = 1 := by
  rw [shape, inertia_smul, ρ]
  est [inertia_pos (h.config_ne hx)]

lemma energy (hx : OK E x) (ho : x.Ordinary) :
    inertia (vel E x) = 2 * pot E (config E x) := by
  have he := hx.energy h.valid ho
  rw [model, sys, Split.reg_H, Split.H, K_eq] at he
  rw [vel, h.inertia_pull, pot_eq, config, h.un.push_pull, RegSys.phys_of_ordinary _ ho]
  est [he]

lemma energy_shape (hx : OK E x) (ho : x.Ordinary) :
    inertia (speed E x) = 2 * pot E (shape E x) := by
  have hp : pot E (shape E x) = ρ E x ^ 2 * pot E (config E x) := by
    simp only [pot, shape, map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow,
      abs_of_pos (h.ρ_pos hx), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    vector
  rw [speed, inertia_smul, h.energy hx ho, hp, mul_left_comm]

lemma w_sq (hx : OK E x) : inertia (w E x) = inertia (speed E x) - v E x ^ 2 := by
  rw [w, inertia_sub, inertia_smul, h.unit_shape hx, dot_smul, dot_comm, v]
  vector

lemma v_sq (hx : OK E x) (ho : x.Ordinary) :
    v E x ^ 2 ≤ 2 * pot E (shape E x) := by
  rw [← h.energy_shape hx ho, ← sub_nonneg, ← h.w_sq hx]
  exact inertia_nonneg _

lemma herm_w (hx : OK E x) (hj : regJ x = 0) : herm (shape E x) (w E x) = 0 := by
  apply Complex.ext
  · change dot _ _ = 0
    rw [w, dot_sub, dot_smul, ← inertia, h.unit_shape hx, mul_one, v, sub_self]
  · have he : (herm (config E x) (vel E x)).im = 0 := by
      rw [← h.un.J_push, config, vel, h.un.push_pull, h.un.push_pull,
        ← regJ_eq_phys h.pos hx, hj]
      rfl
    -- angular scales with common factor
    rw [w, sub_eq_add_neg, ← neg_smul, herm_add, ← Complex.coe_smul, herm_smul,
      Complex.add_im, Complex.im_ofReal_mul]
    have e : (herm (shape E x) (shape E x)).im = 0 := by unfold herm; vector
    rw [e, mul_zero, add_zero, shape, speed, ← Complex.coe_smul, ← Complex.coe_smul,
      smul_herm, herm_smul, Complex.conj_ofReal, Complex.im_ofReal_mul,
      Complex.im_ofReal_mul, he, mul_zero, mul_zero, Complex.zero_im]

/-! ## Continuity on the energy surface -/

lemma continuous_config : ContinuousOn (config E) (world E) :=
  E.pull.continuous.comp_continuousOn (continuousOn_position h.pos 2 0)

lemma continuous_ρ : ContinuousOn (ρ E) (world E) :=
  (Continuous.comp_continuousOn (continuous_iff_continuousAt.mpr
    (fun x => (analytic_inertia x).continuousAt)) h.continuous_config).sqrt.sqrt

lemma continuous_site : ContinuousOn (site E) (world E) := h.continuous_ρ.pow _

lemma continuous_shape : ContinuousOn (shape E) (world E) :=
  ((h.continuous_ρ.pow _).inv₀ (fun _ hx => pow_ne_zero _ (h.ρ_pos hx).ne')).smul
    h.continuous_config

lemma continuous_speed (hx : OK E x) (ho : x.Ordinary) :
    ContinuousWithinAt (speed E) (world E) x := by
  have rd := (RegPoint.analyticAt_read ho).continuousAt
  have hc : ContinuousAt (model E).phys x :=
    rd.congr (by
      filter_upwards [RegPoint.isOpen_ordinary.mem_nhds ho] with y hy
      exact ((model E).phys_of_ordinary hy).symm)
  exact (h.continuous_ρ x hx).smul
    (E.pull.continuous.continuousAt.comp hc.snd).continuousWithinAt

lemma continuous_dot : ContinuousOn (fun x => dot (config E x) (vel E x)) (world E) := by
  simp only [← h.pairing, config, vel, h.un.push_pull]
  exact continuousOn_virial h.pos 0

end Frame

lemma v_eq (E : PFrame) (x) : v E x = dot (config E x) (vel E x) / ρ E x := by
  rw [v, speed, shape, dot_smul, dot_comm, dot_smul, dot_comm]
  vector

lemma Frame.continuous_v (h : Frame E) : ContinuousOn (v E) (world E) := by
  rw [funext (v_eq E)]
  exact h.continuous_dot.div h.continuous_ρ (fun _ hx => (h.ρ_pos hx).ne')

lemma Frame.continuous_w (h : Frame E) (hx : OK E x) (ho : x.Ordinary) :
    ContinuousWithinAt (w E) (world E) x :=
  (h.continuous_speed hx ho).sub ((h.continuous_v x hx).smul (h.continuous_shape x hx))

/-! ## The orbit -/

def orbit (E : PFrame) (x : State) (t) := (model E).flow 0 t x
abbrev times (E : PFrame) (x : State) := (model E).times 0 x

variable {t : ℝ}

lemma orbit_pass (ht : t ∈ times E x) : Pass E.m 0 x (orbit E x t) t :=
  (model E).pass_flow ht

lemma orbit_ok (ht : t ∈ times E x) : OK E (orbit E x t) := (orbit_pass ht).good_right

lemma time_zero (hx : OK E x) : 0 ∈ times E x := ⟨_, Pass.refl hx⟩

lemma time_interval (ht : t ∈ times E x) : Icc 0 t ⊆ times E x :=
  ((model E).ordConnected_times 0 x).out (time_zero (orbit_pass ht).good_left) ht

namespace Frame

variable (h : Frame E)
include h

lemma orbit_eq (hp : Pass E.m 0 x y t) : orbit E x t = y :=
  RegSys.Pass.flow hp h.valid

lemma orbit_zero (hx : OK E x) : orbit E x 0 = x := h.orbit_eq (Pass.refl hx)

lemma times_mem (ht : t ∈ times E x) : times E x ∈ 𝓝 t :=
  (h.valid.isOpen_times 0 x).mem_nhds ht

lemma continuous_orbit : ContinuousOn (orbit E x) (times E x) :=
  (h.valid.arc_flow 0 x).continuous

lemma continuousAt_orbit (ht : t ∈ times E x) : ContinuousAt (orbit E x) t :=
  h.continuous_orbit.continuousAt (h.times_mem ht)

lemma tendsto_orbit (ht : t ∈ times E x) :
    Tendsto (orbit E x) (𝓝 t) (𝓝[world E] (orbit E x t)) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.continuousAt_orbit ht,
    mem_of_superset (h.times_mem ht) (fun _ hs => orbit_ok hs)⟩

lemma isolated (ht : t ∈ times E x) : ∀ᶠ u in 𝓝[≠] t, (orbit E x u).Ordinary := by
  have he := (h.valid.arc_flow 0 x).isolated ht
  rw [nhdsWithin_eq_nhds.mpr (h.times_mem ht)] at he
  exact eventually_nhdsWithin_iff.mpr he

lemma eventually_ord (ht : t ∈ times E x) (ho : (orbit E x t).Ordinary) :
    ∀ᶠ s in 𝓝 t, (orbit E x s).Ordinary :=
  h.continuousAt_orbit ht (RegPoint.isOpen_ordinary.mem_nhds ho)

/-! ## Differential equations at ordinary points -/

variable (ht : t ∈ times E x) (ho : (orbit E x t).Ordinary)
include ht ho
local notation "y₀" => orbit E x t

lemma deriv_phys :
    HasDerivAt (fun s => (model E).phys (orbit E x s))
      (Split.A.vec E.m ((model E).phys y₀)) t := by
  have hz : (y₀).read none ∈ Split.A.dom E.m := by
    rw [← Split.reg_ordinary]
    exact (orbit_ok ht).mem_ordinary h.valid ho
  have he : (fun s => (model E).phys (orbit E x s)) =ᶠ[𝓝 t]
      (fun s => (orbit E x s).read none) :=
    (h.eventually_ord ht ho).mono fun _ he => RegSys.phys_of_ordinary _ he
  rw [he.hasDerivAt_iff, RegSys.phys_of_ordinary _ ho, ← Split.reg_vec _ h.pos hz]
  exact ((h.valid.arc_flow 0 x).deriv ht ho).hasDerivAt (h.times_mem ht)

lemma deriv_config :
    HasDerivAt (fun s => config E (orbit E x s)) (vel E y₀) t :=
  E.pull.hasFDerivAt.comp_hasDerivAt _ (h.deriv_phys ht ho).fst

lemma deriv_vel :
    HasDerivAt (fun s => vel E (orbit E x s))
      (- (ρ E y₀ ^ 4)⁻¹ • pullK E (shape E y₀)) t := by
  rw [h.pullK_eq, shape, map_smul, config, h.un.push_pull]
  have hp := h.ρ_pos (orbit_ok ht)
  rw [Split.accel_smul _ _ (inv_pos.mpr (pow_pos hp 2)), map_neg, map_smul,
    smul_neg, smul_smul, show - (ρ E y₀ ^ 4)⁻¹ * (((ρ E y₀ ^ 2)⁻¹) ^ 2)⁻¹ = -1 by vector [hp],
    neg_one_smul, neg_neg]
  exact E.pull.hasFDerivAt.comp_hasDerivAt _ (h.deriv_phys ht ho).snd

omit h ht ho in
lemma deriv_dot {p q : ℝ → Z} {p' q'} (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => dot (p s) (q s)) (dot p' (q t) + dot (p t) q') t := by
  unfold dot herm
  cd [hp, hq]
  vector

lemma deriv_ρ :
    HasDerivAt (fun s => ρ E (orbit E x s)) (v E y₀ / (2 * ρ E y₀ ^ 2)) t := by
  have hi : HasDerivAt (fun s => inertia (config E (orbit E x s)))
      (dot (vel E y₀) (config E y₀) + dot (config E y₀) (vel E y₀)) t :=
    deriv_dot (h.deriv_config ht ho) (h.deriv_config ht ho)
  rw [dot_comm] at hi
  have hp := inertia_pos (h.config_ne (orbit_ok ht))
  rw [v_eq]
  apply ((hi.sqrt hp.ne').sqrt (Real.sqrt_pos_of_pos hp).ne').congr_deriv
  unfold ρ
  vector [Real.sq_sqrt (Real.sqrt_pos_of_pos hp).le]

lemma deriv_site :
    HasDerivAt (fun s => site E (orbit E x s)) (3 * v E y₀ / 2) t := by
  unfold site
  cd [h.deriv_ρ ht ho]
  vector [h.ρ_pos (orbit_ok ht)]

lemma deriv_shape :
    HasDerivAt (fun s => shape E (orbit E x s)) ((site E y₀)⁻¹ • w E y₀) t := by
  have hp := h.ρ_pos (orbit_ok ht)
  unfold shape
  cd [h.deriv_ρ ht ho, h.deriv_config ht ho]
  · exact pow_ne_zero _ hp.ne'
  · unfold site w speed shape
    vector [hp]

lemma deriv_speed :
    HasDerivAt (fun s => speed E (orbit E x s))
      ((site E y₀)⁻¹ • ((v E y₀ / 2) • speed E y₀ - pullK E (shape E y₀))) t := by
  unfold speed
  cd [h.deriv_ρ ht ho, h.deriv_vel ht ho]
  unfold site
  vector [h.ρ_pos (orbit_ok ht)]

lemma deriv_v :
    HasDerivAt (fun s => v E (orbit E x s)) (inertia (w E y₀) / (2 * site E y₀)) t := by
  apply (deriv_dot (h.deriv_shape ht ho) (h.deriv_speed ht ho)).congr_deriv
  rw [h.w_sq (orbit_ok ht), dot_comm, dot_smul, w, dot_sub, dot_smul, dot_smul,
    dot_sub, dot_smul, h.dot_pullK, ← inertia, dot_comm, ← v, h.energy_shape (orbit_ok ht) ho]
  vector

lemma deriv_w :
    HasDerivAt (fun s => w E (orbit E x s))
      ((site E y₀)⁻¹ • (-(v E y₀ / 2) • w E y₀ +
        (pot E (shape E y₀) - inertia (w E y₀)) • shape E y₀ - pullK E (shape E y₀))) t := by
  apply ((h.deriv_speed ht ho).sub ((h.deriv_v ht ho).smul (h.deriv_shape ht ho))).congr_deriv
  rw [h.w_sq (orbit_ok ht), h.energy_shape (orbit_ok ht) ho]
  unfold w
  vector

end Frame

/-! ## Virial monotonicity -/

private lemma le_of_right {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t, ∃ v, HasDerivAt f v u ∧ 0 ≤ v) :
    f a ≤ f b := by
  have hz : IsClosed (f ⁻¹' Ici (f a) ∩ Icc a b) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  refine hz.Icc_subset_of_forall_mem_nhdsWithin (show f a ≤ f a from le_rfl)
    ?_ (right_mem_Icc.mpr hab)
  rintro t ⟨(ht : f a ≤ f t), ht'⟩
  obtain ⟨u, (htu : t < u), hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd t ht')
  have hm : MonotoneOn f (Icc t (min u b)) := by
    have hd' (z) (hz : z ∈ interior (Icc t (min u b))) :
        ∃ v, HasDerivAt f v z ∧ 0 ≤ v := by
      rw [interior_Icc] at hz
      exact hu ⟨hz.1, lt_of_lt_of_le hz.2 (min_le_left ..)⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (hc.mono (Icc_subset_Icc ht'.1 (min_le_right ..)))
    · intro z hz
      exact (hd' z hz).choose_spec.1.differentiableAt.differentiableWithinAt
    · rintro z hz
      obtain ⟨v, hv, hv0⟩ := hd' z hz
      exact hv.deriv.symm ▸ hv0
  have hmin := lt_min htu ht'.2
  filter_upwards [Ioc_mem_nhdsGT hmin] with z hz'
  exact ht.trans (hm (left_mem_Icc.mpr hmin.le) ⟨hz'.1.le, hz'.2⟩ hz'.1.le)

/-- An interval of forward motion. -/
structure Leg (E : PFrame) (x : State) (t : ℝ) : Prop where
  frame : Frame E
  nonneg : 0 ≤ t
  end_mem : t ∈ times E x

lemma inertia_zero : inertia 0 = 0 := by unfold inertia dot herm; vector

/-- Rest in scale-invariant variables. -/
structure Rest (E : PFrame) (x : State) : Prop where
  ok : OK E x
  ord : x.Ordinary
  center : Center E (shape E x)
  zero : w E x = 0

lemma Rest.v_sq (hr : Rest E x) (h : Frame E) : v E x ^ 2 = 2 * pot E (shape E x) := by
  have he := h.w_sq hr.ok
  rw [hr.zero, inertia_zero,
    h.energy_shape hr.ok hr.ord] at he
  vector [he]

namespace Leg

variable (l : Leg E x t) {u : ℝ}
include l

lemma start : OK E x := (orbit_pass l.end_mem).good_left
lemma zero : orbit E x 0 = x := l.frame.orbit_zero l.start
lemma times : Icc 0 t ⊆ times E x := time_interval l.end_mem
lemma ok (hu : u ∈ Icc 0 t) : OK E (orbit E x u) := orbit_ok (l.times hu)

lemma continuous {B : Type*} [TopologicalSpace B] {f : State → B} (hf : ContinuousOn f (world E)) :
    ContinuousOn (fun s => f (orbit E x s)) (Icc 0 t) :=
  hf.comp (l.frame.continuous_orbit.mono l.times) (fun _ hs => l.ok hs)

private lemma mono {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hd : ∀ u ∈ Icc 0 t, (orbit E x u).Ordinary → ∃ v, HasDerivAt f v u ∧ 0 ≤ v) :
    MonotoneOn f (Icc 0 t) := by
  intro a ha b hb hab
  apply le_of_right hab (hf.mono (Icc_subset_Icc ha.1 hb.2))
  intro s hs
  have h0 := ha.1.trans hs.1
  have h1 := lt_of_lt_of_le hs.2 hb.2
  filter_upwards [(l.frame.isolated (l.times ⟨h0, h1.le⟩)).filter_mono (nhdsGT_le_nhdsNE _),
    Ioc_mem_nhdsGT h1] with u ho hu
  exact hd u ⟨h0.trans hu.1.le, hu.2⟩ ho

lemma monotone_v : MonotoneOn (fun s => v E (orbit E x s)) (Icc 0 t) := by
  apply l.mono (l.continuous l.frame.continuous_v)
  intro s hs ho
  exact ⟨_, l.frame.deriv_v (l.times hs) ho, div_nonneg (inertia_nonneg _)
    (mul_nonneg zero_le_two (l.frame.site_pos (l.ok hs)).le)⟩

lemma v_interval (hu : u ∈ Icc 0 t) :
    v E (orbit E x u) ∈ Icc (v E x) (v E (orbit E x t)) := by
  have he : v E (orbit E x 0) ≤ v E (orbit E x u) :=
    l.monotone_v (left_mem_Icc.mpr l.nonneg) hu hu.1
  rw [l.zero] at he
  exact ⟨he, l.monotone_v hu (right_mem_Icc.mpr l.nonneg) hu.2⟩

lemma v_le : v E x ≤ v E (orbit E x t) :=
  (l.v_interval (right_mem_Icc.mpr l.nonneg)).1

private lemma bounds_aux (a b : ℝ) (hab : ∀ s ∈ Icc 0 t, 0 ≤ a * v E (orbit E x s) + b) :
    a * site E x ≤ a * site E (orbit E x t) + 3 * b * t / 2 := by
  have hm : MonotoneOn (fun s => a * site E (orbit E x s) + 3 * b * s / 2) (Icc 0 t) := by
    apply l.mono
    · exact (continuousOn_const.mul (l.continuous l.frame.continuous_site)).add
        ((continuousOn_const.mul continuousOn_id).div_const _)
    · intro u hu ho
      refine ⟨_, ((l.frame.deriv_site (l.times hu) ho).const_mul a).add
        (((hasDerivAt_id' u).const_mul _).div_const _), ?_⟩
      est [hab u hu]
  simpa only [l.zero, mul_zero, zero_div, add_zero] using
    hm (left_mem_Icc.mpr l.nonneg) (right_mem_Icc.mpr l.nonneg) l.nonneg

lemma site_bounds :
    site E (orbit E x t) - site E x ∈ Icc (3 * v E x * t / 2) (3 * v E (orbit E x t) * t / 2) := by
  constructor
  · have h := l.bounds_aux 1 (-v E x) (fun s hs => by est [(l.v_interval hs).1])
    est [h]
  · have h := l.bounds_aux (-1) (v E (orbit E x t)) (fun s hs => by est [(l.v_interval hs).2])
    est [h]

/-! ## Equality case -/

omit l in
private lemma derivative_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {c f' : F} (ht : 0 < t) (hu : u ∈ Icc 0 t)
    (hd : HasDerivAt f f' u) (hc : ∀ s ∈ Icc 0 t, f s = c) : f' = 0 := by
  rw [← hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht u hu)]
  exact ((hasDerivAt_const u c).hasDerivWithinAt.congr hc (hc u hu)).derivWithin
    (uniqueDiffOn_Icc ht u hu)

variable (ht : 0 < t) (he : v E x = v E (orbit E x t))
include ht he

private lemma w_zero_aux (hu : u ∈ Icc 0 t) (ho : (orbit E x u).Ordinary) :
    w E (orbit E x u) = 0 := by
  by_contra hn
  exact (div_pos (inertia_pos hn)
    (mul_pos zero_lt_two (l.frame.site_pos (l.ok hu)))).ne'
    (derivative_const ht hu (l.frame.deriv_v (l.times hu) ho) (fun s hs =>
      (l.v_interval hs).2.antisymm (he ▸ (l.v_interval hs).1)))

lemma shape_eq (hu : u ∈ Icc 0 t) : shape E (orbit E x u) = shape E x := by
  have hm : MonotoneOn (fun s => -inertia (shape E (orbit E x s) - shape E x)) (Icc 0 t) := by
    apply l.mono
    · exact ((continuous_iff_continuousAt.mpr fun x => (analytic_inertia x).continuousAt)
        |>.comp_continuousOn ((l.continuous l.frame.continuous_shape).sub continuousOn_const)).neg
    · intro s hs ho
      have hd := (l.frame.deriv_shape (l.times hs) ho).sub_const (shape E x)
      rw [l.w_zero_aux ht he hs ho, smul_zero] at hd
      refine ⟨_, ((analytic_inertia _).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd).neg, ?_⟩
      rw [map_zero, neg_zero]
  have hi := hm (left_mem_Icc.mpr l.nonneg) hu hu.1
  simp only [l.zero, sub_self, inertia_zero,
    neg_le_neg_iff] at hi
  by_contra hn
  exact (inertia_pos (sub_ne_zero.mpr hn)).not_ge hi

lemma rest (hu : u ∈ Icc 0 t) : Rest E (orbit E x u) := by
  have hf : Free E (shape E x) := by
    have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Icc 0 t ∧ (orbit E x s).Ordinary := by
      filter_upwards [Ioc_mem_nhdsGT ht, (l.frame.isolated (time_zero l.start)).filter_mono
        (nhdsGT_le_nhdsNE _)] with s hs ho
      exact ⟨⟨hs.1.le, hs.2⟩, ho⟩
    obtain ⟨s, hs, ho⟩ := hevent.exists
    rw [← l.shape_eq ht he hs]
    exact (l.frame.free_shape (l.ok hs)).mpr ho
  have ho (s) (hs : s ∈ Icc 0 t) : (orbit E x s).Ordinary := by
    rw [← l.frame.free_shape (l.ok hs), l.shape_eq ht he hs]
    exact hf
  have hw (s) (hs : s ∈ Icc 0 t) := l.w_zero_aux ht he hs (ho s hs)
  refine ⟨l.ok hu, ho u hu, ⟨l.frame.unit_shape (l.ok hu),
    (l.frame.free_shape (l.ok hu)).mpr (ho u hu), ?_⟩, hw u hu⟩
  have hz := derivative_const ht hu (l.frame.deriv_w (l.times hu) (ho u hu)) hw
  rw [hw u hu, inertia_zero,
    sub_zero, smul_zero, zero_add, smul_eq_zero] at hz
  exact (sub_eq_zero.mp
    (hz.resolve_left (inv_ne_zero (l.frame.site_pos (l.ok hu)).ne'))).symm

end Leg

/-! ## Area dissipation

For zero angular momentum on ordinary intervals the determinant A satisfies

  A'' + g A' + f A = 0,  ' = s d/dt.

At relevant rest points f, g > 0 and f' = g' = 0. Near these points

  B² + g A B + (f + g²/2) A²,  B = A',

is a Lyapunov function.
-/

/-- Variables in the scale-invariant system: shape, w, v. -/
abbrev Vars := Z × Z × ℝ

def vars (E : PFrame) (x : State) : Vars := (shape E x, w E x, v E x)

namespace Area

variable (E : PFrame)

def A (r : Vars) := area r.1
def B (r : Vars) := cross r.1 r.2.1
def g (r : Vars) := r.2.2 / 2
def f (r : Vars) := (attraction E r.1).tr - 2 * pot E r.1 + 4 * inertia r.2.1

def drift (r : Vars) : Vars :=
  (r.2.1, (-g r) • r.2.1 + (pot E r.1 - inertia r.2.1) • r.1 - pullK E r.1, inertia r.2.1 / 2)

def D (r : Vars) := B r ^ 2 + g r * A r * B r + (f E r + g r ^ 2 / 2) * A r ^ 2

def fp (r) := fderiv ℝ (f E) r (drift E r)
def gp (r) := fderiv ℝ g r (drift E r)

def margin (r) :=
  4 * g r * (g r * f E r - fp E r - g r * gp E r) - gp E r ^ 2

def Stable (r) := 0 < g r ∧ 0 < f E r ∧ 0 < margin E r

variable {E} {r : Vars}

lemma analytic_A (r) : AnalyticAt ℝ A r := by unfold A; cd [analytic_area]
lemma analytic_B (r) : AnalyticAt ℝ B r := by unfold B; cd [analytic_cross]
lemma analytic_g (r) : AnalyticAt ℝ g r := by unfold g; cd

lemma analytic_f (hr : Free E r.1) : AnalyticAt ℝ (f E) r := by
  unfold f
  cd [hr.analytic_tr, hr.analytic_pot, analytic_inertia]

lemma analytic_drift (hr : Free E r.1) : AnalyticAt ℝ (drift E) r := by
  unfold drift
  cd [analytic_g, hr.analytic_pot, hr.analytic_pullK, analytic_inertia]

lemma analytic_D (hr : Free E r.1) : AnalyticAt ℝ (D E) r := by
  unfold D
  cd [analytic_A, analytic_B, analytic_g, analytic_f (r := r) hr]

lemma analytic_margin (hr : Free E r.1) : AnalyticAt ℝ (margin E) r := by
  unfold margin fp gp
  cd [analytic_g, analytic_f (r := r) hr, analytic_drift (r := r) hr]

lemma Stable.eventually (hs : Stable E r) (hr : Free E r.1) :
    ∀ᶠ r' in 𝓝 r, Stable E r' :=
  ((analytic_g r).continuousAt.eventually (lt_mem_nhds hs.1)).and
    (((analytic_f hr).continuousAt.eventually (lt_mem_nhds hs.2.1)).and
      ((analytic_margin hr).continuousAt.eventually (lt_mem_nhds hs.2.2)))

lemma deriv_A (E : PFrame) (r) : fderiv ℝ A r (drift E r) = B r := by
  unfold A area B cross
  fd
  simp only [drift]
  vector

private lemma cross_drift (E : PFrame) (r) :
    cross r.1 (drift E r).2.1 = -g r * B r +
      (pot E r.1 - inertia r.2.1) * 2 * A r - cross r.1 (pullK E r.1) := by
  simp only [drift, A, B, area, cross]
  vector

private lemma dB (r v : Vars) :
    fderiv ℝ B r v = cross v.1 r.2.1 + cross r.1 v.2.1 := by
  unfold B cross
  fd
  vector

lemma deriv_B (E : PFrame) (hu : inertia r.1 = 1) (hj : herm r.1 r.2.1 = 0) :
    fderiv ℝ B r (drift E r) = -g r * B r - f E r * A r := by
  have he : cross (drift E r).1 r.2.1 = 2 * area r.2.1 := by
    simp only [drift, cross, area]
    vector
  rw [dB, he, area_orthogonal hu hj, cross_drift, pullK, Mat.cross_act]
  unfold f A
  vector

lemma deriv_D (hr : Free E r.1) (hu : inertia r.1 = 1) (hj : herm r.1 r.2.1 = 0) :
    fderiv ℝ (D E) r (drift E r) = -g r * B r ^ 2 +
      gp E r * A r * B r - (g r * f E r - fp E r - g r * gp E r) * A r ^ 2 := by
  unfold D
  fd lhs [analytic_A, analytic_B, analytic_g, analytic_f (r := r) hr]
  rw [deriv_A, deriv_B E hu hj]
  unfold fp gp
  vector

lemma Stable.zero (hs : Stable E r) (hd : D E r ≤ 0) : A r = 0 ∧ B r = 0 := by
  have he : 2 * D E r = B r ^ 2 + 2 * f E r * A r ^ 2 + (B r + g r * A r) ^ 2 := by
    unfold D
    vector
  constructor <;> est [hs.2.1, hd, he]

lemma Stable.escape (hs : Stable E r) (hr : Free E r.1) (hu : inertia r.1 = 1)
    (hj : herm r.1 r.2.1 = 0) :
    fderiv ℝ (D E) r (drift E r) ≤ 0 := by
  have he : -(4 * g r) * fderiv ℝ (D E) r (drift E r) =
      margin E r * A r ^ 2 + (2 * g r * B r - gp E r * A r) ^ 2 := by
    rw [deriv_D hr hu hj]
    unfold margin
    vector
  est [he, hs.1, hs.2.2]

end Area

open Area

def Strong (E : PFrame) (x : State) := x.Ordinary ∧ Stable E (vars E x)
def lyap (E : PFrame) (x) := D E (vars E x)

lemma Frame.continuous_vars (h : Frame E) (hx : OK E x) (ho : x.Ordinary) :
    ContinuousWithinAt (vars E) (world E) x :=
  (h.continuous_shape x hx).prodMk ((h.continuous_w hx ho).prodMk (h.continuous_v x hx))

lemma Strong.eventually (hs : Strong E x) (h : Frame E) (hx : OK E x) :
    ∀ᶠ y in 𝓝[world E] x, Strong E y := by
  unfold Strong
  apply Eventually.and
  · exact mem_nhdsWithin_of_mem_nhds (RegPoint.isOpen_ordinary.mem_nhds hs.1)
  · exact (h.continuous_vars hx hs.1).eventually (hs.2.eventually ((h.free_shape hx).mpr hs.1))

lemma Frame.continuous_lyap (h : Frame E) (hx : OK E x) (ho : x.Ordinary) :
    ContinuousWithinAt (lyap E) (world E) x :=
  (analytic_D (r := vars E x) ((h.free_shape hx).mpr ho)).continuousAt.tendsto.comp
    (h.continuous_vars hx ho)

lemma Duo.strong {L : PFrame} (d : Duo L E) (hr : Rest E x) (hv : L.b < v E x) :
    Strong E x ∧ lyap E x = 0 := by
  have hlt : L.U < pot E (shape E x) := by
    est [hv, d.lag.b_pos, d.lag.b_sq, hr.v_sq d.frame]
  obtain ⟨ha, hk⟩ := d.excess hr.center hlt
  have hb : B (vars E x) = 0 := by
    simp only [B, vars, hr.zero, cross]
    vector
  have hz : lyap E x = 0 := by
    unfold lyap D
    vector [hb, show A (vars E x) = 0 from ha]
  refine ⟨?_, hz⟩
  have hg : 0 < g (vars E x) := div_pos (lt_trans d.lag.b_pos hv) zero_lt_two
  have hf : 0 < f E (vars E x) := by
    simp only [f, vars, hr.zero, inertia_zero, mul_zero, add_zero]
    exact sub_pos.mpr hk
  have hd : drift E (vars E x) = 0 := by
    simp only [drift, vars, hr.zero, smul_zero, inertia_zero, sub_zero, zero_add,
      hr.center.eig, sub_self, zero_div]
    rfl
  refine ⟨hr.ord, hg, hf, ?_⟩
  simp only [margin, fp, gp, hd, map_zero]
  est [hg, hf]

lemma Frame.deriv_vars (h : Frame E) (ht : t ∈ times E x) (ho : (orbit E x t).Ordinary) :
    HasDerivAt (fun s => vars E (orbit E x s))
      ((site E (orbit E x t))⁻¹ • drift E (vars E (orbit E x t))) t := by
  have hv : HasDerivAt (fun s => v E (orbit E x s)) ((site E (orbit E x t))⁻¹ •
      (inertia (w E (orbit E x t)) / 2)) t := (h.deriv_v ht ho).congr_deriv (by vector)
  exact (h.deriv_shape ht ho).prodMk ((h.deriv_w ht ho).prodMk hv)

private lemma Frame.deriv_lyap (h : Frame E) (ht : t ∈ times E x)
    (hs : Strong E (orbit E x t)) (hj : regJ (orbit E x t) = 0) :
    ∃ a, HasDerivAt (fun s => -lyap E (orbit E x s)) a t ∧ 0 ≤ a := by
  have hx := orbit_ok ht
  have hf : Free E (vars E (orbit E x t)).1 := (h.free_shape hx).mpr hs.1
  have hp := h.site_pos hx
  have hl := hs.2.escape hf (h.unit_shape hx) (h.herm_w hx hj)
  refine ⟨_, ((analytic_D hf).differentiableAt.hasFDerivAt.comp_hasDerivAt _
    (h.deriv_vars ht hs.1)).neg, ?_⟩
  rw [map_smul, smul_eq_mul, Left.nonneg_neg_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) hl

lemma Leg.drop (l : Leg E x t) (hj : regJ x = 0)
    (hs : ∀ s ∈ Icc 0 t, Strong E (orbit E x s)) :
    lyap E (orbit E x t) ≤ lyap E x := by
  have hd (s) (hu : s ∈ Icc 0 t) := l.frame.deriv_lyap (l.times hu) (hs s hu)
    (((orbit_pass (l.times hu)).angular l.frame.pos).trans hj)
  have hm : MonotoneOn (fun s => -lyap E (orbit E x s)) (Icc 0 t) := by
    apply l.mono fun s hu => (hd s hu).choose_spec.1.continuousAt.continuousWithinAt
    intro s hu _
    exact hd s hu
  simpa only [l.zero, neg_le_neg_iff] using
    hm (left_mem_Icc.mpr l.nonneg) (right_mem_Icc.mpr l.nonneg) l.nonneg

end OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global
