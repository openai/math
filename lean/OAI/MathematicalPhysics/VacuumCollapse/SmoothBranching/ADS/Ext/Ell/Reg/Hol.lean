module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.RegTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Holo
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Schwarz

/-! # Estimates for bounded holomorphic germs -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped FastInstances FastInstances.Normed Ana.FastC
open Filter Metric Set Ultra

theorem halo_zero {E : Type*} [SeminormedAddCommGroup E] {x : Hy E} :
    Halo 0 x ↔ ‖x‖ ≺ 1 := by simp [Halo]

theorem halo_prod {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {x y : Hy (E × F)} :
    Halo x y ↔ Halo x.1 y.1 ∧ Halo x.2 y.2 := by
  simp only [halo_iff, mem_ball, Prod.dist_eq, max_lt_iff, ev_and, forall_and]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

namespace HolBound

variable {f : Hy (E → F)} {x y z : Hy E}

theorem mono (h : HolBound x f) (hy : Halo x y) : HolBound y f :=
  fun z hz => h z (hy.trans hz)

theorem diff (h : HolBound x f) : Ev (DifferentiableAt ℂ f x) :=
  (h _ (.refl _)).1

theorem val (h : HolBound x f) : ‖f x‖ ≲ 1 :=
  (h _ (.refl _)).2

theorem const {a : Hy F} (ha : ‖a‖ ≲ 1) : HolBound x (fun _ => a) :=
  fun _ _ => ⟨.of_forall (differentiableAt_const _), ha⟩

theorem zero : HolBound x (fun _ => (0 : F)) :=
  const (by simp only [norm_zero]; exact .zero)

theorem cong (h : HolBound x f) {g : Hy (E → F)}
    (he : ∀ y : Hy E, Halo x y → Ev (f y = g y)) : HolBound x g := by
  intro y hy
  obtain ⟨r, hr, hfg⟩ := halo_saturate (fun z => f z = g z) he
  refine ⟨?_, (Bound.of_ev_eq ((he y hy).mono (fun e => congrArg norm e.symm))).trans
    (h y hy).2⟩
  filter_upwards [hfg, hy.ball hr, (h y hy).1] with _ he hy hf
  exact hf.congr_of_eventuallyEq (mem_of_superset (isOpen_ball.mem_nhds hy)
    (fun _ hz => (he _ hz).symm))

theorem add (h : HolBound x f) {g : Hy (E → F)} (h' : HolBound x g) :
    HolBound x (fun y => f y + g y) :=
  fun y hy =>
    let h := h y hy
    let h' := h' y hy
    ⟨(h.1.and h'.1).mono (fun e => e.1.add e.2),
      (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans
        (h.2.add h'.2)⟩

theorem neg (h : HolBound x f) : HolBound x (fun y => -f y) :=
  fun y hy => ⟨(h y hy).1.mono DifferentiableAt.neg, by simpa using (h y hy).2⟩

theorem sub (h : HolBound x f) {g : Hy (E → F)} (h' : HolBound x g) :
    HolBound x (fun y => f y - g y) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem prodMk (h : HolBound x f) {g : Hy (E → G)} (h' : HolBound x g) :
    HolBound x (fun y => (f y, g y)) :=
  fun y hy =>
    let h := h y hy
    let h' := h' y hy
    ⟨(h.1.and h'.1).mono (fun e => e.1.prodMk e.2),
      (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
        (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))).trans
        (h.2.add h'.2)⟩

theorem edge : HolBound x (fun y => y - x) := by
  intro y hy
  simp only [← dist_eq_norm]
  exact ⟨.of_forall (differentiableAt_id.sub_const _), StrictBound.bound hy⟩

theorem id (hx : ‖x‖ ≲ 1) : HolBound x (fun y => y) := by
  simpa only [sub_add_cancel] using edge.add (x := x) (const hx)

theorem cost_to_ball (A : Hy ℝ)
    (h : ∀ y : Hy E, Halo x y → Ev (DifferentiableAt ℂ f y) ∧ ‖f y‖ ≲ A) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, Ev (DifferentiableOn ℂ f (ball x r) ∧
      ∀ y ∈ ball x r, ‖f y‖ ≤ C * |A|) := by
  obtain ⟨r, hr, N, e⟩ := halo_saturate_nat
    (fun y n => DifferentiableAt ℂ f y ∧ ‖f y‖ ≤ n * |A|) (by
      intro y m hy hm
      refine (h y hy).1.and ?_
      obtain ⟨d, _, hd⟩ := (h y hy).2
      filter_upwards [hd, near_atTop.mp (hm.map tendsto_natCast_atTop_atTop) d] with _ hd hm
      exact ((le_abs_self _).trans hd).trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _)))
  exact ⟨r, hr, N, e.mono fun e =>
    ⟨fun _ hy => (e _ hy).1.differentiableWithinAt, fun _ hy => (e _ hy).2⟩⟩

theorem cost_lip {A : Hy ℝ}
    (h : ∀ y : Hy E, Halo x y → Ev (DifferentiableAt ℂ f y) ∧ ‖f y‖ ≲ A)
    (hy : Halo x y) : dist (f y) (f x) ≲ A * dist y x := by
  obtain ⟨r, hr, C, e⟩ := cost_to_ball A h
  refine Bound.of_at ((C+C)/r) ?_
  filter_upwards [e, hy.ball hr] with _ e hy
  rw [abs_of_nonneg dist_nonneg, abs_mul, abs_of_nonneg dist_nonneg, ← mul_assoc,
    div_mul_eq_mul_div, add_mul]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball e.1
    (fun _ hz => (dist_le_norm_add_norm ..).trans
      (add_le_add (e.2 _ hz) (e.2 _ (mem_ball_self hr)))) hy

theorem lip (h : HolBound x f) (hy : Halo x y) (hz : Halo x z) :
    dist (f y) (f z) ≲ dist y z := by
  simpa only [one_mul] using cost_lip (h.mono hz) (hz.symm.trans hy)

theorem maps (h : HolBound x f) (hy : Halo x y) : Halo (f x) (f y) :=
  (h.lip hy (.refl _)).trans_strict hy

theorem comp (h : HolBound x f) {g : Hy (F → G)} (hg : HolBound (f x) g) :
    HolBound x (fun y => g (f y)) :=
  fun y hy =>
    let hy' := hg _ (h.maps hy)
    ⟨(hy'.1.and (h y hy).1).mono (fun e => e.1.comp _ e.2), hy'.2⟩

theorem of_clm {L : Hy (E →L[ℂ] F)} (hL : ‖L‖ ≲ 1) (hx : ‖L x‖ ≲ 1) :
    HolBound x (fun y => L y) := by
  have he : HolBound x (fun y => L (y - x)) := by
    intro y hy
    refine ⟨.of_forall (L.differentiableAt.comp y (differentiableAt_id.sub_const _)),
      (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))).trans ?_⟩
    simpa only [← dist_eq_norm, one_mul] using hL.mul (StrictBound.bound hy)
  simpa only [map_sub, sub_add_cancel] using he.add (const hx)

theorem map_clm (h : HolBound x f) {L : Hy (F →L[ℂ] G)} (hL : ‖L‖ ≲ 1) :
    HolBound x (fun y => L (f y)) :=
  h.comp (of_clm hL <|
    (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm _))).trans
      (by simpa only [mul_one] using hL.mul h.val))

theorem map (h : HolBound x f) (L : F →L[ℂ] G) :
    HolBound x (fun y => L (f y)) :=
  h.map_clm (.const _)

theorem precomp (h : HolBound x f) {g : Hy (G → E)} {u : Hy G}
    (hg : ∀ y : Hy G, Halo u y → Ev (DifferentiableAt ℂ g y) ∧ Halo x (g y)) :
    HolBound u (fun y => f (g y)) :=
  fun y hy => let hy' := h _ (hg y hy).2
              ⟨(hy'.1.and (hg y hy).1).mono (fun e => e.1.comp _ e.2), hy'.2⟩

theorem of_standard {x : E} {f : E → F}
    (h : ∀ᶠ y in nhds x, DifferentiableAt ℂ f y) : HolBound x f := by
  obtain ⟨C, hC⟩ := exists_gt ‖f x‖
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp
    (h.and (h.self_of_nhds.continuousAt.norm (ge_mem_nhds hC)))
  exact holBound_iff.mpr ⟨r, hr, C, .of_forall he⟩

theorem rem (h : HolBound x f) (hy : Halo x y) :
    ‖f y - f x - fderiv ℂ f x (y - x)‖ ≲ dist y x ^ 2 := by
  obtain ⟨r, hr, C, e⟩ := holBound_iff.mp h
  refine Bound.of_at (4 * C / r ^ 2) ?_
  filter_upwards [e, hy.ball hr] with _ e hy
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (sq_nonneg _), div_mul_eq_mul_div,
    mul_div_assoc, ← div_pow]
  exact Ana.Holo.norm_remainder_le hr
    (fun _ hz => (e _ hz).1.differentiableWithinAt) (fun _ hz => (e _ hz).2) hy

theorem rect (h : HolBound x f) {u : Hy E} (hy : Halo x y) (hu : Halo 0 u) :
    dist (f (y + u) - f y) (f (x + u) - f x) ≲ ‖u‖ * dist y x := by
  apply cost_lip (f := fun z => f (z + u) - f z) _ hy
  intro z hz
  have hz' : Halo x (z + u) := hz.trans (by
    simpa only [Halo, dist_eq_norm, add_sub_cancel_left, sub_zero] using hu)
  refine ⟨?_, ?_⟩
  · filter_upwards [(h z hz).1, (h _ hz').1] with _ hz hz'
    exact (DifferentiableAt.comp (f := fun z => z + u) z hz'
      (differentiableAt_id.add_const _)).sub hz
  · simpa only [dist_eq_norm, add_sub_cancel_left] using h.lip hz' hz

end HolBound

/-! ## Flatness in one variable -/

/-- A bounded holomorphic two-input germ around zero, vanishing through
first order in the second input when the first input is zero. -/
structure Flat (f : Hy (E × F → G)) : Prop where
  hol : HolBound 0 f
  zero : Ev (f 0 = 0)
  deriv : Ev (HasFDerivAt (fun y => f (0, y)) (0 : F →L[ℂ] G) 0)

namespace Flat

variable {f : Hy (E × F → G)}

theorem quadratic (h : Flat f) {y : Hy F} (hy : Halo 0 y) :
    ‖f (0, y)‖ ≲ ‖y‖ ^ 2 := by
  have he : HolBound 0 (fun y => f (0, y)) :=
    (HolBound.zero.prodMk (HolBound.id (by simp only [norm_zero]; exact .zero))).comp h.hol
  refine (he.rem hy).congr ?_ (.of_forall (by simp))
  filter_upwards [h.zero, h.deriv] with _ h0 hd
  rw [hd.fderiv]
  change f (0, 0) = 0 at h0
  simp [h0]

theorem flat (h : Flat f) {x : Hy E} {y z : Hy F}
    (hx : Halo 0 x) (hy : Halo 0 y) (hz : Halo 0 z) :
    dist (f (x, y)) (f (x, z)) ≺₀ dist y z := by
  have hu : Halo 0 (y - z) := halo_zero.mpr (by
    simpa only [Halo, dist_eq_norm] using hz.symm.trans hy)
  have hp : Halo 0 (x, z) := halo_prod.mpr ⟨hx, hz⟩
  have he := h.hol.rect hp (u := (0, y - z)) (halo_prod.mpr ⟨.refl _, hu⟩)
  simp only [Prod.mk_add_mk, add_zero, add_sub_cancel, zero_add, Prod.norm_def,
    norm_zero, max_eq_right dist_nonneg, ← dist_eq_norm] at he
  refine (Bound.of_le (.of_forall dist_nonneg) ?_).trans_little
    (Little.add (he.trans_little ?_) ((h.quadratic hu).trans_little ?_))
  · filter_upwards [h.zero] with _ h0
    rw [h0, sub_zero]
    rw [dist_eq_norm, ← dist_zero_right, ← dist_zero_right]
    exact dist_triangle ..
  · simpa only [mul_one] using (Bound.refl (dist y z)).mul_little (StrictBound.little hp)
  · simpa only [pow_two, mul_one, dist_eq_norm] using
      (Bound.refl ‖y - z‖).mul_little (halo_zero.mp hu).little

theorem to_halo (h : Flat f) {x : Hy (E × F)} (hx : Halo 0 x) : Halo 0 (f x) := by
  have h0 : Halo 0 (f 0) := by
    refine halo_iff.mpr fun _ hr => ?_
    filter_upwards [h.zero] with _ e
    exact e.symm ▸ mem_ball_self hr
  exact h0.trans (h.hol.maps hx)

end Flat

/-! ## Holomorphic implicit solution -/

private theorem fix_lemma [CompleteSpace F] {r : ℝ} (hr : 0 < r)
    {f : E × F → F} {s : Set E} (hs : IsOpen s)
    (h : ∀ x ∈ s, ∀ y, ‖y‖ ≤ r →
      DifferentiableAt ℂ f (x, y) ∧ ‖f (x, y)‖ ≤ r ∧
      ∀ z, ‖z‖ ≤ r → dist (f (x, y)) (f (x, z)) ≤ 2⁻¹ * dist y z) :
    ∃ g, ∀ x ∈ s, DifferentiableAt ℂ g x ∧ ‖g x‖ ≤ r ∧ f (x, g x) = g x := by
  have h0 : ‖(0 : F)‖ ≤ r := by simpa using hr.le
  have ex : ∀ x ∈ s, ∃ y, ‖y‖ ≤ r ∧ f (x, y) = y := by
    intro x hx
    let t := {y : F | ‖y‖ ≤ r}
    have ht : IsClosed t := isClosed_le continuous_norm continuous_const
    have hf : MapsTo (fun y => f (x, y)) t t := fun y hy => (h x hx y hy).2.1
    have hc : ContractingWith (⟨2⁻¹, by norm_num⟩ : NNReal)
        (MapsTo.restrict _ _ _ hf) :=
      ⟨(by change (2:ℝ)⁻¹ < 1; norm_num), LipschitzWith.of_dist_le_mul fun y z =>
        (h x hx y y.property).2.2 z z.property⟩
    obtain ⟨y, hy, he, _⟩ := hc.exists_fixedPoint' ht.isComplete hf h0 (edist_ne_top _ _)
    exact ⟨y, hy, he⟩
  choose! g hg he using ex
  let step : (E → F) → (E → F) := fun v x => f (x, v x)
  let u (n : ℕ) := step^[n] 0
  have us (n) : u (n+1) = step (u n) := Function.iterate_succ_apply' ..
  have hd (n) : ∀ x ∈ s, DifferentiableAt ℂ (u n) x ∧ ‖u n x‖ ≤ r := by
    induction n with
    | zero => exact fun _ _ => ⟨differentiableAt_const 0, h0⟩
    | succ n ih =>
      rw [us]
      intro x hx
      have hz := h x hx _ (ih x hx).2
      exact ⟨DifferentiableAt.comp (f := fun y => (y, u n y)) x hz.1
        (differentiableAt_id.prodMk (ih x hx).1), hz.2.1⟩
  have he' (x) (hx : x ∈ s) (n) : dist (g x) (u n x) ≤ (2⁻¹)^n * r := by
    induction n with
    | zero =>
      simpa only [pow_zero, one_mul, u, Function.iterate_zero_apply, Pi.zero_apply,
        dist_zero_right] using hg x hx
    | succ n ih =>
      rw [us, ← he x hx, pow_succ', mul_assoc]
      exact ((h x hx _ (hg x hx)).2.2 _ (hd n x hx).2).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hu : TendstoUniformlyOn u g atTop s := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
      (by norm_num)).mul_const r
    rw [zero_mul] at ht
    refine Metric.tendstoUniformlyOn_iff.mpr fun _ hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
    exact (he' x hx n).trans_lt hn
  have hdg := Ana.Holo.limit hs hu (.of_forall (fun n _ hx =>
    (hd n _ hx).1.differentiableWithinAt))
  exact ⟨g, fun x hx => ⟨hdg.differentiableAt (hs.mem_nhds hx), hg x hx, he x hx⟩⟩

/-- A bounded holomorphic germ of solutions. Every solution in the
zero halo agrees with this germ. -/
theorem Flat.solve [CompleteSpace F] {f : Hy (E × F → F)} (h : Flat f) :
    ∃ g : Hy (E → F), HolBound 0 g ∧
      ∀ x : Hy E, Halo 0 x →
        Ev (f (x, g x) = g x) ∧
        ∀ y : Hy F, Halo 0 y → Ev (f (x, y) = y) → Ev (g x = y) := by
  -- Uniform neighborhood of contraction.
  obtain ⟨r, hr, hc⟩ := halo_saturate
    (fun p : E × F × F =>
      DifferentiableAt ℂ f (p.1, p.2.1) ∧
      dist (f (p.1, p.2.1)) (f (p.1, p.2.2)) ≤ 2⁻¹ * dist p.2.1 p.2.2)
    (x := 0) (by
      intro p hp
      obtain ⟨hx, hp⟩ := halo_prod.mp hp
      obtain ⟨hy, hz⟩ := halo_prod.mp hp
      refine (h.hol (p.1, p.2.1) (halo_prod.mpr ⟨hx, hy⟩)).1.and ?_
      simpa only [abs_of_nonneg dist_nonneg] using
        h.flat hx hy hz (by norm_num : (0:ℝ) < 2⁻¹))
  let d := r / 2
  have hd : 0 < d := half_pos hr
  have hdr : d < r := half_lt_self hr
  let Law : Hy (E → Prop) := fun x => ∀ y, ‖y‖ ≤ d →
    DifferentiableAt ℂ f (x, y) ∧ ‖f (x, y)‖ ≤ d ∧
      ∀ z, ‖z‖ ≤ d → dist (f (x, y)) (f (x, z)) ≤ 2⁻¹ * dist y z
  obtain ⟨s, hs, hs'⟩ := halo_saturate Law (x := 0) (by
    intro x hx
    have hz := (h.to_halo (x := (x, 0))
      (halo_prod.mpr ⟨hx, .refl _⟩)).ball (half_pos hd)
    filter_upwards [hx.ball hr, hc, hz] with _ hx hc hz y hy
    have hp (z : F) (hz : ‖z‖ ≤ d) : (x, y, z) ∈ ball 0 r := by
      rw [mem_ball_zero_iff]
      exact max_lt (mem_ball_zero_iff.mp hx)
        (max_lt (hy.trans_lt hdr) (hz.trans_lt hdr))
    have hc' := hc _ (hp 0 (by simpa using hd.le))
    refine ⟨hc'.1, ?_, fun z hz => (hc _ (hp z hz)).2⟩
    rw [← dist_zero_right]
    exact (dist_triangle _ (f (x, 0)) _).trans ((add_le_add hc'.2
      (mem_ball.mp hz).le).trans (by
        rw [dist_zero_right]
        linarith only [hy])))
  obtain ⟨g, hg⟩ := ev_exists.mp (hs'.mono
    (by intro _; exact fix_lemma hd isOpen_ball (f := f)))
  refine ⟨g, holBound_iff.mpr ⟨s, hs, d, ?_⟩, fun x hx => ⟨?_, fun y hy he => ?_⟩⟩
  · filter_upwards [hg] with _ hg x hx using ⟨(hg _ hx).1, (hg _ hx).2.1⟩
  · filter_upwards [hg, hx.ball hs] with _ hg hx using (hg _ hx).2.2
  · filter_upwards [hs', hg, hx.ball hs, hy.ball hd, he] with _ h hg hx hy he
    have hc := (h _ hx _ (hg _ hx).2.1).2.2 y (mem_ball_zero_iff.mp hy).le
    rw [(hg _ hx).2.2, he] at hc
    exact dist_le_zero.mp (by linarith only [hc])

/-! ## Lift to pairs

A pair represents a value and a divided difference (parameter d).
Essential fact: flatness lifts even when the germ varies slightly
(bounded variation compared to d). Moreover for tiny constituent
inputs we need only a bounded input divided difference to get
a *tiny* output divided difference.
-/

namespace Flat

def pair (d : ℝ) (a b : F) : F × F :=
  (a, (d : ℂ)⁻¹ • (b - a))

def join (d : ℝ) (z : F × F) : F :=
  z.1 + (d : ℂ) • z.2

theorem join_pair (d : ℝ) (a b : F) (h : d = 0 → a = b) :
    join d (pair d a b) = b := by
  unfold join pair
  by_cases hd : d = 0
  · simp [h hd]
  · dsimp only
    rw [smul_inv_smul₀ (by exact_mod_cast hd), add_sub_cancel]

def liftFn (d : ℝ) (f g : E × F → G) (p : E × F × F) : G × G :=
  pair d (f (p.1, p.2.1)) (g (p.1, join d p.2))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem liftFn_pair (d : ℝ) (f g : E × F → G) (x : E) (a b : F) (h : d = 0 → a = b) :
    liftFn d f g (x, pair d a b) = pair d (f (x, a)) (g (x, b)) := by
  unfold liftFn
  dsimp only
  rw [join_pair _ _ _ h]
  rfl

variable {f g : Hy (E × F → G)} {d : Hy ℝ}

private theorem cancel (d : Hy ℝ) : |d|⁻¹ * d ≲ 1 :=
  Bound.of_abs_le (.of_forall (by
    intro _
    rw [abs_mul, abs_inv, abs_abs, abs_one]
    by_cases hd : |d| = 0
    · simp [hd]
    · exact (inv_mul_cancel₀ hd).le))

theorem pair_halo (hf : Flat f) (hg : Flat g)
    (h : ∀ p : Hy (E × F), Halo 0 p → dist (f p) (g p) ≲ d)
    {x : Hy E} {y z : Hy F}
    (hx : Halo 0 x) (hy : Halo 0 y) (hz : Halo 0 z) (hyz : dist z y ≲ d) :
    Halo 0 (pair d (f (x, y)) (g (x, z))) := by
  have hp : Halo 0 (x, y) := halo_prod.mpr ⟨hx, hy⟩
  refine halo_prod.mpr ⟨hf.to_halo hp, ?_⟩
  have h₁ := HolBound.cost_lip (A := d) (f := fun p => f p - g p)
    (fun p hp => ⟨((hf.hol.sub hg.hol) p hp).1, by simpa [dist_eq_norm] using h p hp⟩) hp
  have h₂ : dist (g (x,z)) (f (x,y)) ≺₀ d := by
    refine (Bound.of_le (.of_forall dist_nonneg) (.of_forall (dist_triangle ..))).trans_little
      (((hg.flat hx hz hy).trans_bound hyz).add
        ((Bound.of_ev_eq ?_).trans_little (h₁.trans_little (by
          simpa only [mul_one] using (Bound.refl d).mul_little (StrictBound.little hp)))))
    filter_upwards [hf.zero, hg.zero] with _ hf hg
    rw [hf, hg, sub_self, dist_zero_right, ← dist_eq_norm]
    exact dist_comm ..
  -- divide by d
  refine halo_zero.mpr (little_one_iff.mp ?_)
  simp only [pair, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
  exact ((Bound.refl _).mul_little h₂).trans_bound (cancel d)

theorem lift (hf : Flat f) (hg : Flat g)
    (h : ∀ p : Hy (E × F), Halo 0 p → dist (f p) (g p) ≲ d) (hd : d ≲ 1) :
    Flat (liftFn d f g) := by
  constructor
  · intro p hp
    obtain ⟨hx, hp⟩ := halo_prod.mp hp
    obtain ⟨hy, hy'⟩ := halo_prod.mp hp
    have e : dist (join d p.2) p.2.1 ≺₀ d := by
      simpa only [join, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, mul_one] using (abs_same d).1.mul_little (halo_zero.mp hy').little
    have hz : Halo 0 (join d p.2) := hy.trans (little_one_iff.mp (e.trans_bound hd))
    refine ⟨?_, (halo_zero.mp (hf.pair_halo hg h hx hy hz e.bound)).bound⟩
    filter_upwards [(hf.hol (p.1, p.2.1) (halo_prod.mpr ⟨hx, hy⟩)).1,
      (hg.hol (p.1, join d p.2) (halo_prod.mpr ⟨hx, hz⟩)).1] with _ hf hg
    have hf' := hf.comp (f := fun q : E × F × F => (q.1, q.2.1)) p
      (differentiableAt_fst.prodMk differentiableAt_snd.fst)
    have hg' := hg.comp (f := fun q : E × F × F => (q.1, join d q.2)) p
      (differentiableAt_fst.prodMk (differentiableAt_snd.fst.add
        (differentiableAt_snd.snd.const_smul _)))
    exact hf'.prodMk ((hg'.sub hf').const_smul _)
  · filter_upwards [hf.zero, hg.zero] with _ hf hg
    change f (0, 0) = 0 at hf
    change g (0, 0) = 0 at hg
    simp [liftFn, pair, join, hf, hg]
  · filter_upwards [hf.deriv, hg.deriv] with _ hf hg
    have he : join d (0 : F × F) = 0 := by simp [join]
    rw [← he] at hg
    have hj : DifferentiableAt ℂ (join d) (0 : F × F) :=
      differentiableAt_fst.add (differentiableAt_snd.const_smul _)
    have hf' := hf.comp (f := Prod.fst) (0 : F × F) (differentiableAt_fst.hasFDerivAt)
    have hg' := hg.comp 0 hj.hasFDerivAt
    have ht := hf'.prodMk ((hg'.sub hf').const_smul (d:ℂ)⁻¹)
    simp at ht
    exact ht

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem map_clm (h : Flat f) {L : Hy (G →L[ℂ] W)} (hL : ‖L‖ ≲ 1) :
    Flat (fun p => L (f p)) where
  hol := h.hol.map_clm hL
  zero := by
    filter_upwards [h.zero] with _ h
    rw [h, map_zero]
  deriv := by
    filter_upwards [h.deriv] with _ h
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using L.hasFDerivAt.comp _ h

theorem pull_clm (h : Flat f) {L : Hy (W →L[ℂ] F)} (hL : ‖L‖ ≲ 1) :
    Flat (fun p => f (p.1, L p.2)) where
  hol := by
    have hi := HolBound.id (E := E × W) (x := 0) (by simp only [norm_zero]; exact .zero)
    apply HolBound.comp ((hi.map (.fst ..)).prodMk ((hi.map (.snd ..)).map_clm hL))
    simp only [map_zero]
    exact h.hol
  zero := by
    filter_upwards [h.zero] with _ h
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero]
    exact h
  deriv := by
    filter_upwards [h.deriv] with _ h
    rw [← L.map_zero] at h
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using h.comp _ L.hasFDerivAt

end Flat

theorem HolBound.fderiv [FiniteDimensional ℂ E] [CompleteSpace F]
    {f : Hy (E → F)} {x : Hy E} (h : HolBound x f) :
    HolBound x (fderiv ℂ f) := by
  intro y hy
  obtain ⟨r, hr, C, e⟩ := holBound_iff.mp (h.mono hy)
  have e' : Ev (DifferentiableOn ℂ f (ball y r)) :=
    e.mono (fun h _ hz => (h _ hz).1.differentiableWithinAt)
  refine ⟨?_, (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (.const (2 * C / r))⟩
  · filter_upwards [e'] with _ h
    exact (Ana.Holo.differentiableOn_fderiv isOpen_ball h).differentiableAt (ball_mem_nhds y hr)
  · filter_upwards [e', e] with _ h e
    exact Ana.Holo.norm_fderiv_le hr h (fun _ hz => (e _ hz).2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
