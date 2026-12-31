module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Back
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# The kernel criterion
* `Trial.ride`: for corrected flow comparison we ask for kernel segment tests
  and high-regularity tracking by the auxiliary field. After dilation we see
  ordinary local geometry, so we get all-around comparison and the correction is
  regular everywhere. The kernel correction is dilation-covariant with scale
  radial.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing

set_option autoImplicit false
noncomputable section

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cyl Ultra Geometry Geometry.Kernel Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Local convergence -/

abbrev zoom (a : ℝ) (g : Fabric) := Bichar.dilate (Real.exp a) g

theorem zoom_shift (j : ℤ) (g : Fabric) :
    zoom (Cyl.shift j) g = g ∘ dy j := by
  rw [zoom, exp_shift]; rfl

theorem zoom_cd {n : ℕ∞ω} {g : Fabric} (hg : IsCd n g) (a : ℝ) :
    IsCd n (zoom a g) :=
  ⟨by simpa [zoom, Bichar.dilate] using hg.at_zero, fun {x} hx =>
    (hg.contDiffAt (smul_ne_zero (Real.exp_pos a).ne' hx)).comp _
      (contDiffAt_id.const_smul _)⟩

theorem zoom_good {g : Fabric} (hg : Good g) (a : ℝ) : Good (zoom a g) :=
  fun _ hx => hg _ (smul_ne_zero (Real.exp_pos a).ne' hx)

theorem zoom_fixed {g : Fabric} (hg : Render.IsCSS g) (a : ℝ) : zoom a g = g :=
  hg _ (Real.exp_pos _)

theorem zoom_sub {p : ℕ} {g : Fabric} (e : Echo p g) (a : ℝ) (j : ℤ) :
    zoom (a - Cyl.shift (j * p)) g = zoom a g := by
  funext x
  unfold zoom Bichar.dilate
  rw [← e.int_mul j]
  rw [dy, ← exp_shift, ← mul_smul, ← Real.exp_add, add_sub_cancel]

abbrev Local (n : ℕ) (g : Hy Fabric) (w : Fabric) : Prop :=
  TendsCOn n uf (@g) w X

theorem inX {z : Hy (V 4)} (hz : Halo X z) : Ev (z ∈ X) := by
  obtain ⟨_, hx, h⟩ := hz
  exact h.open isOpen_X hx

variable {k n : ℕ}

namespace Local
variable {g h : Hy Fabric} {w : Fabric}

theorem drop (hg : Local k g w) (hk : n ≤ k) : Local n g w :=
  fun x hx => (hg x hx).of_le (by exact_mod_cast hk)

theorem replace (hg : Local k g w) (he : Ev (g = h)) : Local k h w :=
  fun x hx => (hg x hx).congr
    ((tendsto_fst.eventually he).mono fun _ hi => congrFun hi _) .rfl

theorem shadow (hg : Local k g w) (cg : Ev (IsCd k g)) (ch : Ev (IsCd k h))
    (he : ∀ z : Hy (V 4), Halo X z → Near (𝓝 0) (cnorm k (h - g) z)) :
    Local k h w := by
  have cd : Ev (IsCd k (h - g)) := (ch.and cg).mono fun h => h.1.sub h.2
  intro x hx
  have u : TendsCAt k uf (fun _ => h - g) 0 x := by
    apply TendsCAt.of_tendsto_jnorm
    · filter_upwards [tendsto_fst.eventually cd,
        tendsto_snd.eventually (isOpen_X.eventually_mem hx)] with z cz hz
      exact cz.contDiffAt hz
    refine (tendsto_prod_near (jnorm k (h - g)) _).mpr fun z hz => ?_
    have up := ((Near.const 1).max
      ((hz.map_nhds continuous_rad.continuousAt).inv (rad_pos_iff.mpr hx).ne')).pow k
    have p := up.mul (he z ⟨x, hx, hz⟩)
    rw [mul_zero] at p
    refine squeeze_zero' (.of_forall fun i => jnorm_nonneg ..) ?_ p
    filter_upwards [cd, hz.open isOpen_X hx] with i ci hi
    exact jnorm_le_cnorm ci hi
  simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, zero_add] using u.add (hg x hx)

theorem shadow_error (hg : Local k g w) (hh : Local k h w)
    (z : Hy (V 4)) (hz : Halo X z) :
    Near (𝓝 0) (cnorm k (g - h) z) := by
  obtain ⟨x, hx, hzx⟩ := hz
  have u : TendsCAt k uf (fun _ => g - h) (w - w) x := (hg x hx).sub (hh x hx)
  simpa only [Near, sub_self, cnorm_zero_fun] using tendsto_cnorm hx hzx u

theorem move (hg : Local k g w) {a : Hy ℝ} {r : ℝ} (ha : Near (𝓝 r) a) :
    Local k (zoom a g) (zoom r w) := by
  intro x hx
  exact ((tendsCAt_const ha.tendsto.rexp).smul tendsCAt_id).andThen
    (hg _ (smul_ne_zero (Real.exp_pos r).ne' hx))

end Local

/-- Segment tests are requested after arbitrary rescaling, on a finite band. -/
structure Proper (n : ℕ) (s : Scale) (M : ℝ) (p : ℕ) (f g : Fabric) : Prop where
  echo_aux : Echo p f
  echo : Echo p g
  aux : IsCd n f
  cd : IsCd n g
  good : Good g
  tests (a : ℝ) (z) : rad z ∈ Icc M⁻¹ M →
    Test s (met (zoom a f)) (met (zoom a g)) z

/-! ## The kernel criterion -/

def corr (s : Scale) (f g : Fabric) : Corr :=
  device.statCorr (met f) (met g) s rad

theorem corr_zoom (s : Scale) (f g : Fabric) (a : ℝ) :
    (corr s f g).dilate (Real.exp a) = corr s (zoom a f) (zoom a g) := by
  have h : Box.Match 0 (Real.exp a) (corr s f g) (corr s (zoom a f) (zoom a g)) := by
    have eq (g) : met (zoom a g) = box (met g) 0 (Real.exp a) := by
      funext x; rw [box, zero_add]; rfl
    unfold corr Device.statCorr
    rw [eq, eq]
    exact Box.match_corr _ _ _ _ _
      (fun x => by rw [zero_add, rad_smul, abs_of_pos (Real.exp_pos _)]) (fun _ => rfl)
  refine Corr.ext (funext fun x => ?_) (funext fun x => ?_)
  · rw [h.fwd, zero_add]; rfl
  · rw [h.bwd, zero_add]; rfl

theorem span {M : Hy ℝ} (hM : Near atTop M) {r : Hy ℝ} {x : ℝ}
    (hr : Near (𝓝 x) r) : Ev (r ≤ M) :=
  ((hr.mem (ge_mem_nhds (lt_add_one x))).and (near_atTop.mp hM _)).mono fun h =>
    le_trans h.1 h.2

theorem on_band {M : Hy ℝ} (hM : Near atTop M) {z : Hy (V 4)} (hz : Halo X z) :
    Ev (rad z ∈ Icc M⁻¹ M) := by
  obtain ⟨x, hx, hzx⟩ := hz
  have hr := hzx.map_nhds continuous_rad.continuousAt
  have hl : Near (𝓝 0) M⁻¹ := hM.tendsto.inv_tendsto_atTop
  exact ((hl.ev_lt hr (rad_pos_iff.mpr hx)).mono fun h => h.le).and (span hM hr)

/-- Local shadowing criterion for a ride. The reference field needs the high
regularity shadowing; the vacuum solution need not have that. -/
structure Ticket (n : ℕ) (s : Hy Scale) (M : Hy ℝ) (p : Hy ℕ)
    (f g : Hy Fabric) : Prop where
  high : 60 ≤ n
  scale : Ev (s.Good Kernel.order ∧ M < s.K)
  large : Near atTop M
  proper : Ev (Proper n s M p f g)

/-- The effective field can have any good local limit at each zoom. -/
structure Attempt (n : ℕ) (s : Hy Scale) (M : Hy ℝ) (p : Hy ℕ)
    (f g : Hy Fabric) : Prop extends Ticket n s M p f g where
  limit (a : Hy ℝ) : ∃ w : Fabric, Base w ∧ Local n (zoom a f) w

namespace Attempt
open SmoothBranching.Extensions Ultra.Extensions
variable {s : Hy Scale} {M : Hy ℝ} {p : Hy ℕ} {f g : Hy Fabric}
  (h : Attempt n s M p f g)
include h

theorem aux : Ev (Base f) := by
  refine stable_base (n := n) zero_lt_one fun j => ?_
  obtain ⟨w, b, t⟩ := h.limit (fun [i : UIdx] => Cyl.shift (j i * (1 : ℕ)))
  exact ⟨w, b, t.replace (.of_forall (zoom_shift _ _))⟩

theorem stat {a : Hy ℝ} {w : Fabric} (b : Base w) (ht : Local n (zoom a f) w) :
    Kernel.Stat Kernel.order X (met w) (met (zoom a f)) (met (zoom a g)) s rad where
  op := isOpen_X
  sliced := b.good
  tends := tendsCOn_met (ht.drop h.high)
  inputs z hz := by
    have hn : (60 : ℕ∞ω) ≤ n := by exact_mod_cast h.high
    filter_upwards [h.proper, h.aux, inX hz] with i hi hb hx
    exact ⟨zoom_good hb.good _ _ hx, zoom_good hi.good _ _ hx,
      contDiffAt_met (((zoom_cd hi.cd _).contDiffAt hx).of_le hn)⟩
  good := h.scale.left
  large := tendsto_atTop_mono' _ (h.scale.right.mono fun h => h.le) h.large
  test z hz := by
    filter_upwards [h.proper, on_band h.large hz] with i hi hrad
    exact hi.tests a z hrad
  scale z hz := by
    refine ⟨(inX hz).mono fun hx => ⟨rad_pos_iff.mpr hx, contDiffAt_rad hx⟩, ?_⟩
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨C, -, hc⟩ := (hz.map_nhds ((contDiffAt_rad hx).continuousAt_jnorm
      (k := 60))).bounded
    refine ⟨?_, bound_one_iff.mpr ⟨C, hc.mono fun h => h.le⟩⟩
    have hr := rad_pos_iff.mpr hx
    refine ⟨_, inv_pos.mpr (half_pos hr), ?_⟩
    filter_upwards [(hz.map_nhds continuous_rad.continuousAt).mem
      (le_mem_nhds (half_lt_self hr))] with i h
    simpa only [abs_one, ← div_eq_inv_mul] using
      (one_le_div (half_pos hr)).mpr (le_trans h (le_abs_self (rad z)))

variable [Kernel.API]

theorem regular (hk : k + 6 ≤ n) : Ev (∀ z ∈ X, (corr s f g).Regular k z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  let a : Hy ℝ := ell z
  obtain ⟨w, b, ht⟩ := h.limit a
  have hd : Halo X (dir z) := by
    have hm : Ev (dir z ∈ {x | rad x = 1}) := hz.mono fun h => rad_dir h
    obtain ⟨x, hx, hd⟩ := (isCompact_rad_eq 1).exists_near hm
    exact ⟨x, rad_pos_iff.mp (zero_lt_one.trans_eq (Eq.symm hx)), hd⟩
  have hb : Ev ((corr s (zoom a f) (zoom a g)).Regular k (dir z)) := by
    refine statistical.high (k := k) (h.stat b ht) ?_ _ hd
    intro y hy
    have hn : ((k + 6 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hk
    filter_upwards [h.proper, inX hy] with i hi hiy
    exact ⟨contDiffAt_met (((zoom_cd hi.aux _).contDiffAt hiy).of_le hn),
      contDiffAt_met (((zoom_cd hi.cd _).contDiffAt hiy).of_le hn),
      contDiffAt_rad hiy, contDiffAt_const⟩
  filter_upwards [hb, hz] with i hi hzi
  have hm : Box.Match 0 (Real.exp a) (corr s f g) ((corr s f g).dilate (Real.exp a)) :=
    ⟨fun _ => by rw [zero_add]; rfl, fun _ => by rw [zero_add]; rfl⟩
  rwa [← corr_zoom, hm.regular_iff (Real.exp_pos _).ne', zero_add, exp_ell hzi,
    rad_smul_dir] at hi

theorem base : Ev (Base g) := by
  refine stable_base_met (n := 0) zero_lt_one fun j => ?_
  obtain ⟨w, b, ht⟩ := h.limit (fun [i : UIdx] => Cyl.shift (j i * (1 : ℕ)))
  have t := (h.stat b ht).plus.metric
  simp only [zoom_shift] at t
  exact ⟨w, b, t⟩

end Attempt

/-- The limits depend only on the cycle phase. -/
structure Trial (n : ℕ) (s : Hy Scale) (M : Hy ℝ) (p q : Hy ℕ)
    (f g : Hy Fabric) (w : ℝ → Fabric) : Prop extends Looping (Cyl.shift p) (Cyl.shift q),
    Ticket n s M p f g where
  base (u) : Base (w u)
  even (u) : w (-u) = w u
  follows {a : Hy ℝ} {u : ℝ} : Tick (Cyl.shift q) a u → Local n (zoom a f) (w u)

namespace Trial
variable {s : Hy Scale} {M : Hy ℝ} {p q : Hy ℕ} {f g : Hy Fabric} {w : ℝ → Fabric}
  (h : Trial n s M p q f g w)
include h

theorem attempt : Attempt n s M p f g := by
  refine ⟨h.toTicket, fun a => ?_⟩
  obtain ⟨u, ht⟩ := exists_tick (Cyl.shift q) a
  exact ⟨_, h.base u, h.follows ht⟩

variable [Kernel.API]

theorem ride (hk : k + 6 ≤ n) : Ride k p g f (corr s f g) w q where
  toLooping := h.toLooping
  periodic := h.proper.mono fun hi => hi.echo
  periodic_aux := h.proper.mono fun hi => hi.echo_aux
  periodic_corr := h.proper.mono fun hi => by
    rw [corr_zoom, zoom_shift, zoom_shift]
    exact congrArg₂ (corr s) (funext hi.echo_aux) (funext hi.echo)
  base_seed := h.base
  even := h.even
  regular := by
    have hn : (k : ℕ∞ω) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    filter_upwards [h.proper, h.attempt.regular hk] with i hi hr z hz
    exact ⟨(hi.cd.contDiffAt hz).of_le hn, (hi.aux.contDiffAt hz).of_le hn, hr z hz⟩
  plus ht := by
    simp only [corr_zoom]
    exact (h.attempt.stat (h.base _) (h.follows ht)).plus
  aux ht := (h.follows ht).drop (by omega)

end Trial

theorem period_length (q : ℕ) (hq : 0 < q) :
    Tendsto (fun N : ℕ => Cyl.shift (N * q : ℕ)) atTop atTop := by
  simp only [Nat.cast_mul, shift_mul, Int.cast_natCast]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (shift_pos (by exact_mod_cast hq))

theorem exists_long_repeat {q : Hy ℕ} (hq : Ev (0 < q)) :
    ∃ N : Hy ℕ, Near atTop (Cyl.shift (N * q : ℕ)) := by
  refine ⟨UIdx.index, ?_⟩
  have h : Near atTop (UIdx.index * q) := near_atTop.mpr fun n =>
    ((ev_index n).and hq).mono fun ⟨hne, hp⟩ => hne.trans (Nat.le_mul_of_pos_right _ hp)
  have e : Tendsto (fun N : ℕ => Cyl.shift N) atTop atTop := by
    simpa only [mul_one] using period_length 1 Nat.one_pos
  exact e.comp h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing
