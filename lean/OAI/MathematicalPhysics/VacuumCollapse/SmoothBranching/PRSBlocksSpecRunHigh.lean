module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Piccolo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# High-frequency exclusion

PRS I.C.4; SB Rb7. No loud track exists. After the horizon
estimates, propagate smallness of the transport
component, then the regular metric variables, then the center
coefficients and the remaining metric variable.

This completes `WheelAPI`.

### Horizon estimates

For the high-frequency proof, control along a `Circle`.
Away from the horizon (`Warm`), we use ordinary joint continuity.
Right next to it (`Cold`), use instead the collar expansions
and the scaled instruments of `Lens`.

We also prove estimates on the stress. In particular, its operator
on the metric alone is bounded in both regimes. This uses the
power x^b for each tail factor (background gas).

Then the horizon argument: `Loud.first`, `packet` (metric u and
both gas wings are O(r)); `zero`, `edge` (zero endpoint data,
smallness of X).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open Ultra.Extensions
open scoped RealArith

section
namespace PRS.Spec.Run.Piccolo

open Set Filter Function Ultra Wing Polaris Sphere
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

open Lens

variable {m : ℕ}

/-! ## Key fields -/

namespace Key

variable (k : Key)

def radius (r : ℝ) : ℂ := k.g.R (k.y r)

def part (r z : ℝ) := particle k.g (k.y r) z

def gust (r z : ℝ) :=
  gasSource (m := m) (k.par r).l (ray (-(r^2)) z) (k.part r z)

def treble (r : ℝ) : Instrument m := flute k.p k.i (r^2)

def bass (r : ℝ) : Instrument m := drum k.p k.i (r^2)

def power (r : ℝ) := fade (k.p.b k.i) (r^2)

def cord (r : ℝ) := k.power r / (r : ℂ)^2

theorem pow_eq {r : ℝ} (hr : 0 < r) : k.power r = k.cord r * (r : ℂ)^2 :=
  (div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))).symm

theorem pow_ne {r : ℝ} (hr : 0 < r) : k.power r ≠ 0 := fade_ne (pow_pos hr _) _

end Key

variable {k : Hy Key} {r z : Hy ℝ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.cReal {w : Hy ℂ} {x : ℂ} (h : Near (𝓝 x) w) :
    Near (𝓝 x.re) w.re :=
  h.map_nhds Complex.continuous_re.continuousAt

theorem negative_limit {w : Hy ℝ} {x : ℂ}
    (n : Near (𝓝 x) (Complex.ofReal w)) (g : Ev (w < 0)) (nz : x ≠ 0) :
    x.re < 0 := by
  have e : Near (𝓝 x.re) w := n.cReal
  apply (e.le (Near.const _) (g.mono fun h => h.le)).lt_of_ne
  intro p
  exact nz ((n.unique e.cofReal).trans (by rw [p, Complex.ofReal_zero]))

namespace Circle

theorem regular (h : Circle k) {R : ℝ} (p : 0 < R) :
    ∃ s > 0, ∃ (P : Params) (V : ℂ), ∀ r : Hy ℝ, Near (𝓝 R) r →
      Near (𝓝 s) (k.speed r) ∧ Near (𝓝 P) (k.par r) ∧ Near (𝓝 V) (k.radius r) := by
  obtain ⟨E, A, c, a, _, _, _, _, g, o, mem, n, fit⟩ := h
  have pow := pow_pos p 2
  let kk := E.k c (R^2)
  have nk {r : Hy ℝ} (b : Near (𝓝 R) r) :
      Near (𝓝 kk) (Complex.ofReal (k.slope r)) :=
    ((n.cofReal.prodMk (b.pow 2)).map_nhds (g.k.cont _ pow _ mem)).congr
      ((fit.and (b.ev_pos p)).mono fun h => h.1.k _ (pow_pos h.2 _))
  have neg := negative_limit (nk (Near.const R)) (.of_forall (k.neg _)) (g.k_ne _ mem _ pow)
  refine ⟨-2/kk.re, div_pos_of_neg_of_neg (by norm_num) neg, ?_, ?_, ?_⟩
  case refine_3 =>
    intro r b
    have nr := n.cofReal.prodMk (b.pow 2)
    refine ⟨(Near.const _).div (nk b).cReal neg.ne, ?_, ?_⟩
    · refine (((b.pow 2).neg.cofReal.prodMk ((nk b).prodMk
        ((nr.map_nhds (g.l.cont _ pow _ mem)).prodMk
          ((nr.map_nhds (g.dl.cont _ pow _ mem)).prodMk
            (nr.map_nhds (g.dk.cont _ pow _ mem))))))).congr ?_
      filter_upwards [fit, (b.pow 2).ev_pos pow] with _ f u
      simp only [Key.par, params, uncurry_apply_pair, f.l _ u, f.dl _ u, f.dk _ u, k.q]
      rfl
    · exact (nr.map_nhds (g.R.cont _ pow _ mem)).congr
        ((fit.and ((b.pow 2).ev_pos pow)).mono fun h => h.1.R _ h.2)

theorem regular_part (h : Circle k) {R : ℝ} (p : 0 < R) (Z : ℝ) :
    ∃ P : Particle, ∀ r z : Hy ℝ, Near (𝓝 R) r → Near (𝓝 Z) z →
      Near (𝓝 P) (k.part r z) := by
  obtain ⟨E, A, c, a, _, _, _, _, g, _, m, n, fit⟩ := h
  have pow := pow_pos p 2
  refine ⟨(E.f c (R^2) Z, E.fy c (R^2) Z, E.zfz c (R^2) Z), fun r z b d => ?_⟩
  have nz := n.cofReal.prodMk ((b.pow 2).prodMk d)
  refine ((nz.map_nhds (g.f.cont _ pow _ _ m)).prodMk
    ((nz.map_nhds (g.fy.cont _ pow _ _ m)).prodMk
      (nz.map_nhds (g.zfz.cont _ pow _ _ m)))).congr ?_
  filter_upwards [fit, (b.pow 2).ev_pos pow] with _ f u
  exact Prod.ext (f.f _ u _) (Prod.ext (f.fy _ u _) (f.zfz _ u _))

theorem gust (h : Circle k) {R Z : ℝ} (p : 0 < R) (q : 0 < Z) :
    ∃ B, ∀ r z : Hy ℝ, Near (𝓝 R) r → Near (𝓝 Z) z →
      Near (𝓝 B) (k.gust (m := m) r z) := by
  obtain ⟨_, _, _, _, e⟩ := h.regular p
  obtain ⟨_, j⟩ := h.regular_part p Z
  have ray := (contDiffAt_ray (r := 0) (x := (-(R^2), Z)) contDiffAt_fst contDiffAt_snd
    q.ne').continuousAt
  exact ⟨_, fun r z b d =>
    ((Near.const (1 : ℂ)).prodMk
      ((e r b).2.1.snd.snd.fst.prodMk ((((b.pow 2).neg.prodMk d).map_nhds ray).prodMk
        (j r z b d)))).map_nhds contDiff_gasScale.continuous.continuousAt⟩

end Circle

/-! ## Horizon regime -/

theorem cpow_small (g : Cold r) {b : Hy ℂ} {B : ℂ} (p : 0 < B.re)
    (n : Near (𝓝 B) b) : Tiny ((r : ℂ)^b) := by
  have t : Tiny (r ^ b.re) := by
    have j := g.tiny.near.tendsto.rpow n.cReal.tendsto (Or.inr p)
    rw [Real.zero_rpow p.ne'] at j
    exact j
  exact t.dominates (g.pos.mono fun h => (Complex.norm_cpow_eq_rpow_re_of_pos h b).le)

theorem cpow_bdd (g : Cold r) {b : Hy ℂ} (p : Ev (0 ≤ b.re)) :
    Loose ((r : ℂ)^b) := by
  refine ⟨1, ?_⟩
  filter_upwards [g.small, p] with _ j p
  rw [Complex.norm_cpow_eq_rpow_re_of_pos j.1]
  exact Real.rpow_le_one j.1.le j.2.le p

theorem Cold.squared (g : Cold r) : Cold (r^2) :=
  ⟨by simpa only [Tiny, sq, mul_zero] using g.tiny.near.pow 2,
    g.pos.mono fun p => pow_pos p _⟩

theorem Cold.cord (g : Cold r) : Loose (k.cord r) := by
  refine (cpow_bdd g.squared (b := (k.p.b k.i : ℂ)-1) ?_).congr ?_
  · refine .of_forall ?_
    intro
    simpa using k.hp.one_le_b k.i
  · filter_upwards [g.pos] with _ p
    rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr (pow_pos p 2).ne'), Complex.cpow_one,
      Key.cord, Key.power, fade, Complex.ofReal_pow]

theorem Cold.power (g : Cold r) : Tiny (k.power r) :=
  (g.cord.mulT g.squared.tiny.ofReal).congr (g.pos.mono fun p => by rw [k.pow_eq p, Complex.ofReal_pow])

namespace Circle

open Pair.Arc

theorem collar (h : Circle k) (hr : Cold r) :
    Loose (k.par r) ∧ (∃ s ≥ (2 : ℝ), Near (𝓝 s) (k.speed r)) ∧
      (∀ m, Loose (k.treble (m := m) r) ∧ Loose (k.bass (m := m) r)) := by
  obtain ⟨E, A, c, a, ρ, hρ, ε, hε, g, o, mem, n, fit⟩ := h
  let x : Hy ℝ := r^2
  have gx : Cold x := hr.squared
  let z : Hy Coord := coord E.b a x
  have a0 := n.cofReal
  have nb := a0.map_nhds (g.b _ mem).continuousAt
  have rb : Near (𝓝 (E.b c).re) (k.p.b k.i) :=
    nb.cReal.congr (fit.mono fun f => by rw [f.b]; rfl)
  have B := (Near.const _).le rb (.of_forall (k.hp.one_le_b _))
  have Bp : 0 < (E.b c).re := zero_lt_one.trans_le B
  have nz : Near (𝓝 ((c, 0) : Coord)) z :=
    a0.prodMk ((cpow_small gx (by norm_num) (Near.const 0.01)).near.prodMk
      ((cpow_small gx (by norm_num; rarith [B]) (nb.sub (Near.const 0.99))).near))
  have j := (origin g hρ mem).1
  have ex : Ev (E.Expansion a x) :=
    ((a0.open o mem).and (gx.halo.mem (Ioo_mem_nhdsGT hε))).mono
      fun h => g.expand _ h.1 _ h.2
  have nk : Near (𝓝 (-(E.b c).re⁻¹)) (k.slope r) := by
    have kk := gx.tiny.ofReal.mul
      (nz.map_nhds (g.collar.kReg _ j.1).continuousAt).loose
    have nh := (rb.inv Bp.ne').neg.add kk.near.cReal
    simp only [Complex.zero_re, add_zero] at nh
    apply nh.congr
    filter_upwards [fit, ex, gx.pos] with _ f e p
    have id := congrArg Complex.re ((f.k x p).symm.trans e.k)
    rw [f.b, ← Complex.ofReal_inv, Complex.add_re, Complex.neg_re] at id
    exact id.symm
  refine ⟨?_, ⟨_, ?_, (Near.const _).div nk (neg_ne_zero.mpr (inv_ne_zero Bp.ne'))⟩, ?_⟩
  · have w : Ev (0 ≤ (2 * E.b a - 2).re) := by
      filter_upwards [fit] with _ f
      rw [f.b]; simp; rarith [k.hp.one_le_b k.i]
    have l := (nz.map_nhds (g.collar.l _ j.1).continuousAt).loose
    have dk := (nz.map_nhds (g.collar.dk _ j.1).continuousAt).loose
    have dl := (nz.map_nhds (g.collar.dl _ j.1).continuousAt).loose.add
      ((cpow_bdd gx w).mul (nz.map_nhds (g.collar.dlTail _ j.1).continuousAt).loose)
    refine ((gx.tiny.neg.ofReal.loose.pair
      (nk.loose.ofReal.pair (l.pair (dl.pair dk))))).congr ?_
    filter_upwards [fit, ex, gx.pos] with _ f e p
    dsimp only [z]
    rw [Key.par, params, k.q, ← e.l, ← e.dl, ← e.dk, f.l _ p, f.dk _ p, f.dl _ p]; rfl
  · rw [neg_div_neg_eq, div_inv_eq_mul]
    rarith [B]
  · intro m
    refine ⟨(nz.map_nhds (diff_flute g o j).continuousAt).loose.congr ?_,
      (nz.map_nhds (diff_drum g o j).continuousAt).loose.congr ?_⟩
    · filter_upwards [fit, ex, gx.small] with _ f e d using flute_real k.hp f d e
    · filter_upwards [fit, ex, gx.small] with _ f e d using drum_real k.hp f d e

theorem par (h : Circle k) (hr : Spot r) : Loose (k.par r) := by
  rcases hr.split with c | w
  · exact (h.collar c).1
  obtain ⟨_, ⟨p, _⟩, n⟩ := w.near
  obtain ⟨_, _, _, _, e⟩ := h.regular p
  exact (e _ n).2.1.loose

theorem speed_pos (h : Circle k) (hr : Spot r) :
    ∃ s > 0, Near (𝓝 s) (k.speed r) := by
  rcases hr.split with c | w
  · obtain ⟨_, p, n⟩ := (h.collar c).2.1
    exact ⟨_, lt_of_lt_of_le (by norm_num) p, n⟩
  obtain ⟨_, ⟨p, _⟩, n⟩ := w.near
  obtain ⟨_, p, _, _, e⟩ := h.regular p
  exact ⟨_, p, (e _ n).1⟩

theorem speed (h : Circle k) (hr : Spot r) : Loose (k.speed r) :=
  let ⟨_, _, n⟩ := h.speed_pos hr
  n.loose

theorem speed_inv (h : Circle k) (hr : Spot r) : Loose (k.speed r)⁻¹ :=
  let ⟨_, p, n⟩ := h.speed_pos hr
  (n.inv p.ne').loose

theorem rate (h : Circle k) (hr : Warm r) : Loose (k.rate r) := by
  unfold Key.rate; simp only [div_eq_mul_inv]
  exact (h.speed hr.spot).mul hr.inv

theorem radius (h : Circle k) (hr : Warm r) : Loose (k.radius r) :=
  let ⟨_, ⟨p, _⟩, n⟩ := hr.near
  let ⟨_, _, _, _, e⟩ := h.regular p
  (e _ n).2.2.loose

end Circle

/-! ## Pressure

We first control the integral away from the horizon by a single
sample; then we use chords to control it on the horizon regime.
-/

namespace Key

open MeasureTheory

variable (k : Key) {r : ℝ}

def press (r : ℝ) (u : Polar m) (f : ℝ → Gas m) :=
  stress k.g (k.y r) u f

theorem interval_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 4) (g : ℝ → E) :
    ∃ z ∈ Icc a 4, ‖∫ z in Icc a 4, g z‖ ≤ 8 * ‖g z‖ := by
  let I := ‖∫ z in Icc a 4, g z‖
  by_contra! h
  have p : 0 < I := lt_of_le_of_lt (by positivity) (h a ⟨le_rfl, hb⟩)
  have j : I ≤ I/8 * volume.real (Icc a 4) :=
    norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun z hz => (le_div_iff₀' (by norm_num)).mpr (h z hz).le)
  rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hb)] at j
  rarith [j, p, p*ha]

def mass (r z : ℝ) : (Polar m × Gas m) →L[ℂ] Source m :=
  ((k.radius r)^2 * (z : ℂ)⁻¹) • stressInt (ray (-(r^2)) z) (k.part r z).1

theorem single (hr : r ∈ I) (u : Polar m) (f : ℝ → Gas m) :
    ∃ z ∈ span r, ‖k.press r u f‖ ≤ 8 * ‖k.mass r z (u, f z)‖ := by
  rw [press, stress,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (s := span r) (fun _ h => span_pos hr h) ?_, ← integral_smul]
  · obtain ⟨z, hz, e⟩ := interval_test (show 0 ≤ r^2/2 by positivity)
      (show _ ≤ 4 by rarith [(show 0 < 2+r by rarith [hr.1])*hr.2])
      (fun z => k.mass r z (u, f z))
    refine ⟨z, hz, ?_⟩
    apply le_trans _ e
    apply le_of_eq
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc ?_
    intro z _
    dsimp only
    rw [mass, smul_apply, radius, ← Complex.ofReal_pow, ← Complex.ofReal_inv, mul_smul,
      Complex.coe_smul, Complex.coe_smul, k.q]
    rfl
  · intro z h
    have p : 0 < z := h.1
    rw [g, f_zero k.hp (k.valid_y _) p ?_, Complex.ofReal_zero, stressInt_zero, zero_apply, smul_zero]
    change |Radial.energy (k.g.q (k.y r)) z| ∉ _
    rw [k.q, ← pitch, abs_of_pos (pitch_pos r p)]
    exact fun b => h.2 (bounds p (Ioo_subset_Icc_self b)).2

/-- Pressure bias: the operator on u. -/
def bias (r : ℝ) : Polar m →L[ℂ] Source m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => k.press r u 0
      map_add' := by
        intro u v
        have c : ContinuousOn (0 : ℝ → Gas m) (Ioi 0) := continuousOn_const
        simpa only [press, add_zero] using! stress_add k.hp (k.valid_y r) u v c c
      map_smul' := fun c u => by
        simpa only [smul_zero] using! stress_smul k.g (k.y r) c u 0 }

theorem bias_apply (r : ℝ) (u : Polar m) : k.bias r u = k.press r u 0 := rfl

end Key

namespace Circle

variable {f : Hy (ℝ → Gas m)} {u : Hy (Polar m)}

theorem mass (h : Circle k) (hr : Warm r) (hz : Ev (z ∈ span r)) :
    Loose (k.mass (m := m) r z) := by
  obtain ⟨R, ⟨p, _⟩, n⟩ := hr.near
  obtain ⟨Z, q, t⟩ := hr.pitch hz
  obtain ⟨_, b⟩ := h.regular_part p Z
  have c := (contDiffAt_ray (r := 0) (x := (-(R^2), Z))
    contDiffAt_fst contDiffAt_snd q.ne').continuousAt
  have src := ((n.pow 2).neg.prodMk t).map_nhds c
  have i := ((Near.const (1 : ℂ)).prodMk (src.prodMk (b _ _ n t).fst)).map_nhds
    (contDiff_stressScale (m := m)).continuous.continuousAt
  have v := h.radius hr
  unfold Key.mass
  have v2 : Loose ((k.radius r)^2) := by simpa only [sq] using v.mul v
  exact (v2.mul (t.cofReal.inv (Complex.ofReal_ne_zero.mpr q.ne')).loose).smul i.loose

theorem warm_press (h : Circle k) (hr : Warm r) (l : Loose u)
    (b : ∀ z : Hy ℝ, Ev (0 < z) → Loose (f z)) :
    Loose (k.press r u f) := by
  obtain ⟨z, w⟩ := ev_exists.mp (hr.spot.mem.mono fun p => k.single p u f)
  have p := b z ((hr.spot.mem.and w).mono fun g => span_pos g.1 g.2.1)
  exact ((Loose.const _).mul ((h.mass hr (w.mono And.left)).apply
    (l.pair p)).norm).dominates (w.mono And.right)

theorem warm_press_tiny (h : Circle k) (hr : Warm r) (l : Tiny u)
    (b : ∀ z : Hy ℝ, Ev (0 < z) → Tiny (f z)) :
    Tiny (k.press r u f) := by
  obtain ⟨z, w⟩ := ev_exists.mp (hr.spot.mem.mono fun p => k.single p u f)
  have p := b z ((hr.spot.mem.and w).mono fun g => span_pos g.1 g.2.1)
  exact ((Loose.const _).mulT ((h.mass hr (w.mono And.left)).applyT
    (l.pair p)).norm).dominates (w.mono And.right)

end Circle

namespace Key

variable (k : Key) {r : ℝ}

/-- Tail load followed by its singular zoom. -/
def echo (r : ℝ) (u : Polar m) (b : BandData m) :=
  zoom (k.cord r / (r : ℂ)^2) (k.cord r) (k.power r)
    ((k.bass r).load (k.power r • u, b))

theorem xc (r : ℝ) : Run.xc k.g (k.y r) = (r : ℂ)^2 := by
  rw [Run.xc, k.q, Complex.ofReal_neg, neg_neg, Complex.ofReal_pow]

theorem music_press (hr : r ∈ J) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Fields E m} (h : P.RegAt k.g 1 (k.y r)) (u : Polar m) :
    k.press r u (P.gas (k.y r)) =
      (k.treble r).load (u, pack tr k.g P (k.y r)) + k.echo r u (pack ta k.g P (k.y r)) := by
  have d := k.deck hr
  refine (d.stress_split h u).trans ?_
  rw [d.toSite.drop_tr (d.rad _), d.drop_ta (k.pow_ne hr.1), ← g, k.xc]
  unfold echo cord
  rw [div_div, ← _root_.sq]; rfl

theorem bias_eq (hr : r ∈ J) (u : Polar m) :
    k.bias r u = (k.treble r).load (u, 0) + k.echo r u 0 := by
  have z := congrArg Prod.snd (packets_zero (m := m) k.g (k.y r))
  change (pack tr k.g (0 : Force m) (k.y r), pack ta k.g (0 : Force m) (k.y r)) = (0, 0) at z
  refine (k.music_press hr (P := (0 : Force m)) (Fields.regAt_zero ..) _).trans ?_
  rw [(Prod.mk.inj z).1, (Prod.mk.inj z).2]

theorem echo_scale (hr : 0 < r) (s : ℂ) (u : Polar m) (b : BandData m) :
    ((s * (r : ℂ)^2) • (k.echo r u b).1, s • (k.echo r u b).2) =
      zoom (k.cord r) (k.cord r) (k.power r)
        ((k.bass r).load (s • (k.power r • u, b))) := by
  rw [echo, map_smul, map_smul, zoom_apply, zoom_apply, Prod.smul_mk s]
  have nz := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
  dsimp only
  rw [smul_smul, mul_assoc, mul_div_cancel₀ _ nz, mul_smul]
  rfl

end Key

namespace Circle

variable (h : Circle k) {u : Hy (Polar m)}
include h

theorem treble (hr : Cold r) : Loose (k.treble (m := m) r) := ((h.collar hr).2.2 m).1
theorem bass (hr : Cold r) : Loose (k.bass (m := m) r) := ((h.collar hr).2.2 m).2

theorem echo (hr : Cold r) {s : Hy ℂ} {b : Hy (BandData m)}
    (l : Loose ((s * k.power r) • u)) (m : Loose (s • b)) :
    Loose ((s * (r : ℂ)^2) • k.echo r u b) ∧ Loose (s • (k.echo r u b).2) := by
  simp_rw [mul_smul] at l
  have a := (h.bass hr).fst.apply (l.pair m)
  have both : Loose ((s * (r : ℂ)^2) • (k.echo r u b).1, s • (k.echo r u b).2) :=
    ((hr.cord.smul a.fst).pair ((hr.cord.smul a.snd.fst).pair
      (hr.power.loose.smul a.snd.snd))).congr
        (hr.pos.mono fun p => (k.echo_scale p s u b).symm)
  refine ⟨both.fst.pair ?_, both.snd⟩
  apply (hr.squared.tiny.ofReal.loose.smul both.snd).congr
  refine .of_forall ?_
  intro
  rw [Complex.ofReal_pow, smul_smul, mul_comm]

theorem bias_apply (hr : Spot r) (l : Loose u) : Loose (k.bias r u) := by
  rcases hr.split with d | w
  · have e : Loose (k.echo r u 0) := by
      have a := (h.echo d (b := 0) (s := ((r : ℂ)^2)⁻¹) (u := u)
        ((d.cord.smul l).congr (.of_forall (by intro; rw [Key.cord, inv_mul_eq_div])))
        (by simp only [smul_zero]; exact .zero)).1
      exact a.congr (d.pos.mono fun p => by
        rw [inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne')), one_smul])
    exact (((h.treble d).fst.apply (l.pair .zero)).add e).congr
      (d.small.mono fun p => (k.bias_eq p u).symm)
  · exact h.warm_press w l (fun _ _ => .zero)

end Circle

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]

theorem Loose.operator {L : Hy (E →L[ℂ] F)}
    (h : ∀ v : Hy E, Loose v → Loose (L v)) :
    Loose L := by
  obtain ⟨C, p, k⟩ := Loose.uniform (fun v => ‖v‖ ≤ 1) (fun v => L v) fun v b => h v ⟨1, b⟩
  exact ⟨_, k.mono fun k => L.opNorm_le_of_unit_norm p.le (fun v e => k v e.le)⟩

end

/-! ## Propagation right next to the horizon -/

def tempo (w : Wing) (r e : ℝ) := w.pace (-(r^2)) e

def bell (r e : ℝ) := Pair.zTr (-(r^2)) e

variable {seed : Seed m}

namespace Track

variable (t : Track seed)

def diagT (r e : ℝ) :=
  ((-t.speed r * r * tempo tr r e : ℝ) : ℂ) * (1+t.lam)

def diagB (r e : ℝ) :=
  ((-t.speed r / r * tempo ta r e : ℝ) : ℂ) * (1+t.lam)

def residualT (r e : ℝ) :=
  (-(t.speed r : ℂ)) • ((t.treble r).spray ((r : ℂ) • t.M r) e -
    (tempo tr r e * (bell r e : ℂ)) • spin ((r : ℂ) • t.ψ tr r e))

def residualB (r e : ℝ) :=
  (-(t.speed r : ℂ)) • (t.cord r •
    (t.bass r).spray ((r : ℂ)⁻¹ • t.u r, (r : ℂ) • (t.M r).2) e -
    ((tempo ta r e : ℂ) * (2 / bell r e)) • spin ((r : ℂ) • t.ψ ta r e))

theorem flight {r : ℝ} (hr : r ∈ J) :
    DifferentiableAt ℝ (packets t.g t.P) (t.y r) ∧
    ActualFlight t.g t.lam (t.y r) (t.power r) (packets t.g t.P (t.y r))
      (deriv (packets t.g t.P) (t.y r)) 0 :=
  inner_flight t.hp (fun _ hy => by
    obtain ⟨_, p, rfl⟩ := t.covers hy
    exact t.red _ p) (Key.sq hr)

theorem wheelT {r : ℝ} (hr : r ∈ J) (e : ℝ) (b : BandData m) :
    (t.treble r).wheel t.lam b e =
      (tempo tr r e : ℂ) • ((1+t.lam) • b e - (bell r e : ℂ) • spin (b e)) := by
  refine (wheel_eq (t.deck hr).pitch_tr.cont _ _ _).trans ?_
  rw [← Key.g]
  unfold Run.treble
  rw [t.q]
  rfl

theorem derivT {r : ℝ} (hr : r ∈ J) (e : ℝ) :
    HasDerivAt (fun s => t.ψ tr s e)
      (t.diagT r e • t.ψ tr r e + t.residualT r e) r := by
  obtain ⟨d, f⟩ := t.flight hr
  apply ((der_pkt (deriv_fst (deriv_snd d.hasDerivAt)) e).scomp r (t.deriv r)).congr_deriv
  rw [f.dt, Prod.snd_zero, Prod.fst_zero, map_zero, add_zero, Packet.add_apply]
  change _ • ((t.treble r).wheel _ (t.ψ tr r) e + (t.treble r).spray (t.M r) e) = _
  rw [t.wheelT hr, residualT, map_smul, Packet.smul_apply, map_smul, diagT,
    ← Complex.coe_smul (-t.speed r * r)]
  push_cast
  module

theorem wheelB {r : ℝ} (hr : r ∈ J) (e : ℝ) (b : BandData m) :
    (t.bass r).wheel t.lam b e =
      (tempo ta r e : ℂ) • ((1+t.lam) • b e -
        ((r : ℂ)^2 * (2/bell r e)) • spin (b e)) := by
  refine (wheel_eq ((t.deck hr).pitch_ta (t.pow_ne hr.1)).cont _ _ _).trans ?_
  rw [← Key.g]
  unfold Run.bass Run.echo
  rw [t.q, t.xc, way, ite_eq_left (neg_lt_zero.mpr (pow_pos hr.1 _)), Complex.ofReal_one]
  simp only [mul_one]
  rfl

theorem resistor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℂ} (nz : r ≠ 0) (s t z p l : ℂ) (v b B m : E)
    (eq : r^2 • v = t • (l • b - (r^2*z) • B) + p • r • m) :
    (s*r) • v = (s/r*t*l) • b + s • (p • m - (t*z) • r • B) := by
  apply (smul_right_injective E nz)
  dsimp only
  rw [mul_smul, smul_comm r, smul_smul r r, ← sq, eq, smul_add r,
    smul_smul r (_ * l), ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ nz]
  module

theorem derivB {r : ℝ} (hr : r ∈ J) (e : ℝ) :
    HasDerivAt (fun s => t.ψ ta s e)
      (t.diagB r e • t.ψ ta r e + t.residualB r e) r := by
  obtain ⟨d, f⟩ := t.flight hr
  apply ((der_pkt (deriv_snd (deriv_snd d.hasDerivAt)) e).scomp r (t.deriv r)).congr_deriv
  rw [residualB, map_smul, diagB, ← Complex.coe_smul (-t.speed r * r)]
  push_cast
  have nz := Complex.ofReal_ne_zero.mpr hr.1.ne'
  apply resistor nz
  have b := congrArg (fun v : BandData m => v e) f.db
  rw [Prod.snd_zero, Prod.snd_zero, map_zero, add_zero, t.xc, Packet.add_apply,
    Packet.smul_apply, Packet.smul_apply] at b
  rw [b, ← t.wheelB hr,
    ← Packet.smul_apply ((t.bass r).spray _) (r : ℂ),
    ← map_smul, Prod.smul_mk (r : ℂ), smul_inv_smul₀ nz, smul_smul, ← sq]
  rfl

end Track

variable {e : Hy ℝ}

theorem Cold.chimes (d : Cold r) (he : Ev (e ∈ K)) :
    Loose (bell r e) ∧ Loose (bell r e)⁻¹ ∧ Loose (tempo tr r e) ∧
    Ev (0 ≤ tempo tr r e) ∧ Near (𝓝 (-1)) (tempo ta r e) := by
  obtain ⟨E, he, n⟩ := isCompact_Icc.exists_near he
  have p : 0 < E := lt_trans (by norm_num) (wide he)
  have g : Near (𝓝 E) (gap (-(r^2)) e) := by
    have q := ((n.pow 2).add ((Near.const (2 : ℝ)).mul d.squared.tiny.near.neg)).map_nhds
      (f := Real.sqrt) Real.continuous_sqrt.continuousAt
    simpa only [neg_zero, mul_zero, add_zero, Real.sqrt_sq p.le] using! q
  have w : Near (𝓝 (2*E)) (bell r e) := by rw [two_mul]; exact n.add g
  have tr := (w.mul g).inv (by positivity)
  have ta := w.neg.div ((Near.const (2 : ℝ)).mul g) (by positivity)
  rw [neg_div, div_self (by positivity)] at ta
  exact ⟨w.loose, (w.inv (by positivity)).loose, tr.loose, (tr.ev_pos (by positivity)).mono
    (fun h => h.le), ta⟩

theorem Loose.hear {b : Hy (BandData m)} (g : Loose b) (e : Hy ℝ) :
    Loose (b e) :=
  g.norm.dominates (.of_forall (b.norm_apply_le _))

namespace Loud

variable {t : Hy (Track seed)} (h : Loud t)
include h

/-- First metric gain: u = O(r) by its derivative. -/
theorem first (p : Spot r) : Loose ((r : ℂ)⁻¹ • t.u r) := by
  have m : Mild t.u 2 := by
    intro s q
    refine ⟨_, q.mono t.derivU, (h.circle.speed q).ofReal.neg.smul (?_)⟩
    have l := (h.circle.par q).snd.snd.fst
    exact (l.map _ contDiff_du.continuous).apply (h.roughM q)
  simp_rw [← Complex.ofReal_inv, Complex.coe_smul]
  exact m.grows (.of_forall (fun [_] => t.terminal)) p.mem

theorem tr_left (he : Ev (e ∈ K)) : Fades (fun r => t.ψ tr r e) := by
  refine fade_left (he.mono (fun g => t.quiet _ g)) ⟨fun r => t.diagT r e,
    fun r tr' p => ?_⟩
  have d : Cold r := ⟨tr', p⟩
  obtain ⟨b, _, l, m, _⟩ := d.chimes he
  constructor
  · filter_upwards [p, m] with _ p m
    rw [Track.diagT, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (t.pos _).le) p.le) m)
      (add_nonneg zero_le_one t.hre)
  refine ⟨_, d.small.mono (fun g => t.derivT g e), ?_⟩
  simp only [add_sub_cancel_left, Track.residualT]
  exact (h.circle.speed d.spot).ofReal.neg.smul
    ((((h.circle.treble d).snd.fst.apply (h.roughM d.spot)).hear e).sub
      ((l.ofReal.mul b.ofReal).smul ((Loose.const spin).apply (h.roughPacket d.small tr e he))))

theorem ta_right (he : Ev (e ∈ K)) : Fades (fun r => t.ψ ta r e) := by
  apply fade_right
  · intro d hd
    have w : Warm d := ⟨.of_forall (Key.sub hd), fun z => hd.1.ne' ((Near.const _).unique z)⟩
    exact w.peel (h.roughPacket (.of_forall hd) ta e he)
  refine ⟨fun r => t.diagB r e, fun r tr' p => ?_⟩
  have d : Cold r := ⟨tr', p⟩
  obtain ⟨_, bi, _, _, l⟩ := d.chimes he
  constructor
  · obtain ⟨s, g, n⟩ := (h.circle.collar d).2.1
    have v := (Near.const (3/2)).ev_lt (n.neg.mul l) (by rarith [g])
    filter_upwards [p, v] with _ p v
    rw [Track.diagB, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re,
      ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ p.ne']
    exact v.le.trans (le_mul_of_one_le_right ((show (0 : ℝ) < 3/2 by norm_num).trans v).le
      (le_add_of_nonneg_right t.hre))
  refine ⟨_, d.small.mono (fun g => t.derivB g e), ?_⟩
  simp only [add_sub_cancel_left, Track.residualB]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv (bell _ _)]
  exact (h.circle.speed d.spot).ofReal.neg.smul
    ((d.cord.smul (((h.circle.bass d).snd.fst.apply
      ((h.first d.spot).pair (h.roughM d.spot).snd)).hear e)).sub
        ((l.loose.ofReal.mul ((Loose.const _).mul bi.ofReal)).smul
          ((Loose.const spin).apply (h.roughPacket d.small ta e he))))

/-- Thus both wings are O(r), for all hyper-energies.
Consequently also in packet space. -/
theorem packet (d : Cold r) (w : Wing) :
    Loose ((r : ℂ)⁻¹ • t.ψ w r) := by
  have fades (e : Hy ℝ) (he : Ev (e ∈ K)) : Fades (fun r => t.ψ w r e) := by
    cases w
    · exact h.tr_left he
    · exact h.ta_right he
  obtain ⟨C, _, b⟩ := Loose.uniform (fun e => e ∈ K) (fun e => ((r : ℂ)⁻¹ • t.ψ w r) e)
    (fun e he => ((fades e he) _ d.tiny d.pos).congr
      (.of_forall (by intro; rw [Packet.smul_apply, ← Complex.ofReal_inv, Complex.coe_smul])))
  exact ⟨C, b.mono fun g => (Packet.norm_le _).mpr g⟩

theorem gas_edge (d : Cold r) (hz : Ev (0 < z)) :
    Tiny (t.gas r z) := by
  have g := ((h.packet d tr).norm.max (h.packet d ta).norm).dominates
    ((d.small.and hz).mono fun g => t.pack_cmp g.1 g.2 (r : ℂ)⁻¹)
  simp only [← Complex.ofReal_inv, Complex.coe_smul] at g
  exact tiny_of_fade d.tiny d.pos g

/-! ## Closing the horizon bounds -/

theorem split_stress (d : Cold r) :
    Loose ((r : ℂ) • t.S r) ∧ Loose ((r : ℂ)⁻¹ • (t.S r).2) := by
  have f := h.first d.spot
  obtain ⟨a, b⟩ := h.circle.echo d (s := (r : ℂ)⁻¹) (u := t.u r)
    ((d.power.loose.smul f).congr (.of_forall (by intro; rw [smul_smul, mul_comm])))
    (h.packet d ta)
  have j : Loose ((r : ℂ)⁻¹ • (t.treble r).load (t.u r, t.ψ tr r)) :=
    ((h.circle.treble d).fst.apply (f.pair (h.packet d tr))).congr
      (.of_forall (by intro; rw [← map_smul]; rfl))
  have k : Ev (t.S r = (t.treble r).load (t.u r, t.ψ tr r) + t.echo r (t.u r) (t.ψ ta r)) :=
    d.small.mono fun g => (t.S_eq r).trans (t.music_press g (t.red _ (Key.sub g)).reg _)
  constructor
  · apply ((d.squared.tiny.ofReal.loose.smul j).add a).congr
    filter_upwards [k, d.pos] with _ g p
    rw [smul_smul, Complex.ofReal_pow, mul_comm, sq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr p.ne'),
      g, smul_add]
  · apply (j.snd.add b).congr
    filter_upwards [k] with _ g
    rw [g, Prod.snd_add, smul_add]
    rfl

theorem warmS (p : Warm r) : Loose (t.S r) :=
  (h.circle.warm_press p (p.peel (h.roughM p.spot)).fst (fun _ hz => h.warmGas p hz)).congr
    (.of_forall (t.S_eq r).symm)

theorem cold_tf (d : Cold r) : Tiny (t.S r).2.2 := by
  have b := (h.split_stress d).2
  simp only [← Complex.ofReal_inv, Complex.coe_smul] at b
  exact (tiny_of_fade d.tiny d.pos b).snd

theorem slow (p : Spot r) : Loose (t.R r) := by
  have s : Loose ((r : ℂ) • t.S r) := by
    rcases p.split with d|w
    · exact (h.split_stress d).1
    · exact p.loose.ofReal.smul (h.warmS w)
  have x := ((h.circle.par p).map _ cont_response).apply
    ((h.roughX p).pair ((h.roughD p).pair s))
  refine ((h.circle.speed p).ofReal.smul x).congr (.of_forall ?_)
  intro
  rw [Track.R, mul_comm, mul_smul, ← map_smul _ (r : ℂ)]
  rfl

theorem mild : Mild t.X 2 :=
  fun _ p => ⟨_, p.mono t.derivX, (h.slow p).neg⟩

theorem zero : Ev (Tendsto t.X (𝓝[>] 0) (𝓝 0)) := by
  have s : Fades (fun r => (t.S r).2.1) := by
    intro r t' p
    have b := (h.split_stress ⟨t', p⟩).2
    simp only [← Complex.ofReal_inv, Complex.coe_smul] at b
    exact b.fst
  have q : Fades (fun r => (t.g.q (t.y r) : ℂ) • t.dw r) := by
    intro r t' p
    have g := (Cold.spot ⟨t', p⟩)
    apply ((h.circle.speed_inv g).ofReal.neg.smul (h.slow g).fst.snd.fst).congr
    filter_upwards [g.mem] with _ g
    rw [t.dw_eq g, ← Complex.coe_smul r⁻¹, Complex.ofReal_inv, Complex.ofReal_inv,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr g.1.ne')]
  have d : Fades (fun r : ℝ => (r : ℂ)^2 • t.d r) := by
    intro r t' p
    apply (h.roughD (Cold.spot ⟨t', p⟩)).congr
    filter_upwards [p] with _ p
    rw [sq, mul_smul, ← Complex.coe_smul r⁻¹, Complex.ofReal_inv,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr p.ne')]
    rfl
  filter_upwards [h.mild.limits (.of_forall (by norm_num)), s.limit, q.limit, d.limit]
    with _ a b c d using t.hush a b c d

theorem edge (d : Cold r) : Tiny (t.X r) :=
  tiny_of_fade d.tiny d.pos (h.mild.grows h.zero d.spot.mem)

theorem warmG (p : Warm r) : Loose (t.G r) :=
  let n := p.peel (h.roughM p.spot)
  ((h.circle.par p.spot).map _ contDiff_drive.continuous).apply
    (n.fst.pair (n.snd.fst.pair (h.warmS p).snd.snd))

end Loud

theorem Circle.bias (h : Circle k) (p : Spot r) : Loose (k.bias (m := m) r) :=
  Loose.operator (fun _ => h.bias_apply p)

theorem Circle.alpha (h : Circle k) (p : Spot r) : Loose (alpha 0 (k.par r)) :=
  let n := h.par p
  (((Loose.const _).add n.snd.fst).add (.const _)).sub (n.fst.mul n.snd.snd.fst)

theorem Loud.warm_follow {t : Hy (Track seed)} (h : Loud t) (p : Warm r) :
    Loose (t.follow r) :=
  (h.circle.rate p).ofReal.smul
    (((h.circle.alpha p.spot).smul (h.warmd p)).sub (h.warmG p))

theorem Track.wet {t : Track seed} {r : ℝ} (p : r ∈ I) :
    t.S r - t.bias r (t.u r) = t.press r 0 (t.gas r) := by
  have a := stress_add t.hp (t.valid_y r) (t.u r) 0
    (f := 0) continuousOn_const (t.red _ p).reg.continuousOn
  rw [add_zero, zero_add] at a
  rw [t.S_eq]
  exact (sub_eq_iff_eq_add'.mpr a)

theorem Loud.wet {t : Hy (Track seed)} (h : Loud t) (p : Warm r)
    (g : ∀ z : Hy ℝ, Ev (0 < z) → Tiny (t.gas r z)) :
    Tiny (t.S r - t.bias r (t.u r)) :=
  (h.circle.warm_press_tiny p .zero g).congr
    (p.spot.mem.mono fun j => (Track.wet j).symm)

/-! ## Global semibound for the singular mode -/

theorem Track.re_gamma {t : Track seed} {r : ℝ} (p : r ∈ I) :
    (t.gamma r).re =
      (t.speed r - 1 + t.speed r * t.lam.re)/r + t.speed r * r * (t.par r).l.re := by
  rw [Track.gamma, Complex.div_ofReal_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.add_re, alpha, zero_add,
    show (t.par r).q = ((-(r^2) : ℝ) : ℂ) by rw [← t.q]; rfl,
    Complex.sub_re, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    show (t.par r).k.re = t.slope r from rfl,
    div_eq_iff p.1.ne', add_mul, div_mul_cancel₀ _ p.1.ne']
  have e : t.speed r * t.slope r = -2 := div_mul_cancel₀ _ (t.neg r).ne
  linear_combination e

def Key.loss (k : Key) (r : ℝ) :=
  max 0 ((1 - k.speed r) * r⁻¹) - k.speed r * r * (k.par r).l.re

theorem Circle.loss (h : Circle k) (p : Spot r) :
    Loose (k.loss r) := by
  refine Loose.sub ?_ (((h.speed p).mul p.loose).mul ((h.par p).snd.snd.fst.map _
    Complex.continuous_re))
  rcases p.split with d|w
  · obtain ⟨s, m, n⟩ := (h.collar d).2.1
    refine Loose.zero.congr ?_
    filter_upwards [p.pos, (Near.const _).ev_lt n
      ((show (1 : ℝ) < 2 by norm_num).trans_le m)] with _ g lt
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le) (inv_pos.mpr g).le)]
  · exact Loose.zero.max (((Loose.const _).sub (h.speed p)).mul w.inv)

/-- Uniform lower bound for the real part of the diagonal in
`D = r d`. This uses speed approaching at least 2 near r=0. -/
theorem Loud.gamma {t : Hy (Track seed)} (h : Loud t) :
    ∃ C > 0, Ev (∀ r ∈ I, -C ≤ (t.gamma r).re) := by
  obtain ⟨C, p, k⟩ := Loose.uniform (fun r => r ∈ I) t.loss (fun _ => h.circle.loss)
  refine ⟨C, p, ?_⟩
  filter_upwards [k] with _ k r hr
  have e := le_trans (le_abs_self _) (k r hr)
  rw [Track.re_gamma hr, div_eq_mul_inv]
  unfold Key.loss at e
  rarith [e, le_max_right 0 ((1-t.speed r)*r⁻¹),
    (t.pos r) * t.hre * (inv_pos.mpr hr.1)]

end PRS.Spec.Run.Piccolo
end

section
namespace PRS.Spec.Run.Piccolo

open Set Filter Function Ultra Wing Polaris Sphere
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo Presto Allegro

variable {m : ℕ} {seed : Seed m}

/-! ## Fixed-energy rays, parametrized by z -/

def bend (e z : ℝ) := Real.sqrt (z*(e-z/2))
def tilt (e z : ℝ) := (e-z)/(2*bend e z)
def flow (z s : ℝ) := s/(2*z)
def gapD (r z s : ℝ) := -(s*z)/(4*r^2)

section

variable {e z r : ℝ}

theorem bend_pos (p : z ∈ Ioo 0 (2*e)) : 0 < bend e z :=
  Real.sqrt_pos_of_pos (mul_pos p.1 (by rarith [p.2]))

theorem bend_sq (p : z ∈ Ioo 0 (2*e)) :
    bend e z ^ 2 = z*(e-z/2) :=
  Real.sq_sqrt (mul_pos p.1 (by rarith [p.2])).le

theorem dbend (p : z ∈ Ioo 0 (2*e)) :
    HasDerivAt (bend e) (tilt e z) z := by
  apply (((hasDerivAt_id' z).mul (((hasDerivAt_id' z).div_const 2).const_sub e)).sqrt
    (mul_pos p.1 (by rarith [p.2])).ne').congr_deriv
  unfold tilt bend
  refine congrArg (· / _) ?_; ring

theorem bend_pitch (hr : 0 < r) (hz : 0 < z) :
    z < 2 * pitch r z ∧ bend (pitch r z) z = r := by
  have eq : z * (pitch r z - z/2) = r^2 := by rarith [pitch_mul r hz]
  have p := pos_of_mul_pos_right (eq.symm ▸ pow_pos hr 2) hz.le
  exact ⟨by rarith [p], by rw [bend, eq, Real.sqrt_sq hr.le]⟩

theorem bend_mem (h : e ∈ K) (p : z ∈ Ioo 0 (2*e)) :
    bend e z ∈ I := by
  have w : pitch (bend e z) z = e :=
    mul_right_cancel₀ p.1.ne' (by rw [pitch_mul _ p.1, bend_sq p]; ring)
  exact ⟨bend_pos p, (bounds p.1 (w.symm ▸ h)).1.trans (by norm_num)⟩

theorem gapD_eq (p : z ∈ Ioo 0 (2*e)) (s : ℝ) :
    flow z s + gapD (bend e z) z s = tilt e z * (s / bend e z) := by
  have hz := p.1
  have hr := bend_pos p
  unfold flow gapD tilt
  field_simp
  rw [bend_sq p]; ring

def Key.pulse (k : Key) (e z : ℝ) := flow z (k.speed (bend e z))

theorem Key.tangent (k : Key) (p : z ∈ Ioo 0 (2*e)) :
    HasDerivAt (fun v => (k.y (bend e v), v))
      (k.pulse e z • (z^2/2 + k.g.q (k.y (bend e z)), -k.slope (bend e z) * z)) z := by
  apply (((k.deriv _).comp z (dbend p)).prodMk (hasDerivAt_id' z)).congr_deriv
  rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, k.q, pulse, flow]
  have hz := p.1
  have hr := bend_pos p
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [tilt, bend_sq p]
    field_simp
    ring
  · have ns := (k.neg (bend e z)).ne
    rw [speed]; field_simp

end

/-! ## Transport equation -/

def tuneX : Line m →L[ℂ] State m :=
  joinL (via fstL fstL) (joinL (via fstL (via sndL fstL)) 0)

def tuned : TF m →L[ℂ] State m :=
  joinL 0 (joinL 0 oneL)

namespace Key

variable (k : Key) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def blow (e z : ℝ) : Gas m →L[ℂ] Gas m :=
  (k.pulse e z : ℂ) • (oneL - (z : ℂ) • spin)

def flute (L : E →L[ℂ] State m) (e z : ℝ) : E →L[ℂ] Gas m :=
  (k.pulse e z : ℂ) • via (k.gust (bend e z) z) L

theorem blow_eq (e z : ℝ) (v : Gas m) :
    k.blow e z v = (k.pulse e z : ℂ) • (v - (z : ℂ) • spin v) := rfl

theorem flute_eq (L : E →L[ℂ] State m) (e z : ℝ) (v : E) :
    k.flute L e z v = (k.pulse e z : ℂ) • k.gust (bend e z) z (L v) := rfl

end Key

namespace Track

variable (t : Track seed) {e z : ℝ}

def chirp (e z : ℝ) := t.gas (bend e z) z

def phase (e z : ℝ) := t.lam * t.pulse e z

def source (e z : ℝ) :=
  t.flute tuneX e z (t.X (bend e z)) + t.flute tuned e z (t.d (bend e z))

theorem chord (r : ℝ) : tuneX (t.X r) + tuned (t.d r) = t.M r := by
  change ((t.X r).1.1, (t.X r).1.2.1, 0) + (0, 0, _) = _
  rw [Prod.mk_add_mk, add_zero, Prod.mk_add_mk, add_zero, zero_add, t.fstX, t.sndX]
  rfl

theorem ray_eq (he : e ∈ K) (p : z ∈ Ioo 0 (2*e)) :
    HasDerivAt (t.chirp e)
      (t.phase e z • t.chirp e z + t.blow e z (t.chirp e z) + t.source e z) z := by
  have hr := bend_mem he p
  have w := (t.evo hr).gas z p.1
  rw [vlasov, Fields.gas_zero, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at w
  have d := ((t.red _ hr).reg.gas z p.1).differentiableAt (by decide)
  apply (d.hasFDerivAt.comp_hasDerivAt_of_eq _ (t.tangent p) rfl).congr_deriv
  rw [map_smul, Key.slope, w, t.q]
  change _ • ((1 + t.lam) • t.chirp e z - z • spin (t.chirp e z) +
    t.gust (bend e z) z (t.M (bend e z))) = _
  rw [phase, t.blow_eq, source, t.flute_eq, t.flute_eq, ← smul_add, ← map_add, t.chord,
    smul_add, ← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul]
  module

theorem gap_d (he : e ∈ K) (p : z ∈ Ioo 0 (2*e)) :
    let r := bend e z
    HasDerivAt (fun v => t.d (bend e v))
      ((t.phase e z + t.lam * gapD r z (t.speed r)) • t.d r + tilt e z • t.follow r) z := by
  dsimp only
  apply ((t.derivd (bend_mem he p)).scomp z (dbend p)).congr_deriv
  rw [smul_add, ← Complex.coe_smul, smul_smul, phase, Key.pulse,
    ← mul_add, ← Complex.ofReal_add, gapD_eq p, Complex.ofReal_mul,
    mul_left_comm, Key.rate]

theorem phase_ge (p : 0 < z) : 0 ≤ (t.phase e z).re := by
  rw [phase, mul_comm, Complex.re_ofReal_mul]
  exact mul_nonneg (div_pos (t.pos _) (mul_pos (by norm_num) p)).le t.hre

end Track

/-! ## Rays: limit geometry -/

variable {r e a z : Hy ℝ} {k : Hy Key}

structure Ray (e a : Hy ℝ) : Prop where
  band : Ev (e ∈ K)
  low : ∃ A > 0, Near (𝓝 A) a
  lt : Ev (a < 2*e)

theorem near_bend {E Z : ℝ} (h : Near (𝓝 E) e) (j : Near (𝓝 Z) z) :
    Near (𝓝 (bend E Z)) (bend e z) :=
  (j.mul (h.sub (j.div (Near.const _) (by norm_num)))).map_nhds Real.continuous_sqrt.continuousAt

namespace Ray

variable (h : Ray e a)
include h

theorem top : Loose (2*e) :=
  let ⟨_, _, n⟩ := isCompact_Icc.exists_near h.band
  (Loose.const _).mul n.loose

theorem pos : Ev (0 < a) :=
  let ⟨_, p, n⟩ := h.low
  n.ev_pos p

theorem arc (p : Ev (z ∈ Ico a (2*e))) : Ev (z ∈ Ioo 0 (2*e)) :=
  (h.pos.and p).mono fun g => Ico_subset_Ioo_left g.1 g.2

theorem spot (p : Ev (z ∈ Ico a (2*e))) : Spot (bend e z) :=
  (h.band.and (h.arc p)).mono fun g => bend_mem g.1 g.2

theorem shadow (p : Ev (z ∈ Ico a (2*e))) :
    ∃ Z > 0, Near (𝓝 Z) z := by
  obtain ⟨_, n⟩ := (h.top.of_le ((h.arc p).mono fun g => Ioo_subset_Icc_self g)).near
  obtain ⟨_, w, g⟩ := h.low
  exact ⟨_, w.trans_le (g.le n (p.mono fun u => u.1)), n⟩

theorem cold (p : Ev (z ∈ Ico a (2*e))) (d : Tiny (2*e-z)) : Cold (bend e z) := by
  obtain ⟨E, _, ne⟩ := isCompact_Icc.exists_near h.band
  have nz := ((Near.const (2 : ℝ)).mul ne).swivel (v := z) (by simpa using d.neg)
  have b : bend E (2*E) = 0 := by
    rw [bend, mul_div_cancel_left₀ _ (by norm_num), sub_self, mul_zero, Real.sqrt_zero]
  exact ⟨by simpa only [Tiny, b] using near_bend ne nz, (h.spot p).pos⟩

theorem focus (p : Solo a (2*e) z) :
    ∃ E Z, 0 < Z ∧ 0 < bend E Z ∧ Near (𝓝 E) e ∧ Near (𝓝 Z) z := by
  obtain ⟨E, _, ne⟩ := isCompact_Icc.exists_near h.band
  obtain ⟨Z, w, nz⟩ := h.shadow p.mem
  have n := (Near.const (2 : ℝ)).mul ne
  have j := nz.le n (p.mem.mono fun g => g.2.le)
  have g := j.lt_of_ne (by rintro rfl; exact p.long (n.tiny_sub nz))
  exact ⟨_, _, w, bend_pos ⟨w, g⟩, ne, nz⟩

theorem warm (p : Solo a (2*e) z) : Warm (bend e z) :=
  let ⟨_, _, _, w, ne, nz⟩ := h.focus p
  ⟨h.spot p.mem, fun g => w.ne' ((near_bend ne nz).unique g)⟩

theorem turn (p : Solo a (2*e) z) : Loose (tilt e z) :=
  let ⟨_, _, _, w, ne, nz⟩ := h.focus p
  ((ne.sub nz).div ((Near.const _).mul (near_bend ne nz)) (by positivity)).loose

theorem blow (p : Ev (z ∈ Ico a (2*e))) (c : Circle k) :
    Loose (k.blow (m := m) e z) := by
  obtain ⟨_, w, nz⟩ := h.shadow p
  obtain ⟨_, _, ns⟩ := c.speed_pos (h.spot p)
  exact (ns.div ((Near.const _).mul nz) (by positivity)).loose.ofReal.smul
    ((Loose.const _).sub (nz.loose.ofReal.smul (.const _)))

end Ray

/-! ## Local limits of coefficients -/

section

variable {E : Type*} [NormedAddCommGroup E]

def Sound (x : Hy ℝ) (f : Hy (ℝ → E)) (v : E) : Prop :=
  ∀ y : Hy ℝ, Tiny (y-x) → Near (𝓝 v) (f y)

def Steady (x : Hy ℝ) (f : Hy (ℝ → E)) : Prop :=
  ∃ v : E, Sound x f v

def Pure (x : Hy ℝ) (σ : Hy (ℝ → ℂ)) : Prop :=
  ∃ c ≠ 0, Sound x σ c

theorem Steady.coef {a b x : Hy ℝ} {f : Hy (ℝ → E)} {σ : Hy (ℝ → ℂ)}
    (h : Steady x f) (g : Pure x σ) :
    Loose (f x) ∧ Loose (σ x) ∧ ¬Tiny (σ x) ∧
      ∀ y : Hy ℝ, Solo a b y → Tiny (y-x) → Tiny (f y - f x) ∧ Tiny (σ y - σ x) := by
  have w : Tiny (x-x) := by simp; exact .zero
  obtain ⟨_, h⟩ := h
  obtain ⟨_, nz, g⟩ := g
  have e := h _ w
  have s := g _ w
  exact ⟨e.loose, s.loose, fun t => nz (s.unique t), fun _ _ p =>
    ⟨(h _ p).tiny_sub e, (g _ p).tiny_sub s⟩⟩

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]

theorem near_via {L : Hy (F →L[ℂ] G)} {l : F →L[ℂ] G} (h : Near (𝓝 l) L) (B : E →L[ℂ] F) :
    Near (𝓝 (via l B)) (via L B) :=
  h.map_nhds (f := fun t => via t B) (continuousAt_id.clm_comp continuousAt_const)

theorem Ray.flute (h : Ray e a) (p : Solo a (2*e) z) (c : Circle k) (L : E →L[ℂ] State m) :
    Steady z (k.flute L e) := by
  obtain ⟨_, _, w, q, ne, nz⟩ := h.focus p
  obtain ⟨_, _, _, _, sp⟩ := c.regular q
  obtain ⟨_, gst⟩ := c.gust (m := m) q w
  exact ⟨_, fun v d =>
    let n := nz.swivel d
    let b := near_bend ne n
    ((sp _ b).1.div ((Near.const _).mul n) (by positivity)).cofReal.smul
    (near_via (gst _ _ b n) L)⟩

end

def Key.riftX (k : Key) (e z : ℝ) := -(k.pulse e z : ℂ)
def Key.riftd (k : Key) (e z : ℝ) : ℂ := gapD (bend e z) z (k.speed (bend e z))

theorem Ray.rifts (h : Ray e a) (p : Solo a (2*e) z) (c : Circle k) :
    Pure z (k.riftX e) ∧ Pure z (k.riftd e) := by
  obtain ⟨E, Z, w, q, ne, nz⟩ := h.focus p
  obtain ⟨s, g, _, _, sp⟩ := c.regular q
  refine ⟨⟨-(flow Z s : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (by unfold flow; positivity)), fun v d => ?_⟩,
    ⟨(gapD (bend E Z) Z s : ℂ), Complex.ofReal_ne_zero.mpr
      (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)), fun v d => ?_⟩⟩
  · have n := nz.swivel d
    exact ((sp _ (near_bend ne n)).1.div ((Near.const _).mul n) (by positivity)).cofReal.neg
  · have n := nz.swivel d
    have b := near_bend ne n
    exact (((sp _ b).1.mul n).neg.div ((Near.const _).mul (b.pow 2)) (by positivity)).cofReal

/-! ## Both metric modes are off the transport speed -/

namespace Loud

variable {t : Hy (Track seed)} (h : Loud t)
include h

theorem beat (w : Ray e a) :
    Beat a (2*e) (t.phase e) (t.source e) := by
  refine Beat.add
    (Beat.off h.nz h.tiny (t.flute tuneX e) (fun z => t.X (bend e z)) (t.riftX e)
      (fun _ p => (w.flute p h.circle _).coef (w.rifts p h.circle).1) ?_)
    (Beat.off h.nz h.tiny (t.flute tuned e) (fun z => t.d (bend e z)) (t.riftd e)
      (fun _ p => (w.flute p h.circle _).coef (w.rifts p h.circle).2) ?_)
  · intro z p
    have g := (w.warm p).spot
    refine ⟨h.warmX (w.warm p), _, (g.mem.and (w.arc p.mem)).mono
      (fun g => (t.derivX g.1).scomp _ (dbend g.2)), ?_⟩
    simp only [Track.phase, Key.riftX, mul_neg, add_neg_cancel, zero_smul, sub_zero]
    exact (w.turn p).smul (h.slow g).neg
  · intro z p
    refine ⟨h.warmd (w.warm p), _, (w.band.and (w.arc p.mem)).mono
      (fun g => t.gap_d g.1 g.2), ?_⟩
    simp only [Key.riftd, add_sub_cancel_left]
    exact (w.turn p).smul (h.warm_follow (w.warm p))

theorem low (w : Ray e a) : Tiny (t.chirp e a) := by
  obtain ⟨C, c, sup⟩ := Loose.uniform (fun z => z ∈ Ico a (2*e)) (t.blow (m := m) e)
    (fun _ p => w.blow p h.circle)
  obtain ⟨_, _, n⟩ := w.low
  refine mute w.lt (w.top.sub n.loose) ?_ ?_ c.le ((h.beat w).tremolo ?_)
  · filter_upwards [w.pos, w.band] with _ p g z hz
    exact (t.ray_eq g (Ico_subset_Ioo_left p hz)).continuousAt.continuousWithinAt
  · exact fun z p d => h.gas_edge (w.cold p d) ((w.arc p).mono fun j => j.1)
  · intro z p
    have pos := (w.arc p.mem).mono fun j => j.1
    refine ⟨h.warmGas (w.warm p) pos, pos.mono t.phase_ge,
      t.blow e z, _, (sup.and p.mem).mono (fun g => g.1 _ g.2),
      (w.band.and (w.arc p.mem)).mono (fun g => t.ray_eq g.1 g.2), ?_⟩
    simp only [add_assoc, add_sub_cancel_left, sub_self]
    exact .zero

/-- Transport component is tiny on the full domain. -/
theorem hushed (p : Spot r) (hz : Ev (0 < z)) : Tiny (t.gas r z) := by
  rcases p.split with d|w
  · exact h.gas_edge d hz
  by_cases he : Ev (pitch r z ∈ K)
  · have pos := w.pitch ((hz.and he).mono fun g => (bounds g.1 g.2).2)
    have j := (p.pos.and hz).mono fun g => bend_pitch g.1 g.2
    refine (h.low ⟨he, pos, j.mono And.left⟩).congr ?_
    filter_upwards [j] with _ j
    rw [Track.chirp, j.2]
  · refine Tiny.zero.congr ?_
    filter_upwards [p.mem, hz, ev_not.mpr he] with _ p hz he using (t.support p hz he).symm

end Loud

/-! ## Equation for the regular variables -/

namespace Key

variable (k : Key)

def record (r : ℝ) :=
  ((r : ℂ) * k.speed r) • response (m := m) (k.par r)

/-- Operator on X, including bias (zero-transport pressure). -/
def dry (r : ℝ) : Line m →L[ℂ] Line m :=
  via (k.record r) (joinL oneL (joinL 0 (via (k.bias r) (via fstL fstL))))

/-- Operator on d. -/
def sharp (r : ℝ) : TF m →L[ℂ] Line m :=
  via (k.record r) (joinL 0 (joinL oneL 0))

end Key

theorem Track.readout (t : Track seed) (r : ℝ) :
    t.R r - t.dry r (t.X r) - t.sharp r (t.d r) =
      t.record r (0, 0, t.S r - t.bias r (t.u r)) := by
  change t.record r (t.X r, t.d r, t.S r) -
    t.record r (t.X r, 0, t.bias r (t.X r).1.1) -
    t.record r (0, t.d r, 0) = _
  rw [t.fstX, ← map_sub, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self, sub_zero]

namespace Circle

theorem record (h : Circle k) (p : Spot r) : Loose (k.record (m := m) r) :=
  (p.loose.ofReal.mul (h.speed p).ofReal).smul ((h.par p).map _ cont_response)

theorem dry (h : Circle k) (p : Spot r) : Loose (k.dry (m := m) r) :=
  Loose.operator fun _ l => (h.record p).apply (l.pair (Loose.zero.pair
    ((h.bias p).apply l.fst.fst)))

/-- With reversed parameter, for propagation from the horizon. -/
theorem sharp (h : Circle k) (p : Warm (-r)) :
    Steady r (fun s => k.sharp (m := m) (-s)) ∧ Pure r (fun s => -(k.rate (-s) : ℂ)) := by
  obtain ⟨R, ⟨w, _⟩, n⟩ := p.near
  obtain ⟨u, v, _, _, j⟩ := h.regular w
  have nv (s : Hy ℝ) (d : Tiny (s-r)) : Near (𝓝 R) (-s) :=
    n.swivel (by simpa only [neg_sub_neg, neg_sub] using d.neg)
  constructor
  · exact ⟨_, fun s d =>
      let ne := nv s d
      near_via ((ne.cofReal.mul (j _ ne).1.cofReal).smul
        ((j _ ne).2.1.map_nhds cont_response.continuousAt)) _⟩
  · exact ⟨-((u/R : ℝ) : ℂ), neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)),
      fun s d => ((j _ (nv s d)).1.div (nv s d) w.ne').cofReal.neg⟩

end Circle

theorem reversed {a s : ℝ} (h : a ∈ I) (p : s ∈ Ico (-a) 0) : -s ∈ I :=
  ⟨neg_pos.mpr p.2, (neg_le.mpr p.1).trans_lt h.2⟩

theorem Solo.reverse (p : Solo (-a) 0 r) (h : Spot a) : Warm (-r) :=
  ⟨(h.mem.and p.mem).mono (fun g => reversed g.1 g.2), fun t => p.long (by simpa)⟩

theorem Track.rev (t : Track seed) (s : ℝ) (p : -s ∈ I) :
    HasDerivAt (fun s => t.X (-s)) (t.R (-s)) s := by
  simpa using! (t.derivX p).scomp s (hasDerivAt_id' s).neg

theorem Track.revd (t : Track seed) (s : ℝ) (p : -s ∈ I) :
    HasDerivAt (fun s => t.d (-s))
      ((t.lam * -(t.rate (-s) : ℂ)) • t.d (-s) + -t.follow (-s)) s := by
  apply ((t.derivd p).scomp s (hasDerivAt_id' s).neg).congr_deriv
  rw [neg_smul, one_smul, neg_add, mul_neg, neg_smul]

namespace Loud

variable {t : Hy (Track seed)} (h : Loud t)
include h

theorem off (pa : Spot a) :
    Beat (-a) 0 (fun _ => 0) (fun s => t.sharp (-s) (t.d (-s))) := by
  refine Beat.off h.nz h.tiny (fun s => t.sharp (-s)) (fun s => t.d (-s))
    (fun s => -(t.rate (-s) : ℂ)) ?_ ?_
  · intro s p
    obtain ⟨d, e⟩ := h.circle.sharp (m := m) (p.reverse pa)
    exact d.coef e
  · intro s p
    have w := p.reverse pa
    refine ⟨h.warmd w, _, w.spot.mem.mono (t.revd _), ?_⟩
    simp only [zero_add, add_sub_cancel_left]
    exact (h.warm_follow w).neg

theorem damp (w : Warm r) : Tiny (t.S r - t.bias r (t.u r)) :=
  h.wet w (fun _ => h.hushed w.spot)

/-- Regular variables tiny by propagation from the horizon. -/
theorem regular (pa : Spot a) : Tiny (t.X a) := by
  obtain ⟨C, c, sup⟩ := Loose.uniform (fun r => r ∈ I) (t.dry (m := m))
    (fun _ => h.circle.dry)
  suffices Tiny (t.X (- -a)) by simpa
  refine mute (f := fun s => t.X (-s)) (pa.pos.mono neg_neg_of_pos)
    (Loose.zero.sub pa.loose.neg) ?_ ?_ c.le ((h.off pa).tremolo ?_)
  · filter_upwards [pa.mem] with _ pa s p
    exact (t.rev s (reversed pa p)).continuousAt.continuousWithinAt
  · intro s p d
    exact h.edge ⟨by simpa using d, p.mono fun g => neg_pos.mpr g.2⟩
  · intro s p
    have w := p.reverse pa
    refine ⟨h.warmX w, .of_forall le_rfl, t.dry (-s), _,
      (sup.and w.spot.mem).mono (fun g => g.1 _ g.2), w.spot.mem.mono (t.rev _), ?_⟩
    simp only [zero_smul, sub_zero, Track.readout]
    exact (h.circle.record w.spot).applyT (Tiny.zero.pair (Tiny.zero.pair (h.damp w)))

/-! ## Propagation from the center -/

theorem drive (p : Spot r) : Tiny (t.G r) := by
  have x := (h.regular p).fst
  simp only [Track.X_eq] at x
  apply ((h.circle.par p).map _ contDiff_drive.continuous).applyT
  refine x.fst.pair (x.snd.fst.pair ?_)
  rcases p.split with d|w
  · exact h.cold_tf d
  · exact (((h.circle.bias p).applyT x.fst).unadd (h.damp w)).snd.snd

theorem singular (onset : Tiny t.centerM.2.2) (p : Spot r) : Tiny (t.D r) := by
  obtain ⟨s, ps, d⟩ := cadential (.of_forall fun [_] => t.entersD)
    (p.mem.mono fun g => g.2)
  have q : Spot s := (ps.and p.mem).mono fun g => ⟨g.2.1.trans g.1.1, g.1.2⟩
  obtain ⟨C, c, low⟩ := h.gamma
  refine propagate (ps.mono fun g => g.1.le) (q.loose.sub p.loose) c.le ?_
    (((Loose.const _).smulT onset).unadd d)
  intro u hu
  have g : Spot u := by
    filter_upwards [hu, p.mem, q.mem] with _ hu p q
    exact ⟨p.1.trans_le hu.1, hu.2.trans_lt q.2⟩
  refine soft_of_tiny (g.mem.mono t.derivD)
    ((low.and g.mem).mono fun j => j.1 _ j.2) ?_
  simp only [sub_sub_cancel_left]
  exact ((h.circle.speed g).ofReal.smulT (h.drive g)).neg

theorem false : False :=
  let ⟨v, d⟩ := h.recover (fun _ => h.regular)
  h.impossible v (fun _ => h.regular) (fun _ => h.singular d) (fun _ _ => h.hushed)

end Loud

end PRS.Spec.Run.Piccolo
end

namespace PRS.Spec.Run

/-- High-frequency exclusion. -/
theorem high : High :=
  Piccolo.high_of_quiet fun _ _ _ h => h.false

public theorem makeWheel [Polaris.EulerTheory] [Turn.API] : WheelAPI :=
  wheel_of_high high

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Run.makeWheel

end PRS.Spec.Run

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
