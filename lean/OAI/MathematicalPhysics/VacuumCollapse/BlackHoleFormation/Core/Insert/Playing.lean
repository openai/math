module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert.Script
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Coupon.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Listen
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Playing the E script

Proof of the periodic implant criterion (`CurrentAPI`). Roadmap:

* Single-turn deterministic criterion; use of the ODE robustness
  clause `Control` to meet `Hit`.
* Pitch to chirp: let the E edge be *solvable* at all volume
  settings. Uses `Tempo` (notably the price lift ratio).
* Hearing both prices and dynamics at full volume. At infinitesimal
  cap scales, strong comparison of actual to trial readings gives
  the zoom limits. For global price, angular gate and repulsion we
  invoke the `Coupon` criterion on rates. `Hit` follows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology
open SmoothBranching.Geometry SmoothBranching.Bichar
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed
sb_fix_matrix
open SmoothBranching.Ultra Toll
open Listen

/-!
## Single-turn criterion

* Coupon tests
* Instantaneous height increase (between caps)
* Velocity/price approximation in the northern cap

give all the strict, finite-turn conditions. Here the time origin is
zero; a turn of duration `T` ends at time `-T`.
-/

open Stat (disk)

structure Regular (g : Met) (h : Sheet) : Prop where
  valid : h.Valid g
  high : ∀ s x, ContDiffAt ℝ 3 g (h.pt s x)

lemma Regular.cd {g : Met} {h : Sheet} (r : Regular g h)
    (t : ℝ) {x} (hx : rad x = 1) :
    ContDiffAt ℝ 1 (fun q => actual g h q.1 q.2) (t, x) :=
  (actual_tends (l := (⊤ : Filter Unit))
    (rad_pos_iff.mp (zero_lt_one.trans_eq hx.symm)) r.valid
    (((r.high _ _).of_le (by decide)).tendsCAt)
    (((r.valid.reg _ hx).of_le (by decide)).tendsCAt)).contDiffAt

/-- Blow up the actual measurements on the cap `cap (d • x)`.
Subtract reference price `χ` before rescaling. Normalize costs by β. -/
def magnify (d T β χ : ℝ) (g : Met) (h : Sheet) : Field :=
  fun z =>
    let w := actual g h (-T * z.1) (cap (d • z.2))
    (T * w.1 / β - T * χ / β, T • d⁻¹ • row w.2)

structure Test (Q : Stat.Target) (R ε d b T β χ : ℝ) (g : Met) (h : Sheet) : Prop
    extends Regular g h where
  pos : 0 < T
  small : d ∈ Ioo (0 : ℝ) 1
  south : b ≤ 0
  coupon : Coupon (χ*T) b g h 0 (-T)
  rise : ∀ t x, rad x = 1 → x 2 ∈ Icc b (height d) → 0 < (actual g h t x).2 2
  contact : Contact Q R ε (magnify d T β χ g h)

namespace Test

lemma fence {f f' : ℝ → ℝ} {z : ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hz : ∀ t, f t = z → f' t < 0)
    {s t : ℝ} (hst : s < t) (hs : f s ≤ z) :
    f t < z := by
  have h {u} (hu : s ≤ u) : f u ≤ z :=
    image_le_of_deriv_right_lt_deriv_boundary (a := s) (b := u)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) hs (fun x => hasDerivAt_const x z)
      (fun x _ => hz x) ⟨hu, le_rfl⟩
  apply lt_of_le_of_ne (h hst.le)
  intro e
  have hm : IsLocalMax f t :=
    (eventually_ge_nhds hst).mono fun _ hu => (h hu).trans_eq e.symm
  exact (hz t e).ne (hm.hasDerivAt_eq_zero (hf t))

variable {Q : Stat.Target} {R ε d b T β χ : ℝ} {g : Met} {h : Sheet}
    (hf : Test Q R ε d b T β χ g h)
include hf

lemma square_pos : 0 < 1 - d^2 :=
  sub_pos.mpr (pow_lt_one₀ hf.small.1.le hf.small.2 (by decide))

lemma height_pos : 0 < height d := Real.sqrt_pos.mpr hf.square_pos

lemma up {z} (hz : z ∈ Icc b (height d))
    (s : ℝ) (x : V 3) {u t : ℝ} (hut : u < t)
    (hu : h.step g s x u 2 ≤ z) : h.step g s x t 2 < z := by
  refine fence (f := fun v => h.step g s x v 2)
    (fun v => hasDerivAt_pi.mp (rates hf.valid s v x).2 2) ?_ hut hu
  intro v e
  exact neg_neg_of_pos (hf.rise v _ (h.rad_step ..) (e.symm ▸ hz))

section
variable [Sheet.RayAPI]

lemma rises {s t : ℝ} (hst : t < s) {x : V 3}
    (hx : rad x = 1) (hx2 : b ≤ x 2) :
    min (x 2) (height d) < h.step g s x t 2 := by
  by_contra! hn
  have hmin := le_min hx2 (hf.south.trans hf.height_pos.le)
  have hr := hf.up ⟨hmin, min_le_right ..⟩ s x hst hn
  rw [hf.valid.raw.step_self, angle_eq hx] at hr
  exact (min_le_left ..).not_gt hr

end

variable {x : V 2}

lemma fits (hx : x ∈ disk) : rad (d • x) ≤ d := by
  rw [rad_smul, abs_of_pos hf.small.1]
  exact mul_le_of_le_one_right hf.small.1.le hx

lemma on_disk (hx : x ∈ disk) : rad (d • x) < 1 :=
  (hf.fits hx).trans_lt hf.small.2

lemma unit (hx : x ∈ disk) : rad (cap (d • x)) = 1 :=
  rad_cap (hf.on_disk hx).le

lemma above (hx : x ∈ disk) : height d ≤ cap (d • x) 2 := by
  rw [cap_last, ← rad_sq]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (rad_nonneg _) (hf.fits hx) 2) _)

/-- Step, with normalized flow time and initial datum. -/
def path (d T : ℝ) (g : Met) (h : Sheet) (t : ℝ) (x : V 2) :=
  h.step g 0 (cap (d • x)) (-T * t)

/-- Flow in disk coordinates. -/
def go (d T : ℝ) (g : Met) (h : Sheet) (t : ℝ) (x : V 2) :=
  d⁻¹ • row (path d T g h t x)

lemma cd (hx : x ∈ disk) (t) :
    ContDiffAt ℝ 2 (Function.uncurry (path d T g h)) (t, x) := by
  have hs := (Listen.cd_step hf.valid (k := 2) (by decide) hf.valid.reg
    hf.high 0 (hf.unit hx) (-T * t)).1
  rw [Nat.cast_ofNat] at hs
  have hc : ContDiffAt ℝ 2 (fun z : ℝ × V 2 => cap (d • z.2)) (t, x) :=
    ((cd_cap (hf.on_disk hx)).of_le (by decide)).comp (t, x) (contDiffAt_snd.const_smul _)
  exact hs.comp (t, x)
    (f := fun z => (0, cap (d • z.2), -T * z.1))
    (contDiffAt_const.prodMk (hc.prodMk (contDiffAt_const.mul contDiffAt_fst)))

variable [Sheet.RayAPI] {t : ℝ}

lemma top (hx : x ∈ disk) (ht : 0 ≤ t) :
    height d ≤ path d T g h t x 2 := by
  rcases ht.eq_or_lt with e | ht
  · rw [← e, path, mul_zero, hf.valid.raw.step_self, angle_eq (hf.unit hx)]
    exact hf.above hx
  · have hn : -T * t < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hf.pos) ht
    have hb := (hf.south.trans hf.height_pos.le).trans (hf.above hx)
    have hr := hf.rises hn (hf.unit hx) hb
    rw [min_eq_right (hf.above hx)] at hr
    exact hr.le

lemma reenter (hx : x ∈ disk) (ht : 0 ≤ t) :
    ∀ᶠ y in 𝓝 x, cap (d • go d T g h t y) = path d T g h t y := by
  have hc : ContinuousAt (fun y => path d T g h t y 2) x :=
    continuousAt_pi.mp ((hf.cd hx t).continuousAt.comp
      (f := fun y => (t, y)) (continuousAt_const.prodMk continuousAt_id)) 2
  filter_upwards [hc.eventually (le_mem_nhds (hf.height_pos.trans_le (hf.top hx ht)))] with y hy
  rw [go, smul_inv_smul₀ hf.small.1.ne']
  exact cap_row (h.rad_step ..) hy

omit hf [Sheet.RayAPI] in
lemma time (T t : ℝ) : HasDerivAt (fun s => -T * s) (-T) t := by
  simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-T)

lemma performance :
    Performance (magnify d T β χ g h) (go d T g h)
      (fun x => cost g h 0 (-T) (cap (d • x)) / β - T * χ / β) where
  smooth t _ _ hx := (row.contDiff.comp_contDiffAt _ (hf.cd hx t)).const_smul _
  diff t ht x hx := by
    have ha : rad (d • go d T g h t x) < 1 := by
      rw [go, smul_inv_smul₀ hf.small.1.ne']
      exact rad_row_lt (h.rad_step ..) (hf.height_pos.trans_le (hf.top hx ht.1))
    have hu := rad_cap ha.le
    have he := hf.toRegular.cd (-T*t) hu
    have ang := ((cd_cap ha).differentiableAt (by simp)).comp (go d T g h t x)
      (differentiableAt_id.const_smul d)
    have dv := he.differentiableAt_one.snd.comp (go d T g h t x)
      (f := fun y => (-T*t, cap (d • y))) ((differentiableAt_const _).prodMk ang)
    exact ((row.differentiableAt.comp _ dv).const_smul d⁻¹).const_smul T
  start x hx := by
    have hc : Continuous (fun y : V 2 => d • y) :=
      (show Continuous (id : V 2 → V 2) from continuous_id).const_smul d
    have : ∀ᶠ y in 𝓝 x, rad (d • y) ≤ 1 :=
      ((continuous_rad.comp hc).tendsto x).eventually
        (ge_mem_nhds (hf.on_disk hx))
    filter_upwards [this] with y hy
    rw [go, path, mul_zero, hf.valid.raw.step_self, angle_eq (rad_cap hy),
      row_cap, inv_smul_smul₀ hf.small.1.ne', id_eq]
  evolves t ht x hx := by
    filter_upwards [hf.reenter hx ht.1] with y hy
    simp only [magnify, hy]
    have hp : HasDerivAt (fun s => path d T g h s y)
        (T • (actual g h (-T * t) (path d T g h t y)).2) t := by
      rw [← neg_smul_neg]
      exact (rates hf.valid 0 (-T * t) (cap (d • y))).2.scomp
        t (h := fun s => -T * s) (time T t)
    let L := d⁻¹ • row
    change HasDerivAt _ (T • L _) t
    rw [← map_smul]
    exact L.hasFDerivAt.comp_hasDerivAt _ hp
  pay x hx := by
    let w := cap (d • x)
    refine ⟨fun s => cost g h 0 (-T * s) w / β - (T * χ / β) * s, ?_, ?_, ?_⟩
    · dsimp only [w]
      rw [mul_zero, mul_zero, sub_zero, Listen.cost_self hf.valid _ (hf.unit hx), zero_div]
    · dsimp only [w]
      rw [mul_one, mul_one]
    intro t ht
    simp only [magnify, (hf.reenter hx ht.1).self_of_nhds]
    apply HasDerivAt.sub
    · apply HasDerivAt.div_const
      rw [← neg_mul_neg]
      exact (rates hf.valid 0 (-T * t) w).1.scomp
        t (h := fun s => -T * s) (time T t)
    · simpa only [mul_one] using (hasDerivAt_id' t).const_mul (T * χ / β)

lemma turn_near (hc : Control Q R ε) :
    (turn β d g h 0 (-T)).Near Q.turn (Q.tol/8) (T * χ / β) := by
  have he := hc hf.performance hf.contact
  have e : go d T g h 1 = (turn β d g h 0 (-T)).go := by
    funext x
    rw [go, path, mul_one]
    rfl
  rw [e] at he
  refine ⟨he.map, he.deriv, fun x hx => ?_⟩
  have h := he.cost x hx
  rw [sub_zero] at h
  rw [sub_right_comm]
  exact h

lemma hit (hc : Control Q R ε) :
    Hit Q β (χ*T) d b g h 0 (-T) where
  toCoupon := hf.coupon
  rises _ hx h₂ := hf.rises (neg_neg_of_pos hf.pos) hx h₂
  disk := ⟨Q.tol/8, div_lt_div_of_pos_left Q.tol_pos (by norm_num) (by norm_num),
    _, hf.turn_near hc⟩

end Test

/-!
## Pitch to chirp

Hear the requested leading toll and wind at **all** infinitesimal
cap scales down to the disk scale, and the strong speed cancellation
to order `depth`, at the trial radius. This triggers `Deck`.
-/

open SmoothBranching.World
open Horn (E)

/-- An infinitesimal scale relative to which the disk radius `d`
has a finite ratio. -/
structure Scale (d a : Hy ℝ) (α : ℝ) : Prop where
  tiny : Near (𝓝[>] 0) a
  ratio : Near (𝓝 α) (d/a)

/-- Convergence in C¹ after an order k zoom on scale a. -/
def Lead (a : Hy ℝ) (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : V 2 → F) (f : Hy (V 2 → F)) : Prop :=
  ∀ x, TendsCAt 1 uf (fun _ x => (a^k)⁻¹ • f (a • x)) u x

namespace Lead
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : V 2 → F} {f g : Hy (V 2 → F)} {k : ℕ} {a : Hy ℝ}
  {v : V 2 → F × G} {z : Hy (V 2 → F × G)}

lemma fst (h : Lead a k v z) :
    Lead a k (fun x => (v x).1) (fun x => (z x).1) :=
  fun x => (h x).fst

lemma snd (h : Lead a k v z) :
    Lead a k (fun x => (v x).2) (fun x => (z x).2) :=
  fun x => (h x).snd

lemma of_sub (h : Lead a k u f)
    (he : Lead a k 0 (fun x => g x - f x)) : Lead a k u g := fun x => by
  simpa only [Pi.zero_apply, zero_add, ← smul_add, sub_add_cancel] using (he x).add (h x)

lemma lower (h : Lead a k u f) (ha : Near (𝓝[>] 0) a) {j} (hj : j < k) :
    Lead a j 0 f := fun x => by
  obtain ⟨i, hi, rfl⟩ := show ∃ i, 0 < i ∧ k = j+i from ⟨k-j, by omega, by omega⟩
  have n := ha.of_within.pow i
  rw [zero_pow hi.ne'] at n
  have s := (tendsCAt_const n.tendsto).smul (h x)
  simp only [zero_smul] at s
  refine s.congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually ha.mem_of_within] with _ hp
  rw [← mul_smul, pow_add, mul_inv_rev, mul_inv_cancel_left₀
    (pow_ne_zero _ (mem_Ioi.mp hp).ne')]

lemma bridge {h : Hy (V 2 → F)}
    (he : Lead a k 0 (fun x => f x - g x))
    (he' : Lead a k 0 (fun x => g x - h x)) :
    Lead a k 0 (fun x => f x - h x) := fun x => by
  simpa only [Pi.zero_apply, add_zero, ← smul_add, sub_add_sub_cancel] using! (he x).add (he' x)

end Lead

namespace Scale
variable {d a : Hy ℝ} {α : ℝ} (h : Scale d a α) {y : Hy (V 2)} {y₀ : V 2}
include h

lemma pos : Ev (0 < a) := h.tiny.mem_of_within

lemma near (hy : Near (𝓝 y₀) y) : Near (𝓝 0) (a • y) := by
  simpa only [zero_smul] using h.tiny.of_within.smul hy

lemma fits (hy : Near (𝓝 y₀) y) : Ev (rad (a • y) < 1) :=
  ((h.near hy).map_nhds continuous_rad.continuousAt).mem
    (Iio_mem_nhds (by simp))

lemma near_E (hy : Near (𝓝 y₀) y) (b) :
    Near (𝓝 ((α^2 + rad y₀^2)/2)) (E d (capP b (a • y))/a^2) := by
  have r := hy.map_nhds continuous_rad.continuousAt
  refine (((h.ratio.pow 2).add (r.pow 2)).div (.const 2) (by norm_num)).congr ?_
  filter_upwards [h.pos, h.fits hy] with _ ha hy
  have e := rad_eq_one.mp (rad_capP b hy.le)
  rw [Toll.square, row_capP, ← rad_sq, rad_smul, abs_of_pos ha] at e
  rw [E, ← e, add_sub_cancel_right]
  field_simp

lemma match_eq (hy : Near (𝓝 y₀) y) {b} (he : Ev (a^2 = 2*E d (capP b (a • y)))) :
    (α^2 + rad y₀^2)/2 = 1/2 := by
  apply (h.near_E hy b).eq_of_const
  filter_upwards [h.pos, he] with _ ha he
  rw [div_eq_iff (pow_pos ha 2).ne', he]
  ring

end Scale

namespace Current
open SmoothBranching.Ultra.Extensions

/-! ### Change of station

Affine-line argument: the shifted current metric and sampled station
are very close; compare their readings by interpolating them as
points very close on the line. -/

variable {p : Script} {J : ℕ} {d T χ μ s c R : Hy ℝ} {μ₀ s₀ c₀ R₀ : ℝ} {g₀ : Met} {g : Hy Met}
variable {a τ : Hy ℝ} {α t : ℝ}
variable {Q : Stat.Target} (w : Current p Q J d T χ μ s c R μ₀ s₀ c₀ R₀ g₀ g)
include w

lemma center_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) w.center.1

lemma mem_shell (t : ℝ) {x} (hx : rad x = 1) :
    tx t (R₀ • x) ∈ shell rim stop := by
  show rad (sp _) ∈ Icc rim stop
  rw [sp_tx, rad_smul, abs_of_pos w.center_pos, hx, mul_one]
  exact ⟨le_trans (by norm_num [rim]) w.center.1, le_trans w.center.2 (by norm_num [stop])⟩

lemma sample_tends (b) {k : ℕ} {A : Hy (ℝ → Met)}
    (hg : TendsCAt (k+1 : ℕ) uf (fun _ z => A z.1 z.2) (fun z => g₀ z.2)
      (0, tx 0 (R₀ • capP b 0))) :
    TendsCAt k uf (fun _ z => readCap (A z.1) 0 R b z.2)
      (fun z => readCap g₀ 0 R₀ b z.2) (0, 0) := by
  have o := tendsCAt_id (l := uf) (n := k) (x := ((0, 0) : ℝ × V 2))
  have h := o.snd.post ((cd_capP b (by simp)).of_le (WithTop.coe_le_coe.mpr le_top))
  have hr : rad (capP b 0) = 1 := rad_capP b (by simp)
  have hn := rad_pos_iff.mp (zero_lt_one.trans_eq hr.symm)
  rw [Nat.cast_add, Nat.cast_one] at hg
  have temp := (o.fst.prodMk ((tendsCAt_const tendsto_const_nhds).prodMk
      ((tendsCAt_const w.radius.tendsto).prodMk h))).andThen
    (read_tends_param (g := @A) (g₀ := fun _ => g₀) w.center_pos.ne' hn hg
      (w.sliced _ (w.mem_shell _ hr)))
  exact temp.fst.prodMk (temp.snd.fst.prodMk (temp.snd.snd.clm row))

lemma change_station (hs : Scale d a α) (b) {B : Hy Met}
    (hb : TendsCOn (J+5 : ℕ) uf (fun _ => (d^p.depth)⁻¹ • (shift τ g - B)) 0 univ) :
    TendsCAt p.depth uf (fun _ => readCap B 0 R b) (readCap g₀ 0 R₀ b) 0 ∧
    Lead a p.depth 0 (fun x => readCap g τ R b x - readCap B 0 R b x) := by
  let z := tx 0 (R₀ • capP b 0)
  have hz := w.mem_shell 0 (rad_capP b (x := 0) (by simp))
  have kpos : 0 < p.depth := Nat.succ_pos _
  have lo : (1 : ℕ∞ω) ≤ p.depth := by exact_mod_cast kpos
  -- Compare metrics along an affine line: current window at 0,
  -- sampled station at `marker`.
  let marker : Hy ℝ := -d^p.depth
  have hm : Near (𝓝 0) marker := by
    simpa only [zero_pow kpos.ne', neg_zero] using (w.tiny.of_within.pow p.depth).neg
  let A : Hy (ℝ → Met) := fun t =>
    shift τ g + t • (d^p.depth)⁻¹ • (shift τ g - B)
  have station : Ev (A marker = B) := by
    filter_upwards [w.tiny.mem_of_within] with _ hd
    dsimp only [A, marker]
    rw [neg_smul, smul_inv_smul₀ (pow_ne_zero _ (mem_Ioi.mp hd).ne'), neg_sub, add_sub_cancel]
  have hvar : TendsCAt (J+5 : ℕ) uf (fun _ y => A y.1 y.2) (fun y => g₀ y.2) (0, z) := by
    have o := tendsCAt_id (l := uf) (n := (J+5 : ℕ)) (x := ((0 : ℝ), z))
    simpa only [Pi.zero_apply, smul_zero, add_zero] using!
      (o.snd.andThen (w.tends τ z hz)).add (o.fst.smul (o.snd.andThen (hb z trivial)))
  have hv := w.sample_tends b (k := p.depth) (A := A)
    (hvar.of_le (Nat.cast_le.mpr (Nat.add_le_add w.budget (by decide))))
  have cur : TendsCAt p.depth uf (fun _ => readCap g τ R b) (readCap g₀ 0 R₀ b) 0 := by
    refine (((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen hv).congr
      (.of_forall ?_) .rfl
    intro
    simp only [A, zero_smul, add_zero, readCap, read_shift, zero_add]
  have sta : TendsCAt p.depth uf (fun _ => readCap B 0 R b) (readCap g₀ 0 R₀ b) 0 := by
    refine (((tendsCAt_const hm.tendsto).prodMk tendsCAt_id).andThen hv).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually station] with _ h
    rw [h]

  refine ⟨sta, fun y => (zoom hs.tiny (cur.sub sta) ?_ y trivial).of_le lo⟩
  intro x
  -- Pointwise first. A slope estimate along the line suffices;
  -- the limit readout is constant along the line!
  have near := hs.tiny.of_within.smul (.const x)
  rw [zero_smul] at near
  have hh := (tendsCAt_id.prodMk (tendsCAt_const near.tendsto)).andThen hv
  have dp : Near (𝓝 (α^p.depth)) ((a^p.depth)⁻¹ • ((0 : ℝ)-marker)) := by
    simpa only [marker, zero_sub, neg_neg, smul_eq_mul, div_eq_inv_mul, mul_pow, inv_pow] using
      hs.ratio.pow p.depth
  have gap := (hh.of_le lo).tendsto_smul_sub hm.tendsto tendsto_const_nhds dp.tendsto
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at gap
  refine gap.congr' ?_
  filter_upwards [station] with _ hb
  rw [hb]
  simp only [A, zero_smul, add_zero, readCap, read_shift, zero_add]

/-! ### Leading terms on all scales -/

lemma tone (hs : Scale d a α) {u : Hy ℝ} (hu : Near (𝓝 t) u) (b) :
    Lead a p.e (fun x => s₀ * (p.tone b μ₀ α t x).1)
      (fun x => s * (p.tone b μ d u x).1) ∧
    Lead a (p.m+1) (fun x => s₀ • (p.tone b μ₀ α t x).2)
      (fun x => s • (p.tone b μ d u x).2) := by
  have sc := w.strength.prodMk (hs.ratio.prodMk hu)
  have tn (x : V 2) := ((tendsCAt_const sc.tendsto).prodMk (tendsCAt_id (n := 1)
    (x := x))).post (((p.cd_tone b).of_le (by simp)).contDiffAt)
  refine ⟨fun x => ((tendsCAt_const w.volume.tendsto).mul (tn x).fst).congr ?_ .rfl,
    fun x => ((tendsCAt_const w.volume.tendsto).smul (tn x).snd).congr ?_ .rfl⟩ <;>
  filter_upwards [tendsto_fst.eventually hs.tiny.mem_of_within] with ⟨_, y⟩ h <;>
  have hp := mem_Ioi.mp h <;>
  have e := p.tone_scale b μ (d/a) u y hp.le <;>
  rw [mul_div_cancel₀ _ hp.ne'] at e <;>
  rw [e]
  · dsimp only
    rw [smul_eq_mul, mul_left_comm (_⁻¹), inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
  · dsimp only
    rw [smul_comm (_⁻¹), inv_smul_smul₀ (pow_ne_zero _ hp.ne')]

/-- Every requested leading term on this scale is actually heard by
the trial microphones! -/
lemma trial (high : 0.95 ≤ s₀) (hs : Scale d a α) (ht : Sphere.Tick T (-τ) t) (b) :
    let v : Hy (V 2 → ℝ × ℝ × V 2) := readCap g τ R b
    Lead a p.depth 0 (fun x => (v x).1) ∧
    Lead a p.e (fun x => s₀ * (p.tone b μ₀ α t x).1)
      (fun x => (v x).2.1 - Script.bias μ s c χ) ∧
    Lead a (p.m+1) (fun x => s₀ • (p.tone b μ₀ α t x).2) (fun x => (v x).2.2) := by
  obtain ⟨B, u, hu, pitch, hb⟩ := w.sample high ht
  obtain ⟨stat, gap⟩ := w.change_station hs b hb
  obtain ⟨ht₁, ht₂⟩ := w.tone hs hu b
  have tn : TendsCAt p.depth uf (fun _ => p.tone b μ d u) (p.tone b μ₀ 0 t) 0 :=
    ((tendsCAt_const (w.strength.prodMk (w.tiny.of_within.prodMk hu)).tendsto).prodMk
      tendsCAt_id).post
      (((p.cd_tone b).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  have bias : Near (𝓝 (Script.bias μ₀ s₀ c₀ 0)) (Script.bias μ s c χ) :=
    (w.strength.mul (((Near.const _).mul ((Near.const _).sub w.volume)).mul
      (w.coeff.map_nhds Real.continuous_sqrt.continuousAt))).add (w.volume.mul w.quiet)
  have tends := tendsCAt_fixed (c := (0 : ℝ)) |>.prodMk
    (((tendsCAt_const bias.tendsto).add ((tendsCAt_const w.volume.tendsto).mul tn.fst)).prodMk
      ((tendsCAt_const w.volume.tendsto).smul tn.snd))
  have flat := zoom_same hs.tiny stat tends (pitch.mono fun h => (p.pitch h b).eq)
  have lo : (1 : ℕ∞ω) ≤ p.depth := by exact_mod_cast (Nat.succ_pos _ : 0 < p.depth)
  have comb := gap.bridge (h := fun x =>
    (0, Script.bias μ s c χ + s * (p.tone b μ d u x).1, s • (p.tone b μ d u x).2))
    (fun x => (flat x trivial).of_le lo)

  have he : p.e < p.depth := by unfold Script.e Script.depth Bill.z Bill.b; omega
  have hm : p.m+1 < p.depth := by unfold Script.m Bill.m Script.depth Bill.z Bill.b; omega
  refine ⟨?_, ht₁.of_sub ?_, ht₂.of_sub (comb.snd.snd.lower hs.tiny hm)⟩
  · simpa only [Prod.fst_sub, sub_zero] using! comb.fst
  · simp only [sub_sub]
    exact comb.snd.fst.lower hs.tiny he

lemma scale_of_ge (ha : Near (𝓝[>] 0) a) (had : Ev (d ≤ a)) :
    ∃ α ∈ Icc (0 : ℝ) 1, Scale d a α := by
  have : Ev (d/a ∈ Icc (0 : ℝ) 1) := by
    filter_upwards [w.tiny.mem_of_within, had] with _ hd h
    have ha := (mem_Ioi.mp hd).trans_le h
    exact ⟨(div_pos hd ha).le, (div_le_one ha).mpr h⟩
  obtain ⟨α, h₁, h₂⟩ := isCompact_Icc.exists_near this
  exact ⟨_, h₁, ha, h₂⟩

lemma scale : Scale d d 1 where
  tiny := w.tiny
  ratio := (Near.const 1).congr (w.tiny.mem_of_within.mono
    fun h => (div_self (mem_Ioi.mp h).ne').symm)

/-! ### Strict chirp -/

-- Under matched scaling E = a²/2, the lift χ in the price
-- target lets us add any multiple s₀Kα^e to the leading toll.

lemma boost (high : 0.95 ≤ s₀) (b t y) (ha : 0 ≤ α)
    (he : (α^2 + rad y^2)/2 = 1/2) :
    ∃ K : ℝ, μ₀/4 < s₀ * (p.tone b μ₀ α t y).1 + s₀ * K * α^p.e := by
  rcases ha.eq_or_lt with h | h
  · refine ⟨0, ?_⟩
    subst α
    have r : rad y = 1 := by
      apply (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp
      linarith only [he]
    rw [p.tone_zero, mul_zero, zero_mul, add_zero]
    dsimp only
    rw [r, one_pow, mul_one, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) high) w.good.pos
  · simp_rw [← sub_lt_iff_lt_add', mul_right_comm s₀ _ (α^p.e),
      ← div_lt_iff₀' (mul_pos (lt_of_lt_of_le (by norm_num) high) (pow_pos h p.e))]
    exact exists_gt _

lemma lift (high : 0.95 ≤ s₀) (K : ℝ) :
    Ev (s * K * d^p.e ≤ Script.bias μ s c χ) := by
  have hs := w.volume.ev_pos (lt_of_lt_of_le (by norm_num) high)
  filter_upwards [hs, w.low, w.strength.ev_pos w.good.pos, w.tiny.mem_of_within,
    w.ratio.mem (mem_atTop K)] with _ hp hs hm hd hk
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hd _)).mp hk) hp.le) ?_
  have : 0 ≤ 1-s := sub_nonneg.mpr hs
  exact le_add_of_nonneg_left (by positivity)

omit w in
lemma lifted {n : ℕ} {a d μ v bias K r : ℝ} (ha : 0 < a) (hm : 0 < μ) (he : a^2 = 2*r)
    (hl : K*d^(2*n) ≤ bias)
    (ht : μ/4 < (a^(2*n))⁻¹ * (v-bias) + K*(d/a)^(2*n)) :
    r^n/4 ≤ v/μ := by
  have A := sq_nonneg a
  have h := pow_pos ha (2*n)
  rw [div_pow, ← mul_div_assoc, div_eq_inv_mul (K*_), ← mul_add, lt_inv_mul_iff₀ h] at ht
  rw [le_div_iff₀ hm, div_mul_eq_mul_div, mul_div_assoc]
  apply le_trans _ (le_trans ht.le (le_trans (add_le_add le_rfl hl) (sub_add_cancel _ _).le))
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [he, A])
    (by linarith only [he, A]) _) (by positivity)

lemma chirp (high : 0.95 ≤ s₀) : Bill.Chirp p.n μ₀ d R g := by
  intro a ha hd τ b y y₀ hy
  obtain ⟨α, ha', hs⟩ := w.scale_of_ge ha hd
  obtain ⟨t, ht⟩ := Sphere.exists_tick T (-τ)
  obtain ⟨speed, toll, wind⟩ := w.trial high hs ht b
  have hk : 2*(p.n+1)+1 < p.m+1 := by
    unfold Script.m Bill.m
    have := p.large
    omega
  refine ⟨(speed y₀).near hy, (wind.lower ha hk y₀).near hy, fun he => ?_⟩
  obtain ⟨K, hK⟩ := w.boost high b t y₀ ha'.1 (hs.match_eq hy he)
  have lim := ((toll y₀).near hy).add ((w.volume.mul (.const K)).mul (hs.ratio.pow p.e))
  filter_upwards [hs.pos, he, w.lift high K,
    (Near.const _).ev_lt lim hK] with _ ha he hl ht
  exact lifted ha w.good.pos he hl ht

/-- Opening E. -/
lemma play : Bill.Play J p.n s₀ μ₀ d R g :=
  w.deck ⟨w.tiny, w.radius, w.tends, w.setup, w.chirp⟩

end Current

/-!
## Estimates on actual vs trial

The relation in `Deck` is for the ambient jet of the error (with
angular extension). On standard belts we only need boundedness
and rise. Near poles it makes the error negligible through first
derivative, even in the fine scale at which we need to hear wind.
-/

local notation "Base" => Horn.Base

-- Ambient (degree-zero) extensions of actual and trial readings,
-- respectively. Their difference is `Horn.error`.

def primary (g : Met) (q : Base) :=
  actual g (edge g rim stop) q.1 (angle q.2)

def mock (g : Met) (R : ℝ) (q : Base) :=
  (Toll.read g q.1 R (angle q.2)).2

lemma Regular.primary_cd {g : Met} (hg : Regular g (edge g rim stop))
    {q : Base} (h : rad q.2 = 1) : ContDiffAt ℝ 1 (primary g) q :=
  (hg.cd q.1 (rad_angle q.2)).comp q (f := fun q => (q.1, angle q.2))
    (contDiffAt_fst.prodMk ((contDiffAt_angle
      (rad_pos_iff.mp (zero_lt_one.trans_eq h.symm))).comp q contDiffAt_snd))

namespace Current

variable {p : Script} {J : ℕ} {d T χ μ s c R : Hy ℝ} {μ₀ s₀ c₀ R₀ : ℝ} {g₀ : Met} {g : Hy Met}
variable {a τ : Hy ℝ} {α t : ℝ}
variable {Q : Stat.Target} (w : Current p Q J d T χ μ s c R μ₀ s₀ c₀ R₀ g₀ g)
include w
variable {q : Hy Base} {x : V 3}

local notation "hE" => edge g rim stop

lemma regular : Ev (Regular g hE) := by
  filter_upwards [w.play.strict, w.setup] with _ hv hs
  have hk : (3 : ℕ∞ω) ≤ (J+5 : ℕ) := by exact_mod_cast (show 3 ≤ J+5 by omega)
  refine ⟨hv.toValid, fun t x => (hs.high _ ?_).of_le hk⟩
  show rad (sp _) ∈ Icc rim stop
  rw [Sheet.sp_pt, hv.rad_phase]
  exact Ioo_subset_Icc_self (hv.bounds ..)

def offset (τ : ℝ) (f : Base → ℝ × V 3) (q : Base) :=
  f (q + (τ, 0))

omit w in
lemma offset_pt (τ) (f : Base → ℝ × V 3) (x) :
    offset τ f (0, x) = f (τ, x) := by simp [offset]

omit w in
lemma offset_norm (τ) (f : Base → ℝ × V 3) (x) :
    jnorm 1 (offset τ f) (0, x) = jnorm 1 f (τ, x) := by
  unfold offset
  rw [jnorm_comp_add_right]
  simp

lemma proxy {y : Hy (V 3)} (hu : Ev (rad y = 1)) (hx : Near (𝓝 x) y)
    (τ : Hy ℝ) :
    ∃ C, Ev (ContDiffAt ℝ 1 (offset τ (mock g R)) (0, y) ∧
        jnorm 1 (offset τ (mock g R)) (0, y) ≤ C) := by
  have rx := (hx.map_nhds continuous_rad.continuousAt).eq_of_const hu
  have ne := rad_pos_iff.mp (zero_lt_one.trans_eq rx.symm)
  have mem := w.mem_shell 0 (rad_angle x)
  have k : (1 : ℕ∞ω)+1 ≤ (J+5 : ℕ) := by exact_mod_cast (show 1+1 ≤ J+5 by omega)
  have o := tendsCAt_id (l := uf) (n := 1) (x := ((0 : ℝ), x))
  have inpt := o.fst.prodMk ((tendsCAt_const w.radius.tendsto).prodMk
    (o.snd.post (contDiffAt_angle ne)))
  have rr := rad_angle x
  have rd := inpt.andThen (read_tends w.center_pos.ne'
    (rad_pos_iff.mp (zero_lt_one.trans_eq rr.symm)) ((w.tends τ _ mem).of_le k) (w.sliced _ mem))
  have tc : TendsCAt (1 : ℕ) uf (fun _ => offset τ (mock g R)) (mock g₀ R₀) (0, x) := by
    refine rd.snd.congr (.of_forall fun _ => ?_) .rfl
    simp only [read_shift, offset, mock, Prod.fst_add, Prod.snd_add, add_zero]
  have jet := tc.nearJet ((Near.const 0).prodMk hx)
  exact ⟨_, jet.cd.and (jet.jnorm.mem (ge_mem_nhds (lt_add_one _)))⟩

-- Jet of the error in recentered ambient coordinates;
-- also gives bounded jet of the actual readings.

lemma jets (loud : s₀ = 1) (hu : Ev (rad q.2 = 1)) (hx : Near (𝓝 x) q.2) :
    ∃ C, Ev (
      let f := offset q.1 (Horn.error g R)
      ContDiffAt ℝ 1 f (0, q.2) ∧ jnorm 1 f (0, q.2) ≤ μ₀ * E d q.2 ^ Bill.b p.n ∧
      jnorm 1 (primary g) q ≤ C) := by
  obtain ⟨D, mock_ok⟩ := w.proxy hu hx q.1
  have e := ((w.tiny.of_within.pow 2).add ((Near.const 1).sub
    ((hx.apply 2).pow 2))).div (.const 2) (by norm_num)
  have l := (Near.const μ₀).mul (e.pow (Bill.b p.n))
  refine ⟨(μ₀ * E 0 x ^ Bill.b p.n + 1) + D, ?_⟩
  filter_upwards [hu, mock_ok, w.regular, w.play.faithful loud,
    l.mem (ge_mem_nhds (lt_add_one _))] with _ hu ⟨cd, b⟩ reg fa e
  have ca : ContDiffAt ℝ 1 (offset q.1 (primary g)) (0, q.2) :=
    (reg.primary_cd (q := (0, q.2)+(q.1, 0)) (by simpa)).comp (0, q.2)
      (contDiffAt_id.add contDiffAt_const)
  have ce : ContDiffAt ℝ (1 : ℕ) (offset q.1 (Horn.error g R)) (0, q.2) := ca.sub cd
  have en := (offset_norm _ _ _).trans_le (fa q hu)
  refine ⟨ce, en, ?_⟩
  have eq : offset q.1 (primary g) = offset q.1 (Horn.error g R) + offset q.1 (mock g R) :=
    Eq.symm (sub_add_cancel _ _)
  apply (offset_norm _ _ _).symm.trans_le
  rw [eq]
  exact (jnorm_add ce cd).trans (add_le_add (en.trans e) b)

lemma bounded (loud : s₀ = 1) (hu : Ev (rad q.2 = 1)) (hx : Near (𝓝 x) q.2) :
    (∃ C, Ev (|(actual g hE q.1 q.2).1 - χ| ≤ C)) ∧
    (∃ C, Ev (‖fderiv ℝ (Coupon.wind g hE) q‖ ≤ C)) := by
  obtain ⟨C, h⟩ := w.jets loud hu hx
  let L := ContinuousLinearMap.snd ℝ ℝ (V 3)
  constructor
  · obtain ⟨B, -, hb⟩ := w.quiet.bounded
    refine ⟨C+B, ?_⟩
    filter_upwards [hu, h, hb] with _ hu h b
    apply (abs_sub ..).trans (add_le_add _ b.le)
    rw [← angle_eq hu]
    exact (norm_fst_le (primary g q)).trans ((norm_le_jnorm ..).trans h.2.2)
  · refine ⟨‖L‖ * C, ?_⟩
    filter_upwards [hu, h, w.regular] with _ hu h reg
    exact (fderiv_le_jnorm le_rfl).trans ((jnorm_clm_comp L (reg.primary_cd hu)).trans
      (mul_le_mul_of_nonneg_left h.2.2 (norm_nonneg _)))

variable {y : Hy (V 2)} {y₀ : V 2}

omit w in
-- E^b, even after scaling for wind, is negligible.
lemma scaled (ha : Scale d a α) (hy : Near (𝓝 y₀) y) (b) :
    Near (𝓝 0) ((a^(p.m+1))⁻¹ * (μ₀ * E d (capP b (a • y)) ^ Bill.b p.n)) := by
  obtain ⟨k, hk, h⟩ : ∃ k, 0 < k ∧ k+(p.m+1) = 2 * Bill.b p.n := by
    unfold Script.m Bill.m Bill.b
    exact ⟨4*p.n+3, by omega, by omega⟩
  have t := (ha.tiny.of_within.pow k).mul
    ((Near.const μ₀).mul ((ha.near_E hy b).pow (Bill.b p.n)))
  rw [zero_pow hk.ne', zero_mul] at t
  apply t.congr
  filter_upwards [ha.pos] with _ ha
  rw [div_pow, ← pow_mul, ← h, pow_add _ k, ← mul_div_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ha.ne'), div_eq_inv_mul]

lemma error_cap (loud : s₀ = 1) (ha : Scale d a α) (τ : Hy ℝ) (b) :
    Lead a (p.m+1) 0 (fun x =>
      actual g hE τ (capP b x) - (Toll.read g τ R (capP b x)).2) := by
  intro y₀
  rw [← Nat.cast_one]
  refine TendsCAt.of_nearJet fun y hy => ?_
  have u := ((NearJet.const ha.tiny.of_within hy).smul
    (NearJet.id (n := 1) hy)).post (g := capP b)
      ((cd_capP b (by simp)).of_le (by simp))
  have hu := (ha.fits hy).mono fun h => rad_capP b h.le
  obtain ⟨_, he⟩ := w.jets (q := (τ, capP b (a • y))) loud hu u.near
  let f : Hy (Base → ℝ × V 3) := (a^(p.m+1))⁻¹ • offset τ (Horn.error g R)
  have v := (NearJet.fixed (c := (0 : ℝ)) hy).prodMk u
  -- Composing small ambient jets with the convergent chart jets
  -- preserves smallness.
  have jet := NearJet.of_jnorm (f := f) (n := 1) v.near
    (he.mono fun h => h.1.const_smul ((a^(p.m+1))⁻¹)) (by
      refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_
        (scaled (p := p) (μ₀ := μ₀) ha hy b)
      filter_upwards [he, ha.pos] with _ h hp
      have hp := (inv_pos.mpr (pow_pos hp (p.m+1))).le
      exact (jnorm_const_smul _ h.1).trans_le (by
        rw [Real.norm_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left h.2.1 hp))
  refine (v.andThen jet).congr ?_ .rfl
  filter_upwards [ha.fits hy] with _ fit
  have ct : Continuous (fun y => rad (a • y : V 2)) :=
    continuous_rad.comp ((continuous_id (X := V 2)).const_smul a)
  filter_upwards [(ct.tendsto y).eventually (gt_mem_nhds fit)] with z hz
  simp only [f, Pi.smul_apply, offset_pt, Horn.error, angle_eq (rad_capP b hz.le)]

-- The cap readout, zoomed by a, with price χ subtracted
-- and scaling by price degree and wind degree.

lemma hears (full : Ev (s = 1)) (ha : Scale d a α) (ht : Sphere.Tick T (-τ) t) (b) (y) :
    TendsCAt 1 uf (fun _ => Coupon.zoom p.n χ g hE b a τ) (p.tone b μ₀ α t) y := by
  have loud := w.volume.eq_of_const full
  obtain ⟨-, toll, wind⟩ := w.trial (by rw [loud]; norm_num) ha ht b
  have err := w.error_cap loud ha τ b
  have lt : p.e < p.m+1 := by unfold Script.e Script.m Bill.m; omega
  have t₁ := (err.fst.lower ha.tiny lt y).add (toll y)
  have t₂ := ((err.snd y).clm row).add (wind y)
  refine (t₁.prodMk t₂).congr ?_ (.of_forall fun z => ?_)
  · filter_upwards [tendsto_fst.eventually full] with ⟨_, _⟩ h
    have eq : Script.bias μ s c χ = χ := by simp [Script.bias, h]
    simp only [Prod.fst_sub, Prod.snd_sub, readCap, eq, map_smul, map_sub, ← smul_add,
      sub_add_cancel, sub_add_sub_cancel]
    rfl
  · simp only [loud, Pi.zero_apply, Prod.snd_zero, map_zero,
      zero_add, one_smul, one_mul, Prod.mk.eta]

/-! ## At full volume -/

variable (full : Ev (s = 1))
include full

lemma earns : Coupon.Rates p.n d T χ g hE where
  pos := p.large
  tiny := w.tiny
  period := w.period
  high := w.ratio
  valid := w.regular.mono fun h => h.valid
  cd := w.regular.mono fun h _ hx => (h.primary_cd hx).snd
  belt q _ hu hx bl :=
    let loud := w.volume.eq_of_const full
    ⟨w.play.rises loud q hu hx bl, w.bounded loud hu hx⟩
  cap b _ τ _ ha _ hα hr := by
    obtain ⟨t, ht, tk⟩ := Sphere.exists_tick_unit T (-τ)
    refine ⟨_, fun y _ => w.hears full ⟨ha, hr⟩ tk b y,
      fun _ hy => w.good.tone_sign hα _ _ hy, ?_⟩
    rintro rfl rfl y hy
    simp only [p.tone_one]
    exact w.good.south t ht y hy

local notation "β" => d^p.e * T

-- Specialize to the disk scale and the turn clock
-- so `Coupon.zoom` gives `magnify`.

lemma disk_scale {t : Hy ℝ} {t₀} (ht : Near (𝓝 t₀) t) (x : V 2) :
    TendsCAt 1 uf (fun _ y => magnify d T β χ g hE (t, y))
      (fun y => p.play μ₀ true (t₀, y)) x := by
  have hT := w.large.ev (eventually_gt_atTop 0)
  have ht' : Sphere.Tick T (-(-T * t)) t₀ := by
    refine ⟨0, ht.congr ?_⟩
    filter_upwards [hT] with _ h
    rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ h.ne', Int.cast_zero, sub_zero]
  simp only [← p.tone_one]
  refine (w.hears full w.scale ht' true x).congr ?_ .rfl
  filter_upwards [tendsto_fst.eventually (w.period.and hT)] with ⟨_, y⟩ ⟨he, hT⟩
  simp only [Coupon.zoom, magnify]
  rw [smul_eq_mul, ← sub_div, ← mul_sub, mul_comm (d^p.e),
    mul_div_mul_left _ _ hT.ne', div_eq_inv_mul, pow_succ, mul_inv,
    ← he, mul_smul]
  rfl

lemma hit [Sheet.RayAPI] [Coupon.API] :
    Ev (Hit Q β (χ*T) d (-height d) g hE 0 (-T)) := by
  obtain ⟨B, ε, hc, hplay⟩ := w.good.contact
  have co : Ev (Contact Q B ε (magnify d T β χ g hE)) :=
    hplay.stable fun ht x _ => w.disk_scale full ht x
  filter_upwards [w.regular, w.setup, w.tiny.mem (Ioo_mem_nhdsGT zero_lt_one),
    (w.earns full).earn, co] with _ reg setup hd ⟨coupon, rise⟩ co
  exact Test.hit ⟨reg, setup.pos, hd, neg_nonpos.mpr (Real.sqrt_nonneg _), coupon, rise, co⟩ hc

end Current

public theorem currentAPI [Sheet.RayAPI] [Coupon.API] : CurrentAPI where
  finish w := w.play.strict.and
    (w.play.bounds.and (ev_imp.mpr fun full => w.hit full))

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Insert.currentAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Insert
