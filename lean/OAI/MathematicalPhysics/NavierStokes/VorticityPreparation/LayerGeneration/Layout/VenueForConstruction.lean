module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Tools

/-! # Venue for the construction

For the elementary tools see `Layout.Tools`; here we package them
and pull in the other standing geometric and budget inputs. This is
where we also settle

* qualitative placement of flat label domains;
* the port (priced straight-window placement);
* scale bookkeeping for Twin stacks.

Still no schedules at this point!
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

/-! ## From flat labels to placements

Start with **any** of our working bodies `B` in flat labels. Use an
open periodic aperture in the circular coordinates, inside the fixed
buffered tube `region`. This is `Shape B`. Recall that the flat label
$x$ and circular parameter $p$ relate by

  $x = (w p₀, w p₁, r^{-2} p₂)$,   $w = r d^{3/2}$,

where $r$ is the contraction depth, $d$ the model size, and the longitude
is written on a cover in both systems (period $r^{-2}$ in labels).
The **native placement** is $x ↦ d \, \mathrm{circ}(p)$. This is volume
preserving; $w$ is tuned just so that $w² r^{-2} = d³$. Postcomposing
by any whole-space motion gives us a chart on this body. In particular
we needn't prove injectivity modulo periods, qualitative regularity
or volume directly at each new placement. Prices are another matter.
-/

attribute [scoped trop_rule] Flat.w.eq_1 Flat.per.eq_1

theorem zoom_scalar (a : ℝ) (x : R3) : zoom a a x = a • x := by
  ext i; fin_cases i <;> simp

/-- Working body. -/
structure Shape (B : Flat) : Prop where
  r : 0 < B.r
  d : 0 < B.d
  region : B.D ⊆ region
  open_D : IsOpen B.D
  periodic (p : R3) (k : ℤ) : p + period k ∈ B.D ↔ p ∈ B.D

theorem label_period (B : Flat) (k : ℤ) :
    B.label (period k) = (k * B.per) • ez := by
  ext i; fin_cases i <;> simp [Flat.label, mul_comm]

namespace Shape
variable {B : Flat}

theorem per (h : Shape B) : 0 < B.per := by bill [h.r]

theorem w (h : Shape B) : 0 < B.w := by bill [h.r, h.d]

theorem open_dom (h : Shape B) : IsOpen B.dom := h.open_D.preimage B.model.continuous

theorem model_label (h : Shape B) (p) : B.model (B.label p) = p := by
  rw [Flat.model, Flat.label, zoom_zoom, show B.w⁻¹ * _ = 1 by bill [h.w],
    show B.r ^ 2 * _ = 1 by bill [h.r], zoom_one]

theorem label_model (h : Shape B) (x) : B.label (B.model x) = x := by
  rw [Flat.model, Flat.label, zoom_zoom, show B.w * _ = 1 by bill [h.w],
    show B.per * _ = 1 by bill [h.r], zoom_one]

theorem model_shift (h : Shape B) (x : R3) (k : ℤ) :
    B.model (x + (k * B.per) • ez) = B.model x + period k := by
  rw [← label_period, map_add, h.model_label]

theorem model_zper (h : Shape B) (x : R3) :
    B.model (x + B.per • ez) = B.model x + period 1 := by simpa using h.model_shift x 1

theorem dom_zper (h : Shape B) : ZPer B.per (fun x => x ∈ B.dom) := by
  intro x
  change (B.model _ ∈ B.D) = (B.model x ∈ B.D)
  rw [h.model_zper, h.periodic]

theorem dom_width (h : Shape B) {x} (hx : x ∈ B.dom) : ‖hor x‖ ≤ B.w * 12 := by
  have hi := h.region hx
  rw [← h.label_model x, Flat.label, hor_zoom, norm_smul, Real.norm_of_nonneg h.w.le]
  refine mul_le_mul_of_nonneg_left ((norm_le_sum_coord _).trans ?_) h.w.le
  simp
  linarith only [hi.1, hi.2]

theorem place_smooth (h : Shape B) {x} (hx : x ∈ B.dom) :
    ContDiffAt ℝ ∞ B.place x :=
  (contDiffAt_const (c := B.d)).smul
    ((gAt_volumeCoordinates (region_pi (h.region hx))).contDiffAt.comp x B.model.contDiff.contDiffAt)

theorem place_det (h : Shape B) {x} (hx : x ∈ B.dom) :
    (fderiv ℝ B.place x).det = 1 := by
  have he : B.place = zoom B.d B.d ∘ volumeCoordinates ∘ B.model := by
    funext y; exact (zoom_scalar ..).symm
  have hp := region_pi (h.region hx)
  rw [he, ((zoom B.d B.d).hasFDerivAt.comp x
    ((differentiableAt_volumeCoordinates hp).hasFDerivAt.comp x B.model.hasFDerivAt)).fderiv]
  rw [det_comp_clm, det_comp_clm, det_volumeCoordinates hp, one_mul, Flat.model, zoom_det, zoom_det]
  bill [h.r, h.d]

theorem place_eq (h : Shape B) {x y} (hx : x ∈ B.dom) (hy : y ∈ B.dom) :
    B.place x = B.place y ↔ ∃ k : ℤ, y = x + (k * B.per) • ez := by
  rw [Flat.place, Flat.place, (smul_right_injective _ h.d.ne').eq_iff,
    volumeCoordinates_eq_volumeCoordinates (region_pi (h.region hx)) (region_pi (h.region hy))]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← h.label_model y, hk, map_add, h.label_model, label_period]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, h.model_shift x k⟩

/-- Our charts are overlays of whole-space motions on native circular
placements. -/
theorem chart (h : Shape B)
    {I} {R : ℝ → ℝ} {F : ℝ → R3 → R3}
    (hr : ∀ t ∈ I, 1 ≤ R t) (hc : ContinuousOn R I)
    (m : Motion) (he : ∀ t, EqOn (F t) (m t ∘ B.place) B.dom) :
    IsChart (B.chart R F) I where
  per_pos := h.per
  dom_open := h.open_dom
  dom_periodic := h.dom_zper
  dom_bdd := ⟨_, fun _ => h.dom_width⟩
  R_one := hr
  R_cont := hc
  smooth := by
    apply cxOn_of_contDiffAt
    rintro ⟨t, x⟩ ⟨_, hx⟩
    exact (m.smooth.contDiffAt.comp (t, x) (contDiffAt_fst.prodMk
      ((h.place_smooth hx).comp (t, x) contDiffAt_snd))).congr_of_eventuallyEq
      ((continuousAt_snd.eventually (h.open_dom.mem_nhds hx)).mono fun _ hy => he _ hy)
  vol t _ x hx := by
    change (fderiv ℝ (F t) x).det = 1
    rw [((he t).eventuallyEq_of_mem (h.open_dom.mem_nhds hx)).fderiv_eq,
      det_fderiv_comp (m.diff t _) ((h.place_smooth hx).differentiableAt (by simp)),
      m.det, h.place_det hx, one_mul]
  eqv t _ x hx y hy := by
    change F t x = F t y ↔ _
    rw [he t hx, he t hy, Function.comp_apply, Function.comp_apply,
      (m.bijective t).injective.eq_iff]
    exact h.place_eq hx hy

theorem of_ward {t fee} {w : Ward} (ward : w.Law t fee)
    (hr : 0 < B.r) (hd : 0 < B.d) (he : B.D = w.zone) : Shape B := by
  refine ⟨hr, hd, ?_, ?_, ?_⟩ <;> rw [he]
  · intro x hx
    have b := ward.box x hx
    exact ⟨abs_le.mpr ⟨(by norm_num : (-10 : ℝ) ≤ -1.1).trans b.1.1,
      b.1.2.trans (by norm_num)⟩, b.2.trans (by norm_num)⟩
  · exact ward.zone_open
  · simp [Ward.zone, ward.warm_shift]

end Shape

theorem chart_bound_of_rate {c : Chart} {I} (hc : IsChart c I) {P Q : ℝ}
    (hp : 1 ≤ P) (hq : 2 * P ≤ Q)
    (hr : ∀ t ∈ I, ∀ x ∈ c.dom,
      Rate (fun y => c.F t (x + axis (c.R t) y)) 0 P⁻¹ P)
    (hs : ∀ t ∈ I, ∀ x ∈ c.dom, ‖c.F t x‖ ≤ P) :
    ChartBound c I Q := by
  refine ⟨hc, by bill [hp, hq], fun t ht x hx k => ?_⟩
  rw [ax_eq]
  refine (((hr t ht x hx).jet k).shrink (by bill [hp, hq])).weaken ?_
  simp only [map_zero, add_zero]
  bill [hp, hq, hs t ht x hx]

/-! ## The port

The port is at model size $δ$ within a geometric factor of 1,
and is naturally parameterized in physical lengths — the flat-label
convention at depth $δ^{-1/2}$. Use the bent placement from
`Layout.Tools`, at scale $δ$. In particular if we have a price
on a unit-scale bend we can make a good port at any allowed
size and with any allowed cell unit $h$.
-/

theorem port_dome (t : Port) (h : 0 < t.δ) (x : R3) :
    x ∈ t.dome ↔ t.δ⁻¹ • x ∈ tube 1 1 := by
  simp [Port.dome, tube, abs_mul, abs_of_pos h, inv_mul_lt_iff₀ h]

private theorem port_chart_shape (t : Port) (h : 0 < t.δ) :
    IsChart t.chart univ := by
  classical
  let B : Flat := ⟨t.δ, t.δ ^ (-0.5 : ℝ), (tube 1 1).indicator 1⟩
  have hd : B.D = tube 1 1 := by
    ext x
    by_cases hx : x ∈ tube 1 1 <;> simp [B, Flat.D, hx]
  have hB : Shape B := by
    refine ⟨show 0 < t.δ ^ (-0.5 : ℝ) by positivity, h, ?_, ?_, ?_⟩ <;> rw [hd]
    · exact tube_subset_ctube.trans (ctube_mono (by norm_num) (by norm_num))
    · exact isOpen_tube
    · exact fun _ k => add_period_mem k
  have hw : B.w = t.δ := by bill [h]
  have hp : B.per = t.δ := by bill [h]
  have hm (x : R3) : B.model x = t.δ⁻¹ • x := by
    rw [Flat.model, hw, show B.r ^ 2 = t.δ⁻¹ by bill [h]]
    exact zoom_scalar ..
  have e : t.chart = B.chart (fun _ => 1) (fun _ => t.place) := by
    have eq : t.dome = B.dom := Set.ext fun x => by rw [port_dome t h, ← hm, ← hd]; rfl
    rw [Port.chart, Flat.chart, eq, hp]
  rw [e]
  exact hB.chart (fun _ _ => le_rfl) continuousOn_const (t.bend.freeze 1)
    fun _ x _ => by rw [Port.place, Function.comp_apply, Flat.place, hm]; rfl

/-- Installing the bend. -/
theorem port_ok {p : TierBudgets} (c : Circular p) (g : Motion) (free : Free g (p.tierBudget 0))
    (e : ∀ x ∈ region, g 1 (volumeCoordinates x) = Bend.straighten x)
    (t : Port) (he : t.bend = g.dilate t.δ)
    (hd : Within (p.tierBudget 30500) t.δ 1)
    (hs : Within (p.tierBudget 30500) t.h p.h₀) :
    t.OK p ∧ Free t.bend (p.tierBudget 31000) := by
  have h : 0 < t.δ := by bill [hd]
  have f : Free t.bend (p.tierBudget 31000) := by
    rw [he]
    exact (free.dilate _ ⟨h, hd⟩).mono (by bill [])
  have hr {x : R3} (hx : x ∈ t.dome) : t.δ⁻¹ • x ∈ region :=
    ctube_mono (by norm_num) (by norm_num) (tube_subset_ctube ((port_dome t h _).mp hx))
  have ht (x : R3) (hx : x ∈ t.dome) :
      t.place x = t.δ • Bend.straighten (t.δ⁻¹ • x) := by
    rw [Port.place, he, g.dilate_apply h.ne', inv_smul_smul₀ h.ne', e _ (hr hx)]
  refine ⟨⟨hd, hs, f.move, f.supp, f.bound, ?_, ?_, ?_, ?_⟩, f⟩
  · apply chart_bound_of_rate (port_chart_shape t h) (P := p.tierBudget 31100)
      (by bill []) (by bill [])
    · intro _ _ x hx
      change Rate (fun y => t.place (x + axis 1 y)) _ _ _
      simp only [axis, one_pow, inv_one, zoom_one, Port.place]
      have b := c.rate (t.δ⁻¹ • (x + 0)) (by simpa using hr hx)
      have a := ((Rate.id (0 : R3) (by bill [] : 0 < (p.tierBudget 31100)⁻¹)).const_add x).smul t.δ⁻¹
      exact ((((a.post (b.shrink (B := (p.tierBudget 31050)⁻¹)
        (by bill [hd]))).smul t.δ).weaken (by bill [hd])).post
          (f.cost.slice 1 _)).weaken (by bill [])
    · intro _ _ x hx
      let y := t.δ • volumeCoordinates (t.δ⁻¹ • x)
      have hy : ‖y‖ ≤ p.tierBudget 31000 := by
        rw [norm_smul]; bill [hd, c.size _ (hr hx)]
      exact (norm_le_norm_sub_add _ y).trans (by
        change ‖t.bend 1 y - y‖ + _ ≤ _
        bill [hy, f.cost.disp 1 y])
  · intro x hx
    rw [ht x hx]
    exact mul_inv_cancel_left₀ h.ne' _
  · intro x y hx hy h1 h2
    rw [ht x hx, ht y hy, ← smul_sub, Bend.axis _ _ (by simp [h1]) (by simp [h2]),
      ← smul_sub, smul_inv_smul₀ h.ne']
  · intro x hx hz
    have hz' : |(t.δ⁻¹ • x) 2| ≤ 0.05 := by
      change |t.δ⁻¹ * x 2| ≤ _
      rw [abs_mul]; bill [hz, h]
    rw [ht x hx, Bend.window (hr hx) hz']
    ext i; fin_cases i <;> simp [mul_add, h.ne']

/-! ## Venue -/

open Trop (Trigger)

/-- Our elementary toolbox at the funded prices. -/
structure Purse (p : TierBudgets) : Prop extends Circular p where
  bends : Bends p
  turn : Turn p
  resizes : Resizes p
  ferries : Ferries (p.tierBudget 0)

/-- Needle (= prescribed split body, motions and winding to build upon),
with the conditions for doing the layout: geometry of the Twin (core
winding step) and Ward (room system with connecting bridges), a
toolbox, and budgets for the Needle and the booth (workspace/device
setup). Keep the explicit witnesses to the Twin and Ward laws,
so we can actually budget with them. -/
structure Venue extends Needle where
  k : ℕ
  fee : ℝ
  ok : toNeedle.OK
  aperture : Aperture p booth
  short_L : booth.L ≤ p.tierBudget 110000
  twin : t.Law k
  cheap : fee ≤ p.keel
  ward : w.Law t fee
  purse : Purse p

theorem purse :
    ∀ᶠ p in funded, Purse p := by
  obtain ⟨C, _, h⟩ := ferries
  filter_upwards [circular, bends, turn, resizes, pennies C] using
    fun _ c b t r f => ⟨c, b, t, r, h _ f⟩

/-! ### Winding scales

For $i$ iterates of a Twin step we have:

* $d = d(i)$, square root winding degree (hence depth **factor**);
* $α = α(i)$, enlargement of the room system;
* $β = β(i)$, transverse scale change within that system
  (relative to the system's own units);
* $K^i$, distortion overhead.

The volume identity is $(β d)^2 α^3=1$. Later we will always use
**short** stacks: both $α$ and $K^i$ fit within the keel. Then $β$
compares well to $1/d$. And `Needle.GeoOK.slack` ensures these
stacks can still go deep enough (even $d$ comparable to $V^9$).
-/

namespace Venue
variable (v : Venue)

/-- Square root winding degree. -/
def d (i : ℕ) : ℝ := (v.t.d : ℝ) ^ i

/-- Ambient dilation. -/
def α (i : ℕ) : ℝ := (v.t.L : ℝ) ^ i

/-- Transverse contraction. -/
def β (i : ℕ) : ℝ := v.t.scale ^ i

/-- Affordable stack length, in enlargement and distortion overhead. -/
abbrev Short (i : ℕ) : Prop :=
  v.α i ≤ v.p.keel ∧ v.t.K ^ i ≤ v.p.keel

@[scoped trop_rule] theorem fee_price : Trop.Trigger v.fee (1 ≤ v.fee ∧ v.fee ≤ v.p.keel) :=
  ⟨v.ward.P_ge, v.cheap⟩

@[scoped trop_rule] theorem depth_base :
    Trop.Trigger v.R0 (Within v.p.keel v.R0 (v.p.κ ^ (0.5 : ℝ))) := v.ok.split

@[scoped trop_rule] theorem size_base : Trop.Trigger v.d0 (Within v.p.keel v.d0 1) := v.ok.place

@[scoped trop_rule] theorem twin_d :
    Trop.Trigger v.t.d ((3 : ℝ) ≤ v.t.d ∧ (v.t.d : ℝ) ≤ v.p.keel) :=
  ⟨by exact_mod_cast v.twin.d_large, v.ok.deg⟩

@[scoped trop_rule] theorem d_big (i) : Trop.Trigger (v.d i) (1 ≤ v.d i) :=
  one_le_pow₀ (by bill [])

theorem d_add (i j) : v.d (i + j) = v.d i * v.d j := pow_add ..

theorem d_strict : StrictMono v.d := pow_right_strictMono₀ (by bill [])

theorem d_le {i j} (h : i ≤ j) : v.d i ≤ v.d j := v.d_strict.monotone h

theorem d_pow (i) : (v.t.m : ℝ) ^ i = v.d i ^ 2 := by
  rw [Twin.m, Nat.cast_pow, d, pow_right_comm]

@[scoped trop_rule] theorem d_zero : v.d 0 = 1 := pow_zero _
@[scoped trop_rule] theorem d_one : v.d 1 = v.t.d := pow_one _

theorem short {i} (hi : v.d i ≤ v.p.V ^ 10) : v.Short i := v.ok.slack i hi

@[scoped trop_rule] theorem twin_L :
    Trop.Trigger v.t.L ((10 : ℝ) ≤ v.t.L ∧ (v.t.L : ℝ) ≤ v.p.keel) :=
  ⟨by exact_mod_cast v.twin.L_large,
    by simpa [α] using (v.short (i := 1) (by bill [])).1⟩

@[scoped trop_rule] theorem α_big (i) : Trop.Trigger (v.α i) (1 ≤ v.α i) :=
  one_le_pow₀ (by bill [])

theorem le_α (i : ℕ) : (i : ℝ) ≤ v.α i :=
  calc
    (i : ℝ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
    _ ≤ v.α i := pow_le_pow_left₀ (by norm_num) (by bill []) i

@[scoped trop_rule] theorem K_pow (i : ℕ) : Trop.Trigger (v.t.K ^ i) (1 ≤ v.t.K ^ i) :=
  one_le_pow₀ v.twin.K_ge

theorem shorter {i j} (hj : v.Short j) (hi : i ≤ j) : v.Short i :=
  ⟨(pow_le_pow_right₀ (by bill []) hi).trans hj.1,
    (pow_le_pow_right₀ v.twin.K_ge hi).trans hj.2⟩

@[scoped trop_rule] theorem β_cost (i) :
    Trop.Trigger (v.β i) (0 < v.β i ∧ (v.β i * v.d i) ^ 2 * (v.α i) ^ 3 = 1) := by
  have hs : (v.t.L : ℝ) ^ 3 = (v.t.b : ℝ) ^ 2 := by exact_mod_cast v.twin.scale
  have hb : 0 < (v.t.b : ℝ) := by bill [hs]
  refine ⟨pow_pos v.twin.scale_pos i, ?_⟩
  rw [β, d, α, Twin.scale, ← mul_pow, pow_right_comm _ i, pow_right_comm _ i,
    ← mul_pow, show _ * (v.t.L : ℝ) ^ 3 = 1 by bill [hs, hb], one_pow]

@[scoped trop_rule] theorem depth_eq (i) : v.depth i = v.R0 * v.d i := rfl
@[scoped trop_rule] theorem size_eq (i) : v.size i = v.d0 * v.α i := rfl

@[scoped trop_rule] theorem s_price :
    Trop.Trigger (v.d v.is) (Within v.p.keel (v.depth v.is) v.p.Rs) := v.ok.begin_depth

@[scoped trop_rule] theorem f_price :
    Trop.Trigger (v.d v.fin) (Within v.p.keel (v.depth v.fin) v.p.Rf) := v.ok.end_depth

@[scoped trop_rule] theorem s_short : Trop.Trigger (v.α v.is) (v.Short v.is) :=
  v.short (by bill [])

@[scoped trop_rule] theorem T_d : v.T.d = v.d0 := rfl
@[scoped trop_rule] theorem U_d : v.U.d = v.size v.is := rfl
@[scoped trop_rule] theorem T_r : v.T.r = v.R0 := rfl
@[scoped trop_rule] theorem U_r : v.U.r = v.depth v.is := rfl

theorem s_pos : 0 < v.is := v.d_strict.lt_iff_lt.mp (by bill [])

@[scoped trop_rule] theorem support : v.booth.W = v.p.tierBudget 81000 := v.aperture.support
@[scoped trop_rule] theorem length :
    Trop.Trigger v.L (100 * v.booth.W ≤ v.L ∧ v.L ≤ v.p.tierBudget 110000) :=
  ⟨v.aperture.length, v.short_L⟩
@[scoped trop_rule] theorem radial : v.booth.H = v.p.tierBudget 85000 := v.aperture.radial
@[scoped trop_rule] theorem cost : v.booth.P = v.p.tierBudget 100000 := v.aperture.cost

end Venue

/-! ## Static ambient stack

`roll` is for the plain stack (no rotations). It piles up Twin
steps conjugated by dilations. Its endpoint on the room system
is exactly given by the model-coordinate transfer `Ward.spine`.

Use this on any reasonable scale $a$; this specifies the size
of the **starting** system, so it arrives at size $a α$. At
the split system's size, it's the given stack from the Needle
except for a cyclic permutation of the coordinates there.
-/

namespace Venue
variable (v : Venue)

/-- Endpoint, unrotated. Physical scale a. -/
def roll (a : ℝ) (i : ℕ) : R3 → R3 :=
  (rollPlain v.t.M v.t.L i).dilate a 1

variable {a : ℝ}

theorem roll_zero (a) : v.roll a 0 = id := by
  rw [roll, rollPlain_zero, Motion.refl_dilate]; rfl

theorem roll_one (ha : a ≠ 0) : v.roll a 1 = v.t.M.dilate a 1 := by
  rw [roll, rollPlain_succ, rollPlain_zero, zero_motion, pow_zero, Motion.dilate_one,
    freeze_dilate _ _ ha]
  rfl

theorem roll_add (ha : a ≠ 0) (i j) :
    v.roll a (i + j) = v.roll (a * v.α i) j ∘ v.roll a i := by
  rw [roll, rollPlain_add _ (by bill []), Motion.dilate_trans _ _ ha,
    Motion.dilate_dilate _ (pow_ne_zero i (by bill [])) ha]
  rfl

theorem roll_placed (ha : a ≠ 0) (i) {x} (hx : x ∈ v.w.zone) :
    v.roll a i (a • volumeCoordinates x) = (a * v.α i) • volumeCoordinates (v.w.spine i x) := by
  rw [roll, Motion.dilate_apply _ ha, inv_smul_smul₀ ha, (v.ward.spine i).placed x hx, smul_smul]
  rfl

theorem roll_stack (i x) :
    v.stack i 1 (cyc3 x) = cyc3 (v.roll v.d0 i x) := by
  rw [Needle.stack, Twin.stack, ← Motion.conjOrtho_dilate,
    Motion.conjOrtho_apply, cyc3.symm_apply_apply]; rfl

theorem roll_fixed (ha : 0 ≤ a) (i) {x : R3}
    (hx : a * (6 * v.α i) < ‖x‖) : v.roll a i x = x := by
  have s := rollPlain_supp _ v.twin.one_le_L (by norm_num) v.twin.supp i
  exact s.dilate_closedBall ha _ _ (mem_closedBall_zero_iff.not.mpr hx.not_ge)

theorem stack_fixed (i) {x : R3} (hx : v.d0 * (6 * v.α i) < ‖x‖) :
    v.stack i 1 x = x := by
  obtain ⟨x, rfl⟩ := cyc3.surjective x
  rw [v.roll_stack, v.roll_fixed (by bill []) i (by simpa using hx)]

end Venue

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
