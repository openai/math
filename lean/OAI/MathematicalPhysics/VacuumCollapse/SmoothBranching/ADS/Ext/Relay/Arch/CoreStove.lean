module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Coffer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryHyperLip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox

/-!
# Estimates for the arch

We establish the estimates that feed `MeridianTheory`; then the
delicate angular accuracy. Two parts:

* Estimates at the turn and regularity and budgets on the working box.
* Quantitative estimates along rays and for their variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Probe

/-!
## Arch launch estimates

We work under the priming assumptions at persistent cost; `Hearth` also
specifies parameters coming from the available round-ray estimates.
Here we do the calculation at the turn, then coarse budgets along the
resulting rays.

Many estimates here and below are by `rodprobe`, using the pegs
(for comparison of scales) from our setup. Some auxiliary estimates,
even elementary ones, are accordingly put in this setup. Later, when
varying a formula up to errors, we will often explicitly pad an
expression with zero terms or factors of one before running `rodprobe`,
to help it match terms.
-/

section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ} {C E : K}

theorem Forge.Tiny.pegs (h : f.Tiny dw) : Probe.Scale f.d f.m := by
  obtain ⟨e, a, p, s₀, d, m, _⟩ := h.dial
  have k : KSolve.Dial f.d e := ⟨s₀, p, a, d.symm, h.d_le⟩
  refine ⟨⟨h.d_pos, h.d_le⟩, m.symm ▸ p _, ?_⟩
  rw [m, ← k.npow, ← k.one, ← k.npow]
  congr 1
  norm_num
  ring

/-- Arch calculation setup. -/
structure Hearth (f : Forge K) (dw : ℝ) (C E : K) : Prop extends f.Primed dw where
  lo : 1 ≤ C
  hi : C ≤ f.m⁻¹
  profile : Round.Profile f.m f.S E f.g
  service : Round.Service C f.m f.S E f.g

theorem Forge.Primed.hearth (hf : f.Primed dw) : ∃ C E, Hearth f dw C E :=
  let ⟨E, C, lo, hi, p, t⟩ := hf.supply
  ⟨C, E, hf, lo, by rw [← one_div]; exact (le_div_iff₀ p.m_pos).mpr hi, p, t⟩

namespace Hearth

variable (h : Hearth f dw C E)
include h

theorem spin : f.S ∈ Icc (f.m^1000) (f.m^999) :=
  ⟨h.profile.s_lo, h.profile.s_hi⟩

theorem s_pos : 0 < f.S := by
  rodprobe h.pegs [h.spin]

end Hearth

namespace Hearth

open ZoomCalc.BigZ

section
omit [Request] [Design] [Block]
variable [GenericTheory]

theorem size4 {a b c d r : K} :
    size (vec4 a b c d) ≤ r ↔ |a| ≤ r ∧ |b| ≤ r ∧ |c| ≤ r ∧ |d| ≤ r := by
  rw [size_pi_le_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [Cart.size_k]

end

/-- Forgiving turn box, in particular allowing some variation of Y. -/
def Outer (p : Turn K) : Prop :=
  p.1 ∈ Icc 0.9967 0.9969 ∧ |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1

def Inner (p : Turn K) : Prop :=
  p.1 ∈ Icc 0.99675 0.99685 ∧ |p.2.1| ≤ 0.5 ∧ |p.2.2| ≤ 0.5

/-- `Outer` ⊃ `Inner` ⊃ `Porch` ⊃ `turns`. First two inclusions with room at price 0. -/
def Porch (p : Turn K) : Prop :=
  p.1 ∈ Icc 0.99677 0.99683 ∧ |p.2.1| ≤ 0.2 ∧ |p.2.2| ≤ 0.2

variable (h : Hearth f dw C E)
include h

theorem peak : (crown : K) ∈ Icc 0.99679486 0.99679487 := by
  rodprobe (unfold := [crown, pitch, pitchWith]) h.pegs

variable {p : Turn K}

theorem porch (hp : p ∈ f.turns) : Porch p := by
  rodprobe h.pegs [h.peak, hp]

theorem pitch_box (hp : Outer p) :
    1 - p.1^2 ∈ Icc 0.006 0.007 ∧ pitch p.1 ∈ Icc 0.07 0.09 := by
  rodprobe (unfold := [pitch, pitchWith]) h.pegs [hp]

open West

theorem rim (hp : Outer p) :
    radius f.toAlloy p ∈ Icc 2.99 3.01 ∧ |radius f.toAlloy p - 3| ≤ f.m^999 := by
  rodprobe (unfold := [radius]) h.pegs [h.spin, hp]

theorem site (hp : Outer p) : Site f.toAlloy p :=
  ⟨lt_of_lt_of_le (by norm_num) (h.pitch_box hp).1.1, h.s_pos,
   lt_of_lt_of_le (by norm_num) (h.rim hp).1.1⟩

theorem band (hp : Outer p) : f.point p ∈ Round.band := by
  change |srad _ - 3| ≤ _
  rw [(h.site hp).rad]
  rodprobe h.pegs [h.rim hp]

theorem slate (hp : Outer p) : Round.Slate C f.m f.S f.g (f.point p) :=
  h.service.slate _ (h.band hp)

theorem high_lat (hp : Outer p) : 2 ≤ |f.point p 3| := by
  change 2 ≤ |radius f.toAlloy p * p.1|
  rodprobe h.pegs [hp, h.rim hp]

/-! ### Comparing to the Schwarzschild data -/

variable [GenericTheory]

theorem bases :
    size (Alloy.west : K4) ≤ 1 ∧ size time ≤ 6 := by
  rw [← time_eq]
  rw [Alloy.west, size4, size4]
  rodprobe h.pegs

theorem radial_size (hp : Outer p) : size (radial p.1) ≤ 1 := by
  change size (vec4 0 (pitch p.1) 0 p.1) ≤ 1
  rw [size4]
  rodprobe h.pegs [hp, h.pitch_box hp]

theorem poise_err (hp : Outer p) :
    size (poise f.toAlloy p - time) ≤ f.m^999 := by
  rw [poise_def, add_sub_cancel_left]
  rodprobe h.pegs [hp, h.radial_size hp, h.spin]

theorem west_err (hp : Outer p) :
    size (metric f.toAlloy p *ᵥ Alloy.west - Alloy.west) ≤ f.m^998 := by
  nth_rw 2 [← (h.site hp).schwarz_west]
  rw [← Matrix.sub_mulVec]
  unfold metric
  rodprobe h.pegs [(h.slate hp).close, h.spin, h.bases]

omit [GenericTheory] in
theorem factor_err (hp : Outer p) :
    |(2 / srad (f.point p) - 1) - (-1/3)| ≤ f.m^998 := by
  rw [(h.site hp).rad, show (-1/3 : K) = 2/3 - 1 by norm_num]
  rodprobe h.pegs [h.rim hp]

theorem time_err (hp : Outer p) :
    size (metric f.toAlloy p *ᵥ poise f.toAlloy p - (-1/3 : K) • time) ≤ f.m^997 := by
  rw [← sub_add_sub_cancel _ (Round.schwarz (f.point p) *ᵥ time)]
  nth_rw 2 [schwarz_time]
  rw [← sub_smul]
  unfold metric
  rodprobe h.pegs [(h.slate hp).close, h.spin, (h.slate hp).norm, h.bases,
    h.poise_err hp, h.factor_err hp]

theorem quad_err (hp : Outer p) :
    |quad f.toAlloy p - 1| ≤ f.m^996 := by
  rw [← quad_ref, quad, Geod.bil]
  rodprobe h.pegs [h.west_err hp, h.bases]

theorem base_err (hp : Outer p) :
    |base f.toAlloy p - (-9)| ≤ f.m^996 := by
  rw [← base_ref, base, Geod.bil]
  rodprobe h.pegs [h.time_err hp, h.poise_err hp, h.bases]

theorem cross_err (hp : Outer p) :
    |cross f.toAlloy p - 0| ≤ f.m^996 := by
  rw [← cross_ref, cross, Geod.bil]
  rodprobe h.pegs [h.west_err hp, h.poise_err hp, h.bases]

theorem discriminant (hp : Outer p) :
    |discr f.toAlloy p - 9| ≤ f.m^995 := by
  rw [show (9 : K) = 0^2 - 1 * (-9) by norm_num]
  rodprobe (unfold := [discr]) h.pegs [h.quad_err hp, h.base_err hp, h.cross_err hp]

theorem amount (hp : Outer p) :
    |f.amount p - 3| ≤ f.m^994 := by
  have sq : K.sqrt 9 = (3 : K) := by rodprobe h.pegs
  rw [amount_def, show (3 : K) = (-0 + K.sqrt 9) / 1 by rw [sq]; ring]
  rodprobe h.pegs [h.discriminant hp, h.quad_err hp, h.cross_err hp]

theorem mom_err (hp : Outer p) :
    size ((f.seed p).2 - anchor) ≤ f.m^993 := by
  rw [seed_snd, aim_def, anchor, Matrix.mulVec_add, Matrix.mulVec_smul]
  rodprobe h.pegs [h.time_err hp, h.west_err hp, h.amount hp, h.bases]

theorem gain (hp : Outer p) :
    (f.seed p).2 0 ∈ Icc 1.7 1.8 := by
  rodprobe h.pegs [anchor_zero, h.mom_err hp] with [(f.seed p).2 0 - anchor 0]

theorem regular (hp : Outer p) : Regular f.toAlloy p where
  toSite := h.site hp
  det := by rodprobe (unfold := [metric]) h.pegs [(h.slate hp).det]
  symm := h.profile.symm _ (h.band hp)
  quad_ok := by rodprobe h.pegs [h.quad_err hp]
  discr_ok := by rodprobe h.pegs [h.discriminant hp]
  amount_ok := by rodprobe h.pegs [h.amount hp]

theorem seed (hp : Outer p) : Round.Seed f.S f.g (f.seed p) :=
  let r := h.regular hp
  { pace := r.pace
    null := r.null
    rad := by rw [seed_fst, r.R_eq]; rodprobe h.pegs [hp]
    vel := by rw [r.V_eq]; rodprobe h.pegs [hp]
    pitch := by rw [r.pitch_eq h.s_pos.le]; rodprobe h.pegs [h.pitch_box hp]
    good := .inr (le_trans (by norm_num) (h.high_lat hp)) }

end Hearth

/-! ### Through three derivatives -/

/-- Budget for third derivatives, above and beyond the bound
on first and second derivatives. -/
def Forge.large (f : Forge K) : K :=
  (f.d ^ s 600)⁻¹

namespace Coffer

variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [GenericTheory] [ArcTheory]
  {M : X → Mat4 K} {v w : X → K4} {x : X} {L p q : K}

section
omit [Request] [Design] [Block]

theorem dot4 (hv : Coffer L v x p) (hw : Coffer L w x q) :
    Coffer L (fun x => v x ⬝ᵥ w x) x (8*4*p*q) :=
  hv.dot hw (by norm_num) (by norm_num)

theorem mv4 (h : Coffer L M x p) (hv : Coffer L v x q) :
    Coffer L (fun x => M x *ᵥ v x) x (8*4*p*q) :=
  h.mulVec hv (by norm_num) (by norm_num)

end

/-- Square root composed with a function whose value is close to one
on a coarse scale. -/
theorem root10 [ElemTheory] {F : X → K} (h : Coffer L F x p)
    (k : Hearth f dw C E) (b : F x ∈ Icc 0.006 100) :
    Coffer L (fun x => K.sqrt (F x)) x (5*(12*10^5)*p^3) := by
  apply h.sqrt (by norm_num) <;> rodprobe k.pegs [b]

theorem inv10 {F : X → K} (h : Coffer L F x p)
    (k : Hearth f dw C E) (b : 0.1 ≤ F x) :
    Coffer L (fun x => (F x)⁻¹) x (5*(6*10^4)*p^3) := by
  apply h.inv (by norm_num) <;> rodprobe k.pegs [b]

omit [Request] [Design] [Block] [ArcTheory] in
theorem relax
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] {F : X → A}
    {a b c : K} (k : Coin F x a b c) (le : a ≤ q ∧ b ≤ q ∧ c ≤ q) : Coin F x q q q :=
  k.mono le.1 le.2.1 le.2.2

end Coffer

namespace Hearth
open West ZoomCalc.BigZ

variable (h : Hearth f dw C E)
include h

theorem large : 1 ≤ f.large := by
  rodprobe (unfold := [Forge.large]) h.pegs

variable [GenericTheory]

theorem turn_size {p : Turn K} (hp : Outer p) : size p ≤ 1 := by
  change size (p.1, p.2.1, p.2.2) ≤ 1
  rodprobe h.pegs [hp]

theorem var {p : Turn K} (hp : Outer p) :
    Coffer f.large (fun p => p) p 1 :=
  .id h.large le_rfl (h.turn_size hp)

section
variable {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] {x : X}

theorem tiny (c : K) (hc : |c| ≤ 1) :
    Coffer f.large (fun _ => c) x 1 :=
  .scalar h.large le_rfl hc

theorem const (c : K) (hc : |c| ≤ 10) :
    Coffer f.large (fun _ => c) x 10 :=
  .scalar h.large (by norm_num) hc

theorem scale : Coffer f.large (fun _ => f.S) x 1 :=
  h.tiny _ (by rodprobe h.pegs [h.spin])

theorem west : Coffer f.large (fun _ => (Alloy.west : K4)) x 1 :=
  .const h.large le_rfl h.bases.1

end

variable [ArcTheory] {p : Turn K}

theorem coffer_radius (hp : Outer p) :
    Coffer f.large (radius f.toAlloy) p (10+8*1*1) :=
  (h.const 3 (by norm_num)).add (h.scale.mul (h.var hp).snd.fst)

theorem coffer_g (hp : Outer p) :
    Coffer f.large f.g (f.point p) f.m⁻¹ := by
  have clear : Round.clear f.S (f.point p) :=
    .inr ((show (0.09 : K) ≤ 2 by norm_num).trans (h.high_lat hp))
  have s := h.slate hp
  refine ⟨h.large, h.lo.trans h.hi, Coin.of_unit ⟨_, h.width.hol _⟩
    (s.norm.trans (by rodprobe h.pegs))
    (fun v hv => (s.diff v hv).trans h.hi)
    (fun v hv => (s.hess clear v hv).trans h.hi), fun v hv =>
      (s.higher 3 (by decide) (by decide) v hv).trans ?_⟩
  rodprobe (unfold := [Forge.large]) h.pegs

variable [ElemTheory]

theorem coffer_pitch (hp : Outer p) :
    Coffer f.large (fun p : Turn K => pitch p.1) p 1e10 :=
  let c := (h.tiny 1 (by norm_num)).sub (h.var hp).fst.sq
  (c.root10 h (by rodprobe h.pegs [hp])).mono (by rodprobe h.pegs)

theorem coffer_radial (hp : Outer p) :
    Coffer f.large (fun p : Turn K => radial p.1) p 1e10 := by
  have hi : (1 : K) ≤ 1e10 := by norm_num
  have z := (h.tiny (x := p) 0 (by norm_num)).mono hi
  apply Coffer.pi
  intro i
  fin_cases i
  · exact z
  · exact h.coffer_pitch hp
  · exact z
  · exact (h.var hp).fst.mono hi

theorem coffer_point (hp : Outer p) :
    Coffer f.large f.point p 1e13 :=
  ((h.coffer_radius hp).smul (h.coffer_radial hp)).mono (by rodprobe h.pegs)

theorem coffer_poise (hp : Outer p) :
    Coffer f.large (poise f.toAlloy) p 1e13 := by
  have t : Coffer f.large (fun _ => time) p 6 :=
    .const h.large (by norm_num) h.bases.2
  rw [show poise f.toAlloy = fun q => _ from funext (poise_def f.toAlloy)]
  exact (t.add ((h.scale.mul (h.var hp).snd.snd).smul
    (h.coffer_radial hp))).mono (by rodprobe h.pegs)

theorem coffer_metric (hp : Outer p) :
    Coffer f.large (metric f.toAlloy) p (f.m^2)⁻¹ :=
  ((h.coffer_g hp).comp (h.coffer_point hp)).mono (by rodprobe h.pegs)

theorem coffer_amount (hp : Outer p) :
    Coffer f.large f.amount p (f.m^32)⁻¹ := by
  have poi := h.coffer_poise hp
  have g := h.coffer_metric hp
  have v := g.mv4 h.west
  have c : Coffer f.large (cross f.toAlloy) p (f.m^3)⁻¹ :=
    (poi.dot4 v).mono (by rodprobe h.pegs)
  have q : Coffer f.large (quad f.toAlloy) p (f.m^3)⁻¹ :=
    (h.west.dot4 v).mono (by rodprobe h.pegs)
  have b := poi.dot4 (g.mv4 poi)
  have d : Coffer f.large (discr f.toAlloy) p (f.m^7)⁻¹ :=
    (c.sq.sub (q.mul b)).mono (by rodprobe h.pegs)
  have root := d.root10 h (by rodprobe h.pegs [h.discriminant hp])
  have inv := q.inv10 h (by rodprobe h.pegs [h.quad_err hp])
  exact Coffer.div_mul (((c.neg.add root).mul inv).mono (by rodprobe h.pegs))

theorem coffer_seed (hp : Outer p) :
    Coffer f.large f.seed p (f.m^40)⁻¹ := by
  have aim := (h.coffer_poise hp).add ((h.coffer_amount hp).smul h.west)
  have mom := ((h.coffer_metric hp).mv4 aim).neg
  exact ((h.coffer_point hp).pair_add mom).mono (by rodprobe h.pegs)

end Hearth

/-! ### Neighborhoods -/

namespace Hearth
open West ZoomCalc.BigZ ZoomCalc.Cart

section
omit [Request] [Design] [Block]

theorem wad {x : K} (hx : |x| ≤ 1000000000) : Price 0 x :=
  (Price.ofNat 1000000000).of_abs_le (hx.trans (le_abs_self _))

theorem crumb : Low 0 (1e-9 : K) := by
  have h : ExactPrice 0 (1000000000 : K) :=
    ⟨Price.ofNat _, ExactPrice.one.low.of_abs_le (by norm_num)⟩
  have := h.inv.low
  rw [neg_zero, show (1000000000 : K)⁻¹ = 1e-9 by norm_num] at this
  exact this

theorem cash {x : K} (hx : |x| ∈ Icc 1e-9 1000000000) : ExactPrice 0 x :=
  ⟨wad hx.2, crumb.of_abs_le ((by norm_num : |(1e-9 : K)| ≤ _).trans hx.1)⟩

variable [GenericTheory] {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]

theorem stack {x : X} (hx : size x ≤ 1000000000) : Price 0 x :=
  price_size.mp ((Price.ofNat 1000000000).of_le (size_nonneg _) hx)

theorem dust {x : X} (hx : High 0 x) : size x ≤ 1e-9 :=
  (le_abs_self _).trans (((high_size.mpr hx).abs_lt crumb).le.trans (by norm_num))

end

variable [GenericTheory]

variable (h : Hearth f dw C E)
include h

variable {p q : Turn K}

omit [GenericTheory] in
theorem porch_inner (hp : Porch p) : Inner p := by
  rodprobe h.pegs [hp]

theorem outer_add (hp : Inner p) (hq : size q ≤ 1e-6) : Outer (p+q) := by
  simp only [Outer, Prod.fst_add, Prod.snd_add]
  rodprobe h.pegs [hp, hq]

omit [GenericTheory] in
theorem outer (hp : Inner p) : Outer p := by
  rodprobe h.pegs [hp]

theorem outer_disc (hp : Inner p) (hq : q ∈ disc 0 p) : Outer q := by
  rw [← add_sub_cancel p q]
  exact h.outer_add hp ((dust hq).trans (by norm_num))

theorem inner_add (hp : Porch p) (hq : size q ≤ 1e-6) : Inner (p+q) := by
  simp only [Inner, Prod.fst_add, Prod.snd_add]
  rodprobe h.pegs [hp, hq]

theorem inner_disc (hp : Porch p) (hq : q ∈ disc 0 p) : Inner q := by
  rw [← add_sub_cancel p q]
  exact h.inner_add hp ((dust hq).trans (by norm_num))

/-! ### First derivatives -/

variable [ArcTheory] [ElemTheory]

/-- Compare also the derivative of momentum with its limiting value
(i.e. zero), by the value error and an upper bound on second derivatives. -/
theorem mom_dif [IntegrationTheory] (hp : Inner p) {v : Turn K}
    (hv : size v ≤ 2) :
    size (difZ (fun y => (f.seed y).2) p v) ≤ f.m^450 := by
  have l : LiftsOn (fun y => (f.seed y).2 - anchor) {y | Outer y} :=
    ((Studio.lifts_seed h.width.lifts).mono (fun _ hy => h.regular hy)).snd.sub
      (.const _)
  have c (y) (hy : Outer y) :
      Coin (fun y => (f.seed y).2 - anchor) y (f.m^993) (f.m^40)⁻¹ (f.m^40)⁻¹ := by
    have k := (h.coffer_seed hy).snd.coin.sub (.const anchor)
    rw [add_zero] at k
    exact { k with val := h.mom_err hy }
  have pos : 0 < f.m^500 := by rodprobe h.pegs
  have k := Coin.interpolate (x := p) (v := v) pos.le l c fun t ht =>
    h.outer_add hp (by rodprobe h.pegs [hv, ht])
  rw [(h.coffer_seed (h.outer hp)).snd.hol.difZ_sub (.const _), difZ_const, sub_zero] at k
  apply le_of_mul_le_mul_left _ pos
  exact k.trans (by rodprobe h.pegs [hv])

omit [ArcTheory] [ElemTheory] in
theorem meridian_size (hp : Outer p) : size (meridian p.1) ≤ 15 := by
  rw [meridian, size4]
  rodprobe h.pegs [h.pitch_box hp, hp]

omit [ArcTheory] in
theorem point_dif (hp : Outer p) {v} (hv : v ∈ f.steps) :
    size (difZ f.point p v) ≤ 100 * f.m^9 := by
  rw [(h.site hp).point_dif]
  rodprobe (unfold := [Forge.μ]) h.pegs [hv, h.spin, h.radial_size hp, h.meridian_size hp, h.rim hp]

theorem seed_dif [IntegrationTheory] (hp : Inner p) {v} (hv : v ∈ f.steps) :
    size (difZ f.seed p v) ≤ f.m^9 * 1000 := by
  have hol := (h.coffer_seed (h.outer hp)).hol
  apply size_prod_le
  · rw [← hol.difZ_fst]
    exact (h.point_dif (h.outer hp) hv).trans (by rodprobe h.pegs)
  · rw [← hol.difZ_snd]
    exact (h.mom_dif hp hv.1).trans (by rodprobe h.pegs)

omit [ArcTheory] [ElemTheory] in
theorem regular_tail (hp : Inner p) :
    ∀ᶠ q in nhdsZ p, Regular f.toAlloy q :=
  (eventually_high_nhdsZ 0).mono fun _ hq => h.regular (h.outer_disc hp hq)

end Hearth

/-! ### Widths -/

namespace Hearth

section
omit [Request] [Design] [Block]

theorem tariff {a b : K} {p q : ℝ} (x : ExactPrice p a) (y : ExactPrice q b)
    (le : |b| ≤ |a|) : p ≤ q :=
  le_of_not_gt fun gt => ((x.price.high gt).abs_lt y.low).not_ge le

theorem root [ArcTheory] [ElemTheory] {X : Type} [Arcs X]
    {F : X → K} {S : Set X} (hf : Hol F S)
    (hp : ∀ x ∈ S, ExactPrice 0 (F x)) :
    Hol (fun x => K.sqrt (F x)) S :=
  fun _ hg sub =>
    let k := hf.arc hg sub
    (hol_sqrt (hp _ (sub zero_mem_delta)).low).arc k fun _ ht =>
      k.high_sub (fun _ hz => (hp _ (sub hz)).price) ht zero_mem_delta

end

open Forge (fee)
open West

variable (h : Hearth f dw C E)
include h

theorem exact_fee (i : ℚ) : ExactPrice (fee dw i) (f.d ^ s i) := by
  rw [Forge.fee, mul_comm]
  exact h.exact_d.pow _

theorem nonneg (i : ℚ) : 0 ≤ fee dw i :=
  mul_nonneg (by rcases h.now with t | t <;> norm_num [t]) (Nat.cast_nonneg _)

theorem jump : 101 * fee dw 600 ≤ fee dw 604 := by
  have x := (h.exact_fee 600).pow 101
  norm_num only [Nat.cast_ofNat] at x
  exact tariff x (h.exact_fee 604) (by rodprobe h.pegs)

theorem wider : fee dw 600 ≤ fee dw 604 :=
  tariff (h.exact_fee _) (h.exact_fee _) (by rodprobe h.pegs)

theorem goods_fee : fee dw 604 ≤ fee dw 607 :=
  tariff (h.exact_fee _) (h.exact_fee _) (by rodprobe h.pegs)

theorem render_fee : fee dw 604 ≤ fee dw 608 :=
  tariff (h.exact_fee _) (h.exact_fee _) (by rodprobe h.pegs)

variable [ArcTheory] [ElemTheory]

theorem radial_hol : Hol (fun p : Turn K => radial p.1) {p | Outer p} := by
  have pt : Hol (fun p : Turn K => pitch p.1) {p | Outer p} :=
    root ((Hol.const 1).sub (Hol.id.fst.pow 2))
      (fun _ hp => cash (by rodprobe h.pegs [hp]))
  apply hol_pi_iff.mpr
  intro i
  fin_cases i
  · exact Hol.const 0
  · exact pt
  · exact Hol.const 0
  · exact Hol.id.fst

theorem point_hol : Hol f.point {p | Outer p} :=
  ((Hol.const 3).add ((Hol.const f.S).mul Hol.id.snd.fst)).smul h.radial_hol

theorem poise_hol : Hol (poise f.toAlloy) {p | Outer p} := by
  rw [show poise f.toAlloy = fun q => _ from funext (poise_def f.toAlloy)]
  exact (Hol.const time).add (((Hol.const f.S).mul Hol.id.snd.snd).smul h.radial_hol)

variable [GenericTheory] {p : Turn K}

section
omit [ArcTheory] [ElemTheory]

theorem point_size (hp : Outer p) : size (f.point p) ≤ 4 := by
  rw [point_def]
  rodprobe h.pegs [h.rim hp, h.radial_size hp]

theorem seed_size (hp : Outer p) : size (f.seed p) ≤ 10 := by
  apply BigZ.size_prod_le
  · exact (h.point_size hp).trans (by norm_num)
  · have an : size anchor ≤ 6 := by
      rodprobe (unfold := [anchor]) h.pegs [h.bases]
    rodprobe h.pegs [an, h.mom_err hp]

theorem point_price (hp : Outer p) : Price 0 (f.point p) :=
  stack ((h.point_size hp).trans (by norm_num))

theorem seed_price (hp : Outer p) : Price 0 (f.seed p) :=
  stack ((h.seed_size hp).trans (by norm_num))

end

theorem seed_hol (hp : Inner p) :
    Hol f.seed (disc (fee dw 600) p) := by
  let S := disc (fee dw 600) p
  have e : S ⊆ disc 0 p := disc_anti (h.nonneg _)
  have out {q} (hq : q ∈ S) : Outer q := h.outer_disc hp (e hq)
  have whole := h.point_hol.mono (show disc 0 p ⊆ _ from fun _ => h.outer_disc hp)
  have pt := whole.mono e
  have m : Hol (metric f.toAlloy) S :=
    (h.width.hol (f.point p)).comp pt (by
      intro q hq
      have high := whole.high_sub_disc
        (fun _ hx => h.point_price (h.outer_disc hp hx))
        (e hq) mem_disc_self (mem_disc.mp hq)
      rw [zero_add, sub_zero] at high
      exact high)
  have v := h.poise_hol.mono (show S ⊆ _ from fun _ => out)
  have w : Hol (fun _ => (Alloy.west : K4)) S := Hol.const _
  have u : Hol (quad f.toAlloy) S := w.dotZ (m.mulVecZ w)
  have c : Hol (cross f.toAlloy) S := v.dotZ (m.mulVecZ w)
  have d : Hol (discr f.toAlloy) S :=
    (c.pow 2).sub (u.mul (v.dotZ (m.mulVecZ v)))
  have a : Hol f.amount S :=
    (c.neg.add (root d (fun _ hq => cash (by rodprobe h.pegs [h.discriminant (out hq)])))).div
      (g := quad f.toAlloy) u (fun _ hq => cash (by rodprobe h.pegs [h.quad_err (out hq)]))
  exact pt.pair (m.mulVecZ (v.add (a.smul w))).neg

end Hearth

/-! ### Rays on this box -/

namespace Forge
omit [Request] [Design] [Block]

def vAt (f : Forge K) (x : ShotPt K) : K4 :=
  Geod.vel f.g (Tape.ray f x)

def paceAt (f : Forge K) (x : ShotPt K) : K :=
  Round.pace f.g (Tape.ray f x)

end Forge

namespace Hearth

open West
open Forge (fee)

/-- Outer box including time. -/
def Box (x : ShotPt K) : Prop := Outer x.1 ∧ |x.2| ≤ 4

def View (x : ShotPt K) : Prop := Inner x.1 ∧ |x.2| ≤ 3

variable (h : Hearth f dw C E)
include h

theorem safe {z t} (hz : Round.Seed f.S f.g z) (ht : |t| ≤ 4) :
    Safe (fee dw 600) (Round.scale 1) f.g z t := by
  have low : Low (fee dw 600) (1e-5 * f.S) :=
    (h.exact_fee _).low.of_abs_le (by rodprobe h.pegs [h.spin])
  exact h.service.paid (h.nonneg 600) low (fun _ _ => h.width.hol _) hz ht

variable {x : ShotPt K}

theorem box (hx : View x) : Box x := by
  rodprobe h.pegs [hx]

theorem view (hx : x ∈ f.window) : View x :=
  ⟨h.porch_inner (h.porch hx.1), le_trans hx.2 (by norm_num)⟩

variable [GenericTheory]

theorem box_disc (hx : View x) {y} (hy : y ∈ disc (fee dw 604) x) : Box y := by
  have k := (mem_disc.mp hy).mono (h.nonneg _)
  refine ⟨h.outer_disc hx.1 k.fst, ?_⟩
  have t : size (y.2 - x.2) ≤ 1e-9 := dust k.snd
  rodprobe h.pegs [hx.2, t]

theorem view_room (hx : x ∈ f.room dw) : View x := by
  obtain ⟨y, hy, d⟩ := hx
  have k := (mem_disc.mp d).mono (h.nonneg _)
  refine ⟨h.inner_disc (h.porch hy.1) k.fst, ?_⟩
  have t : size (x.2 - y.2) ≤ 1e-9 := dust k.snd
  rodprobe h.pegs [hy.2, t]

theorem read (hx : Box x) :
    Round.Reading C f.m f.S E f.g (f.seed x.1) x.2 :=
  h.service.read (h.seed hx.1) hx.2

theorem frame (hx : Box x) : Round.Frame f.S f.g (Tape.ray f x) :=
  (h.read hx).frame

theorem shot (hx : Box x) :
    Safe (fee dw 600) (Round.scale 1) f.g (f.seed x.1) x.2 :=
  h.safe (h.seed hx.1) hx.2

theorem pad (hx : Box x) : Studio.Pad f (fee dw 604) x :=
  ⟨h.regular hx.1, h.frame hx, _, h.wider, h.shot hx⟩

theorem ray_rad (hx : Box x) :
    srad (Tape.ray f x).1 ∈ Icc 2.99 3.01 := by
  rodprobe h.pegs [(h.frame hx).band]

theorem ray_rad_pos (hx : Box x) : 0 < srad (Tape.ray f x).1 :=
  lt_of_lt_of_le (by norm_num) (h.ray_rad hx).1

theorem ray_band (hx : Box x) : (Tape.ray f x).1 ∈ Round.band :=
  le_trans (h.frame hx).band (by norm_num)

theorem ray_pace (hx : Box x) :
    f.paceAt x ∈ Icc 0.99 1.01 :=
  (h.frame hx).pace

variable [ArcTheory] [ElemTheory] [TravelAPI]

theorem ray_hol (hx : View x) : Hol (Tape.ray f) (disc (fee dw 604) x) := by
  have v := h.seed_hol hx.1
  have e : Hol (endpoint f.g) (disc (100 * fee dw 600) (f.seed x.1, x.2)) :=
    (((h.shot (h.box hx)).perturb.1.hol).add
      (Hol.const ((sail f.g (f.seed x.1) x.2).1, 0))).congr
      (fun _ _ => sub_add_cancel ..)
  have proj : MapsTo Prod.fst (disc (fee dw 604) x) (disc (fee dw 600) x.1) :=
    fun _ hy => (mem_disc.mp hy).fst.mono h.wider
  refine e.comp (f := fun y : ShotPt K => (f.seed y.1, y.2))
    ((v.comp (f := fun y : ShotPt K => y.1) Hol.id.fst proj).pair Hol.id.snd) ?_
  intro y hy
  have sp := v.high_sub_disc
    (fun _ hz => h.seed_price (h.outer_disc hx.1 ((mem_disc.mp hz).mono (h.nonneg _))))
    (proj hy) mem_disc_self (mem_disc.mp hy).fst
  exact (sp.mono (by linarith only [h.jump])).pair
    ((mem_disc.mp hy).snd.mono (by linarith only [h.jump, h.nonneg 600]))

section
omit [ArcTheory] [ElemTheory] [TravelAPI]

theorem seed_frame {p} (hp : Outer p) : Round.Frame f.S f.g (f.seed p) := by
  rw [← ray_zero]
  exact h.frame (x := (p, 0)) ⟨hp, by change |(0:K)| ≤ 4; norm_num⟩

theorem clock0 (hx : Box x) : |Tape.time f x - x.2| ≤ C*f.S := by
  rw [← Cart.size_k]
  exact (h.read hx).tau_err.1

theorem clock (hx : Box x) :
    |Tape.time f x| ≤ 5 ∧ |Tape.time f x - x.2| ≤ f.m^998 := by
  rodprobe h.pegs [hx.2, h.clock0 hx, h.spin, h.hi]

end

section
omit [TravelAPI]

theorem ready (hx : Box x) : Tape.Ready f x :=
  ⟨h.regular hx.1, (h.coffer_seed hx.1).hol, h.seed_frame hx.1, h.frame hx,
    ⟨_, _, h.shot hx⟩, (h.clock hx).1.trans (by norm_num)⟩

theorem reel_disc (hx : View x) {y} (hy : y ∈ disc (fee dw 604) x) :
    Tape.Reel f y :=
  (eventually_high_nhdsZ _).mono fun _ hz =>
    h.ready (h.box_disc hx (disc_subset hy hz))

theorem reel (hx : View x) : Tape.Reel f x :=
  h.reel_disc hx mem_disc_self

end

theorem vel_hol (hx : View x) :
    Hol f.vAt (disc (fee dw 604) x) :=
  ((h.ray_hol hx).fst.hol_difZ_const (.disc ..) (0, 1)).congr
    fun _ hy => (h.reel_disc hx hy).pos_dot

theorem pace_hol (hx : View x) :
    Hol f.paceAt (disc (fee dw 604) x) := by
  change Hol (fun y => f.vAt y 0 / K.sqrt 27) _
  simp only [div_eq_mul_inv]
  exact ((h.vel_hol hx).apply 0).mul (.const _)

omit h [GenericTheory] [Request] [Design] [Block] [TravelAPI] [ArcTheory] [ElemTheory] in
theorem sp_sq (p : K4) : ksp p ⬝ᵥ ksp p = (srad p)^2 :=
  (K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).symm

theorem pointAt_hol (hx : View x) :
    Hol f.pointAt (disc (fee dw 604) x) := by
  have z := (h.ray_hol hx).fst
  have sp := (hol_pi_iff (F := fun y => ksp (Tape.ray f y).1)).mpr fun i => z.apply i.succ
  have rad : Hol (fun y => srad (Tape.ray f y).1) (disc (fee dw 604) x) :=
    root (sp.dotZ sp) fun y hy => by
      rw [sp_sq]
      exact cash (by rodprobe h.pegs [h.ray_rad (h.box_disc hx hy)])
  have Y := (z.apply 3).div rad fun y hy =>
    cash (by rodprobe h.pegs [h.ray_rad (h.box_disc hx hy)])
  refine Y.pair (g := fun y => Round.R f.S (Tape.ray f y).1) ?_
  simp only [Round.R, div_eq_mul_inv]
  exact (rad.sub (.const _)).mul (.const _)

theorem wide (hx : View x) : Studio.Wide f (fee dw 604) x :=
  ⟨fun hy => h.pad (h.box_disc hx hy), h.pointAt_hol hx⟩

variable [AxK.Theory]

theorem vector_hol (hx : View x) :
    Hol f.vectorAt (disc (fee dw 604) x) :=
  ((h.pointAt_hol hx).hol_difZ_const (.disc ..) (0, 1)).congr
    fun _ hy => (h.reel_disc hx hy).dot_point

theorem heading_hol (hx : View x) :
    Hol f.headingAt (disc (fee dw 604) x) :=
  ((h.pace_hol hx).inv (fun _ hy =>
      cash (by rodprobe h.pegs [h.ray_pace (h.box_disc hx hy)]))).smul
    (h.vector_hol hx)

end Hearth

namespace Hearth

/-! ### Endpoint derivative budgets -/

open ZoomCalc.BigZ ZoomCalc.Cart

section
omit [Request] [Design] [Block]

theorem sp_le (p : K4) (i : Fin 3) : |p i.succ| ≤ srad p :=
  le_of_sq_le_sq (by
    rw [sq_abs, ← sp_sq]
    exact (sq _).le.trans (Finset.single_le_sum (f := fun j => ksp p j * ksp p j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)))
    (K.sqrt_nonneg _)

theorem ui {u t : K} (he : u ∈ Set.uIcc 0 t) : |u| ≤ |t| := by
  rcases mem_uIcc.mp he with h|h
  · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _)
  · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _)

end

variable [GenericTheory]

variable (h : Hearth f dw C E)
include h

variable {x : ShotPt K}

theorem pos_size (hx : Box x) : size (Tape.ray f x).1 ≤ 40 := by
  have eq : (Tape.ray f x).1 0 = Tape.time f x * K.sqrt 27 := by
    rw [Tape.time_eq]
    exact (div_mul_cancel₀ _ West.sqrt27).symm
  apply size_pi_le_iff.mpr
  intro i
  rw [size_k]
  cases i using Fin.cases with
  | zero => rw [eq]; rodprobe h.pegs [(h.clock hx).1]
  | succ i => exact (sp_le _ i).trans ((h.ray_rad hx).2.trans (by norm_num))

theorem ray_size (hx : Box x) : size (Tape.ray f x) ≤ 40 :=
  size_prod_le (h.pos_size hx) ((h.frame hx).bounds.1.trans (by norm_num))

theorem record_size (hx : Box x) : size (Round.record f.g (f.seed x.1, x.2)) ≤ 40 :=
  size_prod_le (h.ray_size hx) ((h.frame hx).bounds.2.trans (by norm_num))

theorem shot_size (hx : Box x) : size x ≤ 4 :=
  size_prod_le ((h.turn_size hx.1).trans (by norm_num)) (by rw [size_k]; exact hx.2)

variable [ArcTheory]

theorem record (hx : Box x) :
    Coffer f.large (Round.record f.g) (f.seed x.1, x.2) (f.m^10000)⁻¹ := by
  have k := h.service.halo (b := (f.seed x.1, x.2)) (h.seed hx.1) hx.2
    (by rw [sub_self, size_zero]; rodprobe h.pegs)
  constructor
  · exact h.large
  · rodprobe h.pegs
  · refine Coin.of_unit k.hol ((h.record_size hx).trans (by rodprobe h.pegs))
      (fun v hv => (k.diff v).trans (by rodprobe h.pegs [hv, h.hi]))
      (fun v hv => (k.hess v hv).trans (by rodprobe h.pegs))
  · rw [← div_eq_inv_mul]
    exact k.third f.large h.large fun u hu =>
      h.fourth _ (h.ray_band (x := (x.1, u)) ⟨hx.1, (ui hu).trans hx.2⟩)

variable [ElemTheory]

theorem recording (hx : Box x) :
    Coffer f.large (fun y => (Tape.ray f y, f.vAt y)) x (f.m^11000)⁻¹ := by
  have v := Coffer.id h.large (by norm_num : (1:K) ≤ 4) (h.shot_size hx)
  have s := ((h.coffer_seed hx.1).comp v.fst).pair_add v.snd
  exact ((h.record hx).comp (x := x) (f := fun y : ShotPt K => (f.seed y.1, y.2)) s).mono
    (by rodprobe h.pegs)

theorem ray_budget (hx : Box x) :
    Coffer f.large (Tape.ray f) x (f.m^11000)⁻¹ :=
  (h.recording hx).fst

theorem vel_budget (hx : Box x) :
    Coffer f.large f.vAt x (f.m^11000)⁻¹ :=
  (h.recording hx).snd

theorem point_budget (hx : Box x) :
    Coffer f.large f.pointAt x (f.m^300000)⁻¹ := by
  have z := (h.ray_budget hx).fst
  have v : Coffer f.large (fun y => ksp (Tape.ray f y).1) x (f.m^11000)⁻¹ :=
    Coffer.pi fun i => z.apply i.succ
  have dot := v.dot v (by norm_num : (1 : K) ≤ 3) (by norm_num)
  have rad : Coffer f.large (fun y => srad (Tape.ray f y).1) x (f.m^71000)⁻¹ :=
    (dot.root10 h (by rw [sp_sq]; rodprobe h.pegs [h.ray_rad hx])).mono (by rodprobe h.pegs)
  have Y := (z.apply 3).mul (rad.inv10 h (by rodprobe h.pegs [h.ray_rad hx]))
  have sl : Coffer f.large (fun _ => f.S⁻¹) x (f.m^1000)⁻¹ :=
    .scalar h.large (by rodprobe h.pegs) (by rodprobe h.pegs [h.spin])
  have R := (rad.sub (h.const 3 (by norm_num))).mul sl
  exact ((Coffer.div_mul Y).pair_add (Coffer.div_mul R)).mono (by rodprobe h.pegs)

theorem pace_budget (hx : Box x) :
    Coffer f.large f.paceAt x (f.m^12000)⁻¹ := by
  have k := ((h.vel_budget hx).apply 0).mul (h.tiny (K.sqrt 27)⁻¹ (by rodprobe h.pegs))
  exact (Coffer.div_mul k).mono (by rodprobe h.pegs)

variable [TravelAPI] [AxK.Theory]

theorem budgets (hx : View x) :
    Coin f.pointAt x f.cap f.cap f.cap ∧
    Coin f.vectorAt x f.cap f.cap f.cap ∧
    Coin f.headingAt x f.cap f.cap f.cap := by
  have b := h.box hx
  have z := h.point_budget b
  have inv := (h.pace_budget b).inv10 h (by rodprobe h.pegs [h.ray_pace b])
  have v := (z.slope (v := (0, 1)) (by rodprobe h.pegs)).congr
    (h.reel hx).eventually_dot_point
  refine ⟨Coffer.relax z.coin ?_, Coffer.relax v ?_, Coffer.relax (inv.coin.smul v) ?_⟩ <;>
    rodprobe (unfold := [Forge.cap, Forge.large]) h.pegs

theorem smooth [TransferTheory] [FilterTheory] :
    f.Smooth dw f.pointAt ∧ f.Smooth dw f.vectorAt ∧ f.Smooth dw f.headingAt :=
  let l := Studio.lifts_meridian h.width.lifts fun _ hx => h.wide (h.view_room hx)
  ⟨⟨l.1, fun hx => h.pointAt_hol (h.view hx), fun hx => (h.budgets (h.view hx)).1⟩,
   ⟨l.2.1, fun hx => h.vector_hol (h.view hx), fun hx => (h.budgets (h.view hx)).2.1⟩,
   l.2.2, fun hx => h.heading_hol (h.view hx), fun hx => (h.budgets (h.view hx)).2.2⟩

/-! ### Initial data -/

open West

omit h [Request] [Design] [Block] [GenericTheory] [ArcTheory] [ElemTheory]
  [TravelAPI] [AxK.Theory] in
theorem zero_at {p : Turn K} (r : Regular f.toAlloy p) :
    f.pointAt (p, 0) = (p.1, p.2.1) :=
  Prod.ext r.Y_zero r.R_zero

theorem origin {p} (hp : p ∈ f.turns) : f.Origin p := by
  have ip := h.porch_inner (h.porch hp)
  have out := h.outer ip
  have v : View (p, 0) := ⟨ip, by change |(0:K)| ≤ 3; norm_num⟩
  have r := h.regular out
  have velocity := r.vel_zero (h.shot (h.box v))
  refine ⟨h.seed out, ?_, r.velocity, zero_at (f := f) r, Prod.ext velocity.1 velocity.2,
    fun w => ?_⟩
  · rodprobe h.pegs [h.amount out]
  change Tape.shift f.pointAt w (p, 0) = _
  have k := Tape.shift_eq (h.reel v).point_hol w
  have ht : Filter.EventuallyEq (nhdsZ p) (fun p => f.pointAt (p, 0)) (fun p => (p.1, p.2.1)) :=
    (h.regular_tail ip).mono fun _ rq => zero_at (f := f) rq
  have i := HasDifZ.id (x := p) (v := w)
  exact k.trans ((difZ_congr ht w).trans (i.fst.pair i.snd.fst).difZ)

omit [TravelAPI] in
theorem respond (hx : View x) {v} (hv : v ∈ f.steps) :
    Round.Response C f.m f.S f.g (f.seed x.1) (difZ f.seed x.1 v) 1000 x.2 :=
  let b := h.box hx
  h.service.respond (h.seed b.1) b.2 <|
    West.varies (h.seed_frame b.1) (h.coffer_seed b.1).hol (h.regular_tail hx.1) v
      (by rodprobe h.pegs [hv]) (by rodprobe h.pegs [hv])

end Hearth
end

/-!
## Arch trajectory estimates

Here we do the quantitative part of verifying the meridian estimates.
At fixed launch we read off bounds on the error functions and several
time derivatives; in the polar regime these include stronger acceleration
estimates and a jerk bound on the trajectory. For variations of launch
parameters we can use the `small` estimates from the round-ray response,
since the actual launch phase varies particularly little. Most estimates
can work on a whole window. Finally we also consider endpoint
accuracy as given by the `land` criterion. This gives the much deeper
angular accuracy needed to check a sign in the torque calculation.
-/

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix
open scoped ZoomCalc.Fast

variable [Request] [Design] [Block] [Zoom]
variable {f : Forge K} {dw : ℝ} {C E : K}

open Tape Tape.Reel

namespace Hearth

/-- Specialize the calculation setup to a shot in the working window. -/
structure Scene (f : Forge K) (dw : ℝ) (C E : K) (x : ShotPt K) :
    Prop extends Hearth f dw C E where
  mem : x ∈ f.window

namespace Scene
open scoped ZoomCalc.KTrigBox

variable {x : ShotPt K} (k : Scene f dw C E x)
include k

theorem time_bound : |x.2| ≤ 1.6 := k.mem.2

theorem view : View x := k.toHearth.view k.mem

theorem box : Box x := k.toHearth.box k.view

theorem first : |x.1.1 - crown| ≤ f.m^994 := k.mem.1.1

theorem launch :
    x.1.1 ∈ Icc 0.99 1 ∧
    |x.1.2.1| ≤ 0.051 ∧ |x.1.2.2| ≤ 1e-5 ∧
    pitch x.1.1 ∈ Icc 0.07 0.09 := by
  rodprobe k.pegs [k.mem, k.peak, k.pitch_box k.box.1]

omit k [Request] [Design] [Block] in
theorem crown_eq : pitch crown = (0.08 : K) := by
  have sq : crown^2 = (1 : K) - 0.08^2 := K.sq_sqrt (by norm_num)
  rw [pitch, pitchWith, sq, sub_sub_cancel, K.sqrt_sq (by norm_num)]

theorem pitch_close : |pitch x.1.1 - 0.08| ≤ f.m^993 := by
  rw [← crown_eq]
  rodprobe (unfold := [pitch, pitchWith]) k.pegs [k.peak, k.first]

omit k [Request] [Design] [Block] in
theorem osc_functions {t : K} (ht : |t| ≤ 1.6) :
    |Round.cosh t| ≤ 4 ∧ |Round.sinh t| ≤ 4 := by
  ktrigbox [abs_le.mp ht]

variable [GenericTheory]

theorem clock_close : |time f x - x.2| ≤ f.m^998 := (k.clock k.box).2

theorem funcs_close :
    |Round.cosh (time f x) - Round.cosh x.2| ≤ f.m^997 ∧
    |Round.sinh (time f x) - Round.sinh x.2| ≤ f.m^997 := by
  have t : |time f x| ≤ 4 := by rodprobe k.pegs [k.time_bound, k.clock_close]
  have b : |x.2| ≤ 4 := k.time_bound.trans (by norm_num)
  exact ⟨(Round.cosh_lip t b).trans (by rodprobe k.pegs [k.clock_close]),
         (Round.sinh_lip t b).trans (by rodprobe k.pegs [k.clock_close])⟩

omit [GenericTheory] in
theorem hyper :
    |Round.cosh x.2| ≤ 4 ∧ |Round.sinh x.2| ≤ 4 :=
  osc_functions k.time_bound

theorem homogeneous :
    |offset f x| ≤ 1 ∧ |velocity f x| ≤ 1 := by
  rodprobe (unfold := [offset, velocity, osc]) k.pegs [k.funcs_close, k.hyper, k.launch]

/-! ### The error tapes -/

variable [ArcTheory] [ElemTheory] [TravelAPI] [AxK.Theory]

-- Keep a common theory context on the error-estimate lemmas.

set_option linter.unusedSectionVars false

theorem tape : Reel f x := k.reel k.view

theorem reading : Round.Reading C f.m f.S E f.g (f.seed x.1) x.2 :=
  k.read k.box

theorem ang :
    size (errN f x) ≤ f.m^1990 ∧
    size (dot (errN f) x) ≤ f.m^1990 ∧
    size (dot (dot (errN f)) x) ≤ f.m^993 := by
  rw [dot_eq k.tape.errN_hol, sec_eq k.tape.errN_hol]
  exact ⟨k.reading.ang.1, k.reading.ang.2, k.reading.ang_sec⟩

theorem rad :
    |errR f x| ≤ f.m^993 ∧
    |dot (errR f) x| ≤ f.m^993 ∧
    |dot (dot (errR f)) x| ≤ 1 / f.m^5 := by
  rw [dot_eq k.tape.errR_hol, sec_eq k.tape.errR_hol, ← Cart.size_k, ← Cart.size_k (difZ ..)]
  exact ⟨k.reading.rad.1, k.reading.rad.2, k.reading.rad_sec_crude⟩

theorem err_y :
    |errY f x| ≤ f.m^1990 ∧
    |dot (errY f) x| ≤ f.m^1990 ∧
    |dot (dot (errY f)) x| ≤ f.m^993 := by
  have c := k.tape.err_channel
  rw [← c.val, ← c.deriv.val, ← c.deriv.deriv.val]
  simp only [LinearMap.proj_apply]
  rodprobe k.pegs [k.ang]

theorem rate :
    |dot (time f) x - 1| ≤ f.m^998 ∧ |dot (dot (time f)) x| ≤ f.m^993 := by
  rw [sec_eq k.tape.time_hol, dot_eq k.tape.time_hol]
  refine ⟨?_, k.reading.tau_sec⟩
  let F := fun t => time f (x.1, t)
  have hol : HolAt F x.2 :=
    k.tape.time_hol.comp (f := fun t => (x.1, t)) (.pair (.const _) .id)
  have q : size (difZ (fun t => F t - t) x.2 1) ≤ C*f.S := k.reading.tau_err.2
  rw [Cart.size_k, hol.difZ_sub .id, difZ_id] at q
  exact q.trans (by rodprobe k.pegs [k.spin, k.hi])

/-! ### Meridional estimates -/

theorem ypos : |y f x - crown*K.cos x.2| ≤ f.m^984 := by
  rw [k.tape.y_eq, ← add_zero (crown * _)]
  rodprobe k.pegs [k.err_y.1, k.peak, k.clock_close, k.first]

theorem rpos :
    |r f x - (0.08 + (x.1.2.1-0.08)*Round.cosh x.2 + x.1.2.2*Round.sinh x.2)| ≤ f.m^984 := by
  rw [k.tape.r_eq, ← add_zero (_ + _ * Round.sinh x.2)]
  rodprobe k.pegs [k.rad.1, k.funcs_close, k.hyper, k.launch, k.pitch_close]

theorem vy : |(f.vectorAt x).1 - (-(crown * K.sin x.2))| ≤ f.m^984 := by
  rw [show (f.vectorAt x).1 = _ from k.tape.vector_y.val, k.tape.y_dot,
    ← add_zero (-(crown * _)), ← mul_one (-(crown * _))]
  rodprobe k.pegs [k.peak, k.first, k.clock_close, k.rate.1, k.err_y.2.1]

theorem vr :
    |(f.vectorAt x).2 - osc x.1.2.2 (x.1.2.1-0.08) x.2| ≤ f.m^984 := by
  rw [show (f.vectorAt x).2 = _ from k.tape.vector_r.val, k.tape.r_dot,
    ← add_zero (osc ..), ← mul_one (osc ..)]
  rodprobe (unfold := [velocity, osc]) k.pegs
    [k.rate.1, k.rad.2.1, k.funcs_close, k.hyper, k.launch, k.pitch_close]

theorem vbound : |(f.vectorAt x).1| ≤ 2 ∧ |(f.vectorAt x).2| ≤ 2 := by
  rodprobe (unfold := [osc]) k.pegs [k.vy, k.peak, k.vr, k.hyper, k.launch]

theorem ay : |(dot f.vectorAt x).1 - (-(crown * K.cos x.2))| ≤ f.m^984 := by
  rw [show (dot f.vectorAt x).1 = _ from k.tape.vector_y.deriv.val,
    dot, k.tape.y_dot_dif]
  change |(-(0 * _ + _) * _ + _) + _ - _| ≤ _
  rw [zero_mul, zero_add]
  rw [show -(crown*K.cos x.2) = -(crown*(K.cos x.2*1))*1 + 0 + 0 by simp]
  rodprobe (unfold := [dot]) k.pegs [k.rate, k.err_y.2.2, k.first, k.peak, k.clock_close]

theorem radial_acc :
    (dot f.vectorAt x).2 =
    offset f x * dot (time f) x * dot (time f) x +
    velocity f x * dot (dot (time f)) x +
    dot (dot (errR f)) x :=
  k.tape.vector_r.deriv.val.trans k.tape.r_sec

theorem ar : |(dot f.vectorAt x).2| ≤ 2 / f.m^5 := by
  rw [k.radial_acc]
  rodprobe k.pegs [k.rate, k.homogeneous, k.rad.2.2]

theorem heading_dev (v)
    (ht : |difZ (dot (time f)) x v| ≤ f.m^993)
    (hd : size (difZ f.vectorAt x v) ≤ 2 / f.m^5) :
    let dv := difZ f.vectorAt x v
    let dh := difZ f.headingAt x v
    |dh.1 - dv.1| ≤ f.m^985 ∧ |dh.2 - dv.2| ≤ f.m^985 := by
  dsimp only
  rw [k.tape.heading_dif]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have pad (a : K) : a = 0 + (1 : K)⁻¹ * a := by simp
  nth_rw 2 [pad (difZ f.vectorAt x v).1]
  nth_rw 2 [pad (difZ f.vectorAt x v).2]
  rodprobe k.pegs [ht, hd, k.vbound, k.rate.1]

theorem heading_acc :
    |(dot f.headingAt x).1 - (-(crown * K.cos x.2))| ≤ f.m^980 ∧
    |(dot f.headingAt x).2| ≤ (f.m^6)⁻¹ := by
  have hd : size (dot f.vectorAt x) ≤ 2 / f.m^5 :=
    BigZ.size_prod_le (by rw [Cart.size_k]; rodprobe k.pegs [k.ay, k.peak])
      (by rw [Cart.size_k]; exact k.ar)
  rodprobe (unfold := [dot]) k.pegs [k.ay, k.ar, k.heading_dev _ k.rate.2 hd]

/-! ### Polar estimates -/

omit k [Request] [Design] [Block] [GenericTheory] [TravelAPI] [ArcTheory] [ElemTheory]
  [AxK.Theory] in
theorem cos_polar {u : K} (hu : |u| ≤ 1.4) : 0.15 ≤ K.cos u := by
  ktrigbox [abs_le.mp hu]

theorem pos3 : (ray f x).1 3 = y f x * srad (ray f x).1 :=
  (div_mul_cancel₀ _ (k.ray_rad_pos k.box).ne').symm

theorem polar_y (ht : |x.2| ≤ 1.4) :
    0.1 ≤ |(ray f x).1 3| := by
  rw [k.pos3]
  rodprobe k.pegs [k.ypos, k.peak, cos_polar ht, k.ray_rad k.box]

theorem earlier {u} (hu : u ∈ uIcc 0 x.2) : Scene f dw C E (x.1, u) :=
  ⟨k.toHearth, k.mem.1, (ui hu).trans k.mem.2⟩

theorem polar (ht : |x.2| ≤ 1.4) : Round.polarRun f.g (f.seed x.1) x.2 :=
  fun _ hu => (k.earlier hu).polar_y ((ui hu).trans ht)

theorem ar_polar (ht : |x.2| ≤ 1.4) :
    |(dot f.vectorAt x).2 - (r f x - 0.08)| ≤ f.m^980 := by
  have d : |dot (dot (errR f)) x| ≤ C*f.S := by
    rw [sec_eq k.tape.errR_hol]
    exact (k.reading.polar (k.polar ht)).2.2.2.1
  rw [k.radial_acc, k.tape.r_pos]
  -- put r-0.08 = offset + (pitch-0.08) + err
  rw [show pitch x.1.1 + offset f x + errR f x - 0.08 =
      offset f x * 1 * 1 + (pitch x.1.1-0.08) + errR f x by ring]
  rodprobe k.pegs [d, k.spin, k.hi, k.homogeneous, k.rate, k.rad.1, k.pitch_close]

theorem jerk (ht : |x.2| ≤ 1.4) :
    size (dot (dot f.vectorAt) x) ≤ f.m⁻¹ := by
  have j := k.reading.jerk (k.polar ht)
  refine (BigZ.size_prod_le (r := C) ?_ ?_).trans k.hi
  · rw [show (dot (dot f.vectorAt) x).1 = _ from k.tape.vector_y.deriv.deriv.val,
      ← k.tape.y_channel.deriv.deriv.deriv.val, third_eq k.tape.n_hol,
      LinearMap.proj_apply]
    exact (BigZ.size_apply_le _ 2).trans j.2
  · rw [show (dot (dot f.vectorAt) x).2 = _ from k.tape.vector_r.deriv.deriv.val,
      third_eq k.tape.r_hol, Cart.size_k]
    exact j.1

/-! ### Launch variations

The angular coordinate again has high accuracy. The radial error
estimate gets weaker here: we allow for sensitivity to the curvature
near an endpoint.
-/

variable [IntegrationTheory] {h : Turn K} (hh : h ∈ f.steps)
include hh

theorem variation_time :
    |shift (time f) h x| ≤ f.m^997 ∧
    |shift (dot (time f)) h x| ≤ f.m^997 := by
  obtain ⟨hr, _⟩ := (k.respond k.view hh).small (k.seed_dif k.view.1 hh)
  have e := k.tape.time_input.response hr
  change size (shift (time f) h x) ≤ _ ∧ size (shift (dot (time f)) h x) ≤ _ at e
  rw [Cart.size_k, Cart.size_k] at e
  rodprobe k.pegs [e, k.hi, k.spin]

theorem variation_err_y :
    |shift (errY f) h x| ≤ f.m^1001 * 1000 ∧
    |shift (dot (errY f)) h x| ≤ f.m^1001 * 1000 := by
  obtain ⟨_, hr, _⟩ := (k.respond k.view hh).small (k.seed_dif k.view.1 hh)
  obtain ⟨n, n'⟩ := k.tape.N_input.response hr
  rw [← k.tape.err_channel.shift, ← k.tape.err_channel.deriv.shift,
    ← Cart.size_k, ← Cart.size_k]
  exact ⟨(BigZ.size_apply_le (shift (errN f) h x) 2).trans n,
    (BigZ.size_apply_le (shift (dot (errN f)) h x) 2).trans n'⟩

theorem variation_err_r :
    |shift (errR f) h x| ≤ f.m * 1000 ∧
    |shift (dot (errR f)) h x| ≤ f.m * 1000 := by
  obtain ⟨_, _, hr⟩ := (k.respond k.view hh).small (k.seed_dif k.view.1 hh)
  rw [← Cart.size_k, ← Cart.size_k]
  exact k.tape.R_input.response hr

theorem variation_y :
    |(shift f.pointAt h x).1 - h.1*K.cos x.2| ≤ f.m^980 := by
  rw [show (shift f.pointAt h x).1 = _ from k.tape.point_y.shift h, shift,
    k.tape.y_dif,
    show h.1 * K.cos x.2 = (h.1 * K.cos x.2 + 0) + 0 by simp]
  rodprobe (unfold := [shift]) k.pegs
    [hh, k.launch, k.variation_err_y hh, k.variation_time hh, k.clock_close]

theorem variation_vy :
    |(shift f.vectorAt h x).1 - (-(h.1*K.sin x.2))| ≤ f.m^984 := by
  rw [show (shift f.vectorAt h x).1 = _ from k.tape.vector_y.shift h, shift,
    k.tape.y_dot_dif,
    show -(h.1 * K.sin x.2) = -(h.1 * K.sin x.2 + 0)*1 + 0 + 0 by simp]
  rodprobe (unfold := [shift]) k.pegs
    [hh, k.launch, k.variation_err_y hh, k.variation_time hh, k.clock_close, k.rate]

theorem delta_pitch : |dp x (h, 0)| ≤ f.m^8 := by
  rodprobe (unfold := [dp, Forge.μ]) k.pegs [k.launch, hh]

theorem variation_r :
    |(shift f.pointAt h x).2 - osc h.2.1 h.2.2 x.2| ≤ 1e-15 := by
  rw [show (shift f.pointAt h x).2 = _ from k.tape.point_r.shift h, shift,
    k.tape.r_dif,
    show osc h.2.1 h.2.2 x.2 = 0 + (osc (h.2.1-0) h.2.2 x.2 + 0) + 0 by simp]
  rodprobe (unfold := [shift, osc]) k.pegs [hh, k.variation_err_r hh, k.variation_time hh,
    k.funcs_close, k.hyper, k.homogeneous, k.delta_pitch hh]

theorem variation_vr :
    |(shift f.vectorAt h x).2 - osc h.2.2 h.2.1 x.2| ≤ 1e-16 := by
  rw [show (shift f.vectorAt h x).2 = _ from k.tape.vector_r.shift h, shift,
    k.tape.r_dot_dif,
    show osc h.2.2 h.2.1 x.2 = (osc h.2.2 (h.2.1-0) x.2 + 0)*1 + 0 + 0 by simp]
  rodprobe (unfold := [shift, osc]) k.pegs [hh, k.variation_err_r hh, k.variation_time hh,
    k.funcs_close, k.hyper, k.homogeneous, k.delta_pitch hh, k.rate]

theorem variation_heading :
    |(shift f.headingAt h x).1 - (-(h.1*K.sin x.2))| ≤ f.m^980 ∧
    |(shift f.headingAt h x).2 - osc h.2.2 h.2.1 x.2| ≤ 1e-15 := by
  have hd : size (shift f.vectorAt h x) ≤ 2 / f.m^5 :=
    BigZ.size_prod_le (by rw [Cart.size_k]; rodprobe k.pegs [k.variation_vy hh, hh])
      (by rw [Cart.size_k]
          rodprobe (unfold := [osc]) k.pegs [k.variation_vr hh, k.hyper, hh])
  have ht := (k.variation_time hh).2.trans (show f.m^997 ≤ f.m^993 by rodprobe k.pegs)
  rodprobe (unfold := [shift]) k.pegs
    [k.heading_dev (h, 0) ht hd, k.variation_vy hh, k.variation_vr hh]

theorem variation : f.Ruffle x.1 h x.2 where
  mixed := k.tape.mixed h
  y := k.variation_y hh
  vy := by
    rw [← sub_neg_eq_add]
    exact (k.variation_vy hh).trans (by rodprobe k.pegs)
  hy := by rw [← sub_neg_eq_add]; exact (k.variation_heading hh).1
  r := k.variation_r hh
  vr := by
    rw [add_comm]
    exact (k.variation_vr hh).trans (by norm_num)
  hr := by rw [add_comm]; exact (k.variation_heading hh).2

omit hh

theorem hol_pos : HolAt (f.pos x.1) x.2 :=
  k.tape.pos_hol.comp (f := fun t => (x.1, t)) (.pair (.const _) .id)

theorem shape : f.Shape x.1 x.2 :=
  have allow : f.m^984 ≤ f.m^980 := by rodprobe k.pegs
  { reaches := (k.shot k.box).reach
    frame := k.frame k.box
    hol_pos := k.hol_pos
    deriv := (West.pos_dif (k.shot k.box)).difZ
    speed := k.tape.speed
    y := k.ypos.trans allow
    vy := by rw [← sub_neg_eq_add]; exact k.vy.trans allow
    ay := by rw [← sub_neg_eq_add]; exact k.ay.trans allow
    ahy := by rw [← sub_neg_eq_add]; exact k.heading_acc.1
    r := k.rpos.trans allow
    vr := by rw [add_comm]; exact k.vr.trans allow
    ar := k.ar.trans (by rodprobe k.pegs)
    ahr := k.heading_acc.2
    polar := k.ar_polar
    jerk := k.jerk
    shift := k.variation }

end Scene

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
variable [TravelAPI] [AxK.Theory]
variable [TransferTheory] [FilterTheory]

theorem estimate (h : Hearth f dw C E) : f.Estimate dw where
  toTiny := h.toTiny
  toTargets := h.toTargets
  point := h.smooth.1
  vector := h.smooth.2.1
  heading := h.smooth.2.2
  origin := h.origin
  shape {p t} hx := Scene.shape (x := (p, t)) ⟨h, hx⟩

end Hearth

theorem Forge.Primed.estimate
    [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [TravelAPI] [AxK.Theory] [TransferTheory] [FilterTheory]
    (h : f.Primed dw) : f.Estimate dw :=
  let ⟨_, _, k⟩ := h.hearth
  k.estimate

/-! ### Pitch and transverse estimates

The rate of elapsed time should not spend any of our accuracy
in *direction*. We compare with the tangent vector multiplied by
the actual rate. Later, the
angle of the aperture in screen coordinates is computed against the
side direction (the cross product of the angular position and the
unit tangent), accounting also for variation of the elapsed time.
-/

namespace Hearth

variable [GenericTheory]

def pop (v : KV 3) := (K.sqrt (v ⬝ᵥ v))⁻¹ • v

omit [Request] [Design] [Block] [GenericTheory] in
theorem pop_unit (v : KV 3) (hv : v ⬝ᵥ v = 1) {t : K} (ht : 0 < t) :
    pop (t • v) = v := by
  rw [pop, dotProduct_smul, smul_dotProduct, hv]
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq ht.le, inv_smul_smul₀ ht.ne']

variable (h : Hearth f dw C E)
include h

theorem normalize {v w : KV 3} (hv : size v ≤ 10) (q : 0.9 ≤ v ⬝ᵥ v)
    (he : size (w-v) ≤ f.m^1990) :
    size (pop w - pop v) ≤ f.m^1989 := by
  rodprobe (unfold := [pop]) h.pegs [hv, q, he]

theorem wedge {a b v w : KV 3}
    (ha : size a ≤ 10) (hv : size v ≤ 10)
    (hb : size (b-a) ≤ f.m^1990) (he : size (w-v) ≤ f.m^1989) :
    size (Round.Direct.wedge b w - Round.Direct.wedge a v) ≤ f.m^1988 := by
  have step (i j : Fin 3) :
      |(b i*w j - b j*w i) - (a i*v j - a j*v i)| ≤ f.m^1988 := by
    rodprobe h.pegs [ha, hv, hb, he]
  refine BigZ.size_pi_le (by rodprobe h.pegs) fun i => ?_
  rw [Cart.size_k]
  fin_cases i
  · exact step 1 2
  · exact step 2 0
  · exact step 0 1

omit h [Request] [Design] [Block] in
theorem norm_unit {v : KV 3} (hv : v ⬝ᵥ v = 1) : size v ≤ 1 := by
  apply BigZ.size_pi_le zero_le_one
  intro i
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [Cart.size_k, sq_abs, sq, one_pow, ← hv]
  exact Finset.single_le_sum (f := fun i => v i * v i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

omit h [Request] [Design] [Block] in
theorem norm_three {a b c d : K} (ha : |a| ≤ d) (hb : |b| ≤ d) (hc : |c| ≤ d) :
    size (vec3 a b c) ≤ d := by
  refine BigZ.size_pi_le ((abs_nonneg _).trans ha) fun i => ?_
  rw [Cart.size_k]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem norm_axial {v} (hv : size v ≤ 1) : size (Round.axial v) ≤ 1 := by
  apply norm_three <;> rodprobe h.pegs [hv]

theorem pitch_change {z} (hz : Round.Frame f.S f.g z) :
    |Round.pitch 0 f.g z - Round.pitch f.S f.g z| ≤ f.m^996 := by
  let g := fun s => Round.Direct.grad s z.1 (Geod.vel f.g z)
  have d : sdir z.1 ⬝ᵥ sdir z.1 = 1 := by
    have := hz.nn
    rw [Round.n, Round.Direct.turn_dot_turn] at this
    exact this
  have speed : 0.9 ≤ g f.S ⬝ᵥ g f.S := by
    have := hz.speed
    rw [Round.W, Round.Direct.dn_eq, Round.Direct.turn_dot_turn] at this
    change 0.99 ≤ K.sqrt (g f.S ⬝ᵥ g f.S) at this
    calc
      _ ≤ (0.99 : K)^2 := by norm_num
      _ ≤ _^2 := pow_le_pow_left₀ (by norm_num) this 2
      _ = _ := K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
  let a := Round.axial (sdir z.1)
  have ha := h.norm_axial (norm_unit d)
  have sp : size (ksp (Geod.vel f.g z)) ≤ 10 :=
    BigZ.size_pi_le (by norm_num) (fun i => (BigZ.size_apply_le _ i.succ).trans hz.bounds.2)
  have b : size (g f.S) ≤ 20 ∧ size (g 0 - g f.S) ≤ f.m^998 := by
    dsimp only [g, Round.Direct.grad, Round.Direct.radial]
    rodprobe (unfold := [Round.pace]) h.pegs [sp, hz.pace, hz.band, norm_unit d, ha, h.spin]
  rw [Round.Direct.pitch_eq, Round.Direct.pitch_eq]
  change |-(a ⬝ᵥ pop (g 0)) - -(a ⬝ᵥ pop (g f.S))| ≤ _
  change size a ≤ 1 at ha
  rw [neg_sub_neg, abs_sub_comm, ← dotProduct_sub]
  generalize g 0 = A, g f.S = B at b speed ⊢
  rodprobe (unfold := [pop]) h.pegs [ha, b, speed]

theorem line_step (ht : |f.tilt| ≤ 1) : f.line ∈ f.steps := by
  constructor
  · rodprobe (unfold := [Forge.line, Forge.lineWith, Forge.μ]) h.pegs [ht]
  · change |f.m^9| ≤ 2 * f.m^9
    rodprobe h.pegs

omit h

namespace Scene

-- Common theory context for internal scene calculations, as above.

set_option linter.unusedSectionVars false

variable [ArcTheory] [ElemTheory] [TravelAPI] [AxK.Theory]
variable {x : ShotPt K} (k : Scene f dw C E x)
include k

local notation "v" => tangentAlong x.fst.fst (time f x)
local notation "N" => ideal x.fst.fst (time f x)
local notation "F" => Round.front f.S f.g (ray f x)
local notation "b" => Round.side f.S f.g (ray f x)
local notation "B" => normal x.fst.fst
local notation "p" => dot (time f) x

theorem vu : v ⬝ᵥ v = 1 := tan_unit k.tape.ok.west.toSite _

theorem front : size (F - v) ≤ f.m^1989 := by
  have r := k.rate.1
  rw [← pop_unit _ k.vu (show 0 < p by rodprobe k.pegs [r])]
  refine k.normalize (by rodprobe k.pegs [r, norm_unit k.vu]) ?_ ?_
  · rw [dotProduct_smul, smul_dotProduct, k.vu, smul_eq_mul, smul_eq_mul]
    rodprobe k.pegs [r]
  · rw [← k.tape.n_dot, k.tape.n_prime, add_sub_cancel_left]
    exact k.ang.2.1

theorem normal_norm : size B ≤ 1 :=
  norm_three (by rodprobe k.pegs [k.launch]) (by norm_num)
    (by rodprobe k.pegs [k.launch])

theorem n_delta : size (n f x - N) ≤ f.m^1990 := by
  rw [k.tape.n_eq, ideal, add_sub_cancel_left]
  exact k.ang.1

theorem side : size (b - B) ≤ f.m^1988 := by
  rw [← oriented _ (time f x)]
  have u : size (n f x) ≤ 1 := norm_unit k.tape.ok.endpt.nn
  exact k.wedge (by rodprobe k.pegs [u, k.n_delta])
    ((norm_unit k.vu).trans (by norm_num)) k.n_delta k.front

theorem pitches :
    |Round.pitch 0 f.g (ray f x) - 0.08| ≤ 1e-5 ∧
    |Round.pitch f.S f.g (ray f x) - 0.08| ≤ 1e-5 := by
  have s : |Round.pitch f.S f.g (ray f x) - pitch x.1.1| ≤ f.m^1988 := by
    rw [pitch_side, ← neg_neg (pitch _), neg_sub_neg, abs_sub_comm]
    exact (BigZ.abs_apply_le_size (b - B) 2).trans k.side
  have d : |Round.pitch f.S f.g (ray f x) - 0.08| ≤ f.m^992 := by
    exact (abs_sub_le _ (pitch x.1.1) _).trans (by rodprobe k.pegs [s, k.pitch_close])
  refine ⟨(abs_sub_le _ (Round.pitch f.S f.g (ray f x)) _).trans ?_,
    d.trans (by rodprobe k.pegs)⟩
  exact (add_le_add (k.pitch_change k.tape.ok.endpt) d).trans (by rodprobe k.pegs)

theorem side_norm : size b ≤ 2 := by
  rodprobe k.pegs [k.normal_norm, k.side]

/-! ### The span in screen coordinates -/

theorem land (left : ∀ u ∈ uIcc 0 x.2, |x.2-u| ≤ 100 * y f (x.1, u)) :
    Round.land f.m f.g (f.seed x.1) x.2 := by
  constructor
  · exact le_trans (by norm_num) (k.high_lat k.box.1)
  · intro u hu
    have j := k.earlier hu
    apply (left u hu).trans
    change _ ≤ _ * (_ + |(ray f (x.1, u)).1 3|)
    rw [j.pos3, abs_mul]
    have a : 1 ≤ |srad (ray f (x.1, u)).1| := by
      rodprobe k.pegs [j.ray_rad j.box]
    have m : 0 ≤ f.m^1001 := by rodprobe k.pegs
    linarith only [mul_le_mul_of_nonneg_left a (abs_nonneg (y f (x.1, u))),
      le_abs_self (y f (x.1, u)), abs_nonneg (y f (x.1, u)), m]

variable [IntegrationTheory]

/-- Screen column, before identifying it with the actual derivative
of the translated trajectories. -/
def screen (f : Forge K) (x : ShotPt K) (d : K) :=
  Round.coords f.S f.g (ray f x)
    (f.μ⁻¹ • (shift (pos f) f.line x - d • dt))

theorem n_rule :
    difZ (Round.n f.S) (ray f x).1 (shift (pos f) f.line x) =
      shift (n f) f.line x :=
  (k.tape.ok.endpt.hol_n.difZ_comp (x := x) (f := pos f) k.tape.pos_hol (f.line, 0)).symm

theorem angle_formula (d : K) :
    screen f x d 1 =
      (b ⬝ᵥ shift (n f) f.line x - d * (b ⬝ᵥ Glint.drift f.S (ray f x).1)) / f.μ := by
  rw [screen, Glint.ang _ _ k.tape.ok.endpt, k.n_rule]

theorem drift :
    size (Glint.drift f.S (ray f x).1) ≤ f.m^998 := by
  have a := k.norm_axial (norm_unit k.tape.ok.endpt.nn)
  rodprobe (unfold := [Glint.drift]) k.pegs [a, k.spin]

local notation "τ" => time f x
local notation "q" => pitch x.fst.fst

theorem err_shift (land : Round.land f.m f.g (f.seed x.1) x.2)
    (line_ok : f.line ∈ f.steps) :
    size (shift (errN f) f.line x) ≤ f.m^1989 := by
  unfold errN
  rw [k.tape.N_input.value_shift]
  exact ((k.respond k.view line_ok).land land (k.seed_dif k.view.1 line_ok)).trans
    (by rodprobe k.pegs)

/-- Dot against the trial normal before estimating, so the variation
in elapsed time costs nothing to first order. -/
theorem normal_formula :
    B ⬝ᵥ shift (n f) f.line x =
      K.cos τ * f.μ * (-q⁻¹) + (B ⬝ᵥ shift (errN f) f.line x) := by
  rw [shift, k.tape.n_dif', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    normal_tan, smul_zero, zero_add, normal_tangent k.tape.ok.west.toSite]
  rfl

theorem tangent_norm : size (tangent x.1.1) ≤ 20 := by
  apply norm_three <;> rodprobe k.pegs [k.launch]

theorem n_shift (land : Round.land f.m f.g (f.seed x.1) x.2)
    (line_ok : f.line ∈ f.steps) :
    size (shift (n f) f.line x) ≤ 1 := by
  rw [shift, k.tape.n_dif']
  change size (_ + (_ * f.m^9) • _ + _) ≤ 1
  rodprobe (unfold := [shift]) k.pegs [k.variation_time line_ok, norm_unit k.vu,
    k.tangent_norm, k.err_shift land line_ok]

theorem angle (land : Round.land f.m f.g (f.seed x.1) x.2)
    (line_ok : f.line ∈ f.steps) (d : K) (hd : |d| ≤ f.m^980) :
    |screen f x d 1 - (-(K.cos τ * q⁻¹))| ≤ f.m^1960 := by
  have e :
      |(b ⬝ᵥ shift (n f) f.line x) - K.cos τ * f.μ * (-q⁻¹)| ≤ f.m^1987 := by
    apply (abs_sub_le _ (B ⬝ᵥ shift (n f) f.line x) _).trans
    rw [← sub_dotProduct, k.normal_formula, add_sub_cancel_left]
    rodprobe k.pegs [k.side, k.normal_norm, k.err_shift land line_ok, k.n_shift land line_ok]
  rw [k.angle_formula, show -(K.cos τ * q⁻¹) =
      (K.cos τ * f.μ * (-q⁻¹) - 0) / f.μ by
        have : f.μ ≠ 0 := by rodprobe (unfold := [Forge.μ]) k.pegs
        field_simp; ring]
  rw [← sub_div, sub_sub_sub_comm]
  have e' : |b ⬝ᵥ Glint.drift f.S (ray f x).1| ≤ f.m^997 := by
    rodprobe k.pegs [k.side_norm, k.drift]
  rodprobe (unfold := [Forge.μ]) k.pegs [abs_le.mp e, abs_le.mp e', hd]

/-- Use the sharpened calculation and the witness of a lower bound on Y. -/
theorem angles (land : Round.land f.m f.g (f.seed x.1) x.2)
    (line_ok : f.line ∈ f.steps) (d : K) (hd : |d| ≤ f.m^980)
    (hy : f.m^1956 ≤ y f x) :
    |screen f x d 1 + 12.5 * K.cos x.2| ≤ 1e-7 ∧ screen f x d 1 ≤ -(f.m^1957) := by
  have h := k.angle land line_ok d hd
  constructor
  · rw [← sub_neg_eq_add, mul_comm 12.5, show (12.5:K) = (0.08 : K)⁻¹ by norm_num]
    apply (abs_sub_le _ (-(K.cos τ * q⁻¹)) _).trans
    rodprobe k.pegs [h, k.pitch_close, k.clock_close]
  · rw [k.tape.y_eq] at hy
    have a : f.m^1956 - f.m^1990 ≤ x.1.1 * K.cos τ :=
      sub_le_iff_le_add.mpr (hy.trans
        (add_le_add le_rfl ((le_abs_self _).trans k.err_y.1)))
    have c := (div_le_iff₀' (k.launch.1.1.trans_lt' (by norm_num : (0:K) < 0.99))).mpr a
    rodprobe k.pegs [k.launch, c, h]

theorem V_eq : Round.V f.S f.g (ray f x) = (f.vectorAt x).2 := by
  rw [show (f.vectorAt x).2 = _ from k.tape.vector_r.val]
  have z : dot (r f) x =
      difZ (Round.R f.S) (pos f x) (dot (pos f) x) :=
    (West.R_hol _ k.tape.rad).difZ_comp (f := pos f) k.tape.pos_hol _
  rw [z, k.tape.pos_dot, West.R_dif f.S k.tape.rad]
  rfl

theorem r_rule :
    difZ (Round.R f.S) (ray f x).1 (shift (pos f) f.line x) =
      (shift f.pointAt f.line x).2 :=
  ((West.R_hol _ k.tape.rad).difZ_comp (f := pos f) k.tape.pos_hol (f.line, 0)).symm.trans
    (k.tape.point_r.shift f.line).symm

theorem T_rule :
    difZ Round.T (ray f x).1 (shift (pos f) f.line x) =
      shift (time f) f.line x := by
  rw [show time f = fun x => Round.T (pos f x) from funext (time_eq f)]
  exact ((Glint.T_hol _).difZ_comp (f := pos f) k.tape.pos_hol (f.line, 0)).symm

theorem screen_rad (ht : |f.tilt| ≤ 1) (d : K) (hd : |d| ≤ f.m^980) :
    |screen f x d 0 / f.scale - Round.sinh x.2| ≤ 1e-7 := by
  rw [screen, Glint.rad (z := ray f x) _ _ k.s_pos.ne' k.tape.rad,
    k.r_rule, k.T_rule, k.V_eq, ← k.tape.time_dot]
  have sc : f.scale ≠ 0 := div_ne_zero k.s_pos.ne'
    (by rodprobe (unfold := [Forge.μ]) k.pegs)
  rw [show f.S / (K.sqrt 3 * f.μ) = f.scale from rfl, mul_div_cancel_right₀ _ sc]
  have h := k.variation_r (k.line_step ht)
  change |(shift f.pointAt f.line x).2 -
    (f.tilt * f.m^9 * Round.cosh x.2 + 1*Round.sinh x.2)| ≤ _ at h
  rw [one_mul, add_comm (_ * Round.cosh _), ← sub_sub] at h
  rw [sub_right_comm]
  rodprobe k.pegs [ht, k.hyper, abs_le.mp h, k.vbound, k.rate,
    k.variation_time (k.line_step ht), hd]

end Scene
end Hearth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
