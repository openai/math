module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.TurboFlux

/-!
# Checking the two-model approximation

Here the pointwise approximations on the two guards are propagated through
the Einstein operators. The analytic width control and sentinel coverage
are useful: e.g., a price estimate on either guard bootstraps to an entire
disc at the point, thus transferring derivatives via `EE.MatchDisc`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab AxK Tip Lens Ext
open scoped Matrix

variable [Request] [Design] [Block]

section
variable {v : ℝ}

section

variable {n : ℕ} {A B M : KMat n n}

def twist (A : KMat n n) : KMat n n →ₗ[K] KMat n n := LinearMap.mulLeftRight K (A, Aᵀ)

theorem twist_eq (A M : KMat n n) : twist A M = A * M * Aᵀ := rfl

theorem twist_symm (A) (h : M.IsSymm) : (twist A M).IsSymm := by
  rw [Matrix.IsSymm, twist_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, h.eq, ← mul_assoc]

theorem twist_twist (A B M : KMat n n) : twist A (twist B M) = twist (A * B) M := by
  simp only [twist_eq, mul_assoc, Matrix.transpose_mul]

theorem twist_cancel (h : A * B = 1) (M) : twist A (twist B M) = M := by
  rw [twist_twist, h, twist_eq, Matrix.transpose_one, one_mul, mul_one]

theorem price_transpose (h : Price v A) : Price v Aᵀ := fun i j => h j i

theorem twist_price (ha : Price 0 A) (h : Price v M) : Price v (twist A M) := by
  rw [twist_eq]
  zprice [ha, h, price_transpose ha]

theorem twist_iff (ha : Price 0 A) (hb : Price 0 B) (hi : B * A = 1) :
    Price v (twist A M) ↔ Price v M :=
  ⟨fun h => twist_cancel hi M ▸ twist_price hb h, twist_price ha⟩

end

namespace Axes

variable {Q : KMat 3 3}

abbrev C (Q : KMat 3 3) := Kin.cabinMat Q

/-- Transform covariant 2-tensors by the cabin basis matrix. -/
abbrev pullM (Q) := twist (C Q)ᵀ

abbrev pushM (Q) := twist (C Q)⁻¹ᵀ

abbrev pullF (Q) := twist (C Q)⁻¹

variable [Loom] [Kin.BridgeTheory] (h : Axes Q)
include h

theorem det_C : IsUnit (C Q).det := by rw [C, h.base.cabin_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem right : C Q * (C Q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h.det_C

theorem left : (C Q)⁻¹ * C Q = 1 := Matrix.nonsing_inv_mul _ h.det_C

theorem pullM_pushM (M) : pullM Q (pushM Q M) = M := by
  apply twist_cancel
  rw [← Matrix.transpose_mul, h.left, Matrix.transpose_one]

theorem pushM_pullM (M) : pushM Q (pullM Q M) = M := by
  apply twist_cancel
  rw [← Matrix.transpose_mul, h.right, Matrix.transpose_one]

variable {M : KMat 4 4}

theorem pullM_price (hp : Price v M) : Price v (pullM Q M) :=
  twist_price (price_transpose h.base.cabin_price.1) hp

theorem pushM_price (hp : Price v M) : Price v (pushM Q M) :=
  twist_price (price_transpose h.base.cabin_price.2) hp

theorem pullF_iff : Price v (pullF Q M) ↔ Price v M :=
  twist_iff h.base.cabin_price.2 h.base.cabin_price.1 h.right

end Axes

variable {T : BandSpec} {x y : KV 4} {l : Lens}

theorem Mid.hol_Z [ArcTheory] (hx : Mid T (T.sx x)) (ht : T.OK) {d : ℝ} (hd : 0 < d) :
    Hol (fun z => kZ z ^ 2) (disc d x) ∧ Hol (fun z => (kZ z ^ 2)⁻¹) (disc d x) := by
  let a (z : KV 4) := space z ⬝ᵥ space z
  have hp {z} (hz : z ∈ disc d x) : High 0 (a z) := by
    have hs := srad_disc hz
    have hh := hx.rho_price ht
    rw [rho_eq] at hh
    rw [show a z = srad z ^ 2 by rw [srad_eq, krad_sq]; rfl]
    zprice [hh, hs, hd]
  have ha : Hol a (disc d x) := Hol.sum fun i _ =>
    (Hol.id.apply i.succ).mul (Hol.id.apply i.succ)
  have hi : Hol kZ (disc d x) :=
    ((Hol.const 2).div (p := 0) ((Hol.const 1).add ha)
      (fun z hz => by zprice [hp hz])).sub (.const 1)
  refine ⟨hi.pow 2, (hi.pow 2).inv (p := 0) ?_⟩
  intro z hz
  change ExactPrice _ ((2 / (1 + a z) - 1)^2)
  rw [div_sub_one (by zprice [hp hz])]
  rw [show 2 - (1 + a z) = 1 - a z by ring]
  zprice [hp hz]

/-- The two guards have the same required amplification. Validate
a match on a disc by pointwise checks along this guard. -/
theorem compare [ArcTheory] [AxK.Theory] (ht : T.OK) {τ}
    (hy : l.Guard T y) (hv : l.Lit T τ y)
    {f g : SS.Ten} (hf : Hol f (disc (s 448) y)) (hg : Hol g (disc (s 448) y))
    (h : ∀ z, l.Guard T z → l.Lit T τ z → Price 0 (z 0 - y 0) →
      Price v (g z) ∧ Price (v + s 449) (f z - g z)) :
    EE.MatchDisc (s 448) y (s 449) v f g := by
  have hh {z} (hz : z ∈ disc (s 448) y) (hr : srad y ≤ srad z) :=
    h z (hy.stay ht hz hr) (hv.stay ht hz)
      (((show High _ _ from hz).apply 0).price.mono (by price []))
  refine ⟨hf, hg, fun z hz => ?_⟩
  have h₁ := HalfDisc.exterior le_rfl hg (fun _ hz hr => (hh hz hr).1) z hz
  have h₂ := HalfDisc.exterior le_rfl (hf.sub hg) (fun _ hz hr => (hh hz hr).2) z hz
  exact ⟨by zprice [h₁, h₂], h₁, h₂⟩

end

open Axes
variable [Loom] [Tidy] {R : Radio} {T : BandSpec} {v : ℝ}

section

variable (R T)

/-- Width on the two guards, used also for subtraction of a debt. -/
def Wide (b : LabTen) : Prop :=
  ∀ {l : Lens} {y}, l.Guard T y →
    Hol (b 0) (disc (l.speed T + s 448) (l.lab T R.Q y))

structure Ink (b : LabTen) : Prop where
  wide : Wide R T b
  calm {l : Lens} {y} (hy : l.Guard T y) :
    Kin.Calm R.σ.ν (l.lab T R.Q y) b
  neutral {l : Lens} {y} (hy : l.Guard T y) (θ) :
    b θ (l.lab T R.Q y) = b 0 (l.lab T R.Q y)

/-- Metric coefficients in the lens. -/
abbrev see (l : Lens) := Kin.inner (l.size T) R.Q
abbrev seeF (l : Lens) := Kin.innerF (l.size T) R.Q

theorem see_eq (l : Lens) (b y) :
    see R T l b y =
      (kZ (l.lab T R.Q y) ^ 2)⁻¹ • pullM R.Q (b 0 (l.lab T R.Q y)) := rfl

theorem seeF_eq (l : Lens) (b y) :
    seeF R T l b y =
      (l.size T ^ 2 / 8 * kZ (l.lab T R.Q y) ^ 2) • pullF R.Q (b 0 (l.lab T R.Q y)) := rfl

theorem see_sub (l : Lens) (a b) :
    see R T l (a - b) = see R T l a - see R T l b := by
  funext y
  simp only [see_eq, Pi.sub_apply, map_sub, smul_sub]

theorem seeF_sub (l : Lens) (a b) :
    seeF R T l (a - b) = seeF R T l a - seeF R T l b := by
  funext y
  simp only [seeF_eq, Pi.sub_apply, map_sub, smul_sub]

end

variable {b : LabTen} {x y : KV 4} {l : Lens}

section
variable [Kin.BridgeTheory]

theorem seeF_shift (hq : Axes R.Q) (l : Lens) (b y) :
    srad y ^ 2 • seeF R T l b y =
      kZ (l.lab T R.Q y) ^ 2 •
      pullF R.Q ((rhoDisk (l.lab T R.Q y) ^ 2 / 8) • b 0 (l.lab T R.Q y)) := by
  rw [seeF_eq, hq.rho_lab, map_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem seeF_iff (ht : T.OK) (hq : Axes R.Q) (hy : l.Guard T y) :
    Price v (srad y ^ 2 • seeF R T l b y) ↔
      Price v (rhoDisk (l.lab T R.Q y) ^ 2 • b 0 (l.lab T R.Q y)) := by
  rw [seeF_shift hq, ← map_smul, hq.pullF_iff]
  constructor <;> intro h <;> zprice [h, (hq.mid_lab hy).Z_exact ht]

variable [ArcTheory]

theorem Wide.view (h : Wide R T b) (ht : T.OK) (hq : Axes R.Q) (hy : l.Guard T y) :
    Hol (see R T l b) (disc (s 448) y) ∧ Hol (seeF R T l b) (disc (s 448) y) := by
  have hz := (hq.mid_lab hy).hol_Z ht (d := l.speed T + s 448)
    (by price [l.speed_le ht])
  have m := hq.lab_disc l T y
  have f := (h hy).comp hol_lab m
  exact ⟨(hz.2.comp hol_lab m).smul (f.linear (pullM _)),
    ((Hol.const _).mul (hz.1.comp hol_lab m)).smul (f.linear (pullF _))⟩

end

variable [Solo]

structure Ground (R : Radio) (T : BandSpec) : Prop where
  ok : T.OK
  axes : Axes R.Q
  venue : Venue R.q R.stage.w R.P.p burner (s 430)
  quiet : Ink R T R.g
  cost {x : KV 4} (hx : Hull x) : Price 0 (R.g 0 x)
  low {x : KV 4} (hx : Hull x) : Low 0 (R.g 0 x).det
  trend {l : Lens} {y : KV 4} (hy : l.Guard T y) :
    Price (s 458) (see R T l R.g y - l.floorMetric R.q y)

namespace Ground

variable (h : Ground R T)
include h

theorem width : R.stage.w ≤ s 447 := by price [h.venue.fee]

theorem model_hol (hy : l.Guard T y) : Hol (l.floorMetric R.q) (disc (s 448) y) := by
  cases l
  · exact Hol.const _
  · exact (h.venue.good.reg.hol y (In.ext hy)).mono (hy.af h.width)

variable [Kin.BridgeTheory]

theorem hull (hy : l.Guard T y) : Hull (l.lab T R.Q y) := h.axes.hull_lab h.ok hy

theorem low_lab (hy : l.Guard T y) : Low 0 (R.g 0 (l.lab T R.Q y)).det :=
  h.low (h.hull hy)

theorem Z (hy : l.Guard T y) : ExactPrice 0 (kZ (l.lab T R.Q y)) :=
  (h.axes.mid_lab hy).Z_exact h.ok

theorem low_see (hy : l.Guard T y) : Low 0 (see R T l R.g y).det := by
  rw [see, (h.axes.chart l T).det_inner]
  zprice [h.Z hy, h.low_lab hy]

theorem match_price (hy : l.Guard T y) :
    EE.MatchPrice (s 449) 0 (see R T l R.g y) (l.floorMetric R.q y) := by
  have hc : Price 0 (see R T l R.g y) := by
    rw [see_eq]
    zprice [h.Z hy, h.axes.pullM_price (h.cost (h.hull hy))]
  exact ⟨hc, by zprice [hc, h.trend hy], (h.trend hy).mono (by price [])⟩

theorem low_floor (hy : l.Guard T y) : Low 0 (l.floorMetric R.q y).det := by
  zprice [(h.match_price hy).det.diff, h.low_see hy]

theorem match_disc [ArcTheory] [AxK.Theory] (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    EE.MatchDisc (s 448) y (s 449) 0 (see R T l R.g) (l.floorMetric R.q) :=
  compare h.ok hy hv (Wide.view h.quiet.wide h.ok h.axes hy).1 (h.model_hol hy)
    (fun _ hz _ _ => ⟨(h.match_price hz).right, (h.match_price hz).diff⟩)

theorem div_eq (hy : l.Guard T y) (hb : Ink R T b) :
    EE.Spot.divDen (see R T l R.g) (seeF R T l b) y =
      (l.size T ^ 3 / 8 * kZ (l.lab T R.Q y)) •
        ((C R.Q)⁻¹ *ᵥ divB R.σ.ν R.g b 0 (l.lab T R.Q y)) :=
  (h.axes.chart l T).div_eq (h.quiet.calm hy) (hb.calm hy) (h.Z hy).ne_zero
    (h.low_lab hy).ne_zero 0

theorem div_price {b : Kin.Burden} (hc : R.Compat T v b) (hb : Ink R T b.1)
    (hy : l.Guard T y) :
    Price (v - T.r) ((srad y ^ 2 * l.lever y) •
      EE.Spot.divDen (see R T l R.g) (seeF R T l b.1) y) := by
  have hp := ((h.axes.mid_lab hy).fee_iff h.ok _ _).mp (hc.div 0 _ (h.hull hy))
  rw [h.axes.sx_lab, h.axes.rho_lab, hy.lever_eq h.ok] at hp
  rw [h.div_eq hy hb, smul_smul, ← Matrix.mulVec_smul]
  zprice [h.axes.base.cabin_price.2, hp, h.Z hy]

end Ground

open DrumKit

/-- The drum observation in a chart. -/
def listen (R : Radio) (T : BandSpec) (l : Lens) (W : Roll) (y : KV 4) :=
  W (l.beat T R.G.vertex y) (l.span T y) (unit y)

/-- The relation to the source models after entering the lab through a gauge. -/
structure SignalIn (R : Radio) (T : BandSpec) (v : ℝ) (W : Roll)
    (F : SS.Ten) (f : K → SS.Ten) (b : LabTen) : Prop where
  ink : Ink R T b
  read {l : Lens} {y : KV 4} (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    listen R T l W y =
      pullF R.Q ((rhoDisk (l.lab T R.Q y) ^ 2 / 8) • b 0 (l.lab T R.Q y))
  script : Script T (-2) v W F f

variable {W : Roll} {F : SS.Ten} {f : K → SS.Ten}

namespace SignalIn

variable [Kin.BridgeTheory]
variable (hf : SignalIn R T v W F f b)
include hf

omit [Solo] [Kin.BridgeTheory] in
theorem price (hy : l.Guard T y) (u) :
    Price (v - s 448) (l.model T R.G.vertex F f u y) := by
  have hp := hf.script.price hy R.G.vertex u
  rw [neg_neg, zpow_ofNat] at hp
  zprice [hp, hy.low]

variable (h : Ground R T)
include h

theorem error (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y)
    (u) (hu : Price 0 (y 0 - u)) :
    Price (v + s 457) (seeF R T l b y - l.model T R.G.vertex F f u y) := by
  have he := hf.script.error hy R.G.vertex u hu
  rw [neg_neg, zpow_ofNat] at he
  set g := l.model T R.G.vertex F f u y
  let z := kZ (l.lab T R.Q y)
  have hp : Price (v + s 458) (srad y ^ 2 • (seeF R T l b y - g)) := by
    rw [smul_sub, seeF_shift h.axes, ← hf.read hy hv]
    rw [show z ^ 2 • listen R T l W y - srad y ^ 2 • g =
      z ^ 2 • (listen R T l W y - srad y ^ 2 • g)
        + (z ^ 2 - 1) • srad y ^ 2 • g by rw [smul_sub, sub_smul, one_smul, sub_add_sub_cancel]]
    change Price _ (listen R T l W y - srad y ^ 2 • g) at he
    dsimp only [z, g] at he ⊢
    zprice [he, h.Z hy, (h.axes.mid_lab hy).Z_sq h.ok, hf.price hy u, hy.price]
  zprice [hp, hy.low]

variable [ArcTheory] [AxK.Theory]

theorem match_disc (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    EE.MatchDisc (s 448) y (s 449) (v - s 448) (seeF R T l b)
      (l.model T R.G.vertex F f (y 0)) :=
  compare h.ok hy hv (Wide.view hf.ink.wide h.ok h.axes hy).2 (hf.script.hol hy _ _)
    (fun _ hz hl hu => ⟨hf.price hz _, (hf.error h hz hl _ hu).mono (by price [])⟩)

omit hf h

theorem validate {b : Kin.Burden} (hf : SignalIn R T v W F f b.1) (h : Ground R T)
    (hc : R.Compat T (v + T.r + s 444) b) : Check T R.G.vertex R.q v F f := by
  intro l y hy hv
  have hd := (h.match_disc hy hv).divDen_at (y := y) mem_disc_self
    (h.low_see hy) (h.low_floor hy) (hf.match_disc h hy hv)
  have he := h.div_price hc hf.ink hy
  have he' := (Price.smul (show Price (-(s 448 : ℝ)) (srad y ^ 2 * l.lever y) by
    zprice [hy.price, hy.lever]) hd.diff)
  rw [smul_sub] at he'
  zprice [he, he']

end SignalIn

/-!
## Taking solutions back

There can be a large sweeping term in the output. Of the two
guards, such largeness may only be seen
on the inner guard. This is the debt: not something coming from a
solution in the stationary model which would directly have the
right price and residual. We record its residual separately and
apply the matched disc argument to the remaining part.

The `Layer` includes a variable amount of gain. Initially it's a
little higher, then we'll be able to modify the solution to meet
the exact station requirements (using the quality of the original
match), consuming some of the gain but still enough.
-/

def owing (l : Lens) (d : LabTen) : LabTen :=
  match l with
  | O => 0
  | I => d

def net (l : Lens) (b d : LabTen) : LabTen := b - owing l d

structure Layer (R : Radio) (T : BandSpec) (v G : ℝ) (W : Roll)
    (H : SS.Ten) (h : K → SS.Ten) (b d : LabTen) : Prop where
  lo : (s 450 : ℝ) ≤ G
  hi : G ≤ s 455
  script : Script T 0 (v - s 448) W H h
  read {l : Lens} {y : KV 4} (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    Price (v - s 448 + G)
      (pullM R.Q (net l b d 0 (l.lab T R.Q y)) - listen R T l W y)

open Ext.EE.Spot Playback

def cosm (T : BandSpec) (l : Lens) : K := -3 * l.size T ^ 2

def bill (R : Radio) (T : BandSpec) (l : Lens) (b : LabTen) : Inn :=
  linDensity (cosm T l) (vol (see R T l R.g)) (see R T l R.g) (see R T l b)

def drift (R : Radio) (T : BandSpec) (l : Lens) (w : K → KV 2) (y : KV 4) :=
  match l with
  | O => 0
  | I => tilt R.q (w (tick T R.G.vertex (y 0))) y

structure Debt (R : Radio) (T : BandSpec) (v : ℝ) (w : K → KV 2) (d : LabTen) : Prop where
  wide : Wide R T d
  cabin {y : KV 4} (hy : y ∈ Kin.cabin) : d 0 (I.lab T R.Q y) = 0
  paid {y : KV 4} (hy : I.Guard T y) (hv : I.Lit T R.G.vertex y) :
    Price (v + s 450) (bill R T I d y - drift R T I w y)

variable {d : LabTen} {w : K → KV 2}
variable {G : ℝ} {H : SS.Ten} {h : K → SS.Ten}

omit [Solo] in
theorem see_zero (R T l) : see R T l 0 = 0 := by
  simpa only [sub_self] using see_sub R T l 0 0

theorem Debt.wide_owing (hd : Debt R T v w d) (l) : Wide R T (owing l d) := by
  cases l
  · intro _ _ _
    exact Hol.const _
  · exact hd.wide

theorem Debt.wide_net (hd : Debt R T v w d) (hb : Ink R T b) (l) :
    Wide R T (net l b d) := by
  intro _ _ hy
  exact (hb.wide hy).sub (hd.wide_owing l hy)

theorem Debt.payment [Cal.ZoomTheory] (hd : Debt R T v w d)
    (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    Price (v + s 450) (bill R T l (owing l d) y - drift R T l w y) := by
  cases l
  · rw [owing, bill, see_zero, drift, sub_zero]
    change Price _ (linDensity _ _ _ (fun _ => 0) _)
    rw [(linDensity_linear _ _ _).zero]
    exact Price.zero
  · exact hd.paid hy hv

namespace Layer

variable (hl : Layer R T v G W H h b d)
include hl

omit [Solo] in
theorem price (hy : l.Guard T y) (u) :
    Price (v - s 448) (l.model T R.G.vertex H h u y) := by
  simpa only [neg_zero, zpow_zero, one_smul] using hl.script.price hy R.G.vertex u

variable [Kin.BridgeTheory] (hg : Ground R T)
include hg

theorem error (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y)
    (u) (hu : Price 0 (y 0 - u)) :
    Price (v - s 448 + G) (see R T l (net l b d) y - l.model T R.G.vertex H h u y) := by
  have hm := hg.axes.mid_lab hy
  have he := hl.script.error hy R.G.vertex u hu
  rw [neg_zero, zpow_zero, one_smul] at he
  have he' := (hl.read hy hv).add (he.mono (by price [hl.hi]))
  rw [listen, sub_add_sub_cancel] at he'
  rw [see_eq]
  have eq (a : K) (ha : a ≠ 0) (r s : KMat 4 4) :
      a⁻¹ • r - s = a⁻¹ • ((r - s) - (a - 1) • s) := by
    rw [sub_smul, one_smul, sub_sub_sub_cancel_right, smul_sub, inv_smul_smul₀ ha]
  rw [eq _ (pow_ne_zero _ (hg.Z hy).ne_zero)]
  zprice [hg.Z hy, he', hm.Z_sq hg.ok, hl.price hy u, hl.hi]

theorem add {b' : LabTen}
    (h' : ∀ {l : Lens} {y}, l.Guard T y → l.Lit T R.G.vertex y →
      Price (v - s 448 + s 450) (b' 0 (l.lab T R.Q y))) :
    Layer R T v (s 450) W H h (b + b') d where
  lo := le_rfl
  hi := by price []
  script := hl.script
  read {l y} hy hv := by
    rw [show net l (b + b') d = b' + net l b d by unfold net; abel, Pi.add_apply, Pi.add_apply,
      map_add, add_sub_assoc]
    exact (hg.axes.pullM_price (h' hy hv)).add
      ((hl.read hy hv).mono (by price [hl.lo]))

variable [ArcTheory] [AxK.Theory]

theorem match_disc (hd : Debt R T v w d) (hb : Ink R T b)
    (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    EE.MatchDisc (s 448) y (s 449) (v - s 448) (see R T l (net l b d))
      (l.model T R.G.vertex H h (y 0)) :=
  compare hg.ok hy hv (Wide.view (hd.wide_net hb l) hg.ok hg.axes hy).1 (hl.script.hol hy _ _)
    (fun _ hz hz' hu =>
      ⟨hl.price hz _, (hl.error hg hz hz' _ hu).mono (by price [hl.lo])⟩)

theorem match_bill (hd : Debt R T v w d) (hb : Ink R T b)
    (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y) :
    Price (v - 3 * s 448 + s 449) (bill R T l (net l b d) y -
      chop (l.floorMetric R.q) (l.model T R.G.vertex H h (y 0)) y) := by
  have hc : EE.MatchPrice (s 449) (-2 * s 448) (cosm T l) 0 := by
    unfold cosm
    constructor <;> zprice [l.size_exact T, l.speed_le hg.ok]
  have hm := (hg.match_disc hy hv).linDensity_at mem_disc_self
    (hg.low_see hy) (hg.low_floor hy) hc (hl.match_disc hg hd hb hy hv)
  exact hm.diff.mono (by price [])

end Layer

abbrev Twin (R : Radio) (T' : BandSpec) (v : ℝ) :=
  Duo R.P.p R.stage.w T' v R.q

variable {T' : BandSpec} {D : K} {j k : K → Knob} {J B : Tail}

omit [Solo] in
theorem twin_error [AxK.Theory] (he : Twin R T' v D F f j J B H h k w)
    (hy : l.Guard T y) (hr : l.span T y ≤ 2 * D) :
    Price (v + s 443) (srad y ^ 2 • (
      chop (l.floorMetric R.q) (l.model T R.G.vertex H h (y 0)) y + drift R T l w y -
        l.model T R.G.vertex F f (y 0) y)) := by
  cases l
  · have hf := he.error_outer _ (punct_front T R.G.vertex hy.punct) (by rw [srad_front]; exact hr)
    rw [srad_front, ← chop_front] at hf
    rw [drift, add_zero]
    exact hf
  · exact he.error_inner _ _ (In.ext hy)

variable [Kin.BridgeTheory] [ArcTheory]

omit [Solo] in
theorem Wide.nice (hb : Wide R T b) (ht : T.OK) (hq : Axes R.Q) (hy : l.Guard T y) :
    Cal.niceM (see R T l b) y :=
  Cal.niceM_zoom.mpr ⟨_, (Wide.view hb ht hq hy).1⟩

variable [Cal.ZoomTheory]

theorem Debt.bill_net (hd : Debt R T v w d) (hg : Ground R T)
    (hb : Ink R T b) (hy : l.Guard T y) :
    bill R T l b y = bill R T l (net l b d) y + bill R T l (owing l d) y := by
  rw [net, bill, bill, bill, see_sub]
  symm
  exact (congrArg (· + _) ((linDensity_linear _ _ _).sub
    (Wide.nice hb.wide hg.ok hg.axes hy)
    (Wide.nice (hd.wide_owing l) hg.ok hg.axes hy))).trans (sub_add_cancel ..)

structure Warranty (R : Radio) (T T' : BandSpec) (v G : ℝ) (D : K) (a b : LabTen)
    (W V : Roll) (F : SS.Ten) (f : K → SS.Ten) (j : K → Knob) (J B : Tail)
    (H : SS.Ten) (h : K → SS.Ten) (k : K → Knob) (w : K → KV 2) (d : LabTen) : Prop where
  ground : Ground R T
  source : SignalIn R T v W F f a
  twin : Twin R T' v D F f j J B H h k w
  debt : Debt R T v w d
  layer : Layer R T v G V H h b d
  ink : Ink R T b

namespace Warranty

variable [AxK.Theory] {V : Roll} {a : LabTen}
variable (hf : Warranty R T T' v G D a b W V F f j J B H h k w d)
include hf

theorem bill_error (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y)
    (hr : l.span T y ≤ 2 * D) :
    Price (v + s 443) (srad y ^ 2 • (bill R T l b y - seeF R T l a y)) := by
  rw [hf.debt.bill_net hf.ground hf.ink hy]
  have h₁ := hf.layer.match_bill hf.ground hf.debt hf.ink hy hv
  have h₂ := hf.debt.payment hy hv
  have h₃ := hf.source.error hf.ground hy hv (y 0) (by rw [sub_self]; exact Price.zero)
  have hm := twin_error hf.twin hy hr
  -- sum of the model errors and small transfer errors
  have combine {A B C A' B' C' : KMat 4 4}
      (hm : Price (v + s 443) (srad y ^ 2 • (A' + B' - C')))
      (ha : Price (v - 3 * s 448 + s 449) (A - A'))
      (hb : Price (v + s 450) (B - B'))
      (hc : Price (v + s 457) (C - C')) :
      Price (v + s 443) (srad y ^ 2 • (A + B - C)) := by
    rw [show A + B - C = ((A - A') + (B - B') - (C - C')) + (A' + B' - C') by abel, smul_add]
    zprice [hy.price, hm, ha, hb, hc]
  exact combine hm h₁ h₂ h₃

theorem lab_error (hy : l.Guard T y) (hv : l.Lit T R.G.vertex y)
    (hr : l.span T y ≤ 2 * D) (θ) :
    Price (v + s 443) (rhoDisk (l.lab T R.Q y) ^ 2 •
      ((linRes R.σ.ν R.g b - a) θ (l.lab T R.Q y))) := by
  let hg := hf.ground
  have he : seeF R T l (linRes R.σ.ν R.g b) y = bill R T l b y :=
    (hg.axes.chart l T).linRes_eq (hg.quiet.calm hy) (hf.ink.calm hy) (hg.Z hy).ne_zero
      (hg.low_lab hy).ne_zero
  rw [Pi.sub_apply, Pi.sub_apply, Kin.neutral_linRes (hg.quiet.calm hy) (hf.ink.calm hy)
    (hg.Z hy).ne_zero (hg.low_lab hy).ne_zero θ, hf.source.ink.neutral hy]
  apply (seeF_iff (b := linRes R.σ.ν R.g b - a) hg.ok hg.axes hy).mp
  rw [seeF_sub, Pi.sub_apply, he]
  exact hf.bill_error hy hv hr

theorem sentinel (hx : Out T (T.sx x) ∨ In T (T.sx x))
    (hv : Primary R.G.vertex (x 0)) (hr : T.sx x ≤ 2 * D) (θ) :
    Price (v + s 443) (rhoDisk x ^ 2 • ((linRes R.σ.ν R.g b - a) θ x)) := by
  obtain ⟨l, hl⟩ : ∃ l : Lens, l.zone T (T.sx x) :=
    hx.elim (fun h => ⟨O, h⟩) (fun h => ⟨I, h⟩)
  have hq := hf.ground.axes
  rw [← hq.lab_cab l T x]
  exact hf.lab_error ((hq.guard_cab _ _ _).mpr hl) ((hq.lit_cab ..).mpr hv)
    (by rwa [hq.span_cab]) θ

end Warranty

end

/-!
## Checking at the boundary

The charge prices and the derivative of the brace only need comparisons
on the cabin at the inner scale. We bundle some hypotheses/claims for
these checks here and combine with the bulk checks.
-/

section

open ZoomCalc Wave Wave.Lab AxK Tip Lens Playback DrumKit
open Kin
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Tidy]

variable {R : Radio} {T T' : BandSpec} {v G : ℝ} {u : K} {y : KV 4}

/-- Primary in the inner clock. -/
abbrev Shift (R : Radio) (u : K) := Primary R.G.vertex (ftn * u)

abbrev stampQ (R : Radio) (T : BandSpec) := tick T R.G.vertex

def Dial (R : Radio) (T : BandSpec) (j : K → Knob) (a : Dials) : Prop :=
  ∀ u, Shift R u → a u = j (stampQ R T u)

abbrev WideHere (R : Radio) := Kiosk.Wide Kiosk.cycle R.stage.w

omit [Tidy] [Loom] in
theorem guard_cabin (ht : T.OK) (hy : y ∈ cabin) : I.Guard T y :=
  in_scaled ht hy.1 (by zprice +sign [hy.1, hy.2])

omit [Tidy] in
theorem shift_active (ht : T.OK) {q} (hq : Price (-T.β) q) :
    Shift R (cue T R.G.vertex q) :=
  primary_fast ht (show Price _ (tick T _ (cue T _ _)) by rwa [tick_cue])

variable [Solo]

structure Dock (R : Radio) (T : BandSpec) : Prop extends Ground R T where
  reliable : Reliable R.q Kiosk.cycle R.station
  near : Kiosk.Cost (s 455) (R.station - restPair R.q)

/-- Estimate the brace and charge by freezing at u and applying
the screen comparison lemmas there. The packet band T' may have
larger buffers but uses the same scaling. -/
structure Snap (R : Radio) (v : ℝ) (u : K) (a b : Pair) : Prop where
  brace : Short u v (dBrace R.q R.station a - dBrace R.q (restPair R.q) b)
  time : Price v (timeCharge R.station a u - timeCharge (restPair R.q) b u)
  axis : Price v (axisCharge R.station a u - axisCharge (restPair R.q) b u)

variable {F : SS.Ten} {f : K → SS.Ten} {j : K → Knob}
variable [BraceTheory] [ArcTheory]

theorem Dock.snap (hg : Dock R T) (ht : T'.OK) (hn : T'.N = T.N) (hu : Shift R u)
    (hl : 0 ≤ G) (hr : G ≤ s 455)
    {a : Pair} (ha : WideHere R a) (hd : Dial R T j a.2)
    (hj : Key R.stage.w R.P.p T' v j)
    {m} (hf : Pipe R.stage.w R.P.p burner m F)
    (hp : ∀ y ∈ cabin, Price v (F y))
    (he : ∀ y ∈ cabin, I.Guard T y → I.Lit T R.G.vertex y → Price 0 (y 0 - u) →
      Price (v + G) (a.1 y - F y)) :
    Snap R (v + G - braceFee R.q) u a (F, fun _ => j (stampQ R T u)) := by
  let q := stampQ R T u
  let b : Pair := (F, fun _ => j q)
  have hb : WideHere R b :=
    BraceTheory.wide_station _ hg.venue.good.width hf.reg hf.sta hf.symm (hj.ok q).reg
  have herr : Short u (v + G) (a - b) := by
    refine ⟨fun y hy hz =>
      he y hy (guard_cabin hg.ok hy) (hu.station_stay hz) hz, ?_⟩
    intro t hz n
    change Price _ (Knob.point n (a.2 t) - Knob.point n (j (tick T _ u)))
    rw [hd t (hu.station_stay hz)]
    have h := freeze ht (hj.band n) (fun _ => hj.price _ n) R.G.vertex hz

    simp only [tick, hn] at h
    exact h.mono (by price [hr])
  have hau : Short u v a := by
    constructor
    · intro y hy hz
      have h : Price _ (a.1 y - F y) := herr.bulk y hy hz
      zprice [hl, h, hp y hy]
    · intro t hz n
      change Price _ (Knob.point n (a.2 t))
      rw [hd t (hu.station_stay hz)]
      exact hj.price _ _
  have hc : Short u G (R.station - restPair R.q) :=
    ⟨fun y hy _ => (hg.near.bulk y hy).mono hr, fun _ _ _ => (hg.near.screen _).mono hr⟩
  have op := BraceTheory.ops hg.venue.good.toShape
    (show 0 < Kiosk.cycle from div_pos (by linarith [pi_bounds.left]) (mon_pos _))
  obtain ⟨h₁, h₂, h₃⟩ := (op.lin hg.reliable ha).lip op.rest hb hl hc hau herr
  exact ⟨h₁, h₂, h₃⟩

/-- At the boundary plus bulk. -/
structure HarmonyTest (R : Radio) (T : BandSpec) (v : ℝ) (a : Burden)
    (W : Roll) (F : SS.Ten) (f : K → SS.Ten) (j : K → Knob) : Prop where
  signal : SignalIn R T v W F f a.1
  duet : Duet R.P.p R.stage.w T v (-2) F f
  key : Key R.stage.w R.P.p T v j
  dial : Dial R T j a.2
  wide : WideHere R (innerB ftn R.Q a)
  compat : R.Compat T (v + T.r + s 444) a

omit [Loom] [Tidy] [Solo] [BraceTheory] [ArcTheory] in
theorem flux_off {w : ℝ} (h : ∀ y ∈ extAF w, F y = 0) (g X) :
    Tip.flux g F X 3 = 0 := by
  have hf (n) : F (SS.ring 3 n) = 0 :=
    h _ (.inl (srad_shot 0 (show (0:K) < 3 by norm_num) n).ge)
  simp [Tip.flux, hf]

variable [Kin.BridgeTheory] {a b : Burden} {W V : Roll}

namespace HarmonyTest

variable (hd : HarmonyTest R T v a W F f j) (hg : Dock R T)
include hd hg

theorem charges (q) :
    Price (v + s 444) (Tip.flux R.q.g (f q) (fun _ => dt) 3) ∧
      Price (v + s 444) (Tip.flux R.q.g (f q) axis 3) := by
  by_cases hq : ¬ Price (-T.β) q
  · have h := fun y hy => (hd.duet.inner.band y hy).off hq
    rw [flux_off h, flux_off h]
    exact ⟨Price.zero, Price.zero⟩

  let u := cue T R.G.vertex q
  have hu : Shift R u := shift_active hg.ok (not_not.mp hq)
  have he : tick T R.G.vertex u = q := tick_cue ..
  have hp := hd.duet.inner.pipe q
  have hs : Snap R (v + s 455 - braceFee R.q) u (innerB ftn R.Q a) (f q, fun _ => j q) := by
    rw [show (fun _ : K => j q) = fun _ => j (stampQ R T u) from by rw [stampQ, he]]
    apply hg.snap hg.ok rfl hu (by price []) le_rfl hd.wide hd.dial hd.key hp
    · intro y hy
      have hh := hd.duet.inner.price q y (.inl hy.1)
      rw [neg_neg, zpow_ofNat] at hh
      zprice +sign [hh, hy.1]
    · intro y _ hy hv hu
      rw [← he]
      exact (hd.signal.error hg.toGround hy hv _ hu).mono (by price [])
  have hg' := fun y (hy : srad y = 3) => (hg.venue.good.toric y (.inl hy.ge)).time
  have hp' := fun y (hy : srad y = 3) => hp.sta y (.inl hy.ge)
  obtain ⟨_, h₁, h₂⟩ := hs
  rw [restPair, timeCharge_station hg' hp'] at h₁
  rw [restPair, axisCharge_station hg' hp'] at h₂
  have hw : R.q.width ≤ s 430 := hg.venue.fee
  constructor
  · zprice [h₁, hd.compat.time u, T.N_exact, hw]
  · zprice [h₂, hd.compat.axis u, T.N_exact, hw]

variable [AxK.Theory] [Cal.ZoomTheory] [KmanTheory] [AFTheory] [EarTheory] [SongTheory]

theorem check : Harmony R.stage.w v R.q F f :=
  let hc : Check T R.G.vertex R.q v F f := hd.signal.validate hg.toGround hd.compat
  ⟨fun _ => Check.outer hc hg.ok hd.duet.outer,
    fun q =>
      ⟨Check.inner hc hg.venue hg.ok hd.duet.inner q, (hd.charges hg q).1, (hd.charges hg q).2⟩⟩

end HarmonyTest

/-- Companion check for the output. It uses the layer as supplied. In
particular we can do this before adding a brace correction (to
bound the brace), and again afterwards (to bound the final reply). -/
structure ReplyTest (R : Radio) (T T' : BandSpec) (v G : ℝ) (D : K) (b : Burden)
    (V : Roll) (F : SS.Ten) (f : K → SS.Ten) (j : K → Knob) (J B : Tail)
    (H : SS.Ten) (h : K → SS.Ten) (k : K → Knob) (w : K → KV 2) (d : LabTen) : Prop where
  twin : Twin R T' v D F f j J B H h k w
  debt : Debt R T v w d
  layer : Layer R T v G V H h b.1 d
  dial : Dial R T k b.2
  wide : WideHere R (Kiosk.here R.Q b)

def fixPair (R : Radio) (b : Burden) :=
  dBrace R.q R.station (Kiosk.here R.Q b)

variable {D : K} {J B : Tail} {H : SS.Ten} {h : K → SS.Ten}
variable {k : K → Knob} {w : K → KV 2} {d : LabTen}

omit [Kin.BridgeTheory] [Solo] [BraceTheory] [ArcTheory] in
theorem twin_brace (ht : Twin R T' v D F f j J B H h k w) (q) :
    dBrace R.q (restPair R.q) (h q, fun _ => k q) = (0, fun _ => j q) := by
  change (-wing (clin R.q (h q) (k q)), reply R.q (h q) (k q)) = _
  congr 1
  · funext y
    rw [Pi.neg_apply, wing, ht.clin, Pi.zero_apply, smul_zero, neg_zero]
    rfl
  · funext t
    exact ht.reply q t

namespace ReplyTest

variable (hr : ReplyTest R T T' v G D b V F f j J B H h k w d) (hg : Dock R T)
variable (ht : T'.OK) (hn : T'.N = T.N)
include hr hg ht hn

theorem estimate (hu : Shift R u) :
    Short u (v - s 448 + G - braceFee R.q)
      (fixPair R b - (0, fun _ => j (stampQ R T u))) := by
  rw [← twin_brace hr.twin]
  apply (hg.snap ht hn hu (by price [hr.layer.lo]) hr.layer.hi hr.wide hr.dial hr.twin.knob
    (hr.twin.inner.pipe _) (fun y hy => hr.layer.price (guard_cabin hg.ok hy) u) ?_).brace
  intro y hc hy hv he
  have hf := hr.layer.error hg.toGround hy hv _ he
  rw [see_eq, net, owing, Pi.sub_apply, Pi.sub_apply, hr.debt.cabin hc, sub_zero] at hf
  exact hf

theorem brace (hy : y ∈ cabin) (hu : Shift R (y 0)) :
    Price (v - s 448 + G - braceFee R.q) ((fixPair R b).1 y) := by
  have h : Price _ ((fixPair R b).1 y - 0) :=
    (hr.estimate hg ht hn hu).bulk y hy (by rw [sub_self]; exact Price.zero)
  rwa [sub_zero] at h

theorem reply (hf : Dial R T j a.2) (hu : Shift R u) (n) :
    Price (v + s 443) (readK (R.bare b - a).2 (u,n)) := by
  have hw : R.q.width ≤ s 430 := hg.venue.fee
  change Price _ (Knob.point n ((R.bare b).2 u - a.2 u))
  rw [hf u hu]
  exact ((hr.estimate hg ht hn hu).screen u (by rw [sub_self]; exact Price.zero) n).mono
    (by price [hr.layer.lo, hw])

end ReplyTest

def patch (R : Radio) (b : Burden) : Burden :=
  (unroll R.Q (fixPair R b).1, 0)

variable {x : KV 4}

omit [Kin.BridgeTheory] [BraceTheory] [ArcTheory] in
theorem patch_off (R : Radio) (b : Burden) (hr : 4 * ftn < rhoDisk x) (θ) :
    (patch R b).1 θ x = 0 := by
  rw [rho_eq] at hr
  simp only [patch, unroll, ite_eq_right (show ¬ srad x ≤ 2 * ftn by linarith)]

namespace ReplyTest

variable (hr : ReplyTest R T T' v (s 455) D b V F f j J B H h k w d) (hg : Dock R T)
variable (ht : T'.OK) (hn : T'.N = T.N)
include hr hg ht hn

theorem patch_price (hx : Hull x) (hv : Primary R.G.vertex (x 0)) (θ) :
    Price (v - s 448 + s 450) ((patch R b).1 θ x) := by
  simp only [patch, unroll]
  split
  case isFalse => exact Price.zero
  rename_i hcut
  let y := I.cab T R.Q x
  have hx' : I.lab T R.Q y = x := hg.axes.lab_cab ..
  rw [srad_eq] at hcut
  have hc : y ∈ cabin := (hg.axes.base.cabin_mem x).mpr ⟨hx.1, hcut⟩
  have hp := hr.brace hg ht hn hc ((hg.axes.lit_cab I T ..).mpr hv)
  have hz := hg.toGround.Z (guard_cabin hg.ok hc)
  rw [hx'] at hz
  have hw : R.q.width ≤ s 430 := hg.venue.fee
  change Price _ (kZ x ^ 2 • Axes.pushM R.Q ((fixPair R b).1 y))
  zprice [hz, hg.axes.pushM_price hp, hw]

theorem repair (hw : WideHere R (Kiosk.here R.Q (b + patch R b))) :
    ReplyTest R T T' v (s 450) D (b + patch R b) V F f j J B H h k w d where
  twin := hr.twin
  debt := hr.debt
  layer := hr.layer.add hg.toGround (fun hy hv =>
    hr.patch_price hg ht hn (hg.toGround.hull hy) ((hg.axes.prim_lab ..).mpr hv) _)
  dial := by
    rw [show (b + patch R b).2 = b.2 from add_zero _]
    exact hr.dial
  wide := hw

end ReplyTest

end

/-!
## Basis changes and tail warranty

The tail comparison does not itself require any operator analysis: it
uses the layer comparison on the outer sentinel. Here it's convenient
to use a direct comparison with the drum on this region (i.e. leave out
the conformal weight and avoid using that it is so close to one). We
also do the necessary conversions of the tail under the cabin basis
change.
-/

open ZoomCalc Wave Wave.Lab AxK Tip Lens Axes
open scoped Matrix
variable [Request] [Design] [Block]

section

def bank (t : K) (M : KMat 3 3) : KMat 4 4 :=
  Matrix.of (Fin.cons (ktx t 0) (fun i => ktx 0 (M i)))

variable (s t : K) (M N : KMat 3 3)

@[local simp] theorem row0 (i) : bank t M 0 i = ktx t 0 i := by simp [bank]
@[local simp] theorem rows (i j) : bank t M (Fin.succ i) j = ktx 0 (M i) j := by simp [bank]

theorem bank_mul : bank s M * bank t N = bank (s * t) (M * N) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

theorem bank_T : (bank t M)ᵀ = bank t Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem bank_smul : s • bank t M = bank (s * t) (s • M) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem bank_add : bank s M + bank t N = bank (s + t) (M + N) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp

theorem shore_eq : shore M = bank 0 M := by
  have e : ktx 0 (0 : KV 3) = 0 := funext fun i => by cases i using Fin.cases <;> simp
  rw [bank, e]
  rfl

theorem keta_eq : keta 4 = bank (-1) 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [keta, Matrix.diagonal_apply, Matrix.one_apply]
  exact (Fin.succ_ne_zero _).symm

theorem bg_eq (x) : kBg x = bank (-1) ((kZ x + 1) ^ 2 • 1) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [kBg, Matrix.diagonal_apply, Matrix.one_apply, kZ]
  exact (Fin.succ_ne_zero _).symm

theorem bank_price {t M} {v : ℝ} (ht : Price v t) (hm : Price v M) :
    Price v (bank t M) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [row0, rows, ktx_zero, ktx_succ, Pi.zero_apply]
  exacts [ht, Price.zero, Price.zero, hm _ _]

theorem dt_eq_ : dt = ktx 1 0 := by ext i; fin_cases i <;> rfl

theorem C_eq : C M = bank 1 ((2 : K)⁻¹ • M) := by
  rw [C, Kin.cabinMat, dt_eq_]
  rfl

theorem bank_pm : bank s M * parityM = parityM * bank s M := by
  rw [parityM, keta_eq, mul_neg, neg_mul, bank_mul, bank_mul, mul_one, one_mul,
    mul_comm s]

theorem bank_flip (X) :
    twist (bank s M) (parityM * X * parityM) = parityM * twist (bank s M) X * parityM := by
  simp only [twist_eq, bank_T, mul_assoc]
  rw [bank_pm, ← mul_assoc, bank_pm, mul_assoc]

end

namespace Axes

variable {Q : KMat 3 3} (h : Axes Q)
include h

theorem bg_eq' (x) :
    pullM Q (kBg x) = bank (-1) (((kZ x + 1) / 2) ^ 2 • 1) := by
  rw [pullM, C_eq, twist_eq, Matrix.transpose_transpose, bg_eq, bank_T, bank_mul, bank_mul,
    Matrix.transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, h.ortho, smul_smul]
  congr 2
  ring

theorem bg_price {T : BandSpec} {x} (ht : T.OK) (hx : Mid T (T.sx x)) :
    Price (s 459) (pullM Q (kBg x) - keta 4) := by
  let a := (kZ x + 1) / 2
  have he : Price (s 459) (a ^ 2 - 1) := by
    rw [show a ^ 2 - 1 = (kZ x - 1) * (kZ x + 3) / 4 by dsimp [a]; ring]
    zprice [hx.Z_exact ht, hx.Z_sub ht]
  have eq : bank (-1) (a ^ 2 • 1) - bank (-1) 1 = bank 0 ((a ^ 2 - 1) • 1) := by
    rw [sub_eq_iff_eq_add, bank_add, zero_add, sub_smul, one_smul, sub_add_cancel]
  rw [h.bg_eq', keta_eq, eq]
  apply bank_price Price.zero
  zprice [he]

variable [Loom] [Kin.BridgeTheory]

theorem inv_eq : (C Q)⁻¹ = bank 1 ((2 : K) • Qᵀ) := by
  rw [C, h.base.cabin_inv, dt_eq_]; rfl

theorem pushM_flip (X) : pushM Q (parityM * X * parityM) =
    parityM * pushM Q X * parityM := by
  rw [pushM, h.inv_eq, bank_T, bank_flip]

theorem pullF_flip (X) : pullF Q (parityM * X * parityM) =
    parityM * pullF Q X * parityM := by
  rw [pullF, h.inv_eq, bank_flip]

theorem pushM_shore (A) :
    pushM Q (shore A) = (4 : K) • shore (twist Q A) := by
  rw [pushM, h.inv_eq, twist_eq, Matrix.transpose_transpose, shore_eq, bank_T,
    bank_mul, bank_mul, Matrix.transpose_smul, Matrix.transpose_transpose, shore_eq,
    bank_smul, twist_eq, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num

end Axes

theorem shore_add (A B) : shore (A + B) = shore A + shore B := by
  simp only [shore_eq, bank_add, add_zero]

theorem shore_smul (a : K) (A) : shore (a • A) = a • shore A := by
  simp only [shore_eq, bank_smul, mul_zero]

/-- Tail in axes Q with scale a. -/
def warp (Q : KMat 3 3) (a : K) (B : Tail) : Tail :=
  fun q n => a • twist Qᵀ (B q (Steer.steer Q n))

def enter (Q : KMat 3 3) (T : BandSpec) := warp Q T.N
def leave (Q : KMat 3 3) (T : BandSpec) := warp Qᵀ T.N⁻¹

variable {Q : KMat 3 3} {T : BandSpec}

theorem leave_sub (Q T) (J B : Tail) :
    leave Q T (J - B) = leave Q T J - leave Q T B := by
  funext q n
  simp only [leave, warp, Pi.sub_apply, map_sub, smul_sub]

theorem leave_enter (hq : Axes Q) (T) (B) : leave Q T (enter Q T B) = B := by
  funext q n
  rw [leave, warp, enter, warp, Steer.redo hq.ortho, map_smul, inv_smul_smul₀ T.N_ne,
    twist_cancel (Steer.ortho_t hq.ortho)]

variable {p v : ℝ} {B : Tail}

section

variable [KmanTheory]

theorem warp_ringing (ho : Qᵀ * Q = 1) (hq : Price 0 Q) {a : K} {δ}
    (ha : Price δ a) (h : Ringing p T v B) {v'} (hv : v' ≤ δ + v) :
    Ringing p T v' (warp Q a B) where
  even q n := by simp only [warp, Steer.neg ho, h.even]
  symm q n := (twist_symm _ (h.symm q _)).smul _
  normal q n := by
    rw [warp, twist_eq, Matrix.transpose_transpose, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Steer.val ho, ← Matrix.mulVec_mulVec,
      h.normal, Matrix.mulVec_zero, smul_zero]
  trace q n := by
    rw [warp, Matrix.trace_smul, twist_eq, Matrix.trace_mul_cycle, Steer.ortho_t ho,
      one_mul, h.trace, smul_zero]
  lifts := (LiftsOn.const _).smul ((h.lifts.comp
    (.pair (.fst .id) ((Steer.lifts ho).comp (.snd .id) (fun _ _ => trivial)))
    (fun _ _ => trivial)).linear (twist Qᵀ))
  angle q n :=
    (Hol.const _).smul
      (((h.angle q _).comp (Steer.hol ho) (Steer.ball ho n)).linear (twist Qᵀ))
  band n := ((h.band _).linear (twist Qᵀ)).const_smul _
  price q n :=
    (ha.smul (twist_price (price_transpose hq) (h.price q _))).mono hv

variable [Loom] [Kin.BridgeTheory]

theorem enter_ringing (hq : Axes Q)
    (h : Ringing p T (v + T.r - s 441) B) :
    Ringing p T (v - s 441) (enter Q T B) :=
  warp_ringing hq.ortho hq.base.axes_price T.N_exact.price h (by price [])

theorem leave_ringing (hq : Axes Q)
    (h : Ringing p T (v - s 438) B) :
    Ringing p T (v + T.r - s 438) (leave Q T B) :=
  warp_ringing (Steer.ortho_t hq.ortho) (price_transpose hq.base.axes_price)
    T.N_exact.low.inv h (by price [])

end

variable [Loom] [Tidy] [Kin.BridgeTheory]

/-- The primary expression for the metric from the drum alone
(no tilt, no surgery). -/
def baseTone (R : Radio) (T : BandSpec) (V : DrumKit.Roll) (x : KV 4) :=
  pushM R.Q (V (T.N * (x 0 - R.G.vertex)) (T.sx x) (Steer.steer R.Qᵀ (dirAt x)))

variable {R : Radio}

theorem tone_chart (hq : Axes R.Q) (V) {l : Lens} {y} (hy : l.Guard T y) :
    pullM R.Q (baseTone R T V (l.lab T R.Q y)) = listen R T l V y := by
  rw [baseTone, hq.pullM_pushM, hq.beat_lab, hq.sx_lab, hq.dir_lab hy, Steer.undo hq.ortho,
    listen]

def OuterRead (R : Radio) (T : BandSpec) (v : ℝ) (V : DrumKit.Roll) (b : LabTen) : Prop :=
  ∀ θ x, Out T (T.sx x) → |x 0 - R.G.vertex| ≤ 2 →
    Price (v + s 450) (b θ x - baseTone R T V x)

variable {T' : BandSpec} {d : ℝ}
variable {V : DrumKit.Roll} {F H : SS.Ten} {f h : K → SS.Ten}
variable {j k : K → Knob} {J : Tail} {w : K → KV 2} {b : LabTen}

theorem tail (hq : Axes R.Q) (hs : Step T T' d)
    (ht : Twin R T' v (mon (-d)) F f j J (enter R.Q T B) H h k w)
    (hl : Link T' 0 (v - s 448) V H h) (hb : OuterRead R T v V b)
    (θ t) (hv : |t - R.G.vertex| ≤ 2)
    (r) (hr : r ∈ Set.Icc (mon (-d)) (2 * mon (-d))) (n : KS2) :
    let τ := T.N * (t - R.G.vertex)
    Price (v + T.r + s 442) ((r / T.N) • b θ (here T t r n) -
      (4 : K) • shore (B (τ + r) n + (leave R.Q T J - B) (τ - r) n)) := by
  intro τ
  let m := Steer.steer R.Qᵀ n
  let E := enter R.Q T B
  let M := shore (E (τ+r) m + (J-E) (τ-r) m)
  let y := shot τ r m
  have ho := hs.out hr
  have he : Price (v + s 443) (r • V τ r m - M) := by
    have hh := hl.outer (shot τ r m) (by rw [srad_shot _ ho.pos]; exact ho.step hs)
    rw [time_shot, srad_shot _ ho.pos, unit_shot _ ho.pos, neg_zero, zpow_zero, one_smul] at hh
    have hh' := (ho.small.smul hh).mono (q := v + s 443) (by price [])
    rw [smul_sub] at hh'
    change Price _ (r • V τ r m - r • H y) at hh'
    have hh'' : Price (v + s 443) (r • H y - M) := ht.tail τ r hr m
    simpa only [sub_add_sub_cancel] using hh'.add hh''

  have hx := hb θ (here T t r n)
    (by rwa [sx_here T ho.pos]) (by rwa [time_here])
  rw [baseTone, time_here, sx_here T ho.pos, dir_here T ho.pos] at hx
  change Price _ (_ - pushM R.Q (V τ r m)) at hx
  have ha := ((ho.small.smul hx).mono (q := v + s 443) (by price [])).add (hq.pushM_price he)
  rw [smul_sub, map_sub, map_smul, sub_add_sub_cancel] at ha
  have eq :
      T.N⁻¹ • pushM R.Q M =
        (4 : K) • shore (B (τ + r) n + (leave R.Q T J - B) (τ - r) n) := by
    calc
      _ = (4 : K) • shore
          (leave R.Q T E (τ+r) n + leave R.Q T (J-E) (τ-r) n) := by
        dsimp only [M]
        rw [hq.pushM_shore, smul_comm T.N⁻¹, ← shore_smul, map_add, smul_add]
        simp only [leave, warp, Matrix.transpose_transpose, m]
      _ = _ := by rw [leave_sub, show leave R.Q T E = B from leave_enter hq T B]
  rw [← eq, div_eq_inv_mul, mul_smul, ← smul_sub]
  zprice [ha, T.N_exact]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Turbo
