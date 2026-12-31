module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PlateFacts

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Incidence
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.LocalizedIterationEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules

/-!
# Rectification

Calculation of low temporal flux in the bore, and pilots for
the velocity on the inner edge, from the graph tests.

`Graph.Tested.formula`: conversion from graph to flat flux picks up
the derivative of the radial integral; it is here that `incidence`
enters. `Graph.Tested.v_low`: graph velocity uses the *converted*
flux and then also the first radial Taylor term. In particular it
picks up both a beat from conversion (flat velocity of `ballast`)
and one from radial evaluation.

For the response to targeting, and the velocity tracks and spectrum
on the reference, see `TransferLaw` in `Delivery`, proved at the end
of this file.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField
open scoped FastPack

section

variable [Scale]

/-! ## Restriction and estimates for flat bore wall operators -/

section

open Packet ExteriorPotential Set

variable {w : Width} {f g : Skt} {i : Label} {R : Set (𝓡 × 𝓡)} {a : ℝ}

lemma uniform (h : ‖f‖ ≤ a) : WOver f 1 R (.const a) :=
  WOver.one_iff.mpr (.of_norm h)

variable [Vacuum]

/-- Added flat velocity. -/
def value (d : Dir) (f : Skt) : Skt :=
  flatVel .inner f d

lemma value_sub (d) (f g : Skt) : value d (f - g) = value d f - value d g :=
  congrFun (Scope.flat_sub .inner f g) d

variable [WSharpAPI]

lemma value_over [PatchSet R] (hf : Macro w f) (h : Over f R (.const a)) (d) :
    Over (value d f) R (.const a) :=
  (wover_flatVel hf (WOver.one_iff.mpr h) d).plain

lemma value_norm (hf : Macro w f) (d) : ‖value d f‖ ≤ ‖f‖ :=
  (value_over hf (.of_norm le_rfl) d).norm_const

lemma value_error (hf : Macro w f) (hg : Macro w g) (h : ‖f - g‖ ≤ a) (d) :
    ‖value d f - value d g‖ ≤ a := by
  rw [← value_sub]
  exact (value_norm (hf.sub hg) d).trans h

lemma pot_zero (hf : Macro w f) (h : f i = 0) : flatPot .inner f i = 0 := by
  apply norm_le_zero_iff.mp
  refine TrigonometricField.norm_le fun x hx => flat_local_le hf hx.1 fun u _ => ?_
  rw [h, TrigonometricField.zero_apply, norm_zero]

lemma On.pot {p : Label → Prop} (hp : On p f) (hf : Macro w f) :
    On p (flatPot .inner f) :=
  fun _ hi => pot_zero hf (hp _ hi)

lemma band_pot (p) (hf : Macro w f) :
    band p (flatPot .inner f) = flatPot .inner (band p f) := by
  have hb : Macro w (band p f) := hf.part p
  refine Pack.ext fun i => ?_
  by_cases hi : p i
  · rw [band_pos _ _ hi, ← sub_eq_zero, ← Pack.sub_apply, ← map_sub]
    exact pot_zero (hf.sub hb) (by rw [Pack.sub_apply, band_pos _ _ hi, sub_self])
  · rw [band_neg _ _ hi]
    exact (pot_zero hb (band_neg p f hi)).symm

lemma band_value (p) (hf : Macro w f) (d) :
    band p (value d f) = value d (band p f) := by
  unfold value
  cases d
  · rw [flatVel_z, band_gz, band_pot p hf]; rfl
  · rw [flatVel_a, band_da, band_pot p hf]; rfl
  · exact (red_part p f).symm

lemma norm_band_value (p) (hf : Macro w f) (d) :
    ‖band p (value d f)‖ ≤ ‖band p f‖ := by
  rw [band_value p hf]
  exact value_norm (hf.part p) d

/-! ## First radial Taylor coefficient -/

abbrev Along (d : Dir) := d = .z ∨ d = .a

/-- Insert axial component, setting other components to zero. -/
def axial {E : Type*} [Zero E] (d : Dir) (e : E) :=
  if d = .z then e else 0

def slope (d : Dir) (f : Skt) : Skt :=
  ExteriorPotential.coeff .inner f 1 d

variable {d : Dir}

omit [WSharpAPI] in
section

lemma slope_z (f) : slope .z f = dz (value .w f) := by
  simp [slope, ExteriorPotential.coeff_succ, taylorStep, value]

lemma slope_a (f) : slope .a f = da f - (2 : 𝓡) • value .a f := by
  simp [slope, ExteriorPotential.coeff_succ, taylorStep, value, da_red, two_mul, two_smul]

lemma slope_sub (hd : Along d) (f g : Skt) : slope d (f - g) = slope d f - slope d g := by
  rcases hd with rfl | rfl
  · rw [slope_z, slope_z, slope_z, value_sub, map_sub]
  · rw [slope_a, slope_a, slope_a, value_sub, map_sub, smul_sub, sub_sub_sub_comm]

end

lemma band_slope (p) (hf : Macro w f) (hd : Along d) :
    band p (slope d f) = slope d (band p f) := by
  rcases hd with rfl | rfl
  · rw [slope_z, slope_z, ← band_value p hf]
    exact (pd_part _ p _).symm
  · rw [slope_a, slope_a, map_sub, map_smul, band_da, band_value p hf]

lemma slope_bound (hf : Macro w f) (h : ‖f‖ ≤ a) (hd : Along d) :
    ‖slope d f‖ ≤ ‖K‖ * a := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rcases hd with rfl | rfl
  · rw [slope_z]
    exact (dz_bound _).trans (mul_le_mul_of_nonneg_left (value_norm hf .w) (norm_nonneg _))
  · rw [slope_a]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by tfast))
    refine um_sub (da_bound _) ?_
    rw [norm_smul, norm_ofNat_col, one_mul]
    exact value_norm hf _

lemma slope_error (hf : Macro w f) (hg : Macro w g) (h : ‖f - g‖ ≤ a) (hd : Along d) :
    ‖slope d f - slope d g‖ ≤ ‖K‖ * a := by
  rw [← slope_sub hd]
  exact slope_bound (hf.sub hg) h hd

lemma band_slope_bound (p) (hf : Macro w f) (h : ‖band p f‖ ≤ a) (hd : Along d) :
    ‖band p (slope d f)‖ ≤ ‖K‖ * a := by
  rw [band_slope p hf hd]
  exact slope_bound (hf.part p) h hd

end

/-! ## Flat potential symbols for the plate and its low flux -/

section

open ExteriorPotential Packet

/-- Frozen axial flat velocity coefficient on mean plate mode. -/
def turn : 𝓡 := -(kd / Flat.imp 0 kd)

lemma plate_symbol {i} (hi : PlatePair i) :
    Label.cr i * frozen i = turn := by
  have he : Flat.imp 0 kd * Flat.wallSym .inner 1 0 (Label.k i) = -kd ^ 2 := by
    have h := Flat.imp_mul_wallSym 0 (Label.k i) 1
    rw [ite_eq_left rfl] at h
    rcases hi with rfl | rfl
    · simpa only [Label.k_plate] using h
    · rw [map_neg, Label.k_plate] at h ⊢
      rwa [show Flat.imp 0 (-kd) = Flat.imp 0 kd by simpa using Flat.imp_symm 0 kd, neg_sq] at h
  have hm : Flat.imp 0 kd ≠ 0 := (Flat.imp_pos _ (by tfast)).ne'
  rw [frozen, hi.cr, hi.axis, ← map_inv₀, ← map_pow, ← map_mul, ← map_mul]
  congr 1
  rw [mul_comm, ← eq_div_iff_mul_eq hm] at he
  rw [turn, he, inv_pow, neg_div, mul_neg, ← mul_div_assoc, inv_mul_cancel₀ (by tfast),
    mul_neg, ← mul_div_assoc, mul_one]

section Freeze

variable [Vacuum] [WSharpAPI] {p : Label → Prop} {f : Skt}
  (hf : On p f) (hm : Macro .narrow f) (ha : ∀ i, p i → Label.m i = 0)
include hf hm ha

lemma value_a : value .a f = 0 := by
  refine Pack.ext fun i => ?_
  by_cases hi : p i
  · exact da_apply_zero _ (ha i hi)
  rw [value, flatVel_a, da_apply, hf.pot hm i hi, smul_zero]
  rfl

lemma value_z [FrozenAPI] {q : 𝓡}
    (hc : ∀ i, p i → ‖Label.cr i‖ ≤ ‖kd‖)
    (hs : ∀ i, p i → Label.cr i * frozen i = q)
    (hz : ∀ i, p i → ZR ‖L‖⁻¹ (TrigonometricField.zenv .narrow i (f i))) :
    ‖value .z f - q • f‖ ≤ ‖kd‖ * (‖L‖⁻¹ * ‖f‖) := by
  rw [value, flatVel_z]
  refine Pack.norm_le fun i => ?_
  by_cases hi : p i
  case neg =>
    rw [Pack.sub_apply, (hf.pot hm).gz i hi, (hf.smul q) i hi, sub_self, norm_zero]
    positivity
  rw [Pack.sub_apply, gz_apply, ite_eq_left (ha i hi), Pack.smul_apply, ← algebraMap_smul 𝓒 q,
    ← hs i hi, mul_smul, ← smul_sub, norm_smul]
  refine mul_le_mul (hc i hi) ((flatPot_frozen (by tfast) (by tfast) (hz i hi)).trans ?_)
    (norm_nonneg _) (norm_nonneg _)
  exact mul_le_mul (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left ..))))
    (Pack.norm_apply_le ..) (norm_nonneg _) (by positivity)

end Freeze

variable [Capacity] [Backdrop]

section plateHigh
variable [Vacuum] [WSharpAPI]

lemma plateHigh_a : value .a plateHigh = 0 :=
  value_a plateHigh_pair plateHigh_good.macro fun _ => PlatePair.axis

lemma plateHigh_z [FrozenAPI] :
    ‖value .z plateHigh - weight • height‖ ≤ ‖Ad‖ * ‖kd‖ ^ 2 / ‖L‖ := by
  have h : turn • plateHigh = weight • height := by
    rw [plateHigh, smul_smul, turn, weight]
    congr 1
    ring
  rw [← h]
  refine (value_z plateHigh_pair plateHigh_good.macro (fun _ => PlatePair.axis)
    (fun _ hi => by rw [hi.cr, norm_algebraMap, norm_one, mul_one])
    (fun _ => plate_symbol) (fun i _ => plateHigh_rate i)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left plateHigh_size (by tfast)) (by tfast)).trans ?_
  tfast

/-- First radial coefficient on leading high flux. -/
lemma plateHigh_slope {d} (hd : Along d) :
    ‖slope d plateHigh - axial d ((2 * kd ^ 2) • height)‖ ≤ ‖A‖ := by
  rcases hd with rfl | rfl
  · rw [slope_z]
    exact plateHigh_dz.trans (by tfast)
  · change ‖slope .a plateHigh - 0‖ ≤ _
    rw [slope_a, plateHigh_a, plateHigh_pair.da, smul_zero, sub_zero, sub_zero, norm_zero]
    tfast

end plateHigh

/-- Leading low plate flux contribution (in actual units). -/
def ballast : Skt := (U / 2) • dc (depth ^ 2)

lemma ballast_macro : Macro .narrow ballast := by
  rw [ballast, sq]
  exact (depth_shape.rates.mul depth_shape.rates).dc.smul _

variable [Vacuum] [WSharpAPI] [FrozenAPI]

lemma ballast_value {d} (hd : Along d) :
    ‖value d ballast - axial d (-(U • dc (depth ^ 2)))‖ ≤ pilotErr * ‖U‖ := by
  have h : On (· = 0) ballast := (On.dc (p := (· = 0)) rfl _).smul _
  have ha : ∀ i, i = 0 → Label.m i = 0 := by rintro _ rfl; simp
  rcases hd with rfl | rfl
  case inr =>
    rw [value_a h ballast_macro ha]
    change ‖(0 : Skt) - 0‖ ≤ _
    rw [sub_zero, norm_zero]
    tfast
  have he : (-2 : 𝓡) • ballast = axial .z (-(U • dc (depth ^ 2))) := by
    rw [ballast, neg_smul, smul_smul, mul_div_cancel₀ _ (by norm_num)]
    rfl
  rw [← he]
  refine (value_z h ballast_macro ha ?_ ?_ ?_).trans ?_
  · rintro _ rfl; rw [Label.cr_zero, norm_one]; tfast
  · rintro _ rfl; rw [Label.cr_zero, frozen_zero, one_mul, map_neg, map_ofNat]
  · rintro _ rfl
    rw [TrigonometricField.zenv_zero, ballast, Pack.smul_apply, dc_apply, sq]
    exact rate_smul (depth_shape.rate.mul depth_shape.rate) _
  · have hb : ‖ballast‖ ≤ ‖U‖ := by
      rw [ballast]
      spend2 [depth_shape.size, fun v => EstimatePropagation.via (norm_dc v).le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by tfast))
      (by tfast)).trans (by tfast)

end

/-! ## Global expansion of converted flux -/

section

open ExteriorPotential Packet Set

namespace Graph.Tested
variable [Capacity] [Backdrop] [Vacuum] {r : Graph} {w : Width} (hr : r.Tested w)
include hr

lemma macro_surface : Macro w r.surface := by
  rw [show r.surface = r.y + half by rw [Graph.y, sub_add_cancel]]
  exact hr.good_y.macro.add (Macro.one.csmul _)

section
variable [API]

lemma g_good : Good w r.g := by
  refine (all_good hr.valid hr.macro_surface ?_ hr.good_f).cvt _
  rw [show r.surface = r.y + half by rw [Graph.y, sub_add_cancel], star_add, hr.good_y.real]
  simp [half]

lemma g_norm : ‖r.g‖ ≤ coarse := (norm_cvt_le _ hr.valid _).trans hr.norm_f

end

variable [WSharpAPI]

lemma bounds {R : Set (𝓡 × 𝓡)} [PatchSet R] {a : ℝ} (ha : 0 ≤ a)
    (hf : WOver r.f 1 R (.const a)) : WSharpBounds 1 R r.surface r.f coarse a :=
  wsharp hr.valid hr.macro_surface hr.good_f.macro
    (by tfast) (by tfast) ha (uniform hr.norm_y) hf

lemma bounds_all : WSharpBounds 1 univ r.surface r.f coarse coarse :=
  hr.bounds (by tfast) (uniform hr.norm_f)

lemma g_sub : ‖r.g - r.f‖ ≤ Real.exp (-0.68) :=
  hr.bounds_all.cvt_sub.norm.trans (by tfast)

lemma integral (d) :
    ‖intVel .inner r.surface r.f d - r.y * value d r.f‖ ≤ Real.exp (-1.05) :=
  (hr.bounds_all.intVel_sub d).norm_const.trans (by tfast)

lemma g_tail {i x} (hi : Label.isK i) (hx : x ∈ slab.dom)
    (hz : Real.exp (0.1 * Ex.b) < ‖x.2‖) : ‖r.g i x‖ ≤ kTail := by
  refine um_pass ?_ (hr.f_tail hi hx hz)
  exact (norm_at_le (r.g - r.f) i x).trans (hr.g_sub.trans (by tfast))

lemma band_g_sub (p) : ‖band p r.g - band p r.f‖ ≤ Real.exp (-0.68) := by
  rw [← map_sub]
  exact (norm_band ..).trans hr.g_sub

lemma v_norm (d) : ‖r.v d‖ ≤ coarse := (hr.bounds_all.vel d).norm_const

lemma v_flat (d) : ‖r.v d - value d r.f‖ ≤ Real.exp (-0.68) :=
  (hr.bounds_all.vel_sub d).norm_const.trans (by tfast)

lemma v_taylor (d) : ‖r.v d - value d r.g - r.y * slope d r.f‖ ≤ pilotErr * ‖U‖ :=
  (hr.bounds_all.vel_error d).norm_const.trans (by tfast)

lemma g_k : ‖kPart r.g‖ ≤ ‖A‖ * ‖J‖ :=
  um_pass ((hr.band_g_sub _).trans (by tfast)) hr.kF

lemma g_d : ‖dPart r.g - plateHigh‖ ≤ fuzz :=
  um_trans ((hr.band_g_sub _).trans (by tfast)) hr.dF

/-! ## Low converted flux -/

variable [FrozenAPI]

lemma d_value {d} (hd : Along d) :
    ‖dPart (value d r.f) - axial d (weight • height)‖ ≤ fuzz := by
  rw [band_value _ hr.good_f.macro]
  refine um_via (value d plateHigh) ?_ ?_
  · exact value_error (hr.good_f.macro.part _) plateHigh_good.macro.widen hr.dF d
  · rcases hd with rfl | rfl
    · exact plateHigh_z.trans (by tfast)
    · rw [plateHigh_a]
      change ‖(0 : Skt) - 0‖ ≤ _
      rw [sub_zero, norm_zero]
      tfast

lemma sight : Sight r where
  lowX := (norm_band_value _ hr.good_f.macro .z).trans hr.lowF
  lowA := (norm_band_value _ hr.good_f.macro .a).trans hr.lowF
  dX := hr.d_value (.inl rfl)
  dA := by
    rw [← sub_zero (dPart r.va)]
    exact hr.d_value (.inr rfl)

variable [API]

/-- Rectification formula. -/
lemma formula : Formula (r.g - r.f) (wing r.p) r.b := by
  have hm := all_macro hr.valid hr.macro_surface hr.good_f.macro
  refine hr.incidence hr.sight _ _ (hm.intVel .inner .z) (hr.integral .z) (hr.integral .a) ?_
  rw [g, cvt_eq _ hr.valid, add_assoc, add_sub_cancel_left]

lemma ballast_error : ‖lowPart (r.g - r.f) - ballast‖ ≤ pilotErr * ‖U‖ :=
  hr.formula.coarse hr.primary.flank hr.primary.box

/-! ## Velocity on the graph -/

variable {d : Dir}

omit [API] in
lemma v_high (hd : Along d) :
    ‖highPart (r.v d) - axial d (weight • height)‖ ≤ pilotErr * ‖Ad‖ := by
  refine um_via (highPart (value d r.f)) ?_ ?_
  · rw [← map_sub]
    exact (norm_band ..).trans ((hr.v_flat d).trans (by tfast))
  · rw [split_high, add_sub_right_comm]
    exact um_add ((hr.d_value hd).trans (by tfast))
      ((norm_band_value _ hr.good_f.macro d).trans (hr.kF.trans (by tfast)))

omit [FrozenAPI] [API] in
lemma slope_low (hd : Along d) :
    ‖lowPart (r.y * slope d r.f) - lowPart (height * axial d ((2 * kd ^ 2) • height))‖ ≤
      pilotErr * ‖U‖ := by
  apply hr.radial
  · rw [axial]
    split <;> spend2 [height_size]
  · exact (band_slope_bound _ hr.good_f.macro hr.lowF hd).trans (by tfast)
  · rw [band_slope _ hr.good_f.macro hd]
    refine um_trans ?_ (plateHigh_slope hd)
    exact (slope_error (hr.good_f.macro.part _) plateHigh_good.macro.widen hr.dF hd).trans
      (by tfast)
  · exact band_slope_bound _ hr.good_f.macro hr.kF hd

lemma value_low (hd : Along d) :
    ‖lowPart (value d (r.g - r.f)) - axial d (-(U • dc (depth ^ 2)))‖ ≤ pilotErr * ‖U‖ := by
  have h := hr.g_good.macro.sub hr.good_f.macro
  rw [band_value _ h]
  exact um_trans (value_error (h.part _) ballast_macro.widen hr.ballast_error d) (ballast_value hd)

lemma v_low (hd : Along d) :
    ‖lowPart (r.v d - value d r.f) - dc (axial d (waveLow depth))‖ ≤ pilotErr * ‖U‖ := by
  have eq : r.v d - value d r.f =
      (r.v d - value d r.g - r.y * slope d r.f) + (r.y * slope d r.f + value d (r.g - r.f)) := by
    rw [value_sub, ← add_assoc, sub_add_cancel, sub_add_sub_cancel]
  have beat : lowPart (height * axial d ((2 * kd ^ 2) • height)) + axial d (-(U • dc (depth ^ 2))) =
      dc (axial d (waveLow depth)) := by
    rw [axial, axial, axial]
    split
    · exact beat_radial
    · rw [mul_zero, map_zero, add_zero, dc_zero]
  rw [eq, map_add, map_add, ← beat, add_sub_assoc, add_sub_add_comm]
  refine um_add ((norm_band ..).trans (hr.v_taylor d)) ?_
  exact um_add (hr.slope_low hd) (hr.value_low hd)

end Graph.Tested

end

/-! ## Distant wake allowance -/

section

open ExteriorPotential Packet Set

variable {x : 𝓡 × 𝓡} {z : 𝓡} {f : Skt}

namespace Distance

/-- Allowed size of low graph flux. -/
def allot (z : 𝓡) :=
  if ‖z‖ ≤ Real.exp 0.2 then Real.exp (-1.1) else Real.exp (-1.1) / zRate .narrow z

lemma nn : 0 ≤ allot z := by
  have h := zRate_pos .narrow z
  rw [allot]; split <;> positivity

lemma bound : allot z ≤ Real.exp (-1.1) / zRate .narrow z := by
  rw [allot]
  split
  · exact le_div_self (by tfast) (zRate_pos ..) ((zRate_le ..).trans (Width.zMax_le _))
  · exact le_rfl

lemma steady {z'} (h : ZNear .narrow z z') : allot z' = allot z := by
  rcases lt_or_ge Width.narrow.zMax⁻¹ ‖z‖ with hz | hz
  · rw [allot, allot, h.rate, h.norm hz]
  · have h1 : Width.narrow.zMax⁻¹ ≤ Real.exp 0.2 := by rw [Width.zMax]; tfast
    rw [allot, allot, ite_eq_left (hz.trans h1), ite_eq_left ((h.small hz).trans h1)]

lemma center (h : Over f (ZPatch x.2) (.const (allot x.2))) (hx : x ∈ slab.dom) (i) :
    ‖f i x‖ ≤ allot x.2 := by
  rw [← Cost.eval_const i (allot x.2)]
  exact h x hx (mem_zPatch_self x) i

lemma on_low (hf : Still f) (hx : x ∈ slab.dom) {i : Label} (hi : i.low) :
    ‖f i x‖ ≤ allot x.2 := by
  rw [allot]; split
  · exact hf.near i hi _ hx ‹_›
  · exact hf.far i hi _ hx

lemma low (hf : Still f) :
    Over (lowPart f) (ZPatch z) (.const (allot z)) := by
  intro x hx hs i
  rw [Cost.eval_const, ← steady (show ZNear .narrow z x.2 from hs)]
  by_cases hi : i.low
  · rw [band_pos _ _ hi]
    exact on_low hf hx hi
  · rw [band_neg _ _ hi, TrigonometricField.zero_apply, norm_zero]
    exact nn

/-- Far enough, no other labels survive. -/
lemma all (hm : Macro .narrow f) (hf : Still f) (hz : Real.exp 0.16 ≤ ‖z‖) :
    Over f (ZPatch z) (.const (allot z)) := by
  intro x hx hs i
  rw [Cost.eval_const, ← steady (show ZNear .narrow z x.2 from hs)]
  rcases eq_or_ne i 0 with rfl | hi
  · exact on_low hf hx Label.low_zero
  · rw [hm.core.outer hi hx (far_lt hs (lt_of_lt_of_le (by tfast) hz)), norm_zero]
    exact nn

/-! ## Cutting a wake -/

abbrev edge : 𝓡 := cpowN 0.17

lemma cut_ok : Cuttable edge := ⟨by tfast, by tfast⟩

lemma save (hm : Good .narrow f) (hf : ∀ i, ∀ x ∈ slab.dom, ‖f i x‖ ≤ allot x.2) :
    ∃ w : Skt, DistantWake w ∧ ‖f - w‖ ≤ pilotErr * ‖U‖ := by
  let near := dc (cut edge) * f
  have eq (i x) : near i x = cut edge x * f i x := by
    unfold near
    rw [dc, Pack.single_mul_apply, sub_zero, TrigonometricField.mul_apply]
  have le (i) (x) (hx : x ∈ slab.dom) : ‖near i x‖ ≤ allot x.2 := by
    rw [eq]
    exact um_mul_left ((TrigonometricField.norm_apply_le ..).trans cut_ok.size) (hf i x hx)
  have good : Good .narrow (f - near) :=
    hm.sub (hm.mul_left (cut_ok.rates _ (by tfast)).dc (by rw [star_dc, cut_ok.real]))
  refine ⟨f - near, ⟨good, ?_, ?_⟩, ?_⟩
  · intro i x hx h
    rw [Pack.sub_apply, TrigonometricField.sub_apply, eq,
      cut_ok.one hx (h.trans_lt (by tfast)), one_mul, sub_self]
  · intro i x hx
    change ‖f i x - near i x‖ ≤ pilotErr / (‖emissionTimescale‖ * zRate .narrow x.2)
    refine le_trans ?_ (le_trans (bound (z := x.2)) ?_)
    · exact um_sub (hf i x hx) (le i x hx)
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by tfast) (zRate_pos ..).le
  · rw [sub_sub_cancel]
    refine Pack.norm_le fun i => TrigonometricField.norm_le fun x hx => ?_
    by_cases hz : ‖x.2‖ ≤ Real.exp 0.2
    · exact (le i x hx).trans (by rw [allot, ite_eq_left hz]; tfast)
    · rw [eq, cut_ok.zero hx (lt_trans (by tfast) (lt_of_not_ge hz)), zero_mul, norm_zero]
      tfast

end Distance

variable [Vacuum]

lemma good_value [API] {w} (hf : Good w f) (d) : Good w (value d f) :=
  (all_good valid_half (Macro.one.csmul _) (by simp [half]) hf).flatVel .inner d

variable [WSharpAPI]

lemma Still.saved [API] (hf : Still f) (hm : Good .narrow f) (d) :
    ∃ w : Skt, DistantWake w ∧ ‖lowPart (value d f) - w‖ ≤ pilotErr * ‖U‖ := by
  have hl : Good .narrow (lowPart f) := hm.part (fun _ => Label.low_neg)
  rw [band_value _ hm.macro]
  apply Distance.save (good_value hl d)
  intro i x hx
  exact Distance.center (value_over hl.macro (Distance.low hf) d) hx i

namespace Graph.Tested

variable [Capacity] [Backdrop] {r : Graph} (hr : r.Tested .narrow) (hf : Still r.f)
include hr hf

lemma g_far (hx : x ∈ slab.dom) (hz : Real.exp 0.16 ≤ ‖x.2‖) (i) :
    ‖r.g i x‖ ≤ Real.exp (-1.01) / zRate .narrow x.2 := by
  have b := hr.bounds Distance.nn
    (WOver.one_iff.mpr (Distance.all hr.good_f.macro hf hz))
  exact (Distance.center b.cvt.plain hx i).trans
    (Distance.bound.trans (div_le_div_of_nonneg_right (by tfast) (zRate_pos ..).le))

variable [API] [FrozenAPI]

lemma spectrum {q} (h : PartnerSmall r.b q) : Spectral q r.g where
  «macro» := hr.g_good.macro
  real := hr.g_good.real
  size := hr.g_norm.trans (by tfast)
  k := hr.g_k
  k_far _ hi _ hx hz := hr.g_tail hi hx hz
  d := hr.g_d.trans (by tfast)
  low := by
    refine ⟨_, _, hr.primary.flank, commanded hr.primary.box h, ?_⟩
    intro i x hx hz
    exact hr.formula.near i x (fun hi =>
      (hf.near i hi x hx (hz.trans (by tfast))).trans (by tfast))
  far i _ hx hz := hr.g_far hf hx hz i

variable [Plate] [PrecisePlate]

lemma tracks {d} (hd : Along d) :
    Tracks (axial d Plate.low) (axial d Plate.high) (r.v d) where
  bound := hr.v_norm d
  high := by
    refine um_trans (hr.v_high hd) ?_
    unfold axial
    split
    · exact PrecisePlate.high
    · rw [sub_self, norm_zero]; tfast
  low := by
    obtain ⟨w, hw, hs⟩ := hf.saved hr.good_f d
    refine ⟨w, hw, ?_⟩
    change ‖lowPart (r.v d) - dc _ - w‖ ≤ _
    refine um_trans ?_ hs
    rw [sub_right_comm, ← map_sub]
    refine um_trans (hr.v_low hd) ?_
    rw [← dc_sub, norm_dc]
    unfold axial
    split
    · exact PrecisePlate.low
    · rw [sub_self, norm_zero]; tfast

end Graph.Tested

end

end

/-! ## The rectification estimate -/

public theorem transfer : WStep
    (ExteriorPotential.API ExteriorPotential.WSharpAPI
      ExteriorPotential.FrozenAPI PrecisePlate BiasLaw MetersLaw)
    (: TransferLaw) := by
  filter_upwards
  intros
  exact {
    slow h := response_slow h.g_good.macro
    size h := response_size (h.g_norm.trans (by tfast))
    response_err h hf l _ ht :=
      response_error l h.formula h.primary.flank h.primary.box hf h.g_good.macro ht
    spectrum h hf := h.spectrum hf
    axial h hf := h.tracks hf (.inl rfl)
    angular h hf := h.tracks hf (.inr rfl)
  }

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
