module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale] {f g h : 𝓡 → 𝓡} {x : 𝓡}

namespace SpeedLocalization

abbrev unitDirs : Set 𝓡 := {v | ‖v‖ ≤ 1}

/-! ## Taking advantage of positivity -/

structure Good (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  nonneg (x : 𝓡) : 0 ≤ f x
  cjet (x : 𝓡) : JetBound unitDirs f x ‖f x‖

namespace Good

theorem const {a : 𝓡} (ha : 0 ≤ a) : Good (fun _ => a) :=
  ⟨RegularOn.const a, fun _ => ha, fun _ => JetBound.const _⟩

theorem mul (hf : Good f) (hg : Good g) : Good (fun x => f x * g x) :=
  ⟨hf.reg.mul hg.reg, fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x),
    fun x => (hf.cjet x).rel_mul (hg.cjet x)⟩

theorem add (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) :=
  ⟨hf.reg.add hg.reg, fun x => add_nonneg (hf.nonneg x) (hg.nonneg x),
    fun x => (hf.cjet x).rel_add (hg.cjet x) (hf.nonneg x) (hg.nonneg x)⟩

theorem comp (hf : Good f) (hg : Regular g) (hg' : ∀ x, PositiveOrderJetBound unitDirs g x unitDirs) :
    Good (fun x => f (g x)) :=
  ⟨hf.reg.after hg, fun _ => hf.nonneg _, fun x => (hf.cjet _).comp (hg' x)⟩

theorem affine (hf : Good f) (a b : 𝓡) (hb : ‖b‖ ≤ 1) :
    Good (fun x => f (a + b * x)) where
  reg := hf.reg.after (by fun_prop)
  nonneg x := hf.nonneg _
  cjet x := (hf.cjet _).comp_affine_one a b (by
    intro v hv; show ‖b * v‖ ≤ 1; rw [norm_mul]; exact ProductBound.le_one hb (norm_nonneg _) hv)

theorem mask (hf : Good f) (hf' : Good (fun x => 1 - f x)) : SkyMask f where
  reg := hf.reg
  nonneg := hf.nonneg
  le_one x := sub_nonneg.mp (hf'.nonneg x)
  norm_le x :=
    (norm_mono (hf.nonneg x) (sub_nonneg.mp (hf'.nonneg x))).trans_eq norm_one
  cjet := hf.cjet
  cjet_sub := hf'.cjet
  norm_eq h := Regular.norm_eq_of_cjet hf.reg hf.cjet h
  norm_eq_sub h := Regular.norm_eq_of_cjet (f := fun x => 1 - f x) hf'.reg hf'.cjet h

end Good
end SpeedLocalization

open SpeedLocalization

namespace SkyMask

theorem good (hf : SkyMask f) : Good f :=
  ⟨hf.reg, hf.nonneg, hf.cjet⟩

theorem good' (hf : SkyMask f) : Good (fun x => 1 - f x) :=
  ⟨(RegularOn.const 1).sub hf.reg, fun x => sub_nonneg.mpr (hf.le_one x), hf.cjet_sub⟩

theorem flip (hf : SkyMask f) : SkyMask (fun x => 1 - f x) :=
  hf.good'.mask (by simpa only [sub_sub_cancel] using hf.good)

theorem mul (hf : SkyMask f) (hg : SkyMask g) : SkyMask (fun x => f x * g x) := by
  refine (hf.good.mul hg.good).mask ?_
  simp only [show ∀ a b : 𝓡, 1 - a * b = (1 - a) + a * (1 - b) by
    intro a b; rw [mul_one_sub, ← add_sub_assoc, sub_add_cancel]]
  exact hf.good'.add (hf.good.mul hg.good')

theorem comp (hf : SkyMask f) (hg : Regular g)
    (hg' : ∀ x, PositiveOrderJetBound unitDirs g x unitDirs) :
    SkyMask (fun x => f (g x)) :=
  (hf.good.comp hg hg').mask (hf.good'.comp hg hg')

theorem affine (hf : SkyMask f) (a b : 𝓡) (hb : ‖b‖ ≤ 1) :
    SkyMask (fun x => f (a + b * x)) :=
  (hf.good.affine a b hb).mask (hf.good'.affine a b hb)

theorem zero : SkyMask (fun _ => 0) :=
  (Good.const le_rfl).mask (.const (sub_nonneg.mpr zero_le_one))

theorem one : SkyMask (fun _ => 1) :=
  (Good.const zero_le_one).mask (.const (sub_nonneg.mpr le_rfl))

theorem step : SkyMask cstep := by
  have h : Good cstep := ⟨regular_cstep, cstep_nonneg, cjet_cstep_rel⟩
  refine h.mask ?_
  simpa only [neg_one_mul, ← sub_eq_add_neg, cstep_one_sub] using h.affine 1 (-1) (by simp)

end SkyMask

theorem RisingHere.congr (hf : RisingHere f x) (h : g =ᶠ[𝓝 x] f) :
    RisingHere g x := by
  rwa [RisingHere, h.deriv_eq, h.self_of_nhds]

namespace SpeedLocalization

theorem deriv_le_of_jet {r : ℝ} (hf : JetBound unitDirs f x r) : ‖deriv f x‖ ≤ r := by
  rw [deriv_as_dirDerivWithin]
  exact (hf.cd (show (1 : 𝓡) ∈ unitDirs from norm_one.le)).norm

theorem rising_mul (hf : JetBound unitDirs f x ‖f x‖) (hg : JetBound unitDirs g x ‖g x‖)
    (hf0 : 0 ≤ f x) (hg0 : 0 ≤ g x)
    (hf' : RisingHere f x) (hg' : Monotone g) :
    RisingHere (fun x => f x * g x) x := by
  have hdg : 0 ≤ deriv g x := hg'.deriv_nonneg
  have hl : 0 ≤ deriv f x * g x := mul_nonneg hf'.1 hg0
  have hr : 0 ≤ f x * deriv g x := mul_nonneg hf0 hdg
  have he := (hf.reg.diff.hasDerivAt.mul hg.reg.diff.hasDerivAt).deriv
  change deriv (fun x => f x * g x) x = _ at he
  refine ⟨he.symm ▸ add_nonneg hl hr, le_antisymm (deriv_le_of_jet (hf.rel_mul hg)) ?_⟩
  rw [he, norm_add_of_nonneg hl hr, norm_mul, norm_mul, hf'.2]
  exact le_max_left _ _

theorem Good.rising_mul (hf : Good f) (hg : Good g)
    (hf' : RisingHere f x) (hg' : Monotone g) :
    RisingHere (fun x => f x * g x) x :=
  SpeedLocalization.rising_mul (hf.cjet x) (hg.cjet x) (hf.nonneg x) (hg.nonneg x) hf' hg'

/-! Blending and fixed-width cutoffs. -/

def blend (h f g : 𝓡 → 𝓡) (x : 𝓡) : 𝓡 :=
  (1 - h x) * f x + h x * g x

theorem Good.blend (hf : Good f) (hg : Good g) (hh : SkyMask h) :
    Good (blend h f g) :=
  (hh.good'.mul hf).add (hh.good.mul hg)

theorem blend_zero (h0 : h x = 0) : blend h f g x = f x := by
  rw [blend, h0, sub_zero, one_mul, zero_mul, add_zero]

theorem blend_one (h1 : h x = 1) : blend h f g x = g x := by
  rw [blend, h1, sub_self, zero_mul, one_mul, zero_add]

theorem blend_mem (hh : SkyMask h) {a b : 𝓡} (hf : f x ∈ Icc a b) (hg : g x ∈ Icc a b) :
    blend h f g x ∈ Icc a b := by
  have e (c : 𝓡) : (1 - h x) * c + h x * c = c := by
    rw [← add_mul, sub_add_cancel, one_mul]
  exact ⟨(e a).symm.trans_le (add_le_add
    (mul_le_mul_of_nonneg_left hf.1 (hh.good'.nonneg x))
    (mul_le_mul_of_nonneg_left hg.1 (hh.nonneg x))),
    (add_le_add
      (mul_le_mul_of_nonneg_left hf.2 (hh.good'.nonneg x))
      (mul_le_mul_of_nonneg_left hg.2 (hh.nonneg x))).trans_eq (e b)⟩

variable {a b : 𝓡}

theorem ramp_mask {d} (a) (hd : 1 ≤ ‖d‖) : SkyMask (cramp a d) := by
  have e : cramp a d = fun x => cstep (-(a / d) + d⁻¹ * x) :=
    funext fun x => congrArg cstep (by rw [sub_div, div_eq_inv_mul, neg_add_eq_sub])
  rw [e]
  exact SkyMask.step.affine _ _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hd)

def dawn (a : 𝓡) := cramp a (1 / 1000)
def lit (a b : 𝓡) := cgate a b (1 / 1000)

private theorem width_norm : 1 ≤ ‖(1 / 1000 : 𝓡)‖ := by tfast
private theorem width_pos : (0 : 𝓡) < 1 / 1000 := by positivity

theorem dawn_mask (a : 𝓡) : SkyMask (dawn a) := ramp_mask a width_norm

theorem dawn_zero (hx : x ≤ a) : dawn a x = 0 := cramp.left width_pos hx

theorem dawn_one (hx : a + 1 / 1000 ≤ x) : dawn a x = 1 := cramp.right width_pos hx

theorem lit_mask (a b : 𝓡) : SkyMask (lit a b) :=
  (dawn_mask a).mul (ramp_mask b (by rw [norm_neg]; exact width_norm))

theorem lit_one (hl : a + 1 / 1000 ≤ x) (hr : x ≤ b - 1 / 1000) : lit a b x = 1 :=
  cgate.one width_pos hl hr

theorem lit_mem (h : lit a b x ≠ 0) : x ∈ Icc a b :=
  Ioo_subset_Icc_self (cgate.support width_pos h)

/-- A unit-slope mask. A handy tool for extending affine speed germs
near a seam: combine the two boundary speeds with this mask. -/
def hinge (x : 𝓡) : 𝓡 := 1 / 2 + lit (-(1 / 4)) (1 / 4) x * x

theorem hinge_eq (hl : -(1 / 5) ≤ x) (hr : x ≤ (1 / 5)) : hinge x = 1 / 2 + x := by
  rw [hinge, lit_one (by tiny_linarith only [hl]) (by tiny_linarith only [hr]), one_mul]

theorem hinge_deriv (h : x ∈ Ioo (-(1 / 5)) (1 / 5)) : HasDerivAt hinge 1 x :=
  ((hasDerivAt_id' x).const_add (1 / 2)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds h) fun _ hy => hinge_eq hy.1.le hy.2.le)

theorem hinge_mask : SkyMask hinge := by
  let m := lit (-(1 / 4)) (1 / 4)
  have hm : SkyMask m := lit_mask _ _
  have quarter : ‖(1 / 4 : 𝓡)‖ = 1 := by tfast
  have quarter0 : (0 : 𝓡) ≤ 1 / 4 := by tiny_linarith only
  have small (y) (h : m y ≠ 0) : |y| ≤ 1 / 4 := abs_le.mpr (lit_mem h)
  have s (y) : |m y * y| ≤ 1 / 4 := by
    by_cases h : m y = 0
    · rw [h, zero_mul, abs_zero]; exact quarter0
    rw [abs_mul, abs_of_nonneg (hm.nonneg y)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm.le_one y)).trans (small y h)
  have lo (y) : 1 / 4 ≤ hinge y := by
    change _ ≤ 1 / 2 + m y * y
    tiny_linarith only [(abs_le.mp (s y)).1]
  have hi (y) : 1 / 4 ≤ 1 - hinge y := by
    change _ ≤ 1 - (1 / 2 + m y * y)
    tiny_linarith only [(abs_le.mp (s y)).2]
  have r : Regular hinge := (RegularOn.const _).add (hm.reg.mul RegularOn.id)
  have j (y) : JetBound unitDirs hinge y 1 := by
    refine ((JetBound.const _).add ((hm.cjet y).mul (JetBound.id (le_max_left ‖y‖ 1)
      (fun _ hv => le_trans hv (le_max_right _ _))))).mono ?_
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, ← norm_mul]
    refine max_le col_half_norm.le (max_le ?_ (hm.norm_le y))
    exact (norm_le_of_abs_le (s y)).trans quarter.le
  have lift {z} (hz : 1 / 4 ≤ z) : 1 ≤ ‖z‖ := quarter.ge.trans (norm_mono quarter0 hz)
  exact Good.mask ⟨r, fun y => quarter0.trans (lo y), fun y => (j y).mono (lift (lo y))⟩
    ⟨(RegularOn.const 1).sub r, fun y => quarter0.trans (hi y), fun y =>
      ((JetBound.const 1).sub (j y)).mono (by rw [norm_one, max_self]; exact lift (hi y))⟩

theorem tiny (hx : ‖x‖ < 1) : -(1 / 100000) ≤ x ∧ x ≤ 1 / 100000 := by
  have h : |x| < 1 / 100000 :=
    col_abs_lt (by tiny_linarith only) (hx.trans_le (by tfast))
  exact abs_le.mp h.le

/-! ## Building ramps

We will work with two boxes (low and high intervals)
and make an increasing ramp from the low one to the high one while also
matching seams in each box. -/

/-- Reserve windows will be in this central substrip. -/
abbrev aisle : Set 𝓡 := Icc (9 / 10) (32 / 10)

theorem aisle_eq : aisle = Icc 0.9 3.2 := by
  unfold aisle
  congr 1 <;> norm_num

theorem aisle_dom : aisle ⊆ qBand.dom := aisle_eq ▸ qBand.gate

/-- A low and high box, respectively [a,b] and [c,d]. -/
structure Ribbon (a b c d : 𝓡) (s : Set 𝓡) (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  jet {q} (hq : q ∈ s) : JetBound unitDirs f q ‖f q‖
  range {q} (hq : q ∈ s) : f q ∈ Icc a d
  left {q} (hq : q ∈ s) (hl : q ≤ 12 / 10) : f q ∈ Icc a b
  right {q} (hq : q ∈ s) (hr : 13 / 10 ≤ q) : f q ∈ Icc c d
  rise {q} (hq : q ∈ aisle) : RisingHere f q

/-- A seam value with a global extension respecting a given box. The
argument x measures displacement along the strip from the seam. -/
def EdgeGerm (a b : 𝓡) (l : 𝓡 → 𝓡) : Prop :=
  ∃ f, Good f ∧ (∀ q, f q ∈ Icc a b) ∧ (∀ x : 𝓡, ‖x‖ < 1 → f x = l x)

variable {l r : 𝓡 → 𝓡} {c d : 𝓡}

theorem EdgeGerm.const (ha : 0 ≤ a) (hx : x ∈ Icc a b) : EdgeGerm a b (fun _ => x) :=
  ⟨_, Good.const (ha.trans hx.1), fun _ => hx, fun _ _ => rfl⟩

theorem EdgeGerm.slant (ha : 0 ≤ a) (z m : 𝓡) (he : ∀ x : 𝓡, l x = z + m * x)
    (hl : l (-(1 / 2000)) ∈ Icc a b) (hr : l (1 / 2000) ∈ Icc a b) :
    EdgeGerm a b l := by
  let h := fun x => hinge (0 + 1000 * x)
  have hh : SkyMask h := hinge_mask.affine _ _ (norm_ofNat_col _).le
  refine ⟨_, (Good.const (ha.trans hl.1)).blend (.const (ha.trans hr.1)) hh,
    fun x => blend_mem hh hl hr, fun x hx => ?_⟩
  obtain ⟨x₁, x₂⟩ := tiny hx
  simp only [blend, h, he, hinge_eq (x := 0 + 1000 * x)
    (by tiny_linarith only [x₁]) (by tiny_linarith only [x₂])]
  ring

private theorem EdgeGerm.move (hl : EdgeGerm a b l) (z : 𝓡) {σ : 𝓡} (hs : σ = 1 ∨ σ = -1) :
    ∃ f, Good f ∧ (∀ q, f q ∈ Icc a b) ∧ (∀ x : 𝓡, ‖x‖ < 1 → f (z + σ * x) = l x) := by
  obtain ⟨f, hf, hr, he⟩ := hl
  refine ⟨_, hf.affine (-(σ * z)) σ (by rcases hs with rfl | rfl <;> simp),
    fun q => hr _, fun x hx => ?_⟩
  rw [mul_add, neg_add_cancel_left,
    show σ * (σ * x) = x by rcases hs with rfl | rfl <;> simp, he x hx]

/-- Factor for the central ramp, affine rising in the middle. -/
private def liftBit (q : 𝓡) :=
  99 / 100 + 1 / 100 * hinge (-2 / 10 + 1 / 10 * q)

private theorem lift_good : Good liftBit :=
  (Good.const (by tiny_linarith only : (0 : 𝓡) ≤ 99 / 100)).add
    ((Good.const (by tiny_linarith only : (0 : 𝓡) ≤ 1 / 100)).mul
      (hinge_mask.good.affine _ _ (by tfast)))

private theorem lift_range (q) : liftBit q ∈ Icc (99 / 100) 1 := by
  unfold liftBit
  exact ⟨by tiny_linarith only [hinge_mask.nonneg (-2 / 10 + 1 / 10 * q)],
    by tiny_linarith only [hinge_mask.le_one (-2 / 10 + 1 / 10 * q)]⟩

private theorem lift_rise {q} (hq : q ∈ aisle) : RisingHere liftBit q := by
  have h : -2 / 10 + 1 / 10 * q ∈ Ioo (-(1 / 5)) (1 / 5) :=
    ⟨by tiny_linarith only [hq.1], by tiny_linarith only [hq.2]⟩
  have e := (hinge_deriv h).comp q (((hasDerivAt_id' q).const_mul _).const_add _)
  have d := ((e.const_mul ((1 : 𝓡) / 100)).const_add (99 / 100)).deriv
  change deriv liftBit q = _ at d
  refine ⟨by rw [d]; positivity, le_antisymm (deriv_le_of_jet (lift_good.cjet q)) ?_⟩
  rw [d]
  exact (norm_mono (lift_good.nonneg q) (lift_range q).2).trans (by tfast)

structure FitsBox (a b : 𝓡) : Prop where
  nonneg : 0 ≤ a
  wide : a ≤ 99 / 100 * b

theorem FitsBox.le (hl : FitsBox a b) : a ≤ b := by
  tiny_linarith only [hl.nonneg, hl.wide]

/-- Start with a ramp where we haven't specified seam values. -/
private theorem core (hl : FitsBox a b) (hr : FitsBox c d) (h : b ≤ d) :
    ∃ f, Good f ∧ Ribbon a b c d univ f := by
  have hb := hl.nonneg.trans hl.le
  let g := fun q => b + dawn (12 / 10) q * (d - b)
  have m := dawn_mask (12 / 10)
  have hd := sub_nonneg.mpr h
  have hg : Good g := (Good.const hb).add (m.good.mul (Good.const hd))
  have gm : Monotone g :=
    fun _ _ he => add_le_add_right
      (mul_le_mul_of_nonneg_right (cramp.monotone width_pos.le he) hd) b
  have gr (q) : g q ∈ Icc b d :=
    ⟨le_add_of_nonneg_right (mul_nonneg (m.nonneg q) hd),
      add_le_of_le_sub_left (mul_le_of_le_one_left hd (m.le_one q))⟩
  let f := fun q => liftBit q * g q
  have r {x y z q} (hx : FitsBox x y) (hy : y ≤ g q) (hz : g q ≤ z) :
      f q ∈ Icc x z :=
    ⟨hx.wide.trans (mul_le_mul (lift_range q).1 hy (hx.nonneg.trans hx.le)
      (lift_good.nonneg q)),
      (mul_le_of_le_one_left (hg.nonneg q) (lift_range q).2).trans hz⟩
  have hf : Good f := lift_good.mul hg
  refine ⟨f, hf, hf.reg, fun _ => hf.cjet _, fun {q} _ => r hl (gr q).1 (gr q).2,
    fun {q} _ hq => r hl (gr q).1 ?_, fun {q} _ hq => r hr ?_ (gr q).2,
    fun hq => lift_good.rising_mul hg (lift_rise hq) gm⟩
  · dsimp only [g]
    rw [dawn_zero hq, zero_mul, add_zero]
  · dsimp only [g]
    rw [dawn_one (by tiny_linarith only [hq]), one_mul, add_sub_cancel]

/-- Ramp between any two boxes, matching the two prescribed seam germs.
`σ` is for strip orientation. -/
theorem ribbon (hl : FitsBox a b) (hr : FitsBox c d)
    (ha : a ≤ c) (hb : b ≤ d)
    (left : EdgeGerm a b l) (right : EdgeGerm c d r)
    {σ : 𝓡} (hs : σ = 1 ∨ σ = -1) :
    ∃ f, Ribbon a b c d univ f ∧ ∀ x : 𝓡, ‖x‖ < 1 →
      f (1 / 2 + σ * x) = l x ∧ f (4 + σ * x) = r x := by
  obtain ⟨f, hf, ck⟩ := core hl hr hb
  obtain ⟨L, hL, rL, eL⟩ := left.move (1 / 2) hs
  obtain ⟨R, hR, rR, eR⟩ := right.move 4 hs
  let g := blend (dawn (7 / 10)) L (blend (dawn (7 / 2)) f R)
  have m := dawn_mask (7 / 10)
  have n := dawn_mask (7 / 2)
  have hg : Good g := hL.blend (hf.blend hR n) m
  have center {q} (hq : q ∈ aisle) : g =ᶠ[𝓝 q] f := by
    filter_upwards [Ioo_mem_nhds
      (show 7 / 10 + 1 / 1000 < q by tiny_linarith only [hq.1])
      (show q < 7 / 2 by tiny_linarith only [hq.2])] with x hx
    dsimp only [g]
    rw [blend_one (dawn_one hx.1.le), blend_zero (dawn_zero hx.2.le)]
  refine ⟨g, ⟨hg.reg, fun _ => hg.cjet _, ?_, ?_, ?_, fun hq =>
    (ck.rise hq).congr (center hq)⟩, ?_⟩
  · intro q _
    exact blend_mem m ⟨(rL q).1, (rL q).2.trans hb⟩ (blend_mem n (ck.range (mem_univ q))
      ⟨ha.trans (rR q).1, (rR q).2⟩)
  · intro q hu hq
    refine blend_mem m (rL q) ?_
    rw [blend_zero (dawn_zero (by tiny_linarith only [hq]))]
    exact ck.left hu hq
  · intro q hu hq
    dsimp only [g]
    rw [blend_one (dawn_one (by tiny_linarith only [hq]))]
    exact blend_mem n (ck.right hu hq) (rR q)
  · intro x hx
    obtain ⟨lo, hi⟩ := tiny (show ‖σ * x‖ < 1 by rcases hs with rfl | rfl <;> simpa using hx)
    dsimp only [g]
    constructor
    · rw [blend_zero (dawn_zero (by tiny_linarith only [hi])), eL x hx]
    · rw [blend_one (dawn_one (by tiny_linarith only [lo])),
        blend_one (dawn_one (by tiny_linarith only [lo])), eR x hx]

end SpeedLocalization
end HarmonicTransfer

/-!
## Log speed grid for through-charging

Select the grid, and give helpers for the periodic day masks and
the speed/angular windows.
-/

namespace HarmonicTransfer.SpeedLocalization

open Analysis.AsymptoticField Set ChargingGeometry Slot Filter Topology

theorem putGrid : WStep () (ChargingGeometry.Selected : ChargingGeometry.ReadySlot) := by
  filter_upwards with p
  intro _
  have hp : 1 < ‖P‖ := by tfast
  have hv : ‖vStar‖ < ‖P * vStar‖ := by
    rw [norm_mul]
    exact lt_mul_of_one_lt_left (norm_pos_iff.mpr vStar_pos.ne') hp
  obtain ⟨g, h, k, l⟩ := ChargingGeometry.exists_grid vStar_pos (mul_pos (cpowN_pos _) vStar_pos) hv
    (scalePowerNorm 1.00001)
  let gg : ChargingGeometry.Selected := ⟨g⟩
  exact ⟨gg, l, h, k⟩

variable [Scale] {z z' v w : 𝓡}

theorem norm_of_log_close (hv : 0 < v) (hw : 0 < w)
    (h : |clog w - clog v| ≤ 100000) : ‖v‖ = ‖w‖ := by
  apply (norm_eq_iff_clog hv hw).mpr
  ctrop [h]

theorem log_gap (hv : 0 < v) (hw : 0 < w) (h : ‖v‖ < ‖w‖) :
    clog v + 100000 < clog w := by
  refine lt_of_not_ge fun bad => h.ne (norm_of_log_close hv hw ?_)
  have hm := clog_le_clog hv (col_lt hw.le h).le
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  tiny_linarith only [bad]

variable [ChargingGeometry.Selected]

theorem pitch_half : 200000 < grid.pitch / 2 := by
  have h : (1000000 : 𝓡) < grid.pitch := by ctrop [grid.pitch_pos, grid.pitch_lower]
  tiny_linarith only [h]

abbrev gap (z : 𝓡) := cbar grid.pitch (z - grid.origin)

theorem continuous_dist : Continuous (fun z => |gap z|) :=
  (continuousOn_univ.mp (ni_abs_cbar grid.pitch).continuousOn).comp
     (continuous_id.sub continuous_const)

theorem center_offset (z : 𝓡) : grid.Center (z - gap z) := by
  obtain ⟨k, hk, h⟩ := cbar_eq_add grid.pitch (z - grid.origin)
  refine ⟨-k, cInt.neg_mem hk, ?_⟩
  rw [neg_mul]
  change gap z = _ at h
  tiny_linarith only [h]

theorem gap_zero (h : grid.Center z) : gap z = 0 := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [gap, add_sub_cancel_left, ← zero_add (k * _),
    cbar_add_int grid.pitch_pos.le _ hk, cbar_of_zero]

theorem gap_shift (hz : |gap z| ≤ 100000) (hd : |z' - z| ≤ 100000) :
    gap z' = gap z + (z' - z) := by
  have e : gap z' = cbar grid.pitch (gap z + (z' - z)) := by
    unfold gap
    rw [cbar_cbar_add, show z - grid.origin + (z' - z) = z' - grid.origin by tiny_linarith only]
  rw [e]
  exact cbar_of_mem ⟨by tiny_linarith only [(abs_le.mp hz).1, (abs_le.mp hd).1, pitch_half],
    by tiny_linarith only [(abs_le.mp hz).2, (abs_le.mp hd).2, pitch_half]⟩

theorem gap_at (h : grid.Center z) (hd : |z' - z| ≤ 100000) : gap z' = z' - z := by
  rw [gap_shift (by rw [gap_zero h, abs_zero]; tiny_linarith only) hd, gap_zero h, zero_add]

/-- We can place a grid speed at any positive norm. -/
def align (v : 𝓡) := cexp (clog v - gap (clog v))

theorem align_spec (hv : 0 < v) :
    0 < align v ∧ grid.Center (clog (align v)) ∧ ‖align v‖ = ‖v‖ := by
  let z := clog v - gap (clog v)
  have h : gap (clog v) ≺ₐ clogN := by
    have hb : |gap (clog v)| ≤ grid.pitch / 2 := abs_cbar_le_half grid.pitch_pos _
    ctrop [hb, grid.pitch_upper]
  have hw : ExpOK |z| := by
    apply exp_ok_abs_av.mpr
    exact Arch.sub (av_clog_arch v) ((Arch.total _ _).resolve_right h)
  have h1 := hw.mono (le_abs_self z)
  have h2 := hw.mono (neg_le_abs z)
  have hp : 0 < align v := cexp_pos h1 h2
  have he : clog (align v) = clog v - gap (clog v) := clog_cexp h1 h2
  refine ⟨hp, he.symm ▸ center_offset (clog v), (norm_eq_iff_clog hp hv).mpr ?_⟩
  rwa [he, sub_sub_cancel]

structure Sunny (v : 𝓡) (r : 𝓡 := 100) : Prop where
  pos : 0 < v
  big : Real.exp 0.04 ≤ ‖v‖
  near : |gap (clog v)| ≤ r

theorem Sunny.wide (h : Sunny v) : Sunny v 10000 :=
  ⟨h.pos, h.big, h.near.trans (by tiny_linarith only)⟩

theorem Sunny.safe (h : Sunny v 10000) (hu : ‖v‖ ≤ grid.top) :
    grid.Safe v := by
  refine ⟨h.pos, lt_of_lt_of_le (by tfast) h.big, hu, _, center_offset (clog v), ?_⟩
  rw [sub_sub_cancel]
  ctrop [h.near, ChargingGeometry.one_small_jump]

theorem sunny_of_near (hv : 0 < v) (hb : Real.exp 0.04 ≤ ‖v‖)
    (hc : grid.Center (clog v)) (hlo : v ≤ 16 * w) (hhi : w ≤ 16 * v) :
    Sunny w := by
  have hp : 0 < w := by tiny_linarith only [hv, hlo]
  have aux {x y : 𝓡} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 16 * x) :
      clog y ≤ 100 + clog x := by
    have h0 : (0 : 𝓡) < 16 := by tiny_linarith only
    have k := clog_le_clog hy h
    rw [clog_mul h0.ne' hx.ne'] at k
    tiny_linarith only [k, clog_le_sub_one_of_pos h0]
  have h : |clog w - clog v| ≤ 100 := abs_le.mpr
    ⟨by tiny_linarith only [aux hp hv hlo], by tiny_linarith only [aux hv hp hhi]⟩
  have k : |clog w - clog v| ≤ 100000 := h.trans (by tiny_linarith only)
  exact ⟨hp, hb.trans (norm_of_log_close hv hp k).le, (congrArg abs (gap_at hc k)).trans_le h⟩

/-! Make masks periodic. -/

omit [ChargingGeometry.Selected] in
private theorem Good.fold {f} (hf : Good f) {p : 𝓡} (h : ToFold p f) :
    Good (fun z => f (cbar p z)) :=
  ⟨h.reg hf.reg, fun _ => hf.nonneg _, fun _ => h.jetNorm (hf.cjet _)⟩

theorem ringlet {a b : 𝓡} (hl : -1000 ≤ a) (hr : b ≤ 1000) :
    SkyMask (fun z => lit a b (gap z)) := by
  have hz (x : 𝓡) (h : 1000 < |x|) : lit a b x = 0 :=
    not_ne_iff.mp fun hn => h.not_ge (abs_le.mpr ⟨hl.trans (lit_mem hn).1,
      (lit_mem hn).2.trans hr⟩)
  have hp : 1000 < grid.pitch / 2 := by tiny_linarith only [pitch_half]
  have m := lit_mask a b
  have g := m.good.fold ⟨_, _, hp, hz⟩
  have k := m.good'.fold ⟨_, 1, hp, fun x h => by simp only [hz x h, sub_zero]⟩
  simpa only [one_mul, neg_add_eq_sub] using (g.mask k).affine (-grid.origin) 1 norm_one.le

end HarmonicTransfer.SpeedLocalization

end

end OAI.MathematicalPhysics.NavierStokes
