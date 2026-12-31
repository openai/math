module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Band.SweepMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory

/-!
# Finishing with the screen

ADS qscreen, qpre. Rules for passing to limits with the local
constraints and contributions to the load, at fixed panel, fixed
axes and fixed control. Can be combined with continuity results
for the residual in the bulk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Coda

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

open Kiosk

/-! ## Fits is closed -/

section
variable [Zoom]

variable {c d h k : Pair} {p : Pilot} {P : K} {v : ℝ}

theorem brace_bulk (hc : Fits p c) : (brace p c).1 = 0 := by
  funext y
  simp only [brace, Pi.neg_apply, Pi.zero_apply, wing, hc _ _, smul_zero, neg_zero]

theorem dBrace_bulk (hc : dFits p c h) : (dBrace p c h).1 = 0 := by
  funext y
  simp only [dBrace, Pi.neg_apply, Pi.zero_apply, wing, hc _ _, sub_self, smul_zero, neg_zero]

variable (op : BraceOps p P)
include op

theorem brace_lip (hc : Reliable p P c) (hd : Reliable p P d)
    (h : Cost v (c - d)) :
    Cost (v - braceFee p) (brace p c - brace p d) :=
  Short.cost (fun T => (op.base hc).lip hd (.of_cost h T))

theorem dBrace_cost (hc : Reliable p P c) (wh : Wide P p.width h)
    (hh : Cost v h) :
    Cost (v - braceFee p) (dBrace p c h) :=
  Short.cost (fun T => ((op.lin hc wh).cost (.of_cost hh T)).1)

theorem dBrace_sub (hc : Reliable p P c)
    (wh : Wide P p.width h) (wk : Wide P p.width k) :
    dBrace p c (h - k) = dBrace p c h - dBrace p c k := by
  rw [eq_sub_iff_add_eq, ← (op.lin hc (wh.sub wk)).add wk, sub_add_cancel]

theorem dBrace_lip (hc : Reliable p P c)
    (wh : Wide P p.width h) (wk : Wide P p.width k) (hh : Cost v (h - k)) :
    Cost (v - braceFee p) (dBrace p c h - dBrace p c k) := by
  rw [← dBrace_sub op hc wh wk]
  exact dBrace_cost op hc (wh.sub wk) hh

omit op
variable [BraceTheory]

theorem fits (h : ∀ T n, (brace p c).1 (face T n) = 0) : Fits p c := by
  intro T n
  simpa only [brace, Pi.neg_apply, neg_eq_zero, BraceTheory.wing_face] using h T n

theorem dfits (hh : ∀ T n, (dBrace p c h).1 (face T n) = 0) : dFits p c h := by
  intro T n
  simpa only [dBrace, Pi.neg_apply, neg_eq_zero, BraceTheory.wing_face, sub_eq_zero] using hh T n

variable [WidthTheory]

theorem fits_closed (hp : p.Shape) (hP : 0 < P)
    (hc : Reliable p P c) (approx : ∀ v, ∃ d, Reliable p P d ∧ Cost v (c - d) ∧ Fits p d) :
    Fits p c := by
  apply fits
  intro T n
  apply zero_of_price
  intro v
  obtain ⟨d, hd, hm, hh⟩ := approx (v + braceFee p)
  have h := (brace_lip (BraceTheory.ops hp hP) hc hd hm).bulk _ (face_mem T n)
  simpa only [add_sub_cancel_right, Prod.fst_sub, Pi.sub_apply, brace_bulk hh, Pi.zero_apply,
    sub_zero] using h

theorem dfits_closed (hp : p.Shape) (hP : 0 < P)
    (hc : Reliable p P c) (wh : Wide P p.width h)
    (approx : ∀ v, ∃ k, Wide P p.width k ∧ Cost v (h - k) ∧ dFits p c k) :
    dFits p c h := by
  apply dfits
  intro T n
  apply zero_of_price
  intro v
  obtain ⟨k, wk, hm, hh⟩ := approx (v + braceFee p)
  have ht := (dBrace_lip (BraceTheory.ops hp hP) hc wh wk hm).bulk _ (face_mem T n)
  simpa only [add_sub_cancel_right, Prod.fst_sub, Pi.sub_apply, dBrace_bulk hh, Pi.zero_apply,
    sub_zero] using ht
end

/-! ## Bulk and screen prices -/

variable [Request] [Design] [Block] [Loom] {v w : ℝ} {F G : Burden} {Q : KMat 3 3}

structure CostB (v : ℝ) (F : Burden) : Prop where
  bulk : ∀ θ, ∀ x ∈ fieldShell ftn, Price v (F.1 θ x)
  screen : CostK v F.2

namespace CostB

theorem mono (h : CostB v F) (hw : w ≤ v) : CostB w F :=
  ⟨fun θ x hx => (h.bulk θ x hx).mono hw, fun t => (h.screen t).mono hw⟩

theorem zero : CostB v 0 :=
  ⟨fun _ _ _ => .zero, fun _ => .zero⟩

theorem add (hf : CostB v F) (hg : CostB v G) : CostB v (F + G) :=
  ⟨fun θ x hx => (hf.bulk θ x hx).add (hg.bulk θ x hx),
    fun t => (hf.screen t).add (hg.screen t)⟩

theorem neg (hf : CostB v F) : CostB v (-F) :=
  ⟨fun θ x hx => (hf.bulk θ x hx).neg, fun t => (hf.screen t).neg⟩

theorem sub (hf : CostB v F) (hg : CostB v G) : CostB v (F - G) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : CostB v F) {z : K} (hz : Price w z) : CostB (w + v) (z • F) :=
  ⟨fun θ x hx => hz.smul (hf.bulk θ x hx), fun t => hz.smul (hf.screen t)⟩

theorem congr (hf : CostB v F) (e : SameB ftn F G) : CostB v G :=
  ⟨fun θ x hx => e.1 θ x hx ▸ hf.bulk θ x hx, by rw [← e.2]; exact hf.screen⟩

end CostB

theorem sepK {a b : Dials} (h : ∀ v, CostK v (a - b)) : a = b := by
  funext t
  have e (n) : readK a (t, n) = readK b (t, n) :=
    eq_of_price fun v => h v (t, n)
  exact Prod.ext (funext fun n => congrArg Prod.fst (e n))
    (congrArg (fun x : K × K × K => x.2) (e (KSph.toSph 0)))

theorem sep (h : ∀ v, CostB v (F - G)) : SameB ftn F G :=
  ⟨fun θ x hx => eq_of_price fun v => (h v).bulk θ x hx,
    sepK (fun v => (h v).screen)⟩

/-! ## Price conversion -/

variable {σ : Speed} {c d : Pair}

theorem cycle_pos : 0 < cycle := div_pos K.pi_pos pm

theorem shell_sub : cabinShell ftn ⊆ fieldShell ftn :=
  fun _ hx => ⟨hx.1, hx.2.trans small.le⟩

theorem z_exact {x} (hx : x ∈ cabinShell ftn) : ExactPrice 0 (kZ x) := by
  have h : Price life (rhoDisk x) := by
    unfold rhoDisk
    kgrow [hx.1, hx.2]
  zprice [z_sub (p := life) (by price []) h]

theorem price_scale (h : Price 0 σ.d0) : Price (-(2 * life)) (scale σ) := by
  unfold scale
  zprice [h]

theorem here_sub (Q F G) : here Q (F - G) = here Q F - here Q G := by
  refine Prod.ext ?_ rfl
  funext x
  simp only [here, dome, Kin.inner, Prod.fst_sub, Pi.sub_apply, mul_sub, sub_mul, smul_sub]

theorem outer_sub (Q c d) : outerB ftn Q (c - d) = outerB ftn Q c - outerB ftn Q d := by
  refine Prod.ext ?_ rfl
  funext θ x
  simp only [outerB, outerF, Prod.fst_sub, Pi.sub_apply, mul_sub, sub_mul, smul_sub]
  split
  · rfl
  · exact (sub_self _).symm

variable [Kin.BridgeTheory]

theorem cost_here (hs : Seating ftn Q) (h : CostB v F) : Cost v (here Q F) := by
  refine ⟨fun y hy => ?_, h.screen⟩
  have hx := ((transfer hs).lab_mem y).mpr hy
  simp only [here, dome, Kin.inner]
  zprice [(transfer hs).cabin_price.1, h.bulk 0 _ (shell_sub hx), z_exact hx]

theorem lip_here (hs : Seating ftn Q) (h : CostB v (F - G)) :
    Cost v (here Q F - here Q G) := by
  rw [← here_sub]
  exact cost_here hs h

theorem cost_outer (hs : Seating ftn Q) (h : Cost v c) :
    CostB (v - 2 * life) (outerB ftn Q c) := by
  refine ⟨fun θ x hx => ?_, (h.mono (by price [])).screen⟩
  simp only [outerB, outerF]
  split
  · rename_i hr
    rw [srad_eq] at hr
    have hxc : x ∈ cabinShell ftn := ⟨hx.1, hr⟩
    have hy := ((transfer hs).cabin_mem x).mpr hxc
    zprice [z_exact hxc, (transfer hs).cabin_price.1, h.bulk _ hy]
  · exact .zero

theorem scaled (hs : Seating ftn Q) (hσ : Price 0 σ.d0) (h : Cost v c) :
    CostB (v - 4 * life) (scale σ • outerB ftn Q c) :=
  ((cost_outer hs h).smul (price_scale hσ)).mono (by price [])

/-! ## Feed and load -/

variable [Feedback] {N : Panel} {χ : Signal} {b b' h k : Burden} {z : ℝ}

structure Setup (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden)
    (χ : Signal) (z : ℝ) : Prop where
  ready : Ready N (here Q b)
  sound : Reliable N.q cycle (here Q b)
  speed : Price 0 σ.d0
  seating : Seating ftn Q
  tone : Kiosk.Tone N χ
  cost : SigCost z χ

/-- Price on the feed. -/
abbrev rate (z : ℝ) : ℝ := z - postage - 4 * life

/-- Lipschitz price. -/
def move (N : Panel) (z : ℝ) : ℝ := min (-braceFee N.q) (rate z)

/-- Control part of the differential. -/
def dFeed (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) (h : Burden) :
    Burden :=
  scale σ • outerB ftn Q (dImpulse N (here Q b) χ (here Q h))

theorem load_eq (N σ Q b χ) :
    load N σ Q b χ =
      (res σ.ν b.1, (brace N.q (here Q b)).2) + feed N σ Q b χ := rfl

theorem dLoad_eq (N σ Q b χ h) :
    dLoad N σ Q b χ h =
      (linRes σ.ν b.1 h.1, (dBrace N.q (here Q b) (here Q h)).2) +
        dFeed N σ Q b χ h := rfl

namespace Setup
variable [RelayTheory] (s : Setup N σ Q b χ z)
include s

theorem cost_feed : CostB (rate z) (feed N σ Q b χ) :=
  scaled s.seating s.speed (((console s.ready).output s.tone).cost s.cost)

theorem lip_feed (wb : Wide cycle N.q.width (here Q b'))
    (hv : postage ≤ v) (hh : Cost v (here Q b' - here Q b)) :
    CostB (v + rate z) (feed N σ Q b' χ - feed N σ Q b χ) := by
  unfold feed
  rw [← smul_sub, ← outer_sub]
  exact (scaled s.seating s.speed
    ((console s.ready).stability s.tone s.cost wb hv hh).2).mono (by price [])

theorem cost_dFeed (wh : Wide cycle N.q.width (here Q h)) (hh : Cost v (here Q h)) :
    CostB (v + rate z) (dFeed N σ Q b χ h) :=
  (scaled s.seating s.speed
    (((console s.ready).differential s.tone wh).cost s.cost hh)).mono (by price [])

theorem lip_dFeed (wh : Wide cycle N.q.width (here Q h))
    (wk : Wide cycle N.q.width (here Q k)) (hh : Cost v (here Q h - here Q k)) :
    CostB (v + rate z) (dFeed N σ Q b χ h - dFeed N σ Q b χ k) := by
  apply (s.cost_dFeed (h := h - k) (by rw [here_sub]; exact wh.sub wk)
    (by rw [here_sub]; exact hh)).congr
  unfold dFeed
  rw [← smul_sub, ← outer_sub, here_sub]
  apply SameB.smul
  apply (cabin_ops s.seating small).outer_congr
  obtain ⟨ha, hb⟩ := (console s.ready).dImpulse_add s.tone (wh.sub wk) wk
  rw [sub_add_cancel] at ha hb
  exact ⟨fun _ hx => eq_sub_iff_add_eq.mpr (ha hx).symm,
         eq_sub_iff_add_eq.mpr hb.symm⟩

end Setup

private theorem bundle {v z : ℝ} {f : LabTen} {a : Pair} {G : Burden}
    (ha : Cost (v - braceFee N.q) a) (hg : CostB (v + rate z) G) :
    CostB (v + move N z) ((f, a.2) + G - (f, 0)) := by
  have hb : CostB (v - braceFee N.q) ((f, a.2) - (f, 0)) := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero]
    exact ⟨fun _ _ _ => .zero, ha.screen⟩
  rw [add_sub_right_comm]
  exact (hb.mono (add_le_add le_rfl (min_le_left ..))).add
    (hg.mono (add_le_add le_rfl (min_le_right ..)))

namespace Setup
variable [BraceTheory] (s : Setup N σ Q b χ z)
include s

theorem ops : BraceOps N.q cycle :=
  BraceTheory.ops s.ready.worthy.toShape cycle_pos

variable [RelayTheory]

theorem cost_dLoad (wh : Wide cycle N.q.width (here Q h)) (hh : Cost v (here Q h)) :
    CostB (v + move N z)
      (dLoad N σ Q b χ h - (linRes σ.ν b.1 h.1, 0)) :=
  bundle (dBrace_cost s.ops s.sound wh hh) (s.cost_dFeed wh hh)

theorem lip_dLoad (wh : Wide cycle N.q.width (here Q h))
    (wk : Wide cycle N.q.width (here Q k)) (hh : Cost v (here Q h - here Q k)) :
    CostB (v + move N z)
      (dLoad N σ Q b χ h - dLoad N σ Q b χ k -
        (linRes σ.ν b.1 h.1 - linRes σ.ν b.1 k.1, 0)) := by
  rw [dLoad_eq, dLoad_eq, add_sub_add_comm]
  exact bundle (dBrace_lip s.ops s.sound wh wk hh) (s.lip_dFeed wh wk hh)

theorem lip_load (rb : Reliable N.q cycle (here Q b'))
    (hv : postage ≤ v) (hh : Cost v (here Q b' - here Q b)) :
    CostB (v + move N z)
      (load N σ Q b' χ - load N σ Q b χ - (res σ.ν b'.1 - res σ.ν b.1, 0)) := by
  rw [load_eq, load_eq, add_sub_add_comm]
  exact bundle (brace_lip s.ops rb s.sound hh) (s.lip_feed rb.wide hv hh)

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Coda
