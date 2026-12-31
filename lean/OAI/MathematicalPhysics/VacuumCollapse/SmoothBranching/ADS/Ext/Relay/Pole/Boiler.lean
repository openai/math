module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Locator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Drizzle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal

/-!
# Polar kit widths

Analytic widths obtained by checking the nominal metric along and around
one whole shot, and in a dark trench region. Conclusion: launch, chart
and inversion widths in normalized coordinates; solubility for the
drizzle engine (so the warranties work for lens widths too); and pulse
analytic credit at a slightly different width.

In every era we guarantee one base width and cash the potentially
improved aperture charges, over large sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo ZoomCalc.Cart Set ZoomCalc.BigZ DSL
open scoped Matrix

section
open scoped ZoomCalc.Brace
variable [Zoom]

/-! ## Motion profile -/

namespace Bay
variable (B : Bay K)

/-- Always in the no-wind pose. -/
def air (u : ℝ) : Drizzle.Profile := .pace ⟨B.s,u⟩

open Classical in
def ruler : Drizzle.Ruler :=
  if h : B.Positive then
    { toFun := B.dnorm
      map_add' := fun _ _ => ext3 rfl (add_div ..) (add_div ..)
      map_smul' := fun _ _ => ext3 rfl (mul_div_assoc ..) (mul_div_assoc ..)
      invFun := B.dlabel
      left_inv := h.dlabel_dnorm
      right_inv := h.dnorm_dlabel }
  else .refl ..

theorem Positive.ruler {B : Bay K} (h : B.Positive) (x) :
    B.ruler x = B.dnorm x := by
  rw [Bay.ruler, dite_eq_left h]; rfl

/-- Packaged coordinates for checking widths. -/
def step (c : K × V4 K) : Heel.Step := (c.1,B.param gloss c.2)

def ofStep (e : Heel.Step) := (e.1,B.normCoord gloss e.2)

namespace Positive
variable {B} (h : B.Positive)
include h

theorem slope (x y) :
    B.ruler (B.label x - B.label y) = x - y := by
  rw [B.label_sub, h.ruler, h.dnorm_dlabel]

theorem step_ofStep (e) : B.step (B.ofStep e) = e :=
  Prod.ext rfl (h.param_normCoord _)

theorem ofStep_step (x) : B.ofStep (B.step x) = x :=
  Prod.ext rfl (h.normCoord_param _)
end Positive

theorem step_hol (s) : Hol B.step s :=
  Hol.id.fst.pair ((B.hol_param univ).comp Hol.id.snd (fun _ _ => trivial))

theorem ofStep_hol (s) : Hol B.ofStep s :=
  Hol.id.fst.pair ((B.hol_normCoord univ).comp Hol.id.snd (fun _ _ => trivial))
end Bay

namespace Lode.Temper
variable {B : Bay K} {β : ℝ} (h : Lode.Temper B β)
include h

theorem ruler_det :
    B.ruler.toLinearMap.det = 1/(B.s*B.h)/B.p := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, h.ruler, Bay.dnorm, div_eq_mul_inv]

variable {u t : ℝ}

theorem air_det : ExactPrice 0 ((B.air u).σ * B.ruler.toLinearMap.det) := by
  rw [h.ruler_det]
  change ExactPrice 0 (B.s * _)
  zprice [h.cost, h.coin_h, h.grain]

theorem air_valid (hu : 0 ≤ u) : (B.air u).Valid :=
  ⟨hu, h.cost.price.mono h.beta, h.s.ne', Price.one⟩

theorem enough (ut : u + β ≤ t) : (B.air u).Enough B.ruler t :=
  ⟨(le_add_of_nonneg_right h.beta).trans ut,
    fun hl => h.ruler _ ▸ h.high_dnorm (hl.mono ut)⟩

theorem run_step {x y} :
    (B.air u).run B.ruler (B.step x) (B.step y) ↔ y ∈ disc u x := by
  rw [Bay.air, Drizzle.Profile.run_pace, mem_disc, high_prod_iff]
  refine and_congr Iff.rfl ?_
  let v := y.2 - x.2
  change High u (B.ruler (B.param gloss y.2 - B.param gloss x.2).1) ∧
    High u (B.param gloss y.2 - B.param gloss x.2).2 ↔ _
  rw [Bay.param_sub, h.ruler]
  change High u (B.dnorm (B.dlabel (fireLabel v))) ∧ High u (B.unit gloss * v 3) ↔ High u v
  rw [h.dnorm_dlabel]
  constructor
  · rintro ⟨a,b⟩
    rw [high_pi_iff]
    intro i
    fin_cases i
    · exact a.apply 0
    · exact a.apply 1
    · exact a.apply 2
    · change High u (v 3)
      zprice [h.coin_unit,b]
  · intro a
    unfold fireLabel
    zprice [a,h.coin_unit]

theorem run_iff {x} {e : Heel.Step} :
    (B.air u).run B.ruler (B.step x) e ↔ B.ofStep e ∈ disc u x := by
  rw [← h.run_step, h.step_ofStep]

theorem hol_step_iff {α : Type} [Arcs α] {f : Heel.Step → α} {x} :
    Hol f ((B.air u).box B.ruler (B.step x)) ↔ Hol (fun y => f (B.step y)) (disc u x) := by
  refine ⟨fun g => g.comp (B.step_hol _) (fun _ => h.run_step.mpr), fun g => ?_⟩
  have r := g.comp (B.ofStep_hol ((B.air u).box B.ruler (B.step x))) fun _ => h.run_iff.mp
  simp only [h.step_ofStep] at r
  exact r

end Lode.Temper

/-! ## Width credit -/

/-- Shortening a chord in our labels. -/
def along (c : V4 K) (t : K) :=
  withLast (fireLabel c) (c 3 * t)

theorem berth_along {c} (hc : c ∈ berth) {t} (ht : t ∈ Icc 0 1) :
    along c t ∈ berth := by
  refine ⟨hc.1,hc.2.1,?_⟩
  change |c 3 * t| ≤ 1.9
  brace [hc.2.2,ht]

variable [Request] [Design] [Forecast] [Grain] [Yard]
variable (y : Brochure) (b : Bool)

/-- Credit from the nominator for one shot;
includes the dark trench region. -/
structure Wet (v : K) (u : ℝ) (c : V4 K) : Prop where
  mem : c ∈ berth
  nonneg : 0 ≤ u
  bathed : bathed y b v u
  along {t} : t ∈ Icc 0 1 →
    Hol (Function.uncurry y.nom) (disc u (v,(kit y b v).jump (along c t)))

theorem Wet.mono {y : Brochure} {b v u c} (h : Wet y b v u c) {r} (e : u ≤ r) :
    Wet y b v r c :=
  ⟨h.mem,h.nonneg.trans e,
    fun x hx ha => (h.bathed x hx ha).mono (fun _ i => High.mono i e),
    fun i => (h.along i).mono (fun _ i => High.mono i e)⟩

/-- Credit at all labels of this cap. -/
def Soaked (u : ℝ) := ∀ v, ∀ c ∈ berth, Wet y b v u c

variable [Block]

/-- Analytic widths in return. -/
structure Shower (v : K) (u : ℝ) (c : V4 K) : Prop where
  table : Hol (fun x => (kit y b x.1).fan.table x.2) (disc u (v,fireLabel c))
  flies : let B := cape y.hall b
    (B.air u).Flies B.ruler (fun w => (kit y b w).fan.guide) (B.step (v,c))
  trust : let B := cape y.hall b
    (B.air u).Trust B.ruler (Drizzle.pose (fun w => (kit y b w).fan.guide)) (B.step (v,c))
  pos : Hol (fun x => (kit y b x.1).fan.Z x.2) (disc u (v,c))
  jump : Hol (fun x => (kit y b x.1).jump x.2) (disc u (v,c))
  loc : Hol (fun x => (kit y b x.1).loc x.2)
      {x | ((cape y.hall b).air u).grid.near (v,(kit y b v).jump c) x}
  silk : let B := cape y.hall b
    Drizzle.Silk (fun w => (kit y b w).fan.fringe) ((B.air u).box B.ruler (B.step (v,c)))

structure Water : Prop where
  shower {v u c} : Wet y b v u c → Shower y b v u c
  pulse {v u} : 0 ≤ u → bathed y b v u → 2 * y.slip.fee.wide ≤ u →
    ∀ c, Hol (fun x => (kit y b x.1).pulse x.2) (disc u (v,c))

/-! ## Improved credits -/

open Wax

/-- Era crediting. -/
structure Reservoir (e : Coupon) : Prop where
  porch : e.Fresh → ∀ d b, Soaked (e.day d) b 0
  upper {μ} : e.Upper μ → ∀ d b, Soaked (e.day d) b (Seal.upper.T e)
  lower : e.Lower → ∀ d b v, ∀ c ∈ berth, Kit.reach c ≤ 0.62^2 →
    Wet (e.day d) b v (Seal.lower.T e) c

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard]
variable [Aperture] [Vista] [Bell] [Rider]

class Boiler : Prop where
  water [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ b, Water a.b b
  soaked [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → ∀ b, Soaked a.b b a.w
  venue [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Stagebill} :
    p.OK → a.OK p → (∀ v x, 1 ≤ |x 3| → a.b.nom v x = p.venue x) → ∀ b, Soaked a.b b 0
  reservoir [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p → Reservoir e.coupon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
