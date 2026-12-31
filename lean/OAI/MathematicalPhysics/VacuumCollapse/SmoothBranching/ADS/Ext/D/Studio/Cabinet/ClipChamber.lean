module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix

/-!
# The cabinet and its portfolio

To use a WKB studio on a chamber of one's choice, we want a
**limited** set of pens, and a customized air chosen to work
for each of those pens.

Thus we check a portfolio with weather (families of probes,
determining eligible scalar coefficients), and use its scene
for the cabinet. This file proves a criterion of openness of
the cabinet (hence authorization even for optical probing).

We check the portfolio for the cells, but need also air control
up to a few operations on the base metric. Its condition here:
healthy, det regular on weather probes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc Silo Silo.Passport Silo.Tabs
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- What it takes to authorize opening of a cabinet,
using a portfolio. -/
structure Checked (b : Cabinet) (p : Portfolio (Fin 3)) (P : Weather (Fin 3)) : Prop where
  year : p.year = b.y
  scene : p.scene = b.scene
  cue : b.cue = {f | Cue P (Function.uncurry f)}
  layers : b.Layers b.j b.k
  price : Price 0 b.Λ
  real : conj b.Λ = b.Λ
  valid : b.toll.Valid b.y b.u
  charge : b.toll.charge = b.y.x * c 70
  weather : Weather.Valid P
  broad : broad b.toll ⊆ P
  good : p.Valid P b.toll b.cells
  healthy (a x) : Healthy (p.base a x)

  width : UniformZ (1000*b.toll.charge) (Function.uncurry p.base)
  solid {a} : a ∈ P \ Passport.broad b.toll →
    Solid a.scale (fun i => Function.uncurry p.base (a.visit i))

namespace Checked

variable {b : Cabinet} {p : Portfolio (Fin 3)} {P : Weather (Fin 3)}
variable (h : b.Checked p P)
include h

theorem lobby (a) : b.lobby a = p.lobby a := by
  rw [Cabinet.lobby, ← h.scene]
  rfl

theorem air : b.A = Air P := by
  funext f
  apply propext
  rw [Cabinet.A, h.cue]
  exact ⟨fun h => h.2, fun q => ⟨q.uniform h.broad,q⟩⟩

private theorem diploma :
    Diploma b.plan b.m b.toll P (fun _ => p) (fun i => Fin.elim0 i) where
  year _ _ := h.year.trans (b.year_eq _).symm
  valid _ := h.good.mono fun _ h => (b.mem_plan.mp h).2
  after _ hx _ _ hy := by
    have e := b.occupied_eq (s := .ahead) ⟨_,hx⟩
    have f := b.occupied_eq (s := .now) ⟨_,hy⟩
    cases e.trans f.symm
  guest i := Fin.elim0 i
  beats i := Fin.elim0 i

private theorem terrain :
    b.terrain = Passport.terrain b.plan (fun _ => p) (fun i => Fin.elim0 i) := by
  rw [Cabinet.terrain, Passport.terrain, h.scene]
  congr
  exact funext fun i => Fin.elim0 i

end Checked
end

/-! ## Testing the determinant factors -/

section
open ZoomCalc Silo Silo.Passport Silo.Tabs

variable [Zoom]

private theorem background {g : Matrix (Fin 4) (Fin 4) K} (h : Healthy g) :
    Logic.Background 0 (KC.cmat g) where
  symmetric := h.symm.map _
  price := by simpa only [neg_zero] using h.price.cmat
  negative := by rw [← KC.c_det, KC.ofK_re]; exact h.det_neg
  lower := by rw [← KC.c_det, KC.ofK_re]; exact h.det_low

/-- Testing a holomorphic function of the determinant. -/
private theorem det_probe {s : Tabs.Scale} {g : s.I → Matrix (Fin 4) (Fin 4) K}
    (hs : s.Legal) (h : Solid s g) {u : KC → KC}
    (hu : ∀ p, ExactPrice p (g s.o).det →
      Hol (fun t : K => u t) (disc p (g s.o).det)) :
    s.blue (fun i => u (KC.cmat (g i)).det) := by
  simp only [← KC.c_det]
  obtain ⟨p,hp,l⟩ := h.det
  rw [add_zero] at l
  refine hs.post (u := fun t => u t) (w := p) (f := fun i => (g i).det) (hu _ hp) ⟨?_,l⟩
  let M := Matrix.of fun j k i => g i j k
  have e : M.det = fun i => (g i).det := funext fun i =>
    (Pi.evalRingHom _ i).map_det M
  rw [← e, Matrix.det_apply']
  refine Finset.sum_induction _ _ (fun _ _ => hs.add) (hs.const 0) (fun _ _ => hs.mul ?_ ?_)
  · simpa only [Pi.intCast_def] using hs.const _
  · exact Finset.prod_induction _ _ (fun _ _ => hs.mul) (hs.const 1) (fun _ _ => h.shape _ _)

private theorem hol_cast {S : Set K} : Hol (KC.ofK) S := fun _ ha _ => ha.ofK

private theorem hol_inv [ArcTheory] {p : ℝ} {a : K} (h : ExactPrice p a) :
    Hol (fun x : K => (x : KC)⁻¹) (disc p a) :=
  hol_cast.inv <| fun _ hx => ExactPrice.ofK (by simpa using h.add hx)

private theorem hol_vol [ElemTheory] {p : ℝ} {a : K} (h : ExactPrice p a) (ha : a < 0) :
    Hol (fun x : K => KC.sqrt (-(x : KC))) (disc p a) := by
  refine (hol_csqrt h.ofK.neg.low).comp hol_cast.neg fun x hx => ⟨?_,?_⟩
  · simpa [disc, sub_eq_add_neg, add_comm] using (show High p (x-a) from hx).ofK.neg
  · rw [Set.mem_ofPred, KC.neg_re, KC.ofK_re, neg_pos]
    have hh := (abs_lt.mp (High.abs_lt hx h.low)).2
    rw [abs_of_neg ha] at hh
    simpa using sub_lt_iff_lt_add.mp hh

end

/-! ## Opening -/

namespace Checked
open ZoomCalc Silo Silo.Passport Silo.Tabs

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Cabinet} {p : Portfolio (Fin 3)} {P : Weather (Fin 3)}
variable (h : b.Checked p P)
include h

private theorem venue :
    b.venue = fun a x => KC.cmat (p.base a x) := by
  funext a
  unfold Cabinet.venue
  rw [h.lobby]
  rfl

theorem clearBed :
    Crown.ClearBed (fun z : Unit × Sky => b.venue z.2) (1000 * b.toll.charge) := by
  rw [h.venue]
  exact ⟨fun _ => .matrix fun i j => (h.width.entry i j).ofK,
    fun _ _ => background (h.healthy ..)⟩

theorem venue_width :
    UniformZ (1000 * b.toll.charge) (Function.uncurry b.venue) :=
  h.clearBed.wide ()

private theorem cue_of {f : Sky → K4 → KC}
    (w : UniformZ (1000 * b.toll.charge) (Function.uncurry f))
    (s : ∀ a ∈ P \ Passport.broad b.toll, a.scale.blue
      (fun i => Function.uncurry f (a.visit i))) :
    f ∈ b.cue := by
  rw [h.cue]
  refine ⟨w.lifts, fun a ha => ?_⟩
  by_cases e : a ∈ Passport.broad b.toll
  · exact (cue_iso.mpr w).passes _ e
  · exact s _ ⟨ha,e⟩

variable [ArcTheory] [ElemTheory] [Tabs.Theory] [Pen.Glass.Theory]

theorem openned : b.Open where
  layers := h.layers
  price := h.price
  real := h.real
  valid := h.valid
  charge := h.charge
  firm := by rw [h.terrain,h.air]; exact h.diploma.firm h.valid.balanced h.weather
  aura := by rw [h.terrain]; exact h.diploma.aura
  clear := by rw [h.cue]; exact fun _ hf => Cue.lifts hf
  one := by rw [h.cue]; exact h.weather.const 1
  venue := h.clearBed
  entry i j := by
    refine h.cue_of (h.venue_width.entry i j) ?_
    rw [h.venue]
    exact fun _ ha => (h.weather _ ha.1).blueK ((h.solid ha).shape i j)
  det := by
    refine h.cue_of (h.clearBed.det ()) ?_
    rw [h.venue]
    exact fun _ ha => det_probe (u := (·⁻¹)) (h.weather _ ha.1) (h.solid ha)
      (fun _ => hol_inv)
  vol := by
    refine h.cue_of (h.clearBed.vol ()) ?_
    rw [h.venue]
    exact fun _ ha => det_probe (u := fun d => KC.sqrt (-d)) (h.weather _ ha.1) (h.solid ha)
      (fun _ hp => hol_vol hp (h.healthy ..).det_neg)
  deserves := by rw [h.terrain]; exact h.diploma.deserves

end Checked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Cabinet
