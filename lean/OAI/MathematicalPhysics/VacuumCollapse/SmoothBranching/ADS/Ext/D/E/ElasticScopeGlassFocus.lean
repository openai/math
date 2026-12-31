module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticScopeGlassLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealBooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Focusing the scene on one profile spot

Specialization of the lens guarantees to the aperture used in
the compact profile problem. In particular, the chord integrations
starting on the wax do not leave this aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Elastic Elastic.ScopeGlass Place Elastic.Taylor

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

namespace Place.Atlas
variable (a : Atlas b) (c : a.Cell) (n : Node b.page) (cash : K)

def goggle (w : ℝ) : Taylor.Scene :=
  a.glasses c n cash {x | a.Wax c n w (x,0)}

def scene : Taylor.Scene :=
  a.goggle c n cash (n.date.val + 0.2)

theorem goggle_iff (w : ℝ) (x : Oven.Pnt) :
    x ∈ (a.goggle c n cash w).area ↔
      Price (b.pp w + b.clock) (x 0) ∧
      Price (b.py w) (x 1 - a.x c n) ∧
      Price (b.py w) (x 2 - a.s c n) :=
  a.wax_iff c n w (x,0)

end Place.Atlas

namespace Elastic.ScopeGlass

def OnShift (b : Book) (w : ℝ) : Prop :=
  w ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ)

lemma shift (n : Node b.page) : OnShift b (n.date.val + 0.2) := by
  have h : (n.date.val : ℝ) ≤ Rung.steps b.page := by
    exact_mod_cast Nat.lt_succ_iff.mp n.date.isLt
  exact ⟨by positivity, by linarith⟩

structure WidthPlan (b : Book) (w : ℝ) : Prop where
  py : 0 < b.py w
  pp : b.py w < b.pp w
  dayX : b.pp w < b.dayX w
  clock : 0 < b.clock
  narrow : b.dayX w + b.clock < b.narrow
  budget : b.narrow < b.i 50

lemma widths {w} (hw : OnShift b w) : WidthPlan b w := by
  have hf : 0 < b.f := by eprice [b.yr.pos]
  have y := Book.py_range hf hw
  have p := Book.pp_range hf hw
  have x := Book.dayX_range hf hw
  exact {
    py := lt_of_lt_of_le (by eprice [hf]) y.1
    pp := lt_of_le_of_lt y.2 (lt_of_lt_of_le (by eprice [hf]) p.1)
    dayX := lt_of_le_of_lt p.2 (lt_of_lt_of_le (by eprice [hf]) x.1)
    clock := by eprice [hf]
    narrow := lt_of_le_of_lt (add_le_add x.2 le_rfl) (by eprice [hf])
    budget := by eprice [hf]
  }

variable {a : Atlas b} {c : a.Cell} {n : Node b.page} {cash : K} {w : ℝ}

lemma WidthPlan.pulse (hw : WidthPlan b w) : b.pp w + b.clock < b.narrow :=
  (add_lt_add_left hw.dayX _).trans hw.narrow

lemma WidthPlan.py_lt (hw : WidthPlan b w) : b.py w < b.pp w + b.clock :=
  hw.pp.trans (lt_add_of_pos_right _ hw.clock)

lemma goggle_add {x y : Oven.Pnt} (hx : x ∈ (a.goggle c n cash w).area)
    (hp : Price (b.pp w + b.clock) (y 0))
    (hf : Price (b.py w) (y 1))
    (hg : Price (b.py w) (y 2)) :
    x + y ∈ (a.goggle c n cash w).area := by
  rw [a.goggle_iff] at hx ⊢
  simp only [Pi.add_apply, add_sub_right_comm]
  exact ⟨hx.1.add hp, hx.2.1.add hf, hx.2.2.add hg⟩

lemma goggle_wide (hv : a.Venue) (hc : a.works c n.job) (hw : OnShift b w) :
    Wide b (a.goggle c n cash w).area := by
  have h := widths hw
  constructor
  · have hcent := (hv.turf hc).center (n:=n) rfl
    intro x hx
    rw [a.goggle_iff] at hx
    rw [price_pi_iff]
    intro i
    fin_cases i
    · exact hx.1.mono (h.py.trans h.py_lt).le
    · show Price 0 (x 1)
      rw [← sub_add_cancel (x 1) (a.x c n)]
      exact (hx.2.1.mono h.py.le).add (hcent.apply 2)
    · show Price 0 (x 2)
      rw [← sub_add_cancel (x 2) (a.s c n)]
      exact (hx.2.2.mono h.py.le).add (hcent.apply 3)
  · intro x hx y hy
    have p := (mem_disc.mp hy).price
    rw [← add_sub_cancel x y]
    have st := (h.pulse.trans h.budget).le
    have sy := h.py_lt.le.trans st
    exact goggle_add hx ((p.apply 0).mono st) ((p.apply 1).mono sy) ((p.apply 2).mono sy)

lemma goggle_through (hw : OnShift b w) {l : Rail}
    (lx : Price 0 l.x)
    (lt : Price b.narrow (l.tilt (a.goggle c n cash w))) :
    Through (a.goggle c n cash w) l := by
  intro x hx t ht
  have tp : Price 0 t := Price.one.of_abs_le (by rw [abs_of_nonneg ht.1, abs_one]; exact ht.2)
  have dp : Price (b.py w) (t * ((a.goggle c n cash w).sRef - x 2)) :=
    (tp.mul (((a.goggle_iff ..).mp hx).2.2.sub_symm)).mono (zero_add _).ge
  have h := widths hw
  exact goggle_add hx ((dp.mul lt).mono (h.pulse.le.trans <| le_add_of_nonneg_left h.py.le))
    ((dp.mul lx).mono (by rw [add_zero]))
    ((dp.mul (Price.one (A := K))).mono (by rw [add_zero]))

lemma scene_wide (hv : a.Venue) (hc : a.works c n.job) :
    Wide b (a.scene c n cash).area :=
  goggle_wide hv hc (shift n)

variable [FrameTheory]

lemma Reading.goggle {l} (r : Reading b (a.goggle c n cash w) l)
    (hw : OnShift b w) : l.Valid (a.goggle c n cash w) Rung.freq :=
  r.valid (goggle_through hw r.x r.tilt)

lemma Reading.scene {l} (r : Reading b (a.scene c n cash) l) :
    l.Valid (a.scene c n cash) Rung.freq :=
  Reading.goggle r (shift n)

end Elastic.ScopeGlass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
