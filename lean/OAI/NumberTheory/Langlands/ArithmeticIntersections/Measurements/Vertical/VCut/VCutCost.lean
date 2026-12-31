module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.VCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyConvex
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.SupplyScalar

/-!
The finite cut: price formula and rails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}


namespace VCut

variable {v : VCut} {l : ℕ} {b s : ℝ}

theorem Good.cutLine (h : v.Good) :
    cutLine (v.port l b) s = v.line s := by
  dsimp [Vertical.cutLine,port,line]
  have := sub_ne_zero.mpr h.row_ne.symm
  field_simp
  ring

theorem Good.cutPrice (h : v.Good) {S : Scale} (f : Frame S) :
    cutPrice f (v.port l b) = v.fee f.m := by
  rw [Vertical.cutPrice,h.port_hi,h.port_lo,
    show v.hi - v.lo = 2 * v.span by unfold VCut.hi VCut.lo; ring]
  dsimp [port,fee]
  rw [line_row,line_power,
    show _ - _ = 2 * v.span * |v.slope| by ring,
    mul_left_comm (f.m:ℝ),
    ← div_div,
    div_self (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h.1.ne')]

variable [GateAPI] [Nontrivial N] [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {o : Var} {Z : Signal p L}

/-- A vertical split has independent price, if ready and supplied. -/
theorem Good.cut (h : v.Good) (hK : K.Good) (ho : o ∉ K.osc.dom)
    (hr : K.Ready (v.port l b) Z)
    (hs : Supply c P K (0,v.t) Z v.grade) :
    Bounded c P K (K.insert o (v.port l b) Z) (v.fee c.frame.m) (v.fee c.frame.m) := by
  rw [← h.cutPrice (l := l) (b := b) c.frame]
  refine (GateAPI.law c P K).cut hK ho h.gap hr.isLive (hK.insert ho hr) ?_
  rw [h.cutLine]
  simpa [port] using hs

variable [Process] [Helpers]

omit [GateAPI] in
private theorem interp {t r : ℝ}
    (h : Supply c P K (0,t) Z (v.line t))
    (h' : Supply c P K (0,r) Z (v.line r))
    (hs : s ∈ Set.Icc t r) :
    Supply c P K (0,s) Z (v.line s) := by
  rw [← segment_eq_Icc (hs.1.trans hs.2)] at hs
  obtain ⟨a,d,ha,hd,he,rfl⟩ := hs
  obtain rfl : a = 1-d := by linarith
  rw [smul_eq_mul,smul_eq_mul,
    show v.line ((1-d)*t+d*r) = (1-d)*v.line t+d*v.line r by unfold line; ring]
  exact h.vertical_interp h' ⟨hd,by linarith⟩

theorem Installed.supply (h : v.Installed K o Z)
    (hz : Supply c P K (0,v.t) Z v.grade) :
    (∀ s ∈ Set.Icc v.t v.hi, Supply c P K (0,s) (v.right o Z) (v.line s)) ∧
    (∀ s ∈ Set.Icc v.lo v.t, Supply c P K (0,s) (v.left o Z) (v.line s)) := by
  obtain ⟨l,b,he⟩ := h.port
  have hr := (GateAPI.law c P K).supply_row hz.good h.mem
  have hp := (GateAPI.law c P K).supply_power hz.good h.mem
  have hc := (GateAPI.law c P K).center hz.good h.mem
  rw [he,h.good.cutLine,h.delta,h.power] at hc
  rw [he] at hr hp
  rw [h.power] at hp
  dsimp only [VCut.port] at hc hr hp
  obtain ⟨hr',hp'⟩ := hc (by simpa using hz)
  rw [right,left_eq]
  simp only [VCut.row, VCut.power] at hr hp
  by_cases hs : 0 < v.slope
  · rw [ite_eq_left hs] at hr hp
    rw [ite_eq_left hs,ite_eq_left hs]
    exact ⟨fun _ => interp hp' hp,fun _ he => (interp hr hr' he).neg⟩
  · rw [ite_eq_right hs] at hr hp
    rw [ite_eq_right hs,ite_eq_right hs]
    exact ⟨fun _ he => (interp hr' hr he).neg,fun _ => interp hp hp'⟩

omit [Process] [Helpers] in
theorem Good.install (h : v.Good) (hz : K.Live v.t Z)
    (hs : Supply c P K (0,v.t) Z v.grade) :
    ∃ J o, Bounded c P K J (v.fee c.frame.m) (v.fee c.frame.m) ∧ v.Installed J o Z := by
  obtain ⟨o,ho⟩ := Infinite.exists_notMem_finset K.osc.dom
  obtain ⟨_,_,hr⟩ := h.exists_ready hs.good hz
  exact ⟨_,_,h.cut hs.good ho hr hs,h.insert ho⟩

end VCut

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
