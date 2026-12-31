module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Axis
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sections and axis degrees interface

Paper 9 S4–5; includes elementary whole-model χ formulas needed early
in descent.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal

namespace Fam

variable {D : DivSys} (F : Fam D)

structure AxisFacts : Prop where
  turn_sect (d) (M : F.Model) (x y) :
    F.turn d (M.sect x y) = (twist d M).sect x y
  cut_sect (p) (M : F.Model) (x y) :
    F.cut p (M.sect x y) = (twist (-(p : D)) M).sect x y
  koszul (d e) (M : F.Model) (x y) :
    (twist d M).sect x y ⊓ (twist e M).sect x y = (twist (d ⊓ e) M).sect x y
  /-- Exact meets for disjoint changes. -/
  sect_meet {d e} (h : d ⊓ e = 0) {M N : F.Model}
      (hm : LeOff d M N) (hn : LeOff e N M) (x y) :
    (M ⊓ N).sect x y = M.sect x y ⊓ N.sect x y
  sect_bot (M : F.Model) (y) : M.sect ⊥ y = M.val ⊓ F.rep y
  sect_all (M : F.Model) : M.sect ⊥ ⊤ = M.val
  hilb_all (M : F.Model) (w) : M.hilb ⊥ ⊤ w = F.ell w M.val ⊥
  hilb_twist_pr (p : D.pr) (M : F.Model) (x y w) :
    (twist (p : D) M).hilb x y w = M.hilb x y (w + D.deg p)
  good_bot : F.Good ⊥
  good_top : F.Good ⊤
  good_inf {x y} (hx : F.Good x) (hy : F.Good y) : F.Good (x ⊓ y)
  good_sup {x y} (hx : F.Good x) (hy : F.Good y) : F.Good (x ⊔ y)
  dense_good : Dense {x | F.Good x}
  good_charge (M : F.Model) (i) {x} (hx : F.Good x) :
    ((M.charge i x).toReal : EReal) = M.charge i x
  charge_bot (M : F.Model) (i) : M.charge i ⊥ = 0
  charge_top (M : F.Model) (i) : (M.charges i : EReal) = M.charge i ⊤
  charge_change {M N : F.Model} (h : M ≤ N) (i) {x} (hx : F.Actual x) :
    N.charge i x = M.charge i x + (F.beta i (N.val ⊓ F.rep x) M.val : EReal)
  axis_limit (M : F.Model) (i x) : M.axis i x = M.axisLimit i x
  charge_le_axis (M : F.Model) (i) {x} (hx : F.Actual x) :
    M.charge i x ≤ M.axis i x
  axis_change {M N : F.Model} (h : M ≤ N) (i) {x} (hx : F.Actual x) :
    N.axis i x = M.axis i x + (F.beta i (N.val ⊓ F.rep x) M.val : EReal)
  axis_mono {M N : F.Model} (h : M ≤ N) (i x) : M.axis i x ≤ N.axis i x
  axis_total (M : F.Model) (i) : (M.axis i).total = M.charges i
  axis_twist (d) (M : F.Model) (i x) :
    (twist d M).axis i x = M.axis i x + ↑(D.deg d i * rk x)
  axis_upper {M : F.Model} {d} (h : M ≤ F.line d) (i x) :
    M.axis i x ≤ ↑(D.deg d i * rk x)
  axis_upper' {M : F.Model} {d} (h : F.line d ≤ M) (i x) :
    M.axis i x ≤ ↑(M.charges i - D.deg d i * (1 - rk x))
  charges_line (d) : (F.line d).charges = D.deg d
  charges_free : F.free.charges = 0
  charges_twist (d) (M : F.Model) :
    (twist d M).charges = M.charges + D.deg d
  charges_sub {M N : F.Model} (h : M ≤ N) (i) :
    N.charges i - M.charges i = (F.beta i N.val M.val).toReal
  charges_mono : Monotone (fun M : F.Model => M.charges)
  charges_modular (M N : F.Model) :
    M.charges + N.charges = (M ⊔ N).charges + (M ⊓ N).charges
  band_profit (M : F.Model) (i a) :
    (F.band i a M.val ⊥).toReal = (M.axis i).profit (-a)
  sweep_opt {M : F.Model} {n : F} (hn : n ≤ M.val) {i u}
      (hs : SpansDir F.ell (fun p => F.cut p) i u n)
      (hf : ∀ w : Width, w i < u → F.ell w M.val n = 0) :
    (M.axis i).net (-u) (F.gen n) = ↑((M.axis i).profit (-u))
  /-- Prefix axis estimate, including endpoints of infinite negative charge:
  actual cuts only are required here. -/
  charge_limit (M : F.Model) (i) {x} (hx : F.Actual x) :
    Tendsto (fun a =>
      (F.band i a (M.val ⊓ F.rep x) ⊥ : EReal) - ↑(rk x * a)) atTop (𝓝 (M.charge i x))
  chi_ne_top (M : F.Model) : M.chi ≠ ⊤
  chi_limit (M : F.Model) : Tendsto (M.resid ⊥ ⊤) atTop (𝓝 M.chi)
  chi_le {M : F.Model} {d} (h : F.line d ≤ M) {w} (hw : -D.deg d ≤ w) :
    M.chi ≤ M.resid ⊥ ⊤ w
  resid_anti {M : F.Model} {d} (h : F.line d ≤ M)
      {u v} (hu : -D.deg d ≤ u) (hv : u ≤ v) :
    M.resid ⊥ ⊤ v ≤ M.resid ⊥ ⊤ u
  chi_free : F.free.chi = 0
  chi_super (M N : F.Model) : M.chi + N.chi ≤ (M ⊔ N).chi + (M ⊓ N).chi
  finiteChi_line (d) : (F.line d).FiniteChi
  chi_twist_pr (p : D.pr) (M : F.Model) :
    (twist (p : D) M).chi = M.chi + ↑(quad (D.deg p) + polar (D.deg p) M.charges)
  poly_all (M : F.Model) (w) :
    M.poly ⊥ ⊤ w = quad w + polar M.charges w
  resid_all (M : F.Model) (w) :
    M.resid ⊥ ⊤ w = ↑((F.ell w M.val ⊥).toReal - (quad w + polar M.charges w))

/-- Global section/axis theory. -/
class AxisAPI : Prop where
  ax {D : DivSys} (F : Fam D) [F.Sound] : F.AxisFacts

export AxisAPI (ax)

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
