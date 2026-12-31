module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Series
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Radius
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

noncomputable section

section
open scoped Dominance Price

/-!
# Expansions: vector fields, Borel realization and rapid remainders

* Conormal first derivatives preserve expansions on the two rims.
* Elementary fields include pure terms cut off at the center on
  the inner face.
* `realize` and `Plan.series`: Borel summation. Preserves temporal
  and angular supports of the series. Can impose shrinking radial
  support as well.
* Rapid remainders (series identically zero) are stable under
  derivatives and multiplication by fields with expansions. On the
  outer face they extend regularly through the axis.
* Abstract indicial solver `Gear`: recursion on terms, Borel sum
  the corrections; solve the equation up to rapid remainder.

See `Taylor` for expansions arising from more regular settings.
-/

open scoped Accelerate
open Gauge Topology Filter

variable {G : Gauge} {h : Hub} {f : Face} {u : ℋ W} {n j : ℕ}
variable {g : ℋ (ℕ → W)}

@[expose] public section

/-! ### Conormal derivatives -/

def fee (r : Pt → ℝ) (i : Fin 4) : Pt → ℝ := if i = 0 then 1 else r

/-- Conormal first derivative. No radial factor on the time derivative. -/
def Z (r : Pt → ℝ) (i : Fin 4) (u : W) : W := fun x => fee r i x • pd i u x

@[simp] theorem Z_time {r : Pt → ℝ} {u : W} : Z r 0 u = pd 0 u := by funext; simp [Z, fee]
theorem Z_space {r : Pt → ℝ} {u : W} {i : Fin 3} :
    Z r i.succ u = fun x => r x • pd i.succ u x := by funext; simp [Z, fee]

@[simp] theorem Z_zero (r : Pt → ℝ) (i : Fin 4) : Z r i 0 = 0 := by
  funext; simp [Z, pd]

def rimZ (h : Hub) (i : Fin 4) (u : W) : W := chop h (Z rad i u)

@[simp] theorem rimZ_zero (h : Hub) (i : Fin 4) : rimZ h i 0 = 0 := by
  simp [rimZ, chop]

theorem Allowed.Z (hu : Allowed G h f n j u) (i : Fin 4) :
    Allowed G h f n j (rimZ h i u) where
  logs := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [rimZ, Z_time] using hu.logs.pd_time
    · simpa only [rimZ, Z_space] using hu.logs.pd_space i
  parity p := (hu.parity p).mono fun e => by rw [e, rimZ_zero]

namespace Face

theorem cat_radius {x : Pt} (hx : x ∈ f.zone h) : CAt ⊤ f.radius x := by
  cases f
  · exact cat_rad hx.2
  · exact cat_rho

theorem radius_rim {x : Pt} (hx : x ∈ f.rim h) : f.radius =ᶠ[𝓝 x] rad := by
  cases f
  · exact .rfl
  · exact rho_germ hx.2

theorem fee_rim {x : Pt} (hx : x ∈ f.rim h) (i : Fin 4) :
    fee f.radius i =ᶠ[𝓝 x] fee rad i := by
  unfold fee
  split
  · exact .rfl
  · exact radius_rim hx

end Face

theorem reg_core_rho : Regular G {x ∈ h.cyl | rad x ≤ 1} rho :=
  .inside (fun _ hx => h.barrel_mem hx.1 hx.2) (h.compact_barrel 1) (fun _ _ => cat_rho)

theorem Base.Z (hu : Base G h f u) (i : Fin 4) : Base G h f (Z f.radius i u) where
  smooth := hu.smooth.mono fun h x hx => by
    have p : CAt ⊤ (fee f.radius i) x := by
      unfold fee; split
      · exact contDiffAt_const
      · exact Face.cat_radius hx
    exact p.smul ((h x hx).pd i le_top)
  core hi := by
    subst f
    have p : Evenly G {x ∈ h.cyl | rad x ≤ 1} (fee rho i) := by
      unfold fee; split
      · exact (Regular.fixed 1).estimates
      · exact reg_core_rho.estimates
    exact p.smul ((hu.core rfl).pd i)

theorem Rate.Z {d : ℝ} (hu : Rate G h f d u) (i : Fin 4) : Rate G h f d (Z rad i u) := by
  intro x hx
  have hr : Ev (0 < rad x) := hx.mono fun p => Face.pos p
  have p : G.Sym ⊤ (fee rad i) x (cost x) (fee rad i x) := by
    unfold fee; split
    · exact Sym.fixed 1
    · exact sym_rad hr
  apply (p.smul ((hu x hx).pd i le_top)).mono
  apply Dom.refl.congr_right
  evt [hr]
  unfold cost fee
  split
  · simp
  · rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]

private theorem Z_error {u : W} {g : ℕ → W} (hu : COn ⊤ u (f.zone h))
    (hg : ∀ k < j, COn ⊤ (g k) h.cone) (i : Fin 4)
    {x : Pt} (hx : x ∈ f.rim h) :
    Z f.radius i u - below j (fun k => rimZ h i (g k)) =ᶠ[𝓝 x]
      Z rad i (u - below j g) := by
  filter_upwards [Face.fee_rim hx i, Face.open_zone.mem_nhds (Face.zone_of hx),
    h.open_cone.mem_nhds (Face.cone hx)] with y feq hy hc
  have hg' (k) (hk : k ∈ Finset.range j) := (hg k (Finset.mem_range.mp hk) y hc).diff le_top
  simp only [below, Finset.sum_apply, rimZ, chop_mem hc, Z, Pi.sub_apply, feq,
    ← Finset.smul_sum]
  have S := pd_sub i ((hu y hy).diff le_top) (DifferentiableAt.sum hg')
  have T := pd_sum i hg'
  simp only [← Finset.sum_apply] at T
  rw [T] at S
  rw [← smul_sub, ← Finset.sum_apply, ← S]; rfl

theorem Expansion.vec (hu : Expansion G h f n u g) (i : Fin 4) :
    Expansion G h f n (Z f.radius i u) (fun k => rimZ h i (g k)) := by
  have b := hu.base.Z i
  refine ⟨b.smooth, b.core, fun j => (hu.allowed j).Z i, fun j => error_rate_iff.mpr ?_⟩
  apply ((hu.error_rate j).Z i).congr
  have s : Ev (∀ k : Fin (j+1), COn ⊤ (g k) h.cone) :=
    Ev.forall_finite.mpr fun k => (hu.allowed k).logs.cOn
  evt [hu.smooth, s] with u' s
  exact fun _ hx => Z_error u' (fun k hk => s ⟨k, hk⟩) i hx

theorem Series.vec (hu : Series G h f n u g) (i : Fin 4) :
    Series G h f n (Z f.radius i u) (fun k => rimZ h i (g k)) :=
  ⟨hu.toExpansion.vec i, hu.full.mono fun h => Expansion.vec h i⟩

theorem PH.vec {u : ℋ W} (hu : PH G h f n u) (i : Fin 4) : PH G h f n (Z f.radius i u) :=
  (hu.series.vec i).ph

theorem Plain.vec {u : W} (hu : Plain h f n u) (i : Fin 4) :
    Plain h f n (Z f.radius i u) :=
  (hu.series.vec i).std.plain

theorem Plain.term_vec {u : W} (hu : Plain h f n u) (i : Fin 4) :
    term h f n (Z f.radius i u) = fun j => rimZ h i (term h f n u j) :=
  (hu.series.vec i).std.term_eq

/-! ### Elementary fields -/

/-- A log term realized as a field on one face. -/
def Face.showTerm (f : Face) (u : W) : W := match f with
  | .outer => u
  | .inner => fun x => awaken x • u x

theorem Face.showTerm_germ {u : W} {x : Pt} (hx : x ∈ f.rim h) :
    f.showTerm u =ᶠ[𝓝 x] u := by
  cases f
  · exact .rfl
  · filter_upwards [awaken_germ hx.2] with y hy
    simp [Face.showTerm, hy]

private theorem awaken_dead {u : W} {x : Pt} (hx : rad x < 1/2) :
    Face.inner.showTerm u =ᶠ[𝓝 x] 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  simp [Face.showTerm, awaken_zero hy.le]

theorem Logs.showBase {d : ℝ} (hu : Logs G h d u) : Base G h f (f.showTerm u) where
  smooth := hu.cOn.mono fun h => by
    cases f
    · exact fun _ hx => h _ (Face.cone (f := .outer) hx)
    · intro x hx
      by_cases p : 0 < rad x
      · exact cat_awaken.smul (h x ⟨hx, p⟩)
      · exact contDiffAt_const.congr_of_eventuallyEq (awaken_dead (by price))
  core hi := by
    subst f
    intro x hx
    obtain hc | hc := Ev.or_iff.mp (Ev.all (lt_or_ge (rad x) (1/2)))
    · exact Sym.zero.congr (hc.mono fun p => awaken_dead p)
    have cone : Ev (x ∈ h.cone) := (hx.and hc).mono fun ⟨p, q⟩ => ⟨p.1, by price⟩
    have near : Ev (rad x ≤ 1) := hx.mono fun p => p.2
    have hterm := hu.slack cone (δ := -1) (by norm_num) (by
      evt [near, hc]; price +logs)
    have hs : G.Sym ⊤ u x (fun _ => 1) 1 :=
      (hterm.mono (by dominance only [near, hc])).cost
        (fun i => by unfold cost; split <;> dominance only [hc])
    have b : G.Safe (h.barrel 1) x :=
      .of_compact (h.compact_barrel _) (hx.mono fun p => h.barrel_mem p.1 p.2)
    simpa [Face.showTerm] using (b.sym fun _ _ => cat_awaken).smul hs

theorem Allowed.series (hu : Allowed G h f n j u) (hh : h.Good) :
    Series G h f n (f.showTerm u) (single j u) :=
  ⟨.single hh hu.logs.showBase hu (Ev.all fun _ => Face.showTerm_germ),
    hu.full.mono fun a =>
      Expansion.single hh a.logs.showBase a (Ev.all fun _ => Face.showTerm_germ)⟩

theorem Face.radius_pos {x : Pt} (hx : x ∈ f.zone h) : 0 < f.radius x := by
  cases f
  · exact hx.2
  · exact rho_pos _

theorem cat_real {x : Pt} {u : Pt → ℝ} (hu : CAt ⊤ u x) : CAt ⊤ (fun y => (u y : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp _ hu

theorem Series.radial (hh : h.Good) (d : ℝ) (hd : f.power n j = d)
    (p : n % 4 = j % 4) :
    Series G h f n (fun x => ↑(f.radius x ^ d))
      (Corner.single j (chop h (fun x => ↑(rad x ^ d)))) := by
  apply pure hh _ _ _ _ (.fixed 1) (Ev.all fun x _ => by simp [hd]) p
  · exact Ev.all fun _ hx =>
      cat_real ((Face.cat_radius hx).rpow_const_of_ne (Face.radius_pos hx).ne')
  · intro hi; subst f
    exact .inside (fun _ hx => h.barrel_mem hx.1 hx.2) (h.compact_barrel _)
      fun _ _ => cat_real (cat_rho.rpow_const_of_ne (rho_pos _).ne')
  · exact Ev.all fun _ hx => (Face.radius_rim hx).mono fun _ e => by simp only [e]

theorem pd_tail (x : Pt) (i : Fin 4) : pd i X.tail x = X.tail (axis Pt i) := by
  simpa [pd] using X.fderiv_tail (x := x) differentiableAt_id (axis Pt i)

@[simp] theorem pd_tail_time (x : Pt) : pd 0 X.tail x = 0 := by
  rw [pd_tail]; funext i; simp [X.tail_apply, axis_apply]

@[simp] theorem pd_tail_space (x : Pt) (i : Fin 3) :
    pd i.succ X.tail x = axis (X 3) i := by
  rw [pd_tail]; funext k; simp [X.tail_apply, axis_apply]

theorem pd_rad {x : Pt} (hx : 0 < rad x) (i : Fin 3) : pd i.succ rad x = dir x i := by
  have t := rad_pos.mp hx
  unfold rad
  rw [pd_comp i.succ (differentiableAt_len t) (X.differentiable_tail _)]
  simp [Axes.coord_axis, pd_len _ t, dir]

theorem pd_stationary {f : Pt → ℝ} {x : Pt}
    (h : ∀ y, X.tail y = X.tail x → f y = f x) : pd 0 f x = 0 := by
  unfold pd
  by_cases d : DifferentiableAt ℝ f x
  · have a : X.tail (axis Pt 0) = 0 := by rw [← pd_tail x, pd_tail_time]
    have e (t : ℝ) : f (x + t • axis Pt 0) = f x := h _ (by simp [a])
    rw [← d.lineDeriv_eq_fderiv]
    simp [lineDeriv, e]
  · simp [fderiv_zero_of_not_differentiableAt d]

theorem pd_rad_time (x : Pt) : pd 0 rad x = 0 :=
  pd_stationary fun _ e => by simp [rad, e]

theorem pd_rho_time (x : Pt) : pd 0 rho x = 0 :=
  pd_stationary fun _ e => by simp [rho, awaken, rad, e]

theorem reg_unit_id : Regular G h.unit (fun x => x) :=
  .inside (fun _ hx => h.barrel_mem hx.1 hx.2.le) (h.compact_barrel 1) (fun _ _ => contDiffAt_id)

theorem Series.radiusGrad (hh : h.Good) (i : Fin 3) :
    Series G h f 0 (fun x => ↑(pd i.succ f.radius x))
      (Corner.single 0 (chop h (fun x => ↑(dir x i)))) := by
  apply pure hh _ _ _ (fun x => ↑(X.tail x i)) _ (by
    evt []; intro x hx; simp [Face.power]) rfl
  · exact Ev.all fun _ hx => cat_real ((Face.cat_radius hx).pd _ le_top)
  · intro hi; subst f; exact (reg_core_rho.pd _).clm Complex.ofRealCLM
  · evt []; intro x hx
    filter_upwards [pd_congr_ev i.succ (Face.radius_rim hx),
      h.open_cone.mem_nhds (Face.cone hx)] with y e hy
    simp only [e, pd_rad hy.2]
  · exact (reg_unit_id.apply i.succ).clm Complex.ofRealCLM

def Hub.unitBarrel (h : Hub) := {x ∈ h.barrel 1 | rad x = 1}
theorem Hub.compact_unitBarrel (h : Hub) : IsCompact h.unitBarrel :=
  (h.compact_barrel 1).inter_right (isClosed_eq continuous_rad continuous_const)
theorem Hub.sub_unitBarrel (h : Hub) : h.unit ⊆ h.unitBarrel :=
  fun _ hx => ⟨h.barrel_mem hx.1 hx.2.le, hx.2⟩

theorem Series.cut (hh : h.Good) :
    Series G h f 0 (fun x => ↑(f.cut h x))
      (Corner.single 0 (chop h (fun x => ↑(selector h x)))) := by
  apply pure hh _ _ _ (fun x => ↑(selector h x)) _ (by
    evt []; intro x hx
    have e := selector_dilate (h := h) (x := hat x) hx.2
    rw [dilate_hat] at e
    simp [Face.power, e]) rfl
  · evt []; intro x hx; apply cat_real
    cases f
    · exact cat_selector hx.2
    · exact cat_inner_cut
  · intro hi; subst f
    exact .inside (fun _ hx => h.barrel_mem hx.1 hx.2) (h.compact_barrel _)
      fun _ _ => cat_real cat_inner_cut
  · evt []; intro x hx; cases f
    · exact .rfl
    · exact (cut_germ (h := h) hx.2).mono fun _ e => by simp only [e]
  · exact .inside h.sub_unitBarrel h.compact_unitBarrel fun _ hx =>
      cat_real (cat_selector (by rw [hx.2]; norm_num))

end

/-! ### Borel realization

A genuine internal Borel sum serving the dual estimate structure.

For each term `j`, choose a threshold `m`. Cut off where `w > 2/m`
(in particular cut off near the inner core); then add these layers,
a locally finite sum. Choose the threshold high enough to enforce a
geometric bound with weight `w^(j−n−1/2)` through `j` derivatives,
using that there are rate bounds with any exponent strictly below
`j−n`. The threshold is essentially minimized subject to a lower
bound growing with `j` and also a common lower bound `q` (for
additional localization).

Assume `q` bounded up to gauge. For standard `j` we show the threshold
is also bounded up to gauge: any hyperreal growing faster than the gauge
would meet the requirements, so use underspill. In this range of
thresholds, cutting off doesn't affect the expansion under the gauge.
Thus for series estimates split into a fixed number of layers (depending
also on number of derivatives) plus the geometrically bounded tail.
-/

namespace Borel

def base (f : Face) (x : Pt) : ℝ := f.radius x ^ f.slope

def cut (f : Face) (m : ℝ) (x : Pt) : ℝ :=
  Real.smoothTransition (2 - m * base f x)

def paint (f : Face) (m : ℝ) (u : W) : W :=
  fun x => cut f m x • f.showTerm u x

section

variable {x : Pt}

theorem cat_base (hx : x ∈ f.zone h) : CAt ⊤ (base f) x :=
  (Face.cat_radius hx).rpow_const_of_ne (Face.radius_pos hx).ne'

theorem base_pos (hx : x ∈ f.zone h) : 0 < base f x :=
  Real.rpow_pos_of_pos (Face.radius_pos hx) _

theorem base_rim (hx : x ∈ f.rim h) : base f =ᶠ[𝓝 x] f.w :=
  (Face.radius_rim hx).mono fun _ e => by rw [base, e, Face.w]

theorem base_core (hx : rad x ≤ 1) : 1/2 < base .inner x := by
  have hr : rho x ≤ 1 := by
    unfold rho
    have : 0 ≤ awaken x := Real.smoothTransition.nonneg _
    price
  have p : 1 ≤ base .inner x :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (rho_pos x) hr (by norm_num [Face.slope])
  price

variable {m : ℝ} {a : W}

theorem cut_dead (hm : 2 < m * base f x) : cut f m x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price)

theorem paint_dead (hm : 2 < m * base f x) : paint f m a x = 0 := by
  rw [paint, cut_dead hm, zero_smul]

theorem paint_rim_far (hx : x ∈ f.rim h) (hm : 2 < m * f.w x) :
    paint f m a =ᶠ[𝓝 x] 0 := by
  rw [← (base_rim hx).eq_of_nhds] at hm
  exact ((continuousAt_const.mul (cat_base (Face.zone_of hx)).continuousAt).eventually
    (lt_mem_nhds hm)).mono fun _ p => paint_dead p

theorem paint_rim_near (hx : x ∈ f.rim h) (hm : m * f.w x < 1) :
    paint f m a =ᶠ[𝓝 x] a := by
  rw [← (base_rim hx).eq_of_nhds] at hm
  filter_upwards [(continuousAt_const.mul (cat_base (Face.zone_of hx)).continuousAt).eventually
    (gt_mem_nhds hm), Face.showTerm_germ (u := a) hx] with y p e
  change m * base f y < 1 at p
  rw [paint, e, cut, Real.smoothTransition.one_of_one_le (by price), one_smul]

theorem paint_smooth (ha : COn ⊤ (f.showTerm a) (f.zone h)) :
    COn ⊤ (paint f m a) (f.zone h) :=
  fun x hx =>
    (Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_const (c := 2)).sub ((contDiffAt_const (c := m)).mul (cat_base hx)))).smul
      (ha x hx)

end

theorem rate {d : ℝ} (hu : Rate G h f d u) {m : ℋ ℝ} (hm : Ev (0 ≤ m)) :
    Rate G h f d (paint f m u) := by
  intro x hx
  obtain e|e := Ev.or_iff.mp (Ev.all (lt_or_ge 2 (m * f.w x)))
  · exact Sym.zero.congr ((hx.and e).mono fun p => paint_rim_far p.1 p.2)
  have hmuls : G.Sym ⊤ (fun x => m * f.w x) x (cost x) 1 :=
    ((Sym.const Dom.refl).mul (sym_rad_pow (hx.mono fun p => Face.pos p) _)).mono <| by
      apply Dom.of_const (C := 2); evt [hx, hm, e]
      change ‖m * f.w x‖ ≤ _; price [Face.w_pos hx]
  have sm : G.Sym ⊤ (fun x => Real.smoothTransition (2 - m * f.w x)) x (cost x) 1 :=
    ((Sym.fixed 2).sub hmuls).drift.smoothTransition
  have p := sm.smul (hu x hx)
  simp only [one_mul] at p
  apply p.congr
  evt [hx]
  filter_upwards [Face.showTerm_germ (u := u) hx, base_rim hx] with y a b
  simp only [paint, a, cut, b]

theorem loss {d : ℝ} (hu : Rate G h f d u) (hh : h.Good)
    {m : ℋ ℝ} (hm : Ev (0 ≤ m)) (b : G.Dom m 1) (t : ℝ) :
    Rate G h f t (paint f m u - u) := by
  intro x hx
  obtain p|p := Ev.or_iff.mp (Ev.all (lt_or_ge (m * f.w x) 1))
  · apply Sym.zero.congr
    evt [hx, p]
    simpa using! (paint_rim_near (a := u) hx p).sub (Filter.EventuallyEq.refl _ u)
  apply (((rate hu hm).sub hu) x hx).mono
  have z : Ev (0 < f.w x) := hx.mono fun p => Face.w_pos p
  have z' : Ev (f.w x ≤ 1) := hx.mono fun p => Face.w_le hh p
  dominance only [p, z, z', b]

/-- Geometric bound imposed on cut term. -/
def Stamp (h : Hub) (f : Face) (n j : ℕ) (q : ℝ) (u : W) (m : ℝ) : Prop :=
  max q (j + (4:ℝ)) ≤ m ∧
  ∀ x ∈ f.rim h, ∀ l : List (Fin 4), l.length ≤ j →
    ‖pds l (paint f m u) x‖ ≤
      (1/2 : ℝ) ^ j * |f.w x ^ (j - 1/2 - (n:ℝ)) * (l.map (cost x)).prod|

theorem exists_stamp (hh : h.Good) (hu : Allowed G h f n j u)
    {q : ℋ ℝ} (hq : G.Dom q 1) :
    ∃ m : ℋ ℝ, G.Dom m 1 ∧ Ev (1 ≤ m ∧ Stamp h f n j q u m) := by
  apply Dom.underspill
  intro m big hm
  have mpos : Ev (0 ≤ m) := hm.mono fun p => by price
  refine Ev.and_iff.mpr ⟨?_, ?_⟩
  · have p : Ev (max |q| (j + (4:ℝ)) < m) := by dominance only [big, hq, mpos]
    evt [p]; price
  refine Ev.forall_imp.mpr fun x hx => Ev.forall_words fun l _ => ?_
  obtain e|e := Ev.or_iff.mp (Ev.all (lt_or_ge 2 (m * f.w x)))
  · evt [hx, e]
    rw [pds_congr _ (paint_rim_far hx e), show pds l (0 : W) x = 0 from pds_zero _, norm_zero]
    exact mul_nonneg (by positivity) (abs_nonneg _)
  have z : Ev (0 < f.w x) := hx.mono fun p => Face.w_pos p
  have h₂ := (rate (hu.rate hh (show j-1/4-(n:ℝ) < _ by price)) mpos x hx).bound l le_top
  dominance +defeq only [big, mpos, e, z, h₂]

def thresh (h : Hub) (f : Face) (n : ℕ) (q : ℝ) (g : ℕ → W) (j : ℕ) : ℝ :=
  Classical.epsilon fun m =>
    Stamp h f n j q (g j) m ∧ ∀ k, Stamp h f n j q (g j) k → m < k + 1

variable {q : ℋ ℝ}

theorem threshold (hh : h.Good) (hu : Allowed G h f n j (g j)) (hq : G.Dom q 1) :
    G.Dom (thresh h f n q g j) 1 ∧ Ev (Stamp h f n j q (g j) (thresh h f n q g j)) := by
  obtain ⟨m, b, p⟩ := exists_stamp hh hu hq
  have H : Ev (Stamp h f n j q (g j) (thresh h f n q g j) ∧
      |thresh h f n q g j| ≤ m+1) := by
    evt [p]
    let S : Set ℝ := {k | Stamp h f n j q (g j) k}
    have low : BddBelow S := ⟨_, fun _ h => h.1⟩
    have t : thresh h f n q g j ∈ S ∧
        ∀ k ∈ S, thresh h f n q g j < k + 1 := by
      apply Classical.epsilon_spec (p := fun x => x ∈ S ∧ ∀ k ∈ S, x < k + 1)
      obtain ⟨k, a, b⟩ := exists_lt_of_csInf_lt (s := S) ⟨m, p.2⟩
        (show sInf S < sInf S + 1 by price)
      exact ⟨k, a, fun y hy => lt_of_lt_of_le b (add_le_add (csInf_le low hy) le_rfl)⟩
    exact ⟨t.1, by price only [t.1.1, t.2 m p.2]⟩
  obtain ⟨ha, hb⟩ := Ev.and_iff.mp H
  exact ⟨by dominance only [hb, b], ha⟩

def layer (h : Hub) (f : Face) (n : ℕ) (q : ℝ) (g : ℕ → W) (j : ℕ) : W :=
  paint f (thresh h f n q g j) (g j)

def total (L : ℕ → W) (x : Pt) : ℂ := ∑ᶠ j, L j x

/-- Ordinary properties used for tail control. -/
structure Done (h : Hub) (f : Face) (n : ℕ) (q : ℝ) (g : ℕ → W) : Prop where
  smooth (j : ℕ) : COn ⊤ (layer h f n q g j) (f.zone h)
  stamp (j : ℕ) : Stamp h f n j q (g j) (thresh h f n q g j)

namespace Done

section
variable {q : ℝ} {g : ℕ → W} {x : Pt}
local notation "L" => (layer h f n q g)
local notation "T" => (thresh h f n q g)

theorem lower (p : Done h f n q g) (j : ℕ) : 4 ≤ T j := by price [(p.stamp j).1]

theorem local_finite (p : Done h f n q g) (hx : x ∈ f.zone h) (J : ℕ) :
    ∃ N ≥ J, total L =ᶠ[𝓝 x] below N L := by
  obtain ⟨N, b⟩ := exists_nat_gt (max (J : ℝ) (2 / base f x))
  refine ⟨N, by price, ?_⟩
  have pos := base_pos hx
  have hit : 2 < N * base f x := (div_lt_iff₀ pos).mp (by price)
  filter_upwards [Face.open_zone.mem_nhds hx,
    (continuousAt_const.mul (cat_base hx).continuousAt).eventually (lt_mem_nhds hit)] with y hy e
  change 2 < N * base f y at e
  simp only [total, below, Finset.sum_apply]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  show i ∈ Finset.range N
  by_contra hn
  have ge : N ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hn)
  have t : N ≤ T i := by price only [ge, (p.stamp i).1]
  exact hi (paint_dead (e.trans_le (mul_le_mul_of_nonneg_right t (base_pos hy).le)))

theorem cat_below (p : Done h f n q g) (hx : x ∈ f.zone h) (N : ℕ) : CAt ⊤ (below N L) x := by
  simpa only [below, ← Finset.sum_apply] using
    (show CAt ⊤ (fun y => ∑ i ∈ Finset.range N, L i y) x from
      ContDiffAt.sum fun i _ => p.smooth i _ hx)

theorem cOn (p : Done h f n q g) : COn ⊤ (total L) (f.zone h) := by
  intro x hx
  obtain ⟨N, _, e⟩ := p.local_finite hx 0
  exact (p.cat_below hx N).congr_of_eventuallyEq e

theorem total_dead (p : Done h f n q g) (hx : x ∈ f.zone h) (hi : 2 < q * base f x) :
    total L x = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  apply paint_dead
  exact hi.trans_le <| mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (p.stamp i).1) (base_pos hx).le

theorem core (p : Done h .inner n q g) (hx : rad x ≤ 1) :
    total (layer h .inner n q g) =ᶠ[𝓝 x] 0 := by
  have a : ContinuousAt (base .inner) x :=
    (cat_rho.rpow_const_of_ne (rho_pos x).ne').continuousAt
  filter_upwards [a.eventually (lt_mem_nhds (base_core hx))] with y hy
  change 1/2 < base .inner y at hy
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  exact paint_dead (by price only [hy, p.lower i])

open Finset

theorem pds_tail (p : Done h f n q g) (hh : h.Good)
    (hx : x ∈ f.rim h) (l : List (Fin 4)) {M : ℕ} (hl : l.length ≤ M)
    {d : ℝ} (hd : d ≤ M - 1/2 - n) :
    ‖pds l (total L - below M L) x‖ ≤ 2 * |f.w x ^ d * (l.map (cost x)).prod| := by
  obtain ⟨N, le, e⟩ := p.local_finite (Face.zone_of hx) M
  rw [pds_congr _ (e.sub (Filter.EventuallyEq.refl _ (below M L)))]
  unfold below
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono le)]
  let s := range N \ range M
  have eq : (∑ i ∈ s, L i) = fun y => ∑ i ∈ s, L i y := by simp only [← Finset.sum_apply]
  rw [eq, pds_sum l (fun i _ => (p.smooth i _ (Face.zone_of hx)).lower le_top)]
  have b : ∑ i ∈ s, (1/2:ℝ) ^ i ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := range M)) (by intros; positivity)).trans
      (by price! only [geom_sum_mul (1/2:ℝ) N, show 0 ≤ (1/2:ℝ)^N by positivity])
  apply le_trans _ (mul_le_mul_of_nonneg_right b (abs_nonneg _))
  rw [sum_mul]
  refine (norm_sum_le ..).trans <| sum_le_sum fun i hi => ?_
  have mi : M ≤ i := le_of_not_gt (mt mem_range.mpr (Finset.mem_sdiff.mp hi).2)
  have stamp := (p.stamp i).2 x hx l (hl.trans mi)
  refine stamp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Face.w_pos hx) _)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (Face.w_pos hx) (Face.w_le hh hx) (by price only [mi, hd]))
    (abs_nonneg _)

end
end Done

section
variable (hh : h.Good) (hq : G.Dom q 1) (hg : ∀ i, Allowed G h f n i (g i))
include hh hq hg

local notation "L" => (layer h f n q g)

open Finset

theorem chunk {M : ℕ} (le : j+1 ≤ M) :
    Rate G h f (j+1/2-(n:ℝ)) (below M L - below (j+1) g) := by
  have one (i : ℕ) : Ev (0 ≤ thresh h f n q g i) :=
    (threshold hh (hg i) hq).2.mono fun p => by price only [p.1]
  induction M, le using Nat.le_induction with
  | base =>
    simp only [below, ← sum_sub_distrib]
    apply Rate.sum
    intro i _
    exact loss ((hg i).rate hh (show i-(n:ℝ)-1 < _ by price))
      hh (one i) (threshold hh (hg i) hq).1 _
  | succ M le ih =>
    simp only [below_succ (j := M), add_sub_right_comm (_ : W)]
    exact ih.add (rate ((hg M).rate hh (by price only [le])) (one M))

omit hh hq hg in
theorem uc_tail (p : Ev (Done h f n q g))
    {x : ℋ Pt} (hx : Ev (x ∈ f.rim h)) (M : ℕ) : UCAt ⊤ (total L - below M L) x := by
  apply UCAt.of_ev
  evt [p, hx]
  exact (p.cOn _ (Face.zone_of hx)).sub (p.cat_below (Face.zone_of hx) M)

theorem error (p : Ev (Done h f n q g)) (j : ℕ) :
    Rate G h f (j+1/2-(n:ℝ)) (total L - below (j+1) g) := by
  intro x hx
  constructor
  · have h₁ := (chunk hh hq hg (j := j) le_rfl x hx).uc
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using!
      (uc_tail p hx (j+1)).add h₁
  · intro l le _
    let M := max (j+1) l.length
    have low := chunk hh hq hg (M := M) (le_max_left _ _) x hx
    have hi : G.Dom (pds l (total L - below M L) x)
        (f.w x ^ (j+1/2-(n:ℝ)) * (l.map (cost x)).prod) := by
      apply Dom.of_const (C := 2)
      evt [p, hx]
      exact p.pds_tail hh hx l (le_max_right _ _) (by price only [show j+1 ≤ M from le_max_left ..])
    apply (hi.add (low.bound l le)).congr
    evt [uc_tail p hx M _ le, low.uc _ le] with a b
    simpa only [Pi.sub_apply, sub_add_sub_cancel] using! (pds_add l a b).symm

theorem expansion (p : Ev (Done h f n q g)) :
    Expansion G h f n (total L) g where
  smooth := p.mono fun h => h.cOn
  core e := by
    subst f
    exact fun x hx => Sym.zero.congr ((p.and hx).mono fun ⟨p, h⟩ => p.core h.2)
  allowed := hg
  error j := Expansion.error_rate_iff.mpr (error hh hq hg p j)

end

end Borel

open Borel

/-- Borel realization; see `Plan.series`. `q` is an additional threshold:
with good hub and admissible terms, on the rim the field is zero
wherever `q * w > 2`. -/
public def realize (h : Hub) (f : Face) (n : ℕ) (q : ℝ) (g : ℕ → W) : W :=
  total (layer h f n q g)

@[expose] public section

def StdPlan (h : Hub) (f : Face) (n : ℕ) (g : ℕ → W) : Prop :=
  ∀ j, Allowed ordinary h f n j (g j)

/-- Admissible terms, both layers of estimates. -/
structure Plan (G : Gauge) (h : Hub) (f : Face) (n : ℕ) (g : ℋ (ℕ → W)) : Prop where
  allowed : ∀ j, Allowed G h f n j (g j)
  full : Ev (StdPlan h f n g)

theorem Series.plan (hu : Series G h f n u g) : Plan G h f n g :=
  ⟨hu.allowed, hu.full.mono fun p => Expansion.allowed p⟩

private theorem StdPlan.done {g : ℕ → W} (hg : StdPlan h f n g) (hh : h.Good) (q : ℝ) :
    Done h f n q g where
  smooth j := paint_smooth (Ev.const_iff.mp (Logs.showBase (hg j).logs).smooth)
  stamp j := Ev.const_iff.mp (threshold hh (hg j) (Dom.const q)).2

theorem Plan.series (hg : Plan G h f n g) (hh : h.Good)
    {q : ℋ ℝ} (hq : G.Dom q 1) : Series G h f n (realize h f n q g) g :=
  ⟨expansion hh hq hg.allowed (hg.full.mono fun p => p.done hh _),
    hg.full.mono fun p => expansion hh (Dom.const _) p (Ev.const_iff.mpr (p.done hh _))⟩

theorem realize_zero {g : ℕ → W} {q : ℝ} {x : Pt} (hz : ∀ j, g j x = 0) :
    realize h f n q g x = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro i; unfold layer paint
  cases f <;> simp [Face.showTerm, hz]

theorem log_dom (K : Scale) : K.g.Dom (Real.log K.val) 1 := by
  simpa only [Real.rpow_zero] using K.log_mag.1.dom

theorem Plan.localized {K : Scale} (hg : Plan K.g h .outer n g) (hh : h.Good)
    {e : ℝ} (pe : 0 < e) :
    Ev (∀ x ∈ h.punct, realize h .outer n (Real.log K.val) g x ≠ 0 → rad x ≤ e) := by
  have z : Ev (2 / e ^ (1/4 : ℝ) < Real.log K.val) :=
    K.log_tendsto.eventually (eventually_gt_atTop _)
  evt [hg.full, z] with w z
  intro x hx nz
  by_contra! p
  apply nz
  apply (w.done hh _).total_dead hx
  have lo : e ^ (1/4:ℝ) ≤ base .outer x :=
    Real.rpow_le_rpow pe.le p.le (by norm_num)
  have ep := Real.rpow_pos_of_pos pe (1/4)
  exact ((div_lt_iff₀ ep).mp z).trans_le (mul_le_mul_of_nonneg_left lo (by price only [ep, z]))

/-! ### Rapid errors -/

/-- Vanishing to all orders on a face. -/
def Rapid (G : Gauge) (h : Hub) (f : Face) (u : ℋ W) :=
  Series G h f 0 u 0

namespace Rapid
open scoped EvRW

theorem series (hu : Rapid G h f u) (hh : h.Good) (n : ℕ) : Series G h f n u 0 := by
  have q := Series.delay hu hh n
  have e : delay n 0 = 0 := by funext i; simp [delay]
  simpa only [e, zero_add] using q

theorem of_series (hh : h.Good) (hs : Series G h f n u g) (hz : Ev (g = 0)) :
    Rapid G h f u := by
  evrw [hz] at hs
  have hs' : Series G h f (0+n) u 0 := by simpa using hs
  exact Series.undelay hh hs' (Ev.all fun _ _ => rfl)

theorem zero : Rapid G h f 0 := Series.zero

theorem add {v : ℋ W} (hu : Rapid G h f u) (hv : Rapid G h f v) :
    Rapid G h f (u+v) := by
  simpa [Rapid] using Series.add hu hv

theorem neg (hu : Rapid G h f u) : Rapid G h f (-u) := by
  simpa [Rapid] using Series.neg hu

theorem sub {v : ℋ W} (hu : Rapid G h f u) (hv : Rapid G h f v) : Rapid G h f (u-v) := by
  simp_rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem sum {ι : Type} (s : Finset ι) {u : ℋ (ι → W)}
    (hu : ∀ i ∈ s, Rapid G h f (u i)) : Rapid G h f (∑ i ∈ s, u i) := by
  unfold Rapid
  simpa using! (Series.sum s (g := fun _ => 0) (fun i e => hu i e))

theorem congr (hu : Rapid G h f u) {v : ℋ W} (eq : Ev (Set.EqOn u v (f.zone h))) :
    Rapid G h f v := Series.congr hu eq

theorem rate (hu : Rapid G h f u) (hh : h.Good) (d : ℝ) : Rate G h f d u := by
  obtain ⟨j, hj⟩ := exists_nat_gt d
  simpa [below] using (hu.series hh 0).toExpansion.tail hh j (e := d) (by price)

theorem vec (hu : Rapid G h f u) (i : Fin 4) : Rapid G h f (Z f.radius i u) := by
  have z := Series.vec hu i
  simp only [Pi.zero_apply, rimZ_zero] at z
  exact z

theorem mul (hu : Rapid G h f u) {v : ℋ W} (hv : PH G h f n v)
    (hh : h.Good) : Rapid G h f (u * v) := by
  apply of_series hh (Series.mul hu hv.series hh)
  evt []; funext; simp [convolve]

theorem divRadius (hu : Rapid G h f u) (hh : h.Good) :
    Rapid G h f (fun x => (f.radius x)⁻¹ • u x) := by
  obtain ⟨n, j, a, b⟩ : ∃ n j, f.power n j = -1 ∧ n % 4 = j % 4 := by
    cases f
    · exact ⟨4, 0, by norm_num [Face.power, Face.slope]⟩
    · exact ⟨0, 4, by norm_num [Face.power, Face.slope]⟩
  apply (hu.mul (Series.radial hh _ a b).ph hh).congr
  evt []; intro x hx; simp [mul_comm, Real.rpow_neg_one (f.radius x)]

theorem pd (hu : Rapid G h f u) (hh : h.Good) (i : Fin 4) :
    Rapid G h f (pd i u) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using hu.vec 0
  · apply ((hu.vec i.succ).divRadius hh).congr
    evt []; intro x hx
    simp only [Z_space]; exact inv_smul_smul₀ (Face.radius_pos hx).ne' _

theorem classic (hu : Rapid G h f u) :
    Ev ((fun v : W => Rapid ordinary h f v) u) :=
  (Series.full hu).mono fun p => ⟨p, Ev.const_iff.mpr p⟩

end Rapid

/-! ### Zero extension of rapid outer fields -/

def extend (u : W) (x : Pt) : ℂ := if 0 < rad x then u x else 0

theorem extend_germ {x : Pt} (hx : 0 < rad x) (u : W) :
    extend u =ᶠ[𝓝 x] u :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ p => ite_eq_left p

private theorem rad_axis {x : Pt} (hx : ¬0 < rad x) (y : Pt) :
    rad y ≤ 2 * ‖y - x‖ := by
  have hx' : X.tail x = 0 := not_ne_iff.mp (mt rad_pos.mpr hx)
  have t := X.len_tail_le (y-x)
  rw [X.tail_sub, hx', sub_zero] at t
  exact t.trans (len_le_double _)

namespace Rapid

section
variable {u : W}

theorem smooth (hu : Rapid ordinary h f u) :
    COn ⊤ u (f.zone h) := Ev.const_iff.mp (Series.toExpansion hu).smooth

private theorem axis_deriv (hu : Rapid ordinary h .outer u) (hh : h.Good)
    {x : Pt} (hx : x ∈ h.dom) (hz : ¬0 < rad x) : HasFDerivAt (extend u) (0 : Pt →L[ℝ] ℂ) x := by
  obtain ⟨b, bp, r⟩ := (hu.rate hh 8).uniform_std
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c cp
  filter_upwards [h.open_dom.mem_nhds hx, Metric.ball_mem_nhds x
    (show 0 < c/(4*b) by price)] with y hy e
  simp only [extend, ite_eq_right hz, sub_zero, zero_apply]
  split_ifs with p
  · refine (r y ⟨hy, p⟩).trans ?_
    rw [Face.w_pow]; norm_num [Face.slope]
    rw [Metric.mem_ball, dist_eq_norm] at e
    calc
      _ ≤ b * (2 * ‖y-x‖)^2 := by price only [p, bp, rad_axis hz y]
      _ = (‖y-x‖ * (4*b)) * ‖y-x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lt_div_iff₀ (by price)).mp e).le (norm_nonneg _)
  · simp only [norm_zero]
    positivity

private theorem pd_ext (hu : Rapid ordinary h .outer u) (hh : h.Good) (i : Fin 4) :
    Set.EqOn (StableAttractors.pd i (extend u)) (extend (StableAttractors.pd i u)) h.dom := by
  intro x hx
  change _ = if 0 < rad x then StableAttractors.pd i u x else 0
  split_ifs with p
  · exact pd_congr _ (extend_germ p u)
  · rw [StableAttractors.pd, (axis_deriv hu hh hx p).fderiv]; rfl

private theorem diff (hu : Rapid ordinary h .outer u) (hh : h.Good)
    {x : Pt} (hx : x ∈ h.dom) : DifferentiableAt ℝ (extend u) x := by
  by_cases p : 0 < rad x
  · exact ((hu.smooth x ⟨hx, p⟩).diff le_top).congr_of_eventuallyEq (extend_germ p _)
  · exact (axis_deriv hu hh hx p).differentiableAt

theorem extend_smooth (hu : Rapid ordinary h .outer u) (hh : h.Good) :
    COn ⊤ (extend u) h.dom := by
  intro x hx
  suffices ∀ k : ℕ, CAt k (extend u) x from contDiffAt_infty.mpr (by simpa [CAt] using this)
  intro k
  induction k generalizing u with
  | zero =>
    rw [Nat.cast_zero, CAt, WithTop.coe_zero, contDiffAt_zero]
    exact ⟨_, h.open_dom.mem_nhds hx, fun _ h => (hu.diff hh h).continuousAt.continuousWithinAt⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    have m : ∀ᶠ y in 𝓝 x, y ∈ h.dom := h.open_dom.mem_nhds hx
    exact CAt.succ_of_pd (m.mono fun _ hy => hu.diff hh hy) fun i =>
      (ih (hu.pd hh i)).congr_of_eventuallyEq ((pd_ext hu hh i).eventuallyEq_of_mem m)

end

private theorem bound_ext (hu : Rapid G h .outer u) (hh : h.Good)
    {x : ℋ Pt} (hx : Ev (x ∈ h.dom)) (l : List (Fin 4)) :
    G.Dom (pds l (extend u) x) 1 := by
  induction l using List.reverseRecOn generalizing u with
  | nil =>
    by_cases e : Ev (0 < rad x)
    · have b := (hu.rate hh 0 x ((hx.and e).mono fun p => p)).val
      simp only [Real.rpow_zero] at b
      exact b.congr (e.mono fun p => (extend_germ p _).eq_of_nhds.symm)
    · apply (Dom.const (0:ℂ)).congr
      evt [Ev.not_iff.mpr e] with e
      simp [extend, e]
  | append_singleton l i ih =>
    apply (ih (hu.pd hh i)).congr
    evt [hu.classic, hx] with h₁ hx
    rw [pds_append]
    exact (pds_congr _ ((pd_ext h₁ hh i).eventuallyEq_of_mem
      (h.open_dom.mem_nhds hx))).symm

private theorem evenly (hu : Rapid G h .outer u) (hh : h.Good) :
    Evenly G h.dom (extend u) := by
  intro x hx
  exact ⟨UCAt.of_ev ((hu.classic.and hx).mono fun ⟨p, e⟩ => p.extend_smooth hh _ e),
    fun l _ _ => by simpa using bound_ext hu hh hx l⟩

theorem regular (hu : Rapid G h .outer u) (hh : h.Good) :
    Regular G h.dom (extend u) :=
  ⟨hu.evenly hh, hu.classic.mono fun p => evenly p hh⟩

end Rapid
end
end

/-!
# Abstract indicial solver

`Head` is the relation specifying an initial term. A `Gear` models
a linear operator with a simple indicial part. Solve modulo rapid
by recursion (`truck` builds partial solutions) and then Borel.
The solver also preserves sector vanishing; for Laplacian indicial
this applies only with whole spheres.

Main results in `Gear.Valid`: `series` (solution polyhomogeneous
with specified terms), `rapid` (rapid residual), `sector` (support),
`first` (vanishing at term zero).
-/
@[expose] public section

variable {G : Gauge} {h : Hub} {f : Face} {n j k m : ℕ}

open Finset

variable {u v : W} {g : ℕ → W}

/-- Leading-term relation for fields at order zero. -/
structure Head (h : Hub) (f : Face) (j : ℕ) (u a : W) : Prop where
  plain : Plain h f 0 u
  low (l : ℕ) (_ : l < j) : term h f 0 u l = 0
  top : Set.EqOn (term h f 0 u j) a h.cone

namespace Head

variable {a b : W}

theorem of_zero (hu : StdExpansion h f 0 u g) (eq : Set.EqOn (g 0) a h.cone) :
    Head h f 0 u a := ⟨hu.plain, by omega, by rwa [hu.term_eq]⟩

theorem smooth (hu : Head h f j u a) : COn ⊤ a h.cone := by
  intro x hx
  have germ := hu.top.symm.eventuallyEq_of_mem (h.open_cone.mem_nhds hx)
  exact (Ev.const_iff.mp (hu.plain.exp.allowed j).logs.cOn x hx).congr_of_eventuallyEq germ

theorem zero : Head h f j 0 0 :=
  ⟨.zero, by simp [term_zero], by rw [term_zero]; exact fun _ _ => rfl⟩

theorem add (hu : Head h f j u a) (hv : Head h f j v b) : Head h f j (u+v) (a+b) := by
  refine ⟨hu.plain.add hv.plain, fun l p => ?_, ?_⟩ <;> rw [hu.plain.term_add hv.plain]
  · simp [hu.low l p, hv.low l p]
  · intro x hx; simp [hu.top hx, hv.top hx]

theorem neg (hu : Head h f j u a) : Head h f j (-u) (-a) := by
  refine ⟨hu.plain.neg, fun l p => ?_, ?_⟩ <;> rw [hu.plain.term_neg]
  · simp [hu.low l p]
  · intro x hx; simp [hu.top hx]

theorem fixed (hh : h.Good) (c : ℂ) : Head h f 0 (fun _ => c) (fun _ => c) :=
  of_zero (Series.const hh 0 (Gauge.Dom.const c)).std
    (fun _ hx => by simp [single, chop_mem hx])

theorem mul (hu : Head h f j u a) (hv : Head h f k v b) (hh : h.Good) :
    Head h f (j+k) (u*v) (a*b) := by
  have early {r s : ℕ} (p : r < j ∨ s < k) : term h f 0 u r * term h f 0 v s = 0 := by
    rcases p with p|p
    · rw [hu.low _ p, zero_mul]
    · rw [hv.low _ p, mul_zero]
  refine ⟨hu.plain.mul hv.plain hh, fun l p => ?_, ?_⟩ <;>
    rw [hu.plain.term_mul hv.plain hh, convolve]
  · refine sum_eq_zero fun i hi => early ?_
    rw [mem_antidiagonal] at hi
    omega
  · rw [sum_eq_single_of_mem (j, k) (by simp)]
    · intro x hx; simp [hu.top hx, hv.top hx]
    · rintro ⟨r, s⟩ hi ne
      refine early (r := r) (s := s) ?_
      rw [mem_antidiagonal] at hi
      rw [Ne, Prod.mk.injEq] at ne
      omega

theorem mul_left (hu : Head h f 0 u a) (hv : Head h f j v b) (hh : h.Good) :
    Head h f j (u*v) (a*b) := by simpa only [zero_add] using hu.mul hv hh

theorem vec (hu : Head h f j u a) (i : Fin 4) :
    Head h f j (Z f.radius i u) (Z rad i a) := by
  refine ⟨hu.plain.vec i, fun l p => ?_, ?_⟩ <;> rw [hu.plain.term_vec]
  · simp only [hu.low l p, rimZ_zero]
  · intro x hx
    have germ := hu.top.eventuallyEq_of_mem (h.open_cone.mem_nhds hx)
    simp only [rimZ, chop_mem hx, Z, pd_congr i germ]

end Head

/-- Model scalar indicial operator. -/
inductive Root
  | euler (c : ℝ)
  | lap

namespace Root

def act (r : Root) (u : W) (x : Pt) : ℂ := match r with
  | .euler c => (∑ i : Fin 3, x i.succ • pd i.succ u x) + c • u x
  | .lap => rad x ^ 2 • (∑ i : Fin 3, pd i.succ (pd i.succ u) x)

/-- Right inverse to `act` on allowed terms. -/
def prim (r : Root) (h : Hub) (f : Face) (j : ℕ) (u : W) : W :=
  if j % 4 = 0 then match r with
    | .euler c => primE h (f.power 0 j) c u
    | .lap => primLap h (f.power 0 j) u
  else 0

/-- Open subcone; for Laplace must include whole spheres. -/
structure Sector (r : Root) (h : Hub) (s : Set Pt) : Prop where
  cone : s ⊆ h.cone
  isOpen : IsOpen s
  dilation {x : Pt} {t : ℝ} : x ∈ s → 0 < t → dilate t x ∈ s
  slab : r = .lap → ∀ x ∈ s, ∀ y ∈ h.cone, y 0 = x 0 → y ∈ s

theorem whole (r : Root) : Sector r h h.cone :=
  ⟨Set.Subset.rfl, h.open_cone, fun hx ht => (Hub.dilate_cone ht).mpr hx, fun _ _ _ _ p _ => p⟩

theorem degree_int (hj : j%4 = 0) : ∃ m : ℤ, f.power 0 j = m := by
  obtain ⟨l, rfl⟩ := Nat.dvd_of_mod_eq_zero hj
  cases f
  · refine ⟨l, ?_⟩; unfold Face.power Face.slope; push_cast; ring
  · refine ⟨-l, ?_⟩; unfold Face.power Face.slope; push_cast; ring

theorem allowed (r : Root) {u : ℋ W} (hu : Allowed G h f 0 j u) :
    Allowed G h f 0 j (r.prim h f j u) := by
  unfold prim
  split
  · rename_i hj
    refine ⟨?_, by omega⟩
    cases r
    · exact (hu.logs.primitive _).1
    · exact (hu.logs.primitiveLap (degree_int hj)).1
  · exact .zero

theorem act_zero (r : Root) (x : Pt) : r.act 0 x = 0 := by
  have e (i) : pd i (0:W) = 0 := by funext x; simp [pd]
  cases r <;> simp [act, e]

theorem exact_prim (r : Root) (hu : StdAllowed h f 0 j u) {x : Pt} (hx : x ∈ h.cone) :
    r.act (r.prim h f j u) x = u x := by
  unfold StdAllowed at hu
  unfold prim
  split
  · rename_i hj
    cases r with
    | euler c => exact (Ev.const_iff.mp (hu.logs.primitive c).2 x hx).1
    | lap => exact (Ev.const_iff.mp (hu.logs.primitiveLap (degree_int hj)).2 x hx).1
  · have hz : u = 0 := Ev.const_iff.mp (hu.parity (by omega))
    rw [hz, act_zero]; rfl

theorem sector_prim {r : Root} {s : Set Pt} (hs : Sector r h s)
    (hu : StdAllowed h f 0 j u) (hz : Set.EqOn u 0 s) :
    Set.EqOn (r.prim h f j u) 0 s := by
  intro x hx
  unfold StdAllowed at hu
  unfold prim
  split
  · rename_i hj
    cases r with
    | euler c =>
      exact (Ev.const_iff.mp (hu.logs.primitive c).2 x (hs.cone hx)).2
        (fun _ ht => hz (hs.dilation hx ht))
    | lap =>
      exact (Ev.const_iff.mp (hu.logs.primitiveLap (degree_int hj)).2 x (hs.cone hx)).2
        (fun y hy e => hz (hs.slab rfl x hx y hy e))
  · rfl

end Root

/-- Data needed to run the regular-singular recursion. The indicial map
is componentwise `r` after multiplication by `b`. -/
structure Gear (ι : Type) where
  op : (ι → W) → ι → W
  r : Root
  b : W

namespace Gear
variable {ι : Type}

structure Valid (L : Gear ι) (h : Hub) (f : Face) : Prop where
  good : h.Good
  multiplier (G : Gauge) : Allowed G h f 0 0 (chop h L.b)
  nz : ∀ x ∈ h.cone, L.b x ≠ 0
  ph {G : Gauge} {u : ℋ (ι → W)} : (∀ i, PH G h f 0 (u i)) → ∀ i, PH G h f 0 (L.op u i)
  sub {u v : ι → W} : (∀ i, Plain h f 0 (u i)) → (∀ i, Plain h f 0 (v i)) →
    ∀ i, Set.EqOn (L.op (u-v) i) (L.op u i - L.op v i) (f.zone h)
  germ {x : Pt} {u : ι → W} : x ∈ f.zone h → (∀ i, Plain h f 0 (u i)) →
    (∀ i, u i =ᶠ[nhds x] 0) → ∀ i, L.op u i x = 0
  indicial {j : ℕ} {u a : ι → W} : (∀ i, Head h f j (u i) (a i)) → ∀ i, ∀ x ∈ h.cone,
    term h f 0 (L.op u i) j x * L.b x = L.r.act (a i) x

section
variable (L : Gear ι) (h : Hub) (f : Face) (u : ι → W)

/-- Source for the next indicial solve. -/
def rhs (j : ℕ) (p : ι → W) (i : ι) : W :=
  -(term h f 0 (u i + L.op p i) j * chop h L.b)

/-- Partial solution (stopped just before the indicated term). -/
def truck : ℕ → ι → W
  | 0 => 0
  | j+1 => fun i => truck j i +
     f.showTerm (L.r.prim h f j (L.rhs h f u j (truck j) i))

def src (i : ι) (j : ℕ) := L.rhs h f u j (L.truck h f u j) i
def update (i : ι) (j : ℕ) := L.r.prim h f j (L.src h f u i j)

/-- Solve `u + op solve = 0` to infinite order. -/
def solve (q : ℝ) (i : ι) : W := realize h f 0 q (L.update h f u i)

theorem truck_next (i : ι) (j : ℕ) :
    L.truck h f u (j+1) i = L.truck h f u j i + f.showTerm (L.update h f u i j) := rfl
end

namespace Valid

variable {L : Gear ι} (hv : Valid L h f)
include hv

section
variable {u : ℋ (ι → W)} (hu : ∀ i, PH G h f 0 (u i))
include hu

theorem rhs {p : ℋ (ι → W)} (hp : ∀ i, PH G h f 0 (p i)) (j : ℕ) (i : ι) :
    Allowed G h f 0 j (L.rhs h f u j p i) :=
  ((((hu i).add (hv.ph hp i)).allowed j).mul (hv.multiplier G)).neg

theorem truck_ph (j : ℕ) : ∀ i, PH G h f 0 (L.truck h f u j i) := by
  induction j with
  | zero => exact fun _ => PH.zero
  | succ j ih =>
    intro i
    simp_rw [truck_next]
    exact (ih i).add ((L.r.allowed (hv.rhs hu ih j i)).series hv.good).ph

theorem allowed_src (i : ι) (j : ℕ) : Allowed G h f 0 j (L.src h f u i j) :=
  hv.rhs hu (hv.truck_ph hu j) j i

theorem allowed_update (i : ι) (j : ℕ) : Allowed G h f 0 j (L.update h f u i j) :=
  L.r.allowed (hv.allowed_src hu i j)

theorem series [Finite ι] {q : ℋ ℝ} (hq : G.Dom q 1) (i : ι) :
    Series G h f 0 (L.solve h f u q i) (L.update h f u i) := by
  refine Plan.series ⟨hv.allowed_update hu i, ?_⟩ hv.good hq
  have hall : Ev (∀ i, Plain h f 0 (u i)) := Ev.forall_finite.mpr fun i => (hu i).plain
  evt [hall] with q
  exact hv.allowed_update (fun i => (q i).series.ph) i

end

section
variable {u : ι → W} (hu : ∀ i, Plain h f 0 (u i))
include hu

theorem plain (i : ι) : Plain h f 0 (L.op u i) :=
  Ev.const_iff.mp (hv.ph (fun i => (hu i).series.ph) i).plain

theorem truck (j : ℕ) (i : ι) : Plain h f 0 (L.truck h f u j i) :=
  Ev.const_iff.mp (hv.truck_ph (fun i => (hu i).series.ph) j i).plain

theorem truck_term (i : ι) (j k : ℕ) :
    term h f 0 (L.truck h f u j i) k = if k < j then L.update h f u i k else 0 := by
  induction j with
  | zero => simp [Gear.truck, term_zero]
  | succ j ih =>
    have su := ((hv.allowed_update (fun i => (hu i).series.ph) i j).series hv.good).std
    rw [truck_next, (hv.truck hu j i).term_add su.plain, su.term_eq, Pi.add_apply, ih, single]
    by_cases e : k = j
    · subst k; simp
    · simp [e, show k < j+1 ↔ k < j by omega]

variable (q : ℝ)

theorem series_std [Finite ι] (i : ι) :
    StdExpansion h f 0 (L.solve h f u q i) (L.update h f u i) :=
  (hv.series (fun i => (hu i).series.ph) (Gauge.Dom.const q) i).std

theorem head [Finite ι] (i : ι) (j : ℕ) :
    Head h f j ((L.solve h f u q - L.truck h f u j) i) (L.update h f u i j) := by
  have su := hv.series_std hu q i
  rw [Pi.sub_apply]
  refine ⟨su.plain.sub (hv.truck hu _ _), fun l p => ?_, ?_⟩ <;>
    rw [su.plain.term_sub (hv.truck hu _ _), su.term_eq, Pi.sub_apply, hv.truck_term hu]
  · simp [p]
  · rw [ite_eq_right (lt_irrefl _), sub_zero]
    exact fun _ _ => rfl

/-- To check the `j`th term, take the difference between the solution and
the truck through terms strictly below `j`. The operator acts on this
difference at term `j` by its indicial part. By construction of `update`,
this cancels the residual of the truck at that order. -/
theorem solved [Finite ι] (i : ι) :
    term h f 0 (u i + L.op (L.solve h f u q) i) = 0 := by
  funext j x
  have sp := hv.truck hu j
  have sq := fun i => (hv.series_std hu q i).plain
  have a := hv.plain sp i
  have b := hv.plain sq i
  by_cases hx : x ∈ h.cone
  · have d := hv.indicial (fun i => hv.head hu q i j) i x hx
    have sa : StdAllowed h f 0 j (L.src h f u i j) := hv.allowed_src
      (fun i => (hu i).series.ph) i j
    have eq : L.r.act (L.update h f u i j) x = _ := L.r.exact_prim sa hx
    rw [eq, Gear.src, Gear.rhs, Pi.neg_apply, Pi.mul_apply, chop_mem hx, ← neg_mul] at d
    have e := mul_right_cancel₀ (hv.nz x hx) d
    rw [(b.sub a).term_congr (hv.sub sq sp i).symm, b.term_sub a, (hu i).term_add a] at e
    rw [(hu i).term_add b]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at e ⊢
    linear_combination e
  · exact ((hu i).add b).term_out hx

theorem sector_update {s : Set Pt} (hs : L.r.Sector h s)
    (hz : ∀ i, ∀ k ≤ j, Set.EqOn (term h f 0 (u i) k) 0 s) :
    ∀ i, Set.EqOn (L.update h f u i j) 0 s := by
  -- Zero partial solution on this sector gives zero update on it.
  have step (k : ℕ) (hk : k ≤ j) (low : ∀ i, Set.EqOn (L.truck h f u k i) 0 s) (i : ι) :
      Set.EqOn (L.update h f u i k) 0 s := by
    have a := hv.plain (hv.truck hu k) i
    apply Root.sector_prim hs (hv.allowed_src (fun i => (hu i).series.ph) i k)
    intro x hx
    have q : term h f 0 (L.op (L.truck h f u k) i) k x = 0 := by
      apply a.exp.ray_zero (hs.cone hx)
      filter_upwards [Face.eventually_rim (hs.cone hx), Face.tip_pos] with t p pt
      apply hv.germ (Face.zone_of p) (hv.truck hu k)
      intro l
      filter_upwards [hs.isOpen.mem_nhds (hs.dilation hx pt)] with y hy using low l hy
    simp [Gear.src, Gear.rhs, (hu i).term_add a, q, hz i k hk hx]
  -- Hence through stage j all partial solutions (and updates) vanish here.
  have all (k : ℕ) (hk : k ≤ j) : ∀ i, Set.EqOn (L.truck h f u k i) 0 s := by
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      have hkj : k ≤ j := by omega
      intro i x hx
      rw [truck_next, Pi.add_apply, ih hkj i hx]
      have e := step k hkj (ih hkj) i hx
      cases f <;> simp [Face.showTerm, e]
  exact step j le_rfl (all j le_rfl)

theorem out_update {x : Pt} (hx : x ∉ h.cone) (i : ι) (j : ℕ) :
    L.update h f u i j x = 0 :=
  Ev.const_iff.mp (hv.allowed_update (fun i => (hu i).series.ph) i j).logs.outside x hx

theorem sector {s : Set Pt} (hs : L.r.Sector h s)
    (hz : ∀ i k, Set.EqOn (term h f 0 (u i) k) 0 s)
    (i : ι) {x : Pt} (hx : x ∈ h.cone → x ∈ s) :
    L.solve h f u q i x = 0 := by
  apply realize_zero
  intro j
  by_cases h : x ∈ h.cone
  · exact hv.sector_update hu hs (fun i k _ => hz i k) i (hx h)
  · exact hv.out_update hu h i j

theorem first [Finite ι] (hz : ∀ i, term h f 0 (u i) 0 = 0) (i : ι) :
    term h f 0 (L.solve h f u q i) 0 = 0 := by
  rw [(hv.series_std hu q i).term_eq]
  funext x
  by_cases hx : x ∈ h.cone
  · refine hv.sector_update hu (Root.whole _) ?_ i hx
    rintro l k p
    obtain rfl : k = 0 := by omega
    rw [hz]; exact fun _ _ => rfl
  · exact hv.out_update hu hx i _

end

theorem rapid [Finite ι] {u : ℋ (ι → W)} (hu : ∀ i, PH G h f 0 (u i))
    {q : ℋ ℝ} (hq : G.Dom q 1) (i : ι) :
    Rapid G h f (u i + L.op (L.solve h f u q) i) := by
  refine Rapid.of_series hv.good ((hu i).add (hv.ph (fun i => (hv.series hu hq i).ph) i)).series ?_
  exact (Ev.forall_finite.mpr fun i => (hu i).plain).mono fun t => hv.solved t q i

end Valid
end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
