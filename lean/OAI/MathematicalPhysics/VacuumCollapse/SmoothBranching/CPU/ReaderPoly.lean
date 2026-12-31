module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.P1
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Polynomial arcs

Polynomiality calculus for reader inputs.

* `ArcPoly d` works on the unit ball in the path variable.
* `APoly` imposes standardness of such a degree (relative to the year).
  It commutes even with some unrestricted constructions such as
  tuple formation, finite sum, integration and point differentiation;
  closure under powers uses standardness.

Most of the concrete-degree interpolation needed here can be inherited
from `Laser.P1`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section

noncomputable section

open Finset Filter Stab.Laser
open scoped Topology

/-! ## Arc polynomials -/

/-- A degree bound on the unit interval `[-1,1]`. -/
def ArcPoly {E : Type} [AddCommGroup E] [Module ℝ E] (d : ℕ) (f : ℝ → E) : Prop :=
  ∃ c : ℕ → E, ∀ t, |t| ≤ 1 → f t = ∑ j ∈ range (d+1), t^j • c j

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {d e : ℕ} {f g : ℝ → E}

namespace ArcPoly

lemma iff_ext : ArcPoly d f ↔ ∃ g, P1 d g ∧ ∀ t, |t| ≤ 1 → f t = g t := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨_, .series c, h⟩
  · rintro ⟨g, ⟨c, hg⟩, h⟩
    exact ⟨c, fun t ht => (h t ht).trans (hg t)⟩

lemma mono (h : ArcPoly d f) (le : d ≤ e) : ArcPoly e f := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  exact iff_ext.mpr ⟨_, p.mono le, q⟩

lemma congr (h : ArcPoly d f) (eq : ∀ t, |t| ≤ 1 → f t = g t) : ArcPoly d g := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun t ht => (eq t ht).symm.trans (hc t ht)⟩

lemma of_P1 (h : P1 d f) : ArcPoly d f :=
  iff_ext.mpr ⟨_, h, fun _ _ => rfl⟩

lemma const (x : E) : ArcPoly d (fun _ => x) := of_P1 (.const _)

lemma id : ArcPoly 1 (fun t => t) := of_P1 .id

lemma add (h : ArcPoly d f) (h' : ArcPoly d g) : ArcPoly d (fun t => f t + g t) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  obtain ⟨_, p', q'⟩ := iff_ext.mp h'
  exact iff_ext.mpr ⟨_, p.add p', fun t ht => by rw [q t ht, q' t ht]⟩

lemma map (h : ArcPoly d f) (L : E →ₗ[ℝ] F) : ArcPoly d (fun t => L (f t)) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  exact iff_ext.mpr ⟨_, p.map L, fun t ht => congrArg _ (q t ht)⟩

lemma neg (h : ArcPoly d f) : ArcPoly d (fun t => -f t) := h.map (-LinearMap.id)

lemma bilinear {G : Type} [AddCommGroup G] [Module ℝ G] {g : ℝ → F}
    (h : ArcPoly d f) (h' : ArcPoly e g) (L : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    ArcPoly (d+e) (fun t => L (f t) (g t)) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  obtain ⟨_, p', q'⟩ := iff_ext.mp h'
  exact iff_ext.mpr ⟨_, p.bilinear p' L, fun t ht => by rw [q t ht, q' t ht]⟩

lemma comp {g : ℝ → ℝ} (h : ArcPoly d f) (h' : ArcPoly e g)
    (hg : ∀ t, |t| ≤ 1 → |g t| ≤ 1) : ArcPoly (d*e) (fun t => f (g t)) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  obtain ⟨_, p', q'⟩ := iff_ext.mp h'
  exact iff_ext.mpr ⟨_, p.comp p', fun t ht => by rw [q _ (hg t ht), q' t ht]⟩

lemma sum {ι : Type} {f : ι → ℝ → E} {s : Finset ι} (h : ∀ i ∈ s, ArcPoly d (f i)) :
    ArcPoly d (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma pi {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {f : ℝ → ∀ i, E i} (h : ∀ i, ArcPoly d (fun t => f t i)) : ArcPoly d f := by
  choose c hc using h
  exact ⟨fun j i => c i j, fun t ht => funext fun i => by rw [Finset.sum_apply]; exact hc i t ht⟩

lemma pow {R : Type} [Ring R] [Algebra ℝ R] {f : ℝ → R} (h : ArcPoly d f) (n : ℕ) :
    ArcPoly (n*d) (fun t => f t ^ n) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  exact iff_ext.mpr ⟨_, p.pow n, fun t ht => by rw [q t ht]⟩

lemma prod {ι R : Type} [CommRing R] [Algebra ℝ R]
    {f : ι → ℝ → R} {s : Finset ι} (h : ∀ i ∈ s, ArcPoly d (f i)) :
    ArcPoly (s.card*d) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi]
    rw [add_comm s.card, add_mul, one_mul]
    exact (h i (mem_insert_self ..)).bilinear (ih fun j hj => h j (mem_insert_of_mem hj))
      (LinearMap.mul ℝ R)

/-! ## Interpolation -/

def node (d i : ℕ) : ℝ := i / (d+1 : ℝ)
def weight (d i : ℕ) (t : ℝ) := P1.pw d i (t * (d+1 : ℝ))

lemma node_mem {i : ℕ} (h : i ∈ range (d+1)) : |node d i| ≤ 1 := by
  have q : (i : ℝ) ≤ d+1 := by exact_mod_cast (mem_range.mp h).le
  rw [node, abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ q (by positivity)

private lemma scale_poly (p : P1 d f) (r : ℝ) :
    P1 d (fun t => f (t*r)) := by
  simpa only [smul_eq_mul, mul_one] using p.comp (P1.id.smul_const r)

lemma poly_weight {i : ℕ} (h : i ∈ range (d+1)) : P1 d (weight d i) :=
  scale_poly (P1.pw_poly (Nat.lt_succ_iff.mp (mem_range.mp h))) _

lemma interp (h : ArcPoly d f) (t : ℝ) (ht : |t| ≤ 1) :
    f t = ∑ i ∈ range (d+1), weight d i t • f (node d i) := by
  obtain ⟨_, p, q⟩ := iff_ext.mp h
  have eq := (scale_poly p (d+1 : ℝ)⁻¹).interp (t * (d+1 : ℝ))
  rw [mul_inv_cancel_right₀ (by positivity : (d+1 : ℝ) ≠ 0)] at eq
  rw [q t ht, eq]
  exact sum_congr rfl fun i hi => by rw [q _ (node_mem hi), node, div_eq_mul_inv]; rfl

lemma of_interp (h : ∀ t : ℝ, |t| ≤ 1 →
    f t = ∑ i ∈ range (d+1), weight d i t • f (node d i)) :
    ArcPoly d f :=
  iff_ext.mpr ⟨_, P1.sum (fun i hi => (poly_weight hi).smul_const (f (node d i))), h⟩

/-! ## Germ coefficients -/

private lemma coef_grid (c : ℕ → E) (hc : ∀ j > d, c j = 0)
    (r : ℝ) (hr : r ≠ 0)
    (h : ∀ i ∈ range (d+1), f (i*r) = ∑ j ∈ range (d+1), ((i:ℝ)*r)^j • c j)
    (k : ℕ) :
    ∑ i ∈ range (d+1), ((r⁻¹)^k * P1.cw d i k) • f (i*r) = c k := by
  simp only [mul_smul, ← Finset.smul_sum]
  have a : ∑ i ∈ range (d+1), P1.cw d i k • f (i*r) =
      P1.coef d (fun t => ∑ j ∈ range (d+1), t^j • r^j • c j) k :=
    sum_congr rfl fun i hi => by rw [h i hi]; simp only [mul_pow, mul_smul]
  rw [a, P1.coef_series]
  split_ifs with hk
  · rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr), one_smul]
  · rw [smul_zero, hc k (not_le.mp hk)]

private lemma germ_coef (c : ℕ → E) (hc : ∀ j > d, c j = 0)
    (h : f =ᶠ[𝓝 0] fun t => ∑ j ∈ range (d+1), t^j • c j)
    (le : d ≤ e) (k : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∑ i ∈ range (e+1), ((r⁻¹)^k * P1.cw e i k) • f (i*r) = c k := by
  have a : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ range (e+1),
      f (i*r) = ∑ j ∈ range (e+1), ((i:ℝ)*r)^j • c j := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have ht : Tendsto (fun r : ℝ => i*r) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id : Tendsto _root_.id (𝓝 (0:ℝ)) _).const_mul (i:ℝ)
    filter_upwards [ht.eventually h] with r hr
    refine hr.trans (sum_subset (range_mono (Nat.succ_le_succ le)) ?_)
    intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [hc j hj, smul_zero]
  filter_upwards [a, self_mem_nhdsWithin] with r hr hp
  exact coef_grid c (fun j hj => hc j (le.trans_lt hj)) r (ne_of_gt hp) hr k

end ArcPoly

lemma apCoeff_eq (c : ℕ → E) (hc : ∀ j > d, c j = 0)
    (h : f =ᶠ[𝓝 0] fun t => ∑ j ∈ range (d+1), t^j • c j) :
    apCoeff f = c := by
  let valid (c : ℕ → E) := ∃ d : ℕ, (∀ j > d, c j = 0) ∧
    f =ᶠ[𝓝 0] fun t => ∑ j ∈ range (d+1), t^j • c j
  have hx : valid (apCoeff f) := by
    rw [apCoeff]
    exact Classical.epsilon_spec (p := valid) ⟨c, d, hc, h⟩
  obtain ⟨e, he, he'⟩ := hx
  funext k
  obtain ⟨_, p, q⟩ := ((ArcPoly.germ_coef c hc h (le_max_left d e) k).and
    (ArcPoly.germ_coef _ he he' (le_max_right d e) k)).exists
  exact q.symm.trans p

lemma apCoeff_formula (c : ℕ → E)
    (h : f =ᶠ[𝓝 0] fun t => ∑ j ∈ range (d+1), t^j • c j)
    (k : ℕ) :
    apCoeff f k = if k ≤ d then c k else 0 := by
  let b j := if j ≤ d then c j else 0
  have eq : apCoeff f = b := apCoeff_eq b (fun _ hj => ite_eq_right (not_le.mpr hj))
    (h.mono fun t ht => ht.trans <| sum_congr rfl fun j hj => by
      rw [show b j = c j from ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))])
  rw [eq]

namespace ArcPoly

private lemma eventually_arc : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 :=
  (continuous_abs.continuousAt.eventually (ge_mem_nhds (by simp)))

lemma coeff_high (h : ArcPoly d f) (k : ℕ) (hk : d < k) :
    apCoeff f k = 0 := by
  obtain ⟨c, hc⟩ := h
  exact (apCoeff_formula c (eventually_arc.mono hc) k).trans (ite_eq_right (not_le.mpr hk))

lemma eq_sum (h : ArcPoly d f) (t : ℝ) (ht : |t| ≤ 1) :
    f t = ∑ j ∈ range (d+1), t^j • apCoeff f j := by
  obtain ⟨c, hc⟩ := h
  exact (hc t ht).trans <| sum_congr rfl fun j hj => by
    rw [apCoeff_formula c (eventually_arc.mono hc), ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))]

lemma coeff_zero (h : ArcPoly d f) : apCoeff f 0 = f 0 := by
  simpa only [sum_range_succ', pow_zero, one_smul, pow_succ, mul_zero, zero_smul,
    sum_const_zero, zero_add] using (h.eq_sum 0 (by simp)).symm

def coeffWt (d i k : ℕ) : ℝ := (d+1 : ℝ)^k * P1.cw d i k

lemma coeffWt_rat (d i k : ℕ) : ∃ q : ℚ, coeffWt d i k = (q : ℝ) := by
  rw [coeffWt, P1.cw_rat]
  suffices ∀ x : ℚ, ∃ q : ℚ, (d+1 : ℝ)^k * x = (q : ℝ) from this _
  exact fun x => ⟨(d+1 : ℚ)^k * x, by push_cast; rfl⟩

lemma coeff (h : ArcPoly d f) (k : ℕ) :
    apCoeff f k = ∑ i ∈ range (d+1), coeffWt d i k • f (node d i) := by
  simpa only [node, div_eq_mul_inv, coeffWt, inv_inv] using
    (coef_grid (f := f) _ h.coeff_high (d+1 : ℝ)⁻¹ (by positivity) (fun i hi =>
      h.eq_sum _ (by simpa only [node, div_eq_mul_inv] using node_mem hi)) k).symm

lemma coeff_congr (h : ArcPoly d f) (eq : ∀ t, |t| ≤ 1 → f t = g t) (k : ℕ) :
    apCoeff f k = apCoeff g k := by
  rw [h.coeff, (h.congr eq).coeff]
  exact sum_congr rfl fun i hi => by rw [eq _ (node_mem hi)]

lemma coeff_map (h : ArcPoly d f) (L : E →ₗ[ℝ] F) (k : ℕ) :
    apCoeff (fun t => L (f t)) k = L (apCoeff f k) := by
  rw [(h.map L).coeff, h.coeff]
  simp only [map_sum, map_smul]

lemma coeff_add (h : ArcPoly d f) (h' : ArcPoly d g) (k : ℕ) :
    apCoeff (fun t => f t + g t) k = apCoeff f k + apCoeff g k := by
  rw [(h.add h').coeff, h.coeff, h'.coeff]
  simp only [smul_add, sum_add_distrib]

lemma coeff_scale (h : ArcPoly d f) (r : ℝ) (k : ℕ) :
    apCoeff (fun t => f (t*r)) k = r^k • apCoeff f k := by
  have eq : apCoeff (fun t => f (t*r)) = fun k => r^k • apCoeff f k := by
    refine apCoeff_eq _ (fun j hj => by rw [h.coeff_high j hj, smul_zero]) ?_
    have ht : Tendsto (fun t => t*r) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto _root_.id (𝓝 (0:ℝ)) _).mul_const r
    filter_upwards [ht.eventually eventually_arc] with t htr
    simpa only [mul_pow, mul_smul] using h.eq_sum _ htr
  rw [eq]

end ArcPoly
end

/-! ## The ultrapower API -/

open Ultra Param

lemma Arc.zero : Arc 0 := .of_forall (by simp)
lemma Arc.one : Arc 1 := .of_forall (by simp)

lemma Arc.neg {t : Hy ℝ} (ht : Arc t) : Arc (-t) :=
  Ev.mono ht (by intro _ h; simpa using h)

lemma Arc.mul {s t : Hy ℝ} (hs : Arc s) (ht : Arc t) : Arc (s*t) := by
  filter_upwards [hs, ht] with _ hs ht
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans ht

namespace APoly

section
variable {E F G : Hy Type}
  [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
  [∀ [UIdx], AddCommGroup G] [∀ [UIdx], Module ℝ G]
  {f g : Family (ℝ → E)}

lemma iff : APoly f ↔ ∃ d : Hy ℕ, Std YY d ∧ Ev (ArcPoly d f) := Iff.rfl

lemma degree (h : APoly f) : ∃ d : Hy ℕ, Std YY d ∧ Ev (ArcPoly d f) := h

lemma const (x : Family E) : APoly (fun _ => x) :=
  iff.mpr ⟨0, .const 0, .of_forall (.const _)⟩

lemma zero : APoly (fun _ => (0 : E)) := const _

lemma id : APoly (fun t => t) :=
  iff.mpr ⟨1, .const 1, .of_forall .id⟩

lemma congr (h : APoly f) (eq : ∀ t : Hy ℝ, Arc t → Ev (f t = g t)) : APoly g := by
  obtain ⟨d, hd, h⟩ := h.degree
  have eq' : Ev (∀ t, |t| ≤ 1 → f t = g t) :=
    ev_forall.mpr fun t => ev_imp.mpr (eq t)
  refine iff.mpr ⟨d, hd, ?_⟩
  filter_upwards [h, eq'] with _ h eq using h.congr eq

lemma map (h : APoly f) (L : Family (E →ₗ[ℝ] F)) : APoly (fun t => L (f t)) := by
  obtain ⟨d, hd, h⟩ := h.degree
  exact iff.mpr ⟨d, hd, h.mono (fun p => p.map _)⟩

lemma degree₂ (h : APoly f) {g : Family (ℝ → F)} (h' : APoly g) :
    ∃ d : Hy ℕ, Std YY d ∧ Ev (ArcPoly d f ∧ ArcPoly d g) := by
  obtain ⟨d, hd, h⟩ := h.degree
  obtain ⟨e, he, h'⟩ := h'.degree
  refine ⟨max d e, hd.map₂ he max, ?_⟩
  filter_upwards [h, h'] with _ h h' using
    ⟨h.mono (le_max_left ..), h'.mono (le_max_right ..)⟩

lemma add (h : APoly f) (h' : APoly g) : APoly (fun t => f t + g t) := by
  obtain ⟨d, hd, p⟩ := h.degree₂ h'
  exact iff.mpr ⟨d, hd, p.mono (fun q => q.1.add q.2)⟩

lemma neg (h : APoly f) : APoly (fun t => -f t) := h.map (-LinearMap.id)

lemma sub (h : APoly f) (h' : APoly g) : APoly (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

lemma prodMk (h : APoly f) {g : Family (ℝ → F)} (h' : APoly g) :
    APoly (fun t => (f t, g t)) := by
  apply ((h.map (LinearMap.inl ℝ E F)).add (h'.map (LinearMap.inr ℝ E F))).congr
  exact fun _ _ => .of_forall (by simp)

lemma fst {f : Family (ℝ → E × F)} (h : APoly f) : APoly (fun t => (f t).1) :=
  h.map (LinearMap.fst ..)

lemma snd {f : Family (ℝ → E × F)} (h : APoly f) : APoly (fun t => (f t).2) :=
  h.map (LinearMap.snd ..)

lemma bilinear (h : APoly f) {g : Family (ℝ → F)} (h' : APoly g)
    (L : Family (E →ₗ[ℝ] F →ₗ[ℝ] G)) : APoly (fun t => L (f t) (g t)) := by
  obtain ⟨d, hd, p⟩ := h.degree₂ h'
  exact iff.mpr ⟨d+d, hd.map (fun i => i+i), p.mono (fun q => q.1.bilinear q.2 _)⟩

lemma comp (h : APoly f) {g : Hy (ℝ → ℝ)} (h' : APoly g)
    (maps : ∀ t : Hy ℝ, Arc t → Arc (g t)) :
    APoly (fun t => f (g t)) := by
  have m : Ev (∀ t, |t| ≤ 1 → |g t| ≤ 1) :=
    ev_forall.mpr fun t => ev_imp.mpr (maps t)
  obtain ⟨d, hd, p⟩ := h.degree₂ h'
  refine iff.mpr ⟨d*d, hd.map (fun i => i*i), ?_⟩
  filter_upwards [p, m] with _ p m using p.1.comp p.2 m

variable {R : Hy Type} [∀ [UIdx], Ring R] [∀ [UIdx], Algebra ℝ R]

lemma smul [∀ [UIdx], Module R E] [∀ [UIdx], IsScalarTower ℝ R E]
    {g : Family (ℝ → R)} (hg : APoly g) (hf : APoly f) :
    APoly (fun t => g t • f t) :=
  hg.bilinear hf (Algebra.lsmul ℝ ℝ E).toLinearMap

lemma mul {f g : Family (ℝ → R)} (h : APoly f) (h' : APoly g) :
    APoly (fun t => f t * g t) :=
  h.bilinear h' (LinearMap.mul ..)

lemma one : APoly (fun _ => (1 : R)) := const _

lemma pow {f : Family (ℝ → R)} (h : APoly f) {n : Hy ℕ} (hn : Std YY n) :
    APoly (fun t => f t ^ n) := by
  obtain ⟨d, hd, p⟩ := h.degree
  exact iff.mpr ⟨n*d, hn.map₂ hd Nat.mul, p.mono (fun q => q.pow _)⟩

end

section
variable {f : Hy (ℝ → ℂ)}

lemma conj (h : APoly f) : APoly (fun t => starRingEnd ℂ (f t)) :=
  h.map Complex.conjAe.toLinearMap

lemma star (h : APoly f) : APoly (fun t => star (f t)) := h.conj

lemma re (h : APoly f) : APoly (fun t => (f t).re) := h.map Complex.reLm

lemma im (h : APoly f) : APoly (fun t => (f t).im) := h.map Complex.imLm

lemma ofReal {f : Hy (ℝ → ℝ)} (h : APoly f) : APoly (fun t => (f t : ℂ)) :=
  h.map Complex.ofRealCLM.toLinearMap

end

variable {ι : Hy Type}

section
variable {E : Family (ι → Type)}
  [∀ [UIdx] (i : ι), AddCommGroup (E i)] [∀ [UIdx] (i : ι), Module ℝ (E i)]

lemma apply {f : Family (ℝ → ∀ i, E i)} (h : APoly f) (i : Family ι) :
    APoly (fun t => f t i) :=
  h.map (LinearMap.proj i)

variable [∀ [UIdx], Nonempty ι]

/-- Abstract uniform degree bound on a domain. -/
lemma degree_uniform (p : Family (ι → Prop)) (f : Family (∀ i, ℝ → E i))
    (h : ∀ i : Family ι, Ev (p i) → APoly (f i)) :
    ∃ d : Hy ℕ, Std YY d ∧ Ev (∀ i, p i → ArcPoly d (f i)) := by
  by_contra hn
  obtain ⟨e, _, large, bad⟩ := std_overspill (k := YY)
    (fun e => ¬ ∀ i, p i → ArcPoly e (f i))
    (fun d hd => ev_not.mpr fun g => hn ⟨d, hd, g⟩)
  simp only [not_forall, exists_prop] at bad
  obtain ⟨i, hi⟩ := ev_exists'.mp bad
  obtain ⟨d, hd, good⟩ := (h i (hi.mono And.left)).degree
  apply ev_not.mp (hi.mono And.right)
  filter_upwards [good, not_std_iff.mp large _ hd] with _ g lt using g.mono lt.le

lemma pi {f : Family (ℝ → ∀ i, E i)}
    (h : ∀ i : Family ι, APoly (fun t => f t i)) : APoly f := by
  obtain ⟨d, hd, p⟩ := degree_uniform (fun _ => True) (fun i t => f t i) (fun i _ => h i)
  exact iff.mpr ⟨d, hd, p.mono (fun q => .pi (fun i => q i trivial))⟩

end

variable [∀ [UIdx], Nonempty ι]

lemma sum {E : Hy Type} [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {s : Family (Finset ι)} {f : Family (ι → ℝ → E)}
    (h : ∀ i : Family ι, Ev (i ∈ s) → APoly (f i)) :
    APoly (fun t => ∑ i ∈ s, f i t) := by
  obtain ⟨d, hd, p⟩ := degree_uniform (fun i => i ∈ s) f h
  exact iff.mpr ⟨d, hd, p.mono (fun q => .sum q)⟩

lemma prod {E : Hy Type} [∀ [UIdx], CommRing E] [∀ [UIdx], Algebra ℝ E]
    {s : Family (Finset ι)} {f : Family (ι → ℝ → E)}
    (hs : Std YY s.card) (h : ∀ i : Family ι, Ev (i ∈ s) → APoly (f i)) :
    APoly (fun t => ∏ i ∈ s, f i t) := by
  obtain ⟨d, hd, p⟩ := degree_uniform (fun i => i ∈ s) f h
  exact iff.mpr ⟨s.card*d, hs.map₂ hd Nat.mul, p.mono (fun q => .prod q)⟩

end APoly

/-! ## More coefficient and transfer rules -/

namespace APoly

variable {E F : Hy Type}
  [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
  [∀ [UIdx], AddCommGroup F] [∀ [UIdx], Module ℝ F]
  {f g : Family (ℝ → E)}

lemma coeff_congr (h : APoly f) (eq : ∀ t : Hy ℝ, Arc t → Ev (f t = g t)) :
    Ev (apCoeff f = apCoeff g) := by
  have e : Ev (∀ t, |t| ≤ 1 → f t = g t) :=
    ev_forall.mpr fun t => ev_imp.mpr (eq t)
  obtain ⟨_, _, p⟩ := h.degree
  filter_upwards [p, e] with _ p eq using funext (p.coeff_congr eq)

lemma coeff_map (h : APoly f) (L : Family (E →ₗ[ℝ] F)) (k : Hy ℕ) :
    Ev (apCoeff (fun t => L (f t)) k = L (apCoeff f k)) := by
  obtain ⟨_, _, p⟩ := h.degree
  exact p.mono (fun q => q.coeff_map L k)

lemma coeff_add (h : APoly f) (h' : APoly g) (k : Hy ℕ) :
    Ev (apCoeff (fun t => f t + g t) k = apCoeff f k + apCoeff g k) := by
  obtain ⟨_, _, p⟩ := h.degree₂ h'
  exact p.mono (fun q => q.1.coeff_add q.2 k)

lemma coeff_zero (h : APoly f) : Ev (apCoeff f 0 = f 0) := by
  obtain ⟨_, _, p⟩ := h.degree
  exact p.mono (fun q => q.coeff_zero)

lemma coeff_scale (h : APoly f) (r : Hy ℝ) (k : Hy ℕ) :
    Ev (apCoeff (fun t => f (t*r)) k = r^k • apCoeff f k) := by
  obtain ⟨_, _, p⟩ := h.degree
  exact p.mono (fun q => q.coeff_scale r k)

lemma transfer {ι : Hy Type} [∀ [UIdx], Nonempty ι] (p : Family (ι → Prop))
    {f : Family (ℝ → ι → E)} {g : Family (ℝ → F)}
    (h : ∀ i : Family ι, Ev (p i) → APoly (fun t => f t i))
    (tr : Ev (∀ d, (∀ i, p i → ArcPoly d (fun t => f t i)) → ArcPoly d g)) :
    APoly g := by
  obtain ⟨d, hd, q⟩ := degree_uniform p (fun i t => f t i) h
  refine iff.mpr ⟨d, hd, ?_⟩
  filter_upwards [q, tr] with _ q tr using tr _ q

end APoly

lemma ev_forall_arc (p : Hy (ℝ → Prop)) (h : ∀ t : Hy ℝ, Arc t → Ev (p t)) :
    Ev (∀ t, |t| ≤ 1 → p t) :=
  ev_forall.mpr fun t => ev_imp.mpr (h t)

/-! ## Derivatives and integration -/

section
open scoped FastInstances FastInstances.Normed

namespace ArcPoly

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {d : ℕ}

section
variable {f : ℝ → E → F} {x : E}

lemma fderiv_at (hf : ∀ᶠ y in 𝓝 x, ArcPoly d (fun t => f t y))
    (hd : ∀ t, |t| ≤ 1 → DifferentiableAt ℝ (f t) x) :
    ArcPoly d (fun t => fderiv ℝ (f t) x) := by
  refine of_interp fun t ht => ?_
  have h : f t =ᶠ[𝓝 x] fun y => ∑ i ∈ range (d+1), weight d i t • f (node d i) y :=
    hf.mono (fun _ p => p.interp t ht)
  rw [h.fderiv_eq, fderiv_fun_sum]
  · exact sum_congr rfl fun i hi => fderiv_fun_const_smul (hd _ (node_mem hi)) _
  · exact fun i hi => (hd _ (node_mem hi)).const_smul _

lemma iteratedFDeriv_at (hf : ∀ᶠ y in 𝓝 x, ArcPoly d (fun t => f t y))
    {k : ℕ} (hd : ∀ t, |t| ≤ 1 → ContDiffAt ℝ k (f t) x) :
    ArcPoly d (fun t => iteratedFDeriv ℝ k (f t) x) := by
  refine of_interp fun t ht => ?_
  have h : f t =ᶠ[𝓝 x] fun y => ∑ i ∈ range (d+1), weight d i t • f (node d i) y :=
    hf.mono (fun _ p => p.interp t ht)
  rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_sum_apply]
  · exact sum_congr rfl fun i hi =>
      iteratedFDeriv_const_smul_apply' (a := weight d i t) (hd _ (node_mem hi))
  · exact fun i hi => (hd _ (node_mem hi)).const_smul _

end

lemma pds_at {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ℝ → (ι → ℝ) → F} {x : ι → ℝ} {l : List ι}
    (hf : ∀ᶠ y in 𝓝 x, ArcPoly d (fun t => f t y))
    (hd : ∀ t, |t| ≤ 1 → ContDiffAt ℝ l.length (f t) x) :
    ArcPoly d (fun t => pds l (f t) x) :=
  ((iteratedFDeriv_at hf hd).map (ContinuousMultilinearMap.apply ℝ _ F
    (fun k => Pi.single (l.get k) 1)).toLinearMap).congr
      fun t ht => (pds_eq_iteratedFDeriv (hd t ht)).symm

open MeasureTheory

lemma integral {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : ℝ → α → F} (hf : ∀ᵐ x ∂μ, ArcPoly d (fun t => f t x))
    (hi : ∀ t, |t| ≤ 1 → Integrable (f t) μ) :
    ArcPoly d (fun t => ∫ x, f t x ∂μ) := by
  refine of_interp fun t ht => ?_
  have h : f t =ᵐ[μ] fun x => ∑ i ∈ range (d+1), weight d i t • f (node d i) x :=
    hf.mono (fun _ p => p.interp t ht)
  rw [integral_congr_ae h, integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_smul _ _
  · exact fun i h => (hi _ (node_mem h)).smul (weight d i t)

end ArcPoly

namespace APoly

variable {E F : Hy Type}
  [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
  [∀ [UIdx], NormedAddCommGroup F] [∀ [UIdx], NormedSpace ℝ F]

section
variable {f : Family (ℝ → E → F)} {x : Family E} {s : Family (Set E)}

lemma fderiv_at (hs : Ev (s ∈ 𝓝 x))
    (hf : ∀ y : Family E, Ev (y ∈ s) → APoly (fun t => f t y))
    (hd : ∀ t : Hy ℝ, Arc t → Ev (DifferentiableAt ℝ (f t) x)) :
    APoly (fun t => fderiv ℝ (f t) x) := by
  refine transfer (fun y => y ∈ s) hf ?_
  filter_upwards [hs, ev_forall_arc (fun t => DifferentiableAt ℝ (f t) x) hd] with _ hs hd d p
  exact .fderiv_at (eventually_of_mem hs p) hd

lemma iteratedFDeriv_at {k : Hy ℕ} (hs : Ev (s ∈ 𝓝 x))
    (hf : ∀ y : Family E, Ev (y ∈ s) → APoly (fun t => f t y))
    (hd : ∀ t : Hy ℝ, Arc t → Ev (ContDiffAt ℝ k (f t) x)) :
    APoly (fun t => iteratedFDeriv ℝ k (f t) x) := by
  refine transfer (fun y => y ∈ s) hf ?_
  filter_upwards [hs, ev_forall_arc (fun t => ContDiffAt ℝ k (f t) x) hd] with _ hs hd d p
  exact .iteratedFDeriv_at (eventually_of_mem hs p) hd

lemma fderiv (hf : APoly f) (hd : ∀ t : Hy ℝ, Arc t → Ev (DifferentiableAt ℝ (f t) x)) :
    APoly (fun t => fderiv ℝ (f t) x) :=
  fderiv_at (s := Set.univ) (.of_forall univ_mem) (fun y _ => hf.apply y) hd

lemma iteratedFDeriv {k : Hy ℕ} (hf : APoly f)
    (hd : ∀ t : Hy ℝ, Arc t → Ev (ContDiffAt ℝ k (f t) x)) :
    APoly (fun t => iteratedFDeriv ℝ k (f t) x) :=
  iteratedFDeriv_at (s := Set.univ) (.of_forall univ_mem) (fun y _ => hf.apply y) hd

end

section
variable {ι : Hy Type} [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]
  {f : Family (ℝ → (ι → ℝ) → F)} {x : Family (ι → ℝ)}
  {s : Family (Set (ι → ℝ))} {l : Family (List ι)}

lemma pds_at (hs : Ev (s ∈ 𝓝 x))
    (hf : ∀ y : Family (ι → ℝ), Ev (y ∈ s) → APoly (fun t => f t y))
    (hd : ∀ t : Hy ℝ, Arc t → Ev (ContDiffAt ℝ l.length (f t) x)) :
    APoly (fun t => pds l (f t) x) := by
  refine transfer (fun y => y ∈ s) hf ?_
  filter_upwards [hs, ev_forall_arc (fun t => ContDiffAt ℝ l.length (f t) x) hd]
    with _ hs hd d p
  exact .pds_at (eventually_of_mem hs p) hd

lemma pds (hf : APoly f)
    (hd : ∀ t : Hy ℝ, Arc t → Ev (ContDiffAt ℝ l.length (f t) x)) :
    APoly (fun t => pds l (f t) x) :=
  pds_at (s := Set.univ) (.of_forall univ_mem) (fun y _ => hf.apply y) hd

lemma pd_at (hs : Ev (s ∈ 𝓝 x))
    (hf : ∀ y : Family (ι → ℝ), Ev (y ∈ s) → APoly (fun t => f t y))
    (hd : ∀ t : Hy ℝ, Arc t → Ev (DifferentiableAt ℝ (f t) x))
    (i : Family ι) :
    APoly (fun t => pd i (f t) x) :=
  (fderiv_at hs hf hd).map (ContinuousLinearMap.apply ℝ F (Pi.single i 1)).toLinearMap

lemma pd (hf : APoly f)
    (hd : ∀ t : Hy ℝ, Arc t → Ev (DifferentiableAt ℝ (f t) x))
    (i : Family ι) :
    APoly (fun t => pd i (f t) x) :=
  pd_at (s := Set.univ) (.of_forall univ_mem) (fun y _ => hf.apply y) hd i

end

open MeasureTheory

section
variable {α : Hy Type} [∀ [UIdx], MeasurableSpace α] [∀ [UIdx], Nonempty α]
  {μ : Family (Measure α)} {f : Family (ℝ → α → F)}

lemma integral_of_ae (p : Family (α → Prop)) (hp : Ev (∀ᵐ x ∂μ, p x))
    (hf : ∀ x : Family α, Ev (p x) → APoly (fun t => f t x))
    (hi : ∀ t : Hy ℝ, Arc t → Ev (Integrable (f t) μ)) :
    APoly (fun t => ∫ x, f t x ∂μ) := by
  refine transfer p hf ?_
  filter_upwards [hp, ev_forall_arc (fun t => Integrable (f t) μ) hi] with _ hp hi d q
  exact .integral (hp.mono q) hi

lemma integral (hf : APoly f) (hi : ∀ t : Hy ℝ, Arc t → Ev (Integrable (f t) μ)) :
    APoly (fun t => ∫ x, f t x ∂μ) :=
  integral_of_ae (fun _ => True) (.of_forall (eventually_true _)) (fun x _ => hf.apply x) hi

lemma setIntegral {s : Family (Set α)} (hs : Ev (MeasurableSet s))
    (hf : ∀ x : Family α, Ev (x ∈ s) → APoly (fun t => f t x))
    (hi : ∀ t : Hy ℝ, Arc t → Ev (IntegrableOn (f t) s μ)) :
    APoly (fun t => ∫ x in s, f t x ∂μ) :=
  integral_of_ae _ (hs.mono (fun h => ae_restrict_mem h)) hf hi

end

lemma intervalIntegral {μ : Hy (Measure ℝ)} {a b : Hy ℝ} {f : Family (ℝ → ℝ → F)}
    (hf : ∀ x : Hy ℝ, Ev (x ∈ Set.uIoc a b) → APoly (fun t => f t x))
    (hi : ∀ t : Hy ℝ, Arc t → Ev (IntervalIntegrable (f t) μ a b)) :
    APoly (fun t => ∫ x in a..b, f t x ∂μ) := by
  unfold _root_.intervalIntegral
  apply sub
  · exact setIntegral (.of_forall measurableSet_Ioc)
      (fun x hx => hf x (hx.mono (fun h => Set.Ioc_subset_uIoc h)))
      (fun t ht => (hi t ht).mono (fun h => h.1))
  · exact setIntegral (.of_forall measurableSet_Ioc)
      (fun x hx => hf x (hx.mono (fun h => Set.Ioc_subset_uIoc' h)))
      (fun t ht => (hi t ht).mono (fun h => h.2))

end APoly

end

/-! ## Bounds on coefficients and remainders -/

lemma Arc.bound (b : Budget) {t : Hy ℝ} (ht : Arc t) : t ≲[b] 1 := by
  apply b.of_at (b.const 1)
  exact Ev.mono ht (by simp)

namespace APoly

variable {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E]
  {b : Budget} {v : Hy ℝ} {d : Hy ℕ}

/-- Estimating a hyperfinite sum here needn't lose anything, as the
degree is standard at the year level. -/
private lemma sum_bound (hb : Budget.level YY ≤ b) (hd : Std YY d)
    {f : Family (ℕ → E)} {x : Family E}
    (eq : Ev (x = ∑ i ∈ range (d+1), f i))
    (h : ∀ i : Hy ℕ, Ev (i ≤ d) → ‖f i‖ ≲[b] v) :
    ‖x‖ ≲[b] v := by
  obtain ⟨C, hC, -, hc⟩ := b.uniform (· ≤ d) (fun i => ‖f i‖) (fun _ => v) h
  have hd' := (hd.map (fun n => ((n+1 : ℕ) : ℝ))).level_bound.mono hb
  apply b.of_at (b.mul (b.bound_one.mp hd') hC)
  filter_upwards [eq, hc] with _ eq hc
  rw [abs_norm, eq, mul_assoc]
  rw [← card_range (n := d+1), ← nsmul_eq_mul, ← sum_const, card_range]
  exact norm_sum_le_of_le _ (fun i hi => by
    simpa only [abs_norm] using hc i (Nat.lt_succ_iff.mp (mem_range.mp hi)))

variable [∀ [UIdx], NormedSpace ℝ E]
  {f : Family (ℝ → E)}

lemma coeff_bound (hf : APoly f) (hb : Budget.level YY ≤ b)
    (h : ∀ t : Hy ℝ, Arc t → ‖f t‖ ≲[b] v) (k : Hy ℕ) :
    ‖apCoeff f k‖ ≲[b] v := by
  obtain ⟨d, hd, p⟩ := hf.degree
  by_cases hk : Ev (k ≤ d)
  · apply sum_bound hb hd (p.mono (fun q => q.coeff k))
    intro i hi
    have hw : Std YY |ArcPoly.coeffWt d i k| := by ustd [hd, hd.of_le hi, hd.of_le hk]
    have ht : Arc (ArcPoly.node d i) :=
      hi.mono (fun hi => ArcPoly.node_mem (mem_range.mpr (Nat.lt_succ_iff.mpr hi)))
    simp only [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using (hw.level_bound.mono hb).mul (h _ ht)
  · apply b.of_at (b.const 0)
    filter_upwards [ev_not.mpr hk, p] with _ hk q
    rw [q.coeff_high k (not_le.mp hk), norm_zero, abs_zero, zero_mul]

private lemma tail_eq {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : ℝ → E} {d : ℕ} (p : ArcPoly d f) {t} (ht : |t| ≤ 1) (n : ℕ) :
    f t - (∑ i ∈ range n, t^i • apCoeff f i) =
      ∑ i ∈ range (d+1), t^(n+i) • apCoeff f (n+i) := by
  rw [(p.mono (Nat.le_add_left d n)).eq_sum t ht, Nat.add_assoc, sum_range_add,
    add_sub_cancel_left]

lemma remainder_bound (hf : APoly f) (hb : Budget.level YY ≤ b)
    (h : ∀ t : Hy ℝ, Arc t → ‖f t‖ ≲[b] v)
    {t : Hy ℝ} (ht : Arc t) (n : Hy ℕ) :
    ‖f t - (∑ i ∈ range n, t^i • apCoeff f i)‖ ≲[b] t^n * v := by
  obtain ⟨d, hd, p⟩ := hf.degree
  apply sum_bound hb hd ((p.and ht).mono (fun q => tail_eq q.1 q.2 n))
  intro i _
  simp only [norm_smul, Real.norm_eq_abs]
  apply Budget.Bound.mul _ (coeff_bound hf hb h _)
  apply b.of_at (b.const 1)
  filter_upwards [ht] with _ ht
  rw [abs_abs, abs_pow, abs_pow, one_mul, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (pow_le_one₀ (abs_nonneg _) ht)

private lemma bound_congr {x y z : Hy ℝ} (h : x ≲[b] y) (e : Ev (x = z)) :
    z ≲[b] y := by
  refine Budget.Bound.trans ?_ h
  apply b.of_at (b.const 1)
  exact e.mono (fun hi => by rw [hi, one_mul])

lemma diff_bound (hf : APoly f) (hb : Budget.level YY ≤ b)
    (h : ∀ t : Hy ℝ, Arc t → ‖f t‖ ≲[b] v) {t : Hy ℝ} (ht : Arc t) :
    ‖f t - f 0‖ ≲[b] t * v := by
  have r := hf.remainder_bound hb h ht 1
  simp only [sum_range_one, pow_zero, one_smul, pow_one] at r
  exact bound_congr r (hf.coeff_zero.mono (fun q => by rw [q]))

lemma quadratic_bound (hf : APoly f) (hb : Budget.level YY ≤ b)
    (h : ∀ t : Hy ℝ, Arc t → ‖f t‖ ≲[b] v) {t : Hy ℝ} (ht : Arc t) :
    ‖f t - f 0 - t • apCoeff f 1‖ ≲[b] t^2 * v :=
  bound_congr (hf.remainder_bound hb h ht 2)
    (hf.coeff_zero.mono (fun q => by rw [sum_range_succ, sum_range_one, pow_zero,
      pow_one, one_smul, q, sub_add_eq_sub_sub]))

end APoly

/-! ## Two directions

In the space of fields, linearization can also be done algebraically.
For a diagonal line through a two-variable variation the linear
coefficient adds. We need this without any topology on the output.
-/

namespace ArcPoly

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {d e : ℕ} {g : ℝ → E}

lemma smul {f : ℝ → ℝ} (hf : ArcPoly d f) (hg : ArcPoly e g) :
    ArcPoly (d+e) (fun t => f t • g t) :=
  hf.bilinear hg (LinearMap.lsmul ℝ E)

lemma coeff_shift (hg : ArcPoly d g) :
    apCoeff (fun t => t • g t) 1 = g 0 := by
  let c : ℕ → E
    | 0 => 0
    | j+1 => apCoeff g j
  have h : (fun t => t • g t) =ᶠ[𝓝 0] fun t =>
      ∑ j ∈ range (d+1+1), t^j • c j := by
    filter_upwards [eventually_arc] with t ht
    rw [hg.eq_sum t ht, sum_range_succ' _ (d+1)]
    simp only [c, pow_succ', smul_zero, add_zero, mul_smul, Finset.smul_sum]
  rw [apCoeff_formula c h, ite_eq_left (show 1 ≤ d+1 from Nat.succ_pos d)]
  exact hg.coeff_zero

lemma coeff_diag {f : ℝ → ℝ → E}
    (p : ∀ y, |y| ≤ 1 → ArcPoly d (fun x => f x y))
    (q : ∀ x, |x| ≤ 1 → ArcPoly e (f x)) :
    apCoeff (fun t => f t t) 1 =
      apCoeff (fun x => f x 0) 1 + apCoeff (f 0) 1 := by
  let g (t : ℝ) := ∑ i ∈ range (e+1), t^i • apCoeff (f t) (i+1)
  have ca (k : ℕ) : ArcPoly d (fun t => apCoeff (f t) k) := by
    have c : ArcPoly d (fun t => ∑ i ∈ range (e+1), coeffWt e i k • f t (node e i)) :=
      sum fun i hi => (p _ (node_mem hi)).map (coeffWt e i k • LinearMap.id)
    exact c.congr fun t ht => ((q t ht).coeff k).symm
  have hg : ArcPoly (e+d) g := by
    refine sum fun i hi => smul ?_ (ca _)
    have hp : P1 e (fun t => t^i) := by
      simpa only [smul_eq_mul, mul_one] using
        P1.monomial (Nat.lt_succ_iff.mp (mem_range.mp hi)) (1 : ℝ)
    exact of_P1 hp
  have g0 : g 0 = apCoeff (f 0) 1 := by
    simp [g, sum_range_succ']
  have eq (t : ℝ) (ht : |t| ≤ 1) : f t 0 + t • g t = f t t := by
    rw [((q t ht).mono (Nat.le_succ e)).eq_sum t ht, sum_range_succ']
    rw [add_comm]
    simp only [g, pow_succ', pow_zero, one_smul, (q t ht).coeff_zero, mul_smul, Finset.smul_sum]
  have a := (p 0 (by simp)).mono (show d ≤ 1+(e+d) by omega)
  have b := id.smul hg
  rw [← (a.add b).coeff_congr eq, a.coeff_add b, hg.coeff_shift, g0]

end ArcPoly

lemma APoly.coeff_diag {E : Hy Type}
    [∀ [UIdx], AddCommGroup E] [∀ [UIdx], Module ℝ E]
    {f : Family (ℝ → ℝ → E)}
    (p : ∀ y : Hy ℝ, Arc y → APoly (fun x => f x y))
    (q : ∀ x : Hy ℝ, Arc x → APoly (f x)) :
    Ev (apCoeff (fun t => f t t) 1 =
      apCoeff (fun x => f x 0) 1 + apCoeff (f 0) 1) := by
  obtain ⟨_, _, hp⟩ := degree_uniform (fun y => |y| ≤ 1) (fun y x => f x y) p
  obtain ⟨_, _, hq⟩ := degree_uniform (fun x => |x| ≤ 1) f q
  filter_upwards [hp, hq] with _ p q using ArcPoly.coeff_diag p q

/-! ## Finite differences at the origin

If a row of samples on a path is also the sample of an arc polynomial
at step `u`, we may bound the path difference directly by the remainder
estimate on the polynomial.
-/

namespace APoly

private def wt (n k : ℕ) : ℝ :=
  (((-1 : ℤ) ^ (n-k) * n.choose k : ℤ) : ℝ)

private lemma wt_moment {j n : ℕ} (h : j < n) (u : ℝ) :
    ∑ k ∈ range (n+1), wt n k * (k*u)^j = 0 := by
  have a : ∑ k ∈ range (n+1), wt n k * (k:ℝ)^j = 0 := by
    have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) 0
    rw [fwdDiff_iter_eq_sum_shift] at e
    simpa only [Pi.zero_apply, zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, wt] using e
  simp only [mul_pow, ← mul_assoc, ← sum_mul, a, zero_mul]

private lemma fd_row {E : Type} [AddCommGroup E] [Module ℝ E]
    {f g : ℝ → E} {t s u : ℝ} {n : ℕ}
    (row : ∀ k : ℕ, k ≤ n → g (t+k*s) = f (k*u)) :
    fd n g t s = ∑ k ∈ range (n+1), wt n k •
      (f (k*u) - ∑ j ∈ range n, (k*u)^j • apCoeff f j) := by
  have cancel : (∑ k ∈ range (n+1), wt n k •
      ∑ j ∈ range n, (k*u)^j • apCoeff f j) = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by
      rw [← Finset.sum_smul, wt_moment (mem_range.mp hj), zero_smul]
  simp only [smul_sub, sum_sub_distrib, cancel, sub_zero]
  rw [fd, fwdDiff_iter_eq_sum_shift]
  exact sum_congr rfl fun k hk => by
    rw [nsmul_eq_mul, row k (Nat.lt_succ_iff.mp (mem_range.mp hk)), wt, Int.cast_smul_eq_zsmul]

lemma fd_estimate {E : Hy Type}
    [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    {f g : Family (ℝ → E)} {t s u v : Hy ℝ} {n : Hy ℕ} {b : Budget}
    (hf : APoly f) (hb : Budget.level YY ≤ b)
    (h : ∀ a : Hy ℝ, Arc a → ‖f a‖ ≲[b] v)
    (hn : Std YY n) (hu : Arc (n*u))
    (row : ∀ k : Hy ℕ, Ev (k ≤ n) → Ev (g (t+k*s) = f (k*u))) :
    ‖fd n g t s‖ ≲[b] u^n * v := by
  have hrow : Ev (∀ k : ℕ, k ≤ n → g (t+k*s) = f (k*u)) :=
    ev_forall.mpr fun k => ev_imp.mpr (row k)
  apply sum_bound hb hn (hrow.mono (fun hr => fd_row hr))
  intro k hk
  have harc : Arc (k*u) := by
    filter_upwards [hu, hk] with _ hu hk
    rw [abs_mul, Nat.abs_cast] at hu ⊢
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _)).trans hu
  have err := hf.remainder_bound hb h harc n
  have ks := hn.of_le hk
  have hw : Std YY |wt n k| := by ustd [hn, ks]
  have kz := (ks.map₂ hn (fun k n => (k:ℝ)^n)).level_bound.mono hb
  have adjust : (k*u)^n * v ≲[b] u^n * v := by
    simpa only [mul_pow, mul_assoc, one_mul] using kz.mul (.refl (u^n * v))
  simpa only [norm_smul, Real.norm_eq_abs, one_mul] using
    (hw.level_bound.mono hb).mul (err.trans adjust)

end APoly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
