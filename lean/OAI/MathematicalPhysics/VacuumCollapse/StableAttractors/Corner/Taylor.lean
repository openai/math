module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

/-!
# Taylor via Hadamard division

Two sources of expansions, both using a remainder recurrence derived
from FTC:

* Polar regularity (in angle, time and boundary defining function `bd`).
  Angular extensions are always ambient but evaluation only uses the
  shell. Main results: `Sky.inner`, `Sky.outer`.
* Spatial regularity. Main results: `Regular.outer`, `inset_series`,
  `inset_cross` (matching of an expansion with regular fields as
  coefficients and the inset expansion from spatial Taylor),
  `Regular.taylor` (conormal remainder estimate in inner variables).
-/

open scoped Accelerate
open MeasureTheory Filter Topology

variable {G : Gauge} {h : Hub} {f : Face}

section integrals
open scoped Dominance
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : Set E} {u : ℋ (E × ℝ → F)}

abbrev I : Set ℝ := Set.Icc 0 1

theorem Evenly.integrate (hu : Evenly G (s ×ˢ I) u) :
    Evenly G s (fun x => ∫ t in (0:ℝ)..1, u (x, t)) := by
  intro x hx
  have hv (y : ℋ ℝ) (hy : Ev (y ∈ Set.uIcc (0:ℝ) 1)) :=
    hu (x, y) (by evt [hx, hy] with p q; exact ⟨p, by simpa using q⟩)
  refine (Gauge.sym_intervalIntegral (r := 1) (fun y hy => ?_) (fun y hy => ?_)).mono ?_
  · exact (hv y hy).uc
  · have id : G.Drift ⊤ (fun a => a) x (fun _ => 1) 1 :=
      Gauge.Drift.of_linear (.id _ _) fun i => by simpa using Gauge.Dom.const _
    exact Gauge.Sym.comp (f := fun a => (a, y)) (hv y hy)
      (id.prodMk (Gauge.Drift.const y)).fits_one
  · dominance

theorem Regular.integrate (hu : Regular G (s ×ˢ I) u) :
    Regular G s (fun x => ∫ t in (0:ℝ)..1, u (x, t)) :=
  ⟨hu.estimates.integrate, hu.smooth.mono fun h => Evenly.integrate h⟩

/-- FTC for a straight path, in coordinates. -/
private theorem ftc_pd {v : E → F} (hv : COn ⊤ v s)
    {p : ℝ → E} {w : E} (d : ∀ t, HasDerivAt p w t) (m : Set.MapsTo p I s) :
    v (p 1) - v (p 0) = ∑ i, Axes.coord i w • ∫ t in (0:ℝ)..1, pd i v (p t) := by
  let D (i : ι) (t : ℝ) := Axes.coord i w • pd i v (p t)
  have c (t) (ht : t ∈ Set.uIcc 0 1) := hv (p t) (m (by simpa using ht))
  have diff (t) (ht : t ∈ Set.uIcc 0 1) : HasDerivAt (fun x => v (p x)) (∑ i, D i t) t := by
    rw [← fderiv_eq_sum]
    exact ((c t ht).diff le_top).hasFDerivAt.comp_hasDerivAt t (d t)
  have cont (i) : ContinuousOn (D i) (Set.uIcc 0 1) := fun t ht =>
    (continuousAt_const.smul (((c t ht).pd (l := ⊤) i le_top).continuousAt.comp
      (d t).continuousAt)).continuousWithinAt
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt diff
    (continuousOn_finsetSum _ (fun i _ => cont i)).intervalIntegrable,
    intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable)]
  simp [D]

end integrals

/-- Put terms in multiples of four. -/
def thin (a : ℕ → W) (j : ℕ) : W := if j % 4 = 0 then a (j/4) else 0

@[simp] theorem thin_mul (a : ℕ → W) (j : ℕ) : thin a (4*j) = a j := by simp [thin]

theorem below_thin (a : ℕ → W) (j : ℕ) : below (4*j) (thin a) = below j a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    rw [below_succ, below_succ, below_succ, below_succ, ih, thin_mul, below_succ]
    repeat rw [thin, ite_eq_right (by omega), add_zero]

theorem Expansion.of_thin (hh : h.Good) {u : ℋ W} {a : ℋ (ℕ → W)}
    (hu : Base G h f u)
    (ha : ∀ k : ℕ, Logs G h (f.power 0 (4*k)) (a k))
    (he : ∀ k : ℕ, Rate G h f (4*k) (u - below k a)) :
    Expansion G h f 0 u (thin a) := by
  apply Expansion.of_tail hh hu
  · intro j
    by_cases p : j%4 = 0
    · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero p
      simpa using (⟨ha k, by omega⟩ : Allowed G h f 0 (4*k) (a k))
    · simpa [thin, p] using Allowed.zero
  · intro j
    refine ⟨4*(j+1), by omega, ?_⟩
    simp_rw [below_thin]
    exact (he _).mono hh (by price)

private theorem rim_thick {x : Pt} (hx : x ∈ f.rim h) : x ∈ closure (interior (f.rim h)) := by
  cases f
  · exact subset_closure (mem_interior_iff_mem_nhds.mpr (h.open_punct.mem_nhds hx))
  -- On the inner rim, including at radius 1: approach from above.
  have t : Tendsto (fun s => dilate s x) (𝓝[>] (1:ℝ)) (𝓝 x) := by
    nth_rw 2 [← dilate_one (x := x)]
    exact (der_dilate x 1).continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 1 < s at hs
  have p := h.open_cyl.mem_nhds ((Hub.dilate_cyl (s := s)).mpr hx.1)
  have q : 1 < rad (dilate s x) := by rw [rad_dilate (by price)]; price only [hs, hx.2]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [p, continuous_rad.continuousAt.eventually (lt_mem_nhds q)] with y a b
  exact ⟨a, b.le⟩

theorem rim_sym_congr {x : ℋ Pt} {u v : ℋ W} {c : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
    (hu : G.Sym ⊤ u x c s) (hx : Ev (x ∈ f.rim h)) (eq : Ev (Set.EqOn u v (f.rim h)))
    (hv : Ev (COn ⊤ v (f.rim h))) : G.Sym ⊤ v x c s :=
  hu.via_thick (UCAt.of_ev (by evt [hx, hv] with a b; exact b _ a))
    (hx.mono fun p => rim_thick p) (eq.mono fun e => .of_forall fun _ z => e z)

theorem Rate.of_eq_rim {d : ℝ} {u v : ℋ W} (hv : Rate G h f d v)
    (eq : Ev (Set.EqOn v u (f.rim h))) (hu : Ev (COn ⊤ u (f.rim h))) : Rate G h f d u :=
  fun x hx => rim_sym_congr (hv x hx) hx eq hu

/-! ## Polar -/

/-- Polar coordinates: bd, (time, angle). -/
abbrev Sky := ℝ × Pt

namespace Face

/-- Boundary defining function on the rim. -/
def bd (f : Face) (x : Pt) : ℝ := f.w x ^ (4:ℕ)

@[simp] theorem outer_bd (x : Pt) : outer.bd x = rad x := by
  rw [bd, ← Real.rpow_natCast, w_pow]; norm_num [slope]

@[simp] theorem inner_bd (x : Pt) : inner.bd x = (rad x)⁻¹ := by
  rw [bd, ← Real.rpow_natCast, w_pow]; norm_num [slope]
  rw [Real.rpow_neg (rad_nonneg _), Real.rpow_one]

/-- Blowup of rim, including the bd = 0 end. -/
def sky (f : Face) (h : Hub) : Set Sky := match f with
  | .outer => {p | p.2 ∈ h.unit ∧ 0 ≤ p.1 ∧ |p.2 0 - h.t| + 4*p.1 < h.R}
  | .inner => I ×ˢ h.unit

variable {p : Sky} {x : Pt}
theorem skyUnit (hp : p ∈ f.sky h) : p.2 ∈ h.unit := by cases f; exact hp.1; exact hp.2

theorem skyI (hh : h.Good) (hp : p ∈ f.sky h) : p.1 ∈ I := by
  cases f
  · exact ⟨hp.2.1, by price only [hh.small, hp.2.2]⟩
  · exact hp.1

theorem skyZero (hx : x ∈ h.unit) : (0, x) ∈ f.sky h := by
  cases f
  · exact ⟨hx, le_rfl, by simpa using (show |x 0 - h.t| < h.R from hx.1)⟩
  · exact ⟨⟨le_rfl, zero_le_one⟩, hx⟩

theorem skyShrink (hp : p ∈ f.sky h) {t : ℝ} (ht : t ∈ I) : (t*p.1, p.2) ∈ f.sky h := by
  rcases ht with ⟨_, _⟩
  cases f
  · rcases hp with ⟨a, b, c⟩
    refine ⟨a, mul_nonneg ‹_› b, ?_⟩
    dsimp; price
  · rcases hp with ⟨⟨b, c⟩, a⟩
    refine ⟨⟨mul_nonneg ‹_› b, ?_⟩, a⟩
    dsimp; price

theorem skySub (hh : h.Good) : f.sky h ⊆ I ×ˢ h.unitBarrel :=
  fun _ hp => ⟨skyI hh hp, h.sub_unitBarrel (skyUnit hp)⟩

def view (f : Face) (x : Pt) : Sky := (f.bd x, hat x)

theorem view_sky (hx : x ∈ f.rim h) : f.view x ∈ f.sky h := by
  have u := Hub.hat_unit (cone hx)
  cases f
  · simp only [view, outer_bd]
    exact ⟨u, rad_nonneg _, by simpa using (show |x 0 - h.t| + 4 * rad x < h.R from hx.1)⟩
  · simp only [view, inner_bd]
    have i : (rad x)⁻¹ ∈ I := by constructor <;> price only [hx.2]
    exact ⟨i, u⟩

theorem power_bd (k : ℕ) : rad x ^ f.power 0 (4*k) = f.bd x ^ k := by
  simp only [power, Nat.cast_zero, sub_zero, ← w_pow, Real.rpow_natCast, bd, pow_mul]

theorem sym_bd {x : ℋ Pt} (hx : Ev (0 < rad x)) (k : ℕ) :
    G.Sym ⊤ (fun y => f.bd y ^ k) x (cost x) (f.w x ^ (4*(k:ℝ))) := by
  simp_rw [← power_bd, w_pow, power, Nat.cast_zero, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  exact sym_rad_pow hx _

theorem drift_view (hh : h.Good) {x : ℋ Pt} (hx : Ev (x ∈ f.rim h)) :
    G.Drift ⊤ f.view x (cost x) 1 := by
  have r := hx.mono fun a => pos a
  have p := sym_bd (f := f) (G := G) r 1
  simp only [pow_one, Nat.cast_one, mul_one] at p
  refine (p.drift.mono (Gauge.Dom.of_le ?_)).prodMk (drift_hat r)
  evt [hx] with a
  price +logs only [w_pos a, w_le hh a]

end Face

section
variable {u : ℋ (Sky → ℂ)}

theorem Evenly.view_rate (hu : Evenly G (f.sky h) u) (hh : h.Good) (k : ℕ) :
    Rate G h f (4*(k:ℝ)) (fun y => f.bd y ^ k • u (f.view y)) := by
  intro x hx
  have v := hu _ (hx.mono fun e => Face.view_sky e)
  simpa only [mul_one] using! (Face.sym_bd (hx.mono fun e => Face.pos e) k).smul
    (Gauge.Sym.comp v (Face.drift_view hh hx).fits_one)

namespace Sky

def shrink (p : Sky) (t : ℝ) : Sky := (t*p.1, p.2)
def first := Sum.inl (β := Fin 4) ()

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Difference quotient in the bd coordinate, including at zero. -/
def diff (v : Sky → F) (p : Sky) : F :=
  ∫ t in (0:ℝ)..1, pd first v (shrink p t)

theorem recover {v : Sky → F} (hv : COn ⊤ v (f.sky h))
    {p : Sky} (hp : p ∈ f.sky h) : p.1 • diff v p = v p - v (0, p.2) := by
  have d (t : ℝ) : HasDerivAt (shrink p) (p.1, 0) t := by
    simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const p.1).prodMk (hasDerivAt_const t p.2)
  simpa [shrink, Fintype.sum_sum_type] using! (ftc_pd hv d (fun _ => Face.skyShrink hp)).symm

theorem diff_reg {v : ℋ (Sky → F)} (hv : Regular G (f.sky h) v) (hh : h.Good) :
    Regular G (f.sky h) (diff v) := by
  have map : Regular G (f.sky h ×ˢ I) (fun q => shrink q.1 q.2) :=
    Regular.inside (Set.prod_mono (Face.skySub hh) Set.Subset.rfl)
      ((isCompact_Icc.prod (h.compact_unitBarrel)).prod isCompact_Icc)
      (by intro x _; unfold CAt shrink; fun_prop)
  exact ((hv.pd first).comp map (Ev.all fun hq => Face.skyShrink hq.1 hq.2)).integrate

omit [CompleteSpace F] in
theorem face_reg {v : ℋ (Sky → F)} (hv : Regular G (f.sky h) v) :
    Regular G h.unit (fun y => v (0, y)) :=
  hv.comp ((Regular.fixed _).prodMk reg_unit_id) (Ev.all fun hy => Face.skyZero hy)

theorem diff_iter_reg (hu : Regular G (f.sky h) u) (hh : h.Good) (k : ℕ) :
    Regular G (f.sky h) (diff^[k] u) := by
  induction k with
  | zero => exact hu
  | succ k ih => simpa only [Function.iterate_succ_apply'] using diff_reg ih hh

/-- kth polar Taylor term. -/
def block (h : Hub) (f : Face) (u : Sky → ℂ) (k : ℕ) : W :=
  chop h fun x => f.bd x ^ k • diff^[k] u (0, hat x)

theorem logs_block (hu : Regular G (f.sky h) u) (hh : h.Good) (k : ℕ) :
    Logs G h (f.power 0 (4*k)) (block h f u k) :=
  Logs.pure _ (face_reg (diff_iter_reg hu hh k)) (by evt []; intros; rw [Face.power_bd])

theorem error (hu : Regular G (f.sky h) u) (hh : h.Good) (k : ℕ) :
    Ev (∀ x ∈ f.rim h, u (f.view x) - below k (block h f u) x =
      f.bd x ^ k • diff^[k] u (f.view x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    evt [ih, (diff_iter_reg hu hh k).cOn] with ih hk
    intro x hx
    rw [below_succ, Pi.add_apply, ← sub_sub, ih _ hx, Function.iterate_succ_apply']
    rw [block, chop_mem (Face.cone hx), ← smul_sub, pow_succ, mul_smul]
    exact congrArg _ (recover hk (Face.view_sky hx)).symm

theorem expansion {v : ℋ W} (hu : Regular G (f.sky h) u) (hh : h.Good)
    (hv : Base G h f v) (eq : Ev (∀ x ∈ f.rim h, v x = u (f.view x))) :
    Expansion G h f 0 v (thin (block h f u)) := by
  refine Expansion.of_thin hh hv (logs_block hu hh) fun k => ?_
  apply ((diff_iter_reg hu hh k).estimates.view_rate hh k).of_eq_rim
  · evt [error hu hh k, eq] with er eq
    intro x hx
    rw [Pi.sub_apply, eq x hx, er x hx]
  · have sm : Ev (COn ⊤ (below k (block h f u)) h.cone) := by
      induction k with
      | zero => exact Ev.all fun _ _ => CAt.const _
      | succ k ih =>
        evt [ih, (logs_block hu hh k).cOn] with ih sm
        rw [below_succ]
        exact fun x a => (ih _ a).add (sm _ a)
    evt [hv.smooth, sm] with sv sm
    exact fun x a => (sv _ (Face.zone_of a)).sub (sm _ (Face.cone a))

@[simp] theorem at_zero (u : Sky → ℂ) :
    thin (block h f u) 0 = chop h (fun x => u (0, hat x)) := by simp [thin, block]

theorem inner (hu : Regular G (Face.inner.sky h) u) (hh : h.Good) {v : ℋ W}
    (sm : Ev (COn ⊤ v h.cyl)) (co : Regular G {x ∈ h.cyl | rad x ≤ 1} v)
    (eq : Ev (∀ x ∈ Face.inner.rim h, v x = u (Face.inner.view x))) :
    Series G h .inner 0 v (thin (block h .inner u)) := by
  refine ⟨expansion hu hh ⟨sm, fun _ => co.estimates⟩ eq, ?_⟩
  evt [hu.smooth, sm, co.smooth, eq] with p q r e
  exact expansion p.regular hh ⟨Ev.all q, fun _ => r⟩ (Ev.all e)

theorem cat_outer_view {x : Pt} (hx : 0 < rad x) : CAt ⊤ Face.outer.view x := by
  unfold Face.view
  simp only [Face.outer_bd]
  exact (cat_rad hx).prodMk (cat_hat hx)

theorem outer (hu : Regular G (Face.outer.sky h) u) (hh : h.Good) :
    Series G h .outer 0 (fun x => u (Face.outer.view x)) (thin (block h .outer u)) := by
  have sm : Ev (COn ⊤ (fun x => u (Face.outer.view x)) h.punct) :=
    hu.cOn.mono fun p x hx => CAt.chain (p _ (Face.view_sky hx)) (cat_outer_view hx.2)
  refine ⟨expansion hu hh ⟨sm, by intro he; cases he⟩ (.all fun _ _ => rfl), ?_⟩
  evt [hu.smooth, sm] with p q
  exact expansion p.regular hh ⟨.all q, by intro he; cases he⟩ (.all fun _ _ => rfl)

end Sky
end

/-!
## Spatial

The kth term `spatial k u` is a homogeneous polynomial of degree
k in space, a function on the whole cylinder over the diamond time
range. `spatialRest k u` is the remainder on the diamond after k
terms (degrees < k).
-/

variable {u : ℋ W}

theorem Hub.dom_axial {t : ℝ} (ht : t ∈ h.times) : X.cons t 0 ∈ h.dom := by
  simpa [Hub.dom, Hub.times, rad] using ht

theorem Hub.center_dom {x : Pt} (hx : x ∈ h.cyl) : dilate 0 x ∈ h.dom := by
  simpa [dilate] using Hub.dom_axial hx

theorem Regular.meanD (hu : Regular G h.dom u) (i : Fin 3) : Regular G h.dom (meanD i u) := by
  have d : Regular G (h.dom ×ˢ I) (fun z => dilate z.2 z.1) :=
    Regular.inside (Set.prod_mono h.dom_sub Set.Subset.rfl)
      (h.compact_diamond.prod isCompact_Icc) (fun _ _ => cat_dilate_joint _)
  exact ((hu.pd i.succ).comp d (.all fun e =>
    Hub.dilate_dom (by price only [e.2.1, e.2.2]) e.1)).integrate

theorem recover_spatial {u : W} (hu : COn ⊤ u h.dom) {x : Pt} (hx : x ∈ h.dom) :
    u x - u (dilate 0 x) = ∑ i : Fin 3, x i.succ • meanD i u x := by
  have m : Set.MapsTo (fun t => dilate t x) I h.dom :=
    fun _ ht => Hub.dilate_dom ((abs_of_nonneg ht.1).trans_le ht.2) hx
  have := ftc_pd hu (der_dilate x) m
  rw [Fin.sum_univ_succ] at this
  simpa using! this

theorem spatial_zero (u : W) (x : Pt) : spatial 0 u x = u (dilate 0 x) := by
  simp [spatial, dilate]

theorem spatial_dilate (u : W) (x : Pt) (s : ℝ) (k : ℕ) :
    spatial k u (dilate s x) = s ^ k • spatial k u x := by
  induction k generalizing u with
  | zero => simp [spatial_zero, ← dilate_mul]
  | succ k ih =>
    simp only [spatial, ih, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : dilate s x i.succ = s * x i.succ := by simp [dilate, X.tail_apply]
    rw [← mul_smul, ← mul_smul, e]
    congr 1; ring

def spatials (u : W) : ℕ → W := fun k => spatial k u
def spatialRest (k : ℕ) (u : W) : W := u - below k (spatials u)

@[simp] theorem spatialRest_zero (u : W) : spatialRest 0 u = u := by simp [spatialRest]

theorem spatialRest_rec {u : W} (hu : COn ⊤ u h.dom) {x : Pt} (hx : x ∈ h.dom) (k : ℕ) :
    spatialRest (k+1) u x = ∑ i : Fin 3, x i.succ • spatialRest k (meanD i u) x := by
  simp only [spatialRest, below, Pi.sub_apply, Finset.sum_apply, spatials, smul_sub, Finset.smul_sum]
  rw [Finset.sum_range_succ', spatial_zero, add_comm, ← sub_sub,
    recover_spatial hu hx, Finset.sum_sub_distrib]
  simp only [spatial]
  rw [Finset.sum_comm]

variable {x : ℋ Pt} {c : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}

theorem Regular.spatialRest_sym (hu : Regular G h.dom u) {ψ : ℋ (Pt → Pt)}
    (hx : Ev (ψ x ∈ h.dom))
    (hd : G.Drift ⊤ ψ x c 1) (hs : G.Sym ⊤ (fun y => X.tail (ψ y)) x c s)
    (k : ℕ) :
    G.Sym ⊤ (fun y => spatialRest k u (ψ y)) x c (s ^ k) := by
  induction k generalizing u with
  | zero =>
    simpa only [spatialRest_zero, pow_zero] using!
      Gauge.Sym.comp (f := ψ) (hu.estimates _ hx) hd.fits_one
  | succ k ih =>
    have v (i : Fin 3) := (hs.apply i).smul (ih (hu.meanD i))
    simp_rw [pow_succ']
    apply (Gauge.Sym.sum Finset.univ (fun i _ => v i)).congr
    evt [hu.cOn, hx, hd.uc.continuous] with a b d
    filter_upwards [d.eventually (h.open_dom.mem_nhds b)] with y hy
    simpa using! spatialRest_rec a hy k

open Gauge

theorem drift_pt {ψ : ℋ (Pt → Pt)} (ht : G.Drift ⊤ (fun y => ψ y 0) x c s)
    (hs : G.Drift ⊤ (fun y => X.tail (ψ y)) x c s) : G.Drift ⊤ ψ x c s := by
  apply Drift.pi; intro i
  induction i using Fin.cases with
  | zero => exact ht
  | succ i => exact hs.apply i

/-- Spatial Taylor remainder under dilation into the outer domain. -/
theorem Regular.taylor (hu : Regular G h.dom u) (hh : h.Good) (k : ℕ)
    (hs : Ev (0 < s ∧ s ≤ 1)) (hx : Ev (dilate s x ∈ h.dom)) :
    G.Sym ⊤ (u ∘ dilate s - ∑ m ∈ Finset.range k, s ^ m • spatial m u)
      x (innerCost x) ((s * (1 + rad x)) ^ k) := by
  have v : G.Sym ⊤ (fun y => X.tail (dilate s y)) x (innerCost x) (s * (1 + rad x)) := by
    simp_rw [tail_dilate]
    exact (Sym.const Dom.refl).smul sym_inner_tail
  have d : G.Drift ⊤ (dilate s) x (innerCost x) 1 := by
    apply drift_pt
    · simp_rw [dilate_time]; exact drift_inner_time
    · apply v.drift.mono
      apply Dom.of_const (C := 2)
      evt [hs, hx] with p q
      have r := h.rad_dom q
      rw [rad_dilate p.1.le] at r
      price [hh.small, rad_nonneg x]
  apply (hu.spatialRest_sym hx d v k).congr
  evt []
  apply Eventually.of_forall
  intro y; simp [spatialRest, below, spatials, spatial_dilate]

theorem Regular.spatialRest_rate (hu : Regular G h.dom u) (hh : h.Good) (k : ℕ) :
    Rate G h .outer (4*k) (spatialRest k u) := by
  intro x hx
  rw [show (4:ℝ)*k = ((4*k:ℕ):ℝ) by norm_cast]
  simp only [Real.rpow_natCast, pow_mul, ← Face.bd.eq_def, Face.outer_bd]
  have v := sym_tail (G := G) (hx.mono fun p => p.2)
  refine hu.spatialRest_sym (ψ := id) (hx.mono fun p => p.1) (drift_pt drift_time ?_) v k
  apply v.drift.mono
  apply Dom.of_le
  evt [hx] with p
  price only [p.2, hh.rad_le p]

theorem Regular.spat (hu : Regular G h.dom u) (r : ℝ) (k : ℕ) :
    Regular G {x ∈ h.cyl | rad x ≤ r} (spatial k u) := by
  have sub : {x ∈ h.cyl | rad x ≤ r} ⊆ h.barrel r := fun _ p => h.barrel_mem p.1 p.2
  induction k generalizing u with
  | zero =>
    simp_rw [show ∀ v : W, spatial 0 v = v ∘ dilate 0 from fun v => funext (spatial_zero v)]
    exact hu.comp (Regular.inside sub (h.compact_barrel _) (fun _ _ => cat_dilate))
      (.all fun hx => Hub.center_dom hx.1)
  | succ k ih =>
    simp_rw [spatial]
    have v : Regular G _ (fun x : Pt => x) :=
      Regular.inside sub (h.compact_barrel _) (fun _ _ => contDiffAt_id)
    exact Regular.sumFn Finset.univ fun i _ => (v.apply i.succ).smul (ih (hu.meanD i))

theorem Regular.spat_unit (hu : Regular G h.dom u) (k : ℕ) :
    Regular G h.unit (spatial k u) :=
  (hu.spat 1 k).restrict fun _ p => ⟨p.1, p.2.le⟩

theorem AllSmooth.spat_cyl {v : W} (hv : AllSmooth h.dom v) (k : ℕ) :
    COn ⊤ (spatial k v) h.cyl := by
  intro y hy
  have := (hv.regular (G := ordinary)).spat (rad y) k
  exact (Ev.const_iff.mp this.cOn) y ⟨hy, le_rfl⟩

def spatialTerms (h : Hub) (u : W) (k : ℕ) : W := chop h (spatial k u)

theorem Regular.spat_logs (hu : Regular G h.dom u) (k : ℕ) :
    Logs G h k (spatialTerms h u k) := by
  apply Logs.pure _ (hu.spat_unit k)
  evt []
  intro x _
  rw [Real.rpow_natCast, ← spatial_dilate, dilate_hat]

theorem Regular.outer_expansion (hu : Regular G h.dom u) (hh : h.Good) :
    Expansion G h .outer 0 u (thin (spatialTerms h u)) := by
  apply Expansion.of_thin hh
  · exact ⟨hu.cOn.mono fun p _ e => p _ e.1, by intro e; cases e⟩
  · intro k
    rw [show Face.outer.power 0 (4*k) = k by unfold Face.power Face.slope; push_cast; ring]
    exact hu.spat_logs k
  · intro k
    apply (hu.spatialRest_rate hh k).congr_zone
    evt []
    intro x hx
    simp [spatialRest, below, spatials, spatialTerms, chop_mem (h.punct_cone hx)]

theorem Regular.outer (hu : Regular G h.dom u) (hh : h.Good) :
    Series G h .outer 0 u (thin (spatialTerms h u)) :=
  ⟨hu.outer_expansion hh, hu.smooth.mono fun p => p.regular.outer_expansion hh⟩

theorem Regular.inner_one (hu : Regular G h.dom u) (hh : h.Good) {j k : ℕ} (hj : 4*k ≤ j) :
    Series G h .inner j (spatial k u) (single (j-4*k) (spatialTerms h u k)) := by
  refine Series.single hh (hu.smooth.mono fun p => p.spat_cyl _) (fun _ => hu.spat 1 k)
    ⟨?_, by omega⟩ (.all fun _ hx => (chop_germ (Face.cone hx)).symm)
  rw [show Face.inner.power j (j-4*k) = k by
    unfold Face.power Face.slope
    rw [Nat.cast_sub hj]; push_cast; ring]
  exact hu.spat_logs k

theorem spatial_congr {u v : W} (eq : Set.EqOn u v h.dom) (k : ℕ) :
    Set.EqOn (spatial k u) (spatial k v) h.cyl := by
  induction k generalizing u v with
  | zero => intro x hx; rw [spatial_zero, spatial_zero]; exact eq (Hub.center_dom hx)
  | succ k ih =>
    intro x hx
    rw [spatial, spatial]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (ih ?_ hx)
    intro y hy
    apply intervalIntegral.integral_congr
    intro t ht
    apply pd_congr
    have hy' := Hub.dilate_dom (s := t) (by simp at ht; price) hy
    filter_upwards [h.open_dom.mem_nhds hy'] with z hz using eq hz

@[simp] theorem spatial_null (k : ℕ) : spatial k 0 = 0 := by
  have m (i) : meanD i 0 = 0 := by
    ext x
    simp [meanD, pd]
  induction k with
  | zero => rfl
  | succ k ih => ext x; simp [spatial, m, ih]

theorem pd_star (u : W) (i : Fin 4) : pd i (star u) = star (pd i u) := by
  funext x
  change fderiv ℝ (Complex.conjCLE ∘ u) x _ = _
  rw [ContinuousLinearEquiv.comp_fderiv]
  rfl

theorem spatial_star (u : W) (k : ℕ) : spatial k (star u) = star (spatial k u) := by
  have m (i) (u : W) : meanD i (star u) = star (meanD i u) := by
    funext x
    simp [meanD, pd_star, intervalIntegral.integral_of_le, integral_conj]
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    funext x
    simp [spatial, m, ih]

/-! ## Inset -/

open Focus Focus.Rows Finset

theorem inset_cell (v : Sheet) (n : ℕ) (k : ℤ) (δ : Bool) :
    cell n k δ (inset v) =
      ∑ r ∈ range (n/4+1), spatial r (cell (n-4*r) k δ v) := by
  rw [cell]
  split
  · rename_i p
    simp only [inset, coef_mk, Tone.n_ofNK p, Tone.k_ofNK p, Tone.δ_ofNK]
  · rename_i p
    refine (Finset.sum_eq_zero fun r hr => ?_).symm
    rw [cell, ite_eq_right, spatial_null]
    rw [mem_range] at hr
    unfold Tone.Admits at *
    omega

theorem inset_low (v : Sheet) {i : Tone} (hi : i.n < 4) :
    coef i (inset v) = fun y => coef i v (dilate 0 y) := by
  rw [← cell_self, inset_cell]
  funext y
  simp [Nat.div_eq_of_lt hi, spatial_zero]

variable {n : ℕ} {k : ℤ} {δ : Bool}

theorem inset_congr {u v : Sheet}
    (eq : ∀ j ≤ n, Set.EqOn (cell j k δ u) (cell j k δ v) h.dom) :
    Set.EqOn (cell n k δ (inset u)) (cell n k δ (inset v)) h.cyl := by
  intro y hy
  simp only [inset_cell, Finset.sum_apply]
  exact sum_congr rfl fun r _ => spatial_congr (eq _ (Nat.sub_le ..)) r hy

theorem inset_zero {u : Sheet} (eq : ∀ j ≤ n, Set.EqOn (cell j k δ u) 0 h.dom) :
    Set.EqOn (cell n k δ (inset u)) 0 h.cyl := by
  intro y hy
  rw [inset_cell, Finset.sum_apply]
  exact sum_eq_zero fun r _ => (spatial_congr (eq _ (Nat.sub_le ..)) r hy).trans (by simp)

theorem inset_real {u : Sheet}
    (eq : ∀ j ≤ n, Set.EqOn (cell j (-k) δ u) (star (cell j k δ u)) h.dom) :
    Set.EqOn (cell n (-k) δ (inset u)) (star (cell n k δ (inset u))) h.cyl := by
  intro y hy
  simp only [inset_cell, star_sum, Finset.sum_apply]
  refine sum_congr rfl fun r _ => ?_
  rw [← spatial_star]
  exact spatial_congr (eq _ (Nat.sub_le ..)) r hy

/-- Entry in the common table (n = outer row index, j = inner column index). -/
def spatialEntry (h : Hub) (n j : ℕ) (u : W) : W :=
  delay n (thin (spatialTerms h u)) j

variable {v : ℋ Sheet}

theorem inset_table (j : ℕ) (w : ℕ → W) :
    (fun n => spatialEntry h n j (w n)) =
      ∑ r ∈ range (j/4+1), single (j-4*r) (spatialTerms h (w (j-4*r)) r) := by
  funext n
  rw [Finset.sum_apply]
  rw [sum_eq_single_of_mem ((j-n)/4) (mem_range.mpr (by omega))]
  · rw [spatialEntry, delay, thin, ← ite_not (j<n), ← ite_and, single]
    exact if_ctx_congr (by omega) (fun e => by rw [← e]) (fun _ => rfl)
  · intro r hr ne
    rw [mem_range] at hr
    rw [single, ite_eq_right (by omega)]

theorem inset_series (hh : h.Good) {j : ℕ}
    (hv : ∀ n ≤ j, Regular G h.dom (cell n k δ v)) :
    Series G h .inner j (cell j k δ (inset v))
      (fun n => spatialEntry h n j (cell n k δ v)) := by
  rw [funext fun (_ : Cur) => inset_table (h := h) j (fun n => cell n k δ v)]
  simp_rw [inset_cell]
  apply Series.sum
  intro r hr
  exact (hv _ (Nat.sub_le ..)).inner_one hh (by rw [mem_range] at hr; omega)

theorem spatial_cross {a : ℝ} (ha : 0 < a) (n j : ℕ) (u : W) (y : Pt) :
    a ^ n • spatialEntry h n j u (dilate (a ^ 4) y)
    = a ^ j • spatialEntry h n j u y := by
  rw [spatialEntry, delay, thin, ← ite_not (j<n), ← ite_and]
  split
  · by_cases hy : y ∈ h.cone
    · simp only [spatialTerms, chop_mem hy,
        chop_mem ((Hub.dilate_cone (pow_pos ha 4)).mpr hy), spatial_dilate]
      rw [← mul_smul, ← pow_mul, ← pow_add, show n + 4*((j-n)/4) = j by omega]
    · simp [spatialTerms, chop_out hy,
        chop_out ((Hub.dilate_cone (pow_pos ha 4)).not.mpr hy)]
  · simp

theorem inset_cross (hh : h.Good) {a : ℋ ℝ} (ha : Ev (0 < a)) {j : ℕ}
    (hv : ∀ l ≤ j, Regular G h.dom (cell l k δ v))
    (hw : Regular G h.dom (cell n k δ v)) :
    Ev (Cross h a n j (cell n k δ v) (cell j k δ (inset v))) := by
  evt [ha, (inset_series hh hv).terms, ((hw.outer hh).later hh n).terms] with ha e d
  intro y; rw [d, e]; exact spatial_cross ha n j _ y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
