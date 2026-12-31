module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Silver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.ChartProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Extracting the stationary metric

Package the output of the raw vacuum solver at varying knob positions
and without any seam sources. Also prove the general regularity assertion:
on the computational belt, the naked metric is holomorphic with widths
given by distance from the rings (also holomorphic, at finer scale,
through the rings).

This and `Yard` and `Hess` concern the use of the ADS `ttorus` results,
in particular the precise log asymptotics of the soft metric due to
ring sources. Our stationary setting here: just the initial tuning
family; no inputs from glider junctions or interior adjustments yet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ell Glide
open scoped Matrix

/-! ## A vacuum criterion -/

section
open EE.Spot
variable [Zoom] [Cal.ZoomTheory]

lemma density_iff {x : KV 4} {g : KFieldM} (h : IsMetricAt g x) (Λ : K) :
    density Λ (vol g) g x = 0 ↔ ricci g x = Λ • g x :=
  (h.isMetric.density_zero_iff _ h.vol_ne.isUnit _ _).trans
    (h.isMetric.einstein_zero_iff (Fintype.card_fin _) _ _ _)

lemma density_recovered [AxK.Theory] {a Λ : K} {S : KFieldM} {H : KFieldV} {g : KFieldM}
    (hs : kSolves a Λ S H g) (hg : Set.EqOn (DeT.w g (KerrK.bl a)) H kBelt) :
    Set.EqOn (density Λ (vol g) g) S kBelt := by
  intro x hx
  let v := DeT.w g (KerrK.bl a) - H
  have e {y} (hy : y ∈ kBelt) : v y = 0 := sub_eq_zero.mpr (hg hy)
  have h : (fun _ => 0) =ᶠ[nhdsZ x] v :=
    mem_nhdsZ.mpr ⟨0, fun _ h => (e (kBelt_disc hx h)).symm⟩
  have d := dv_congr (f := fun _ => 0) (fun _ => Cal.nice_const _) h
  rw [dv_const] at d
  have ψ : DeT.symD g v x = 0 := by
    ext i j; simp [DeT.symD, nablaCov, EE.nablaCov, e hx, ← d]
  rw [← hs hx, DeT.redDen, DeT.gaugeDen, ψ, EE.rev_zero, EE.raise_zero, smul_zero, sub_zero]

end

/-! ## Distance tests -/

section
variable [Zoom] {p : ℝ}

/-- A K-valued low test for the vertical coordinate, including the poles. -/
lemma low_sin {y : K} (hy : |y| < K.pi / 2) : Low p y.sin ↔ Low p y := by
  have h := Reads.rep y
  constructor
  · exact fun l => l.of_abs_le (h.sin.abs.le h.abs
      (Filter.Eventually.of_forall fun _ => Real.abs_sin_le_abs))
  · intro l
    have a := (Shadows.real (2 / Real.pi)).low (div_ne_zero two_ne_zero Real.pi_ne_zero)
    have b := a.mul l.abs
    rw [zero_add] at b
    apply b.of_abs_le
    have pos := div_pos zero_lt_two Real.pi_pos
    rw [abs_of_nonneg (mul_nonneg ((Shadows.real _).pos pos).le (abs_nonneg y))]
    apply ((Reads.real _).mul h.abs).le h.sin.abs
    exact (h.abs.ev_lt (Reads.pi_const.div (.ofNat 2) two_ne_zero) hy).mono
      (fun hh => Real.mul_abs_le_abs_sin hh.le)

lemma low_mul {x y : K} (h : ExactPrice 0 x) :
    Low p (x*y) ↔ Low p y :=
  ⟨fun l u => l (by zprice [h, u]), fun l => by simpa using h.low.mul l⟩

lemma low_two (x : KV 2) :
    Low p x ↔ Low p (x 0) ∨ Low p (x 1) := by
  simp only [Low, high_pi_iff, Fin.forall_fin_two, not_and_or]

lemma low_dot {ι : Type} [Fintype ι] {x : ι → K} (h : Low p x) :
    Low (p+p) (x ⬝ᵥ x) := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt high_pi_iff.mpr h)
  apply (Low.mul hi hi).of_abs_le
  rw [abs_of_nonneg (mul_self_nonneg _)]
  exact (Finset.single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)

lemma low_abs_sum (x y : K) :
    Low p (|x| + |y|) ↔ Low p x ∨ Low p y := by
  constructor
  · intro h
    by_cases hh : High p x
    · exact .inr fun k => h (hh.abs.add k.abs)
    · exact .inl hh
  · rintro (l|r)
    · exact l.of_abs_le ((le_add_of_nonneg_right (abs_nonneg y)).trans (le_abs_self _))
    · exact r.of_abs_le ((le_add_of_nonneg_left (abs_nonneg x)).trans (le_abs_self _))

end

variable [Request] [Design] [Block] [Ridge]

/-! ## Solver output -/

variable {θ : KV 2}

lemma valid (h : θ ∈ knobs) : RawVac.Valid (s 472) θ 0 0 :=
  let seam : Soft.Seam (s 472) 0 0 := .zero (by price [])
  ⟨by price [], by price [], by simpa [knobs, disc] using h,
    seam.sourceS, seam.sourceH, fun _ => Price.zero, fun _ => Price.zero,
    fun _ _ => rfl, fun _ _ => rfl⟩

section
variable [Radii.Spec] [RawFamily] [KRespond] [RawVac.Theory]

lemma quality (h : θ ∈ knobs) : RawVac.Quality (family θ) (s 472) θ 0 0 :=
  RawVac.Theory.quality (valid h)

lemma recovery [Cal.ZoomTheory] (h : θ ∈ knobs) : RawVac.Recovery (family θ) 0 0 :=
  RawVac.Theory.recovery (valid h)
    (fun _ _ => (EE.Spot.divDen_linear _).zero _)

omit [RawVac.Theory] in
lemma family_kcr :
    naked θ = kcr hZ Atlas.spin 0 (family θ).core 0 := by
  rw [naked, RawVac.Flock.soft, add_zero]

abbrev cleanWidth : ℝ := rVal + 2 * τVal

variable [Soft.World]

private lemma soft (h : θ ∈ knobs) :
    Light cleanWidth hZ Atlas.spin 0 (family θ).core 0 ∧
    Soft.Size (naked θ) 0 ∧
    ∃ M : Center → Hand → K,
      Price (s 290) (M - goal θ) ∧ Soft.FollowsLogs (Mer.pullG (naked θ)) M := by
  obtain ⟨p, f, J, e, pkt, rev, sharp, mass⟩ := (quality h).sharp
  have b : Soft.Batch p := ⟨pkt, rev⟩
  have rep := b.report (.zero le_rfl)
  have strong := rep.sharp sharp
  have eq : naked θ = Soft.globalSolve p 0 0 := by
    rw [naked, RawVac.Flock.soft, e]; rfl
  rw [e, eq]
  exact ⟨by simpa only [add_zero] using rep.light, strong.size,
    Soft.mass ∘ f, price_pi_iff.mpr mass, strong.logs⟩

variable [LightTheory]

lemma sol (h : θ ∈ knobs) :
    KSol cleanWidth Atlas.spin 0 (family θ).core 0 (naked θ) :=
  family_kcr.symm ▸ LightTheory.sol (soft h).1

lemma hol_family {X} (hx : X ∈ kBelt) :
    Hol (fun θ => naked θ X) knobs := by
  intro f hf h
  have fly := RawVac.Theory.arc (fun _ ht => valid (h ht))
    hf (fun _ => .const _) (fun _ => .const _)
  simp only [family_kcr]
  exact LightTheory.arc (fun _ ht => (soft (h ht)).1)
    (.const _) fly.core (fun _ => .const _) X hx

end

/-! ## Distance criterion -/

variable {X Y : KV 4} {p : ℝ}

def Safe (p : ℝ) (X : KV 4) := ∀ j, Low p (miss X j)

lemma Safe.mono {q} (h : Safe p X) (hp : p ≤ q) : Safe q X :=
  fun j => (h j).mono hp

lemma low_miss (j) :
    Low p (miss X j) ↔ Low p (AxK.srad X - Atlas.mer (loc j) 0) ∨ Low p (X 3) :=
  low_abs_sum ..

lemma Safe.on_disc [AxK.Theory] (h : Safe p X) (hy : Y ∈ disc p X) : Safe p Y := by
  intro j
  rw [low_miss]
  rcases (low_miss _).mp (h j) with l | r
  · obtain ⟨q, hq, d⟩ := hy
    left
    have t := l.sub ((AxK.price_srad_sub d).high hq).sub_symm
    rwa [sub_sub_sub_cancel_left] at t
  · right; simpa using r.add ((mem_disc.mp hy).apply 3)

lemma merLoc_one (j) : Atlas.mer (loc j) 1 = 0 := zero_div _

lemma loc_thin (j) : loc j ∈ Mer.thin :=
  ((loc_price j).high (by price [])).shadows

section
variable [AxK.Theory]

lemma low_polar (hx : X ∈ AxK.polarDom) (he : ExactPrice 0 (X 2)) (j) :
    Low p (miss (AxK.polar X) j) ↔ Low p (bot2 X - Atlas.mer (loc j)) := by
  rw [low_miss, AxK.srad_polar hx, low_two, Pi.sub_apply, Pi.sub_apply,
    merLoc_one, sub_zero]
  apply or_congr Iff.rfl
  exact (low_mul he).trans (low_sin hx.2)

variable [Atlas.Geometry]
open Atlas.Geometry

lemma low_chart (hp : 0 ≤ p) (hx : X ∈ Atlas.domain) (j) :
    Low p (miss (Atlas.chart X) j) ↔ Low p (bot2 X - loc j) := by
  have he : Shadows (Atlas.polar X 2) 3 := (Atlas.mer_sh hx).apply 0
  rw [Atlas.chart, low_polar (polarDomain_subset (Atlas.polar_maps hx))
    (he.exactPrice (by norm_num)), Atlas.polar, bot2_stack2]
  apply not_congr
  have e := mer_disc hp (loc_thin j)
  refine ⟨fun h => ?_, fun h => e.mapsTo h⟩
  obtain ⟨z, hz, eq⟩ := e.surjOn h
  have ht := thin_open (loc_thin j) (disc_anti hp hz)
  rw [← Atlas.unmer_mer hx, ← eq, Atlas.unmer_mer ht]
  exact hz

lemma safe_chart (hp : 0 ≤ p) (hx : X ∈ Atlas.domain) :
    Safe p (Atlas.chart X) ↔ ∀ j, Low p (bot2 X - loc j) :=
  forall_congr' (low_chart hp hx)

lemma safe_tube (hp : 0 ≤ p) (hx : X ∈ Mer.tube) :
    Safe p X ↔ ∀ j, Low p (Mer.project X - loc j) := by
  obtain ⟨x, hx', rfl⟩ := chart_surj hx
  rw [project_chart hx', safe_chart hp hx']

lemma Safe.not_rings (h : Safe p X) (hp : 0 ≤ p) (hq : p < rVal) :
    X ∉ RawVac.rings := by
  rintro ⟨hx, j, hj⟩
  have l := (safe_tube hp hx).mp h j
  let z := pinpoint j (Mer.project X)
  have t : Low (-rVal+p) z := (ExactPrice.mon _).inv.low.smul l
  apply low_dot t
  have peak : Price 0 (z ⬝ᵥ z - 1) := by
    change Price 0 ((z ⬝ᵥ z - 1) / τZ^2) at hj
    rw [← div_mul_cancel₀ (z ⬝ᵥ z - 1) (pow_ne_zero 2 (mon_pos τVal).ne')]
    zprice [hj]
  rw [← sub_add_cancel (z ⬝ᵥ z) 1]
  zprice [peak, hq]

end

lemma Safe.patch [Atlas.Geometry] (h : Safe p X) (hp : 0 ≤ p) :
    Ell.Patch hZ p X := by
  rcases le_or_gt hVal (4*p) with t | t
  · left; exact (ExactPrice.mon hVal).low.mono t
  right
  rcases (low_miss _).mp (h 0) with l | r
  swap
  · exact .inr r
  have m : Atlas.mer (loc 0) ∈ disc p (Atlas.mer 0) :=
    (Atlas.Geometry.mer_disc hp (show 0 ∈ Mer.thin from Shadows.zero)).mapsTo
      (by rw [mem_disc, sub_zero]; zprice [loc_price 0, t])
  rw [Atlas.mer_zero] at m
  have e : High p (Atlas.rad - 3) := by
    rw [Atlas.rad, add_sub_cancel_left]; zprice [t]
  left
  simpa only [Pi.sub_apply, vec2_zero, sub_add_sub_cancel] using
    (l.add ((mem_disc.mp m).apply 0)).add e

/-! ## Standalone metric interface -/

open EE.Spot

/-- The naked metric, forgetting its construction. -/
structure Ingot (θ : KV 2) (g : KFieldM) : Prop where
  tuned : θ ∈ knobs
  metric {X : KV 4} : X ∈ kBelt → IsMetricAt g X
  toric {X : KV 4} : X ∈ kBelt → AxK.ToricAt g X
  rev {X : KV 4} : X ∈ kBelt → AxK.ReversibleAt g X
  hol {X : KV 4} : X ∈ kBelt → Hol g (disc cleanWidth X)
  lifts : LiftsOn g kBelt
  close {X : KV 4} : X ∈ kBelt → Price (2*hVal) (g X - KerrK.bl Atlas.spin X)
  logs : ∃ M, Price (s 290) (M - goal θ) ∧ Soft.FollowsLogs (Mer.pullG g) M
  far {X : KV 4} {p : ℝ} : X ∈ kBelt → 0 ≤ p → p < rVal → Safe p X → Hol g (disc p X)
  vac {X : KV 4} {p : ℝ} : X ∈ kBelt → 0 ≤ p → p < rVal → Safe p X → ricci g X = 0

theorem ingot [Radii.Spec] [RawFamily] [KRespond] [RawVac.Theory] [Soft.World]
    [LightTheory] [AxK.Theory] [Atlas.Geometry] [SlideTheory] [Cal.ZoomTheory]
    (h : θ ∈ knobs) : Ingot θ (naked θ) := by
  have k := sol h
  obtain ⟨light, size, logs⟩ := soft h
  have clear {Y p} (hp : 0 ≤ p) (hq : p < rVal) (d : Safe p Y) :
      (family θ).core Y = 0 :=
    not_not.mp fun hz => d.not_rings hp hq ((quality h).support hz)
  refine ⟨h, k.metric _, k.toric _, k.rev _, k.hol _, k.lifts, ?_, logs, ?_, ?_⟩
  · intro X hx
    simpa only [add_zero, Mer.refG] using size.belt _ hx
  · intro X p hx hp hq d
    rw [family_kcr]
    exact SlideTheory.hol light hp hx (d.patch hp)
      ((Hol.const 0).congr (fun _ hy => (clear hp hq (d.on_disc hy)).symm)) (.const _)
  · intro X p hx hp hq d
    have e := density_recovered k.solves (recovery h).gauge hx
    rw [clear hp hq d] at e
    simpa using (density_iff (k.metric _ hx) 0).mp e

section
omit [Ridge]

lemma tube_belt (hx : X ∈ Mer.tube) : X ∈ kBelt := by
  left
  constructor
  · rw [← real_decimal]
    exact ((Shadows.real _).lt hx.1 (by norm_num)).le
  · exact (hx.1.lt (.ofNat 5) (by norm_num)).le

lemma spin_half : |Atlas.spin| ≤ 1 / 2 :=
  (Atlas.spin_sh.abs.lt (Shadows.one.div (.ofNat 2) two_ne_zero) (by norm_num)).le

lemma radius_big (hx : X ∈ kBelt) : 2.1 ≤ AxK.srad X :=
  le_trans (by norm_num) (kBelt_margin hx).1.le

end

section
variable [KerrK.Theory]

omit [Ridge] in
lemma hol_ref (hx : X ∈ kBelt) : Hol Mer.refG (disc 0 X) := by
  change Hol (KerrK.bl Atlas.spin) _
  exact (KerrK.hol_bl spin_half (radius_big hx)).comp (f := fun y => (Atlas.spin, y))
    ((Hol.const Atlas.spin).pair Hol.id) (by
      intro y h
      simp only [mem_disc, Prod.mk_sub_mk, sub_self]
      exact High.zero.pair (mem_disc.mp h))

omit [Ridge] in
lemma price_ref (hx : X ∈ kBelt) : Price 0 (Mer.refG X) :=
  KerrK.price_bl spin_half (radius_big hx)

lemma Ingot.price {g} (h : Ingot θ g) (hx : X ∈ kBelt) : Price 0 (g X) := by
  simpa only [Mer.refG, sub_add_cancel] using ((h.close hx).mono (by price [])).add (price_ref hx)

end

/-! ## Logarithmic approximation across the chart -/

variable {g : KFieldM}

/-- Parameters of the approximation. -/
structure Ink (θ : KV 2) (g : KFieldM)
    (M : Center → Hand → K) (C : KMat 4 4) : Prop extends Ingot θ g where
  strength : Price (s 290) (M - goal θ)
  constant : Price 0 C
  model {x} : Price εVal x → (∀ j, Low DVal (x - loc j)) →
    Price εVal ((hZ^2)⁻¹ • (Mer.pullG g x - Soft.ref x) - C - Soft.logModel M x)

lemma Ingot.ink (h : Ingot θ g) : ∃ M C, Ink θ g M C :=
  let ⟨M, p, C, c, m⟩ := h.logs
  ⟨M, C, h, p, c, m _⟩

lemma Ink.shadow [Ridge.Valid] [TransferTheory] {M C} (h : Ink θ g M C) :
    Shadows M (Ridge.power 0) := by
  have q : θ ∈ disc 0 0 := disc_anti (by price []) h.tuned
  simpa using (h.strength.high (by price [])).shadows.add (goal_sh (Shadows.zero.on_disc q))

section
omit [Ridge]

/-- Congruence (pullback on matrices). -/
def drag (J : KMat 4 4) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun X := Jᵀ * X * J
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

lemma drag_apply (J A) : drag J A = Jᵀ * A * J := rfl

lemma drag_drag (J K A) : drag J (drag K A) = drag (K*J) A := by
  simp only [drag_apply, Matrix.transpose_mul, mul_assoc]

@[simp] lemma drag_one (A) : drag 1 A = A := by simp [drag_apply]

variable {A J J' : KMat 4 4}

lemma drag_price (hj : Price 0 J) (ha : Price p A) : Price p (drag J A) := by
  rw [drag_apply]; zprice [hj, ha]

lemma drag_price_sub (hj : Price 0 J) (hj' : Price 0 J') (ha : Price 0 A)
    (e : Price p (J - J')) : Price p (drag J A - drag J' A) := by
  rw [drag_apply, drag_apply, ← sub_add_sub_cancel _ (Jᵀ * A * J'), ← mul_sub,
    ← sub_mul, ← sub_mul, ← Matrix.transpose_sub]
  zprice [hj, hj', ha, e]

lemma drag_inv (hj : J.det ≠ 0) (A) : drag J⁻¹ (drag J A) = A := by
  rw [drag_drag, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj), drag_one]

lemma drag_recover {B} (hj : Price 0 J) (hd : Low 0 J.det) (h : Price p (drag J A - B)) :
    Price p (A - drag J⁻¹ B) := by
  have e : Price 0 J⁻¹ := by simpa using hj.matrix_invZ hd
  simpa only [map_sub, drag_inv hd.ne_zero] using drag_price e h

end

/-- Normalized compact perturbation. -/
def stain (g : KFieldM) (X : KV 4) := (hZ^2)⁻¹ • (g X - Mer.refG X)

lemma Ingot.stain_price (h : Ingot θ g) (hx : X ∈ kBelt) : Price 0 (stain g X) := by
  rw [stain, Mer.refG]; zprice [h.close hx]

section
variable [Atlas.Geometry] [AxK.Theory]

open Atlas.Geometry

lemma Ingot.chart (h : Ingot θ g) (hx : X ∈ Atlas.domain) :
    drag (Atlas.chartJac X) (g (Atlas.chart X)) = Mer.pullG g (bot2 X) := by
  let c := Mer.atX (bot2 X)
  have m : c ∈ Atlas.domain := by
    simpa only [Atlas.domain, Set.mem_ofPred, c, Mer.atX, bot2_stack2] using hx
  have k := tube_belt (chart_maps m)
  suffices ∀ t z, drag (Atlas.chartJac (c + Atlas.step t z))
      (g (Atlas.chart (c + Atlas.step t z))) = drag (Atlas.chartJac c) (g (Atlas.chart c)) by
    have e := this (Atlas.polar X 0) (Atlas.polar X 1)
    rw [Atlas.center_step] at e
    exact e
  intro t z
  rw [chart_step, chartJac_step, ← drag_drag,
    (h.toric ((kBelt_shiftT t).mpr k)).axial, (h.toric k).time]
  have rr : (AxK.rotM z)ᵀ * AxK.rotM z = 1 := by
    rw [AxK.transpose_rotM, ← AxK.rotM_add, neg_add_cancel, AxK.rotM_zero]
  congr 1
  rw [drag_apply]
  rw [mul_assoc, mul_assoc, rr, mul_one, ← mul_assoc, rr, one_mul]

variable {M : Center → Hand → K} {C : KMat 4 4}

lemma Ink.chart_price (h : Ink θ g M C) (hx : Price εVal (bot2 X))
    (d : ∀ j, Low DVal (bot2 X - loc j)) :
    Price εVal (drag (Atlas.chartJac X) (stain g (Atlas.chart X)) -
      (C + Soft.logModel M (bot2 X))) := by
  have hd : X ∈ Atlas.domain := (hx.high (by price [])).shadows
  rw [stain, Mer.refG, map_smul, map_sub, h.toIngot.chart hd, drag_apply, metric_chart hd,
    show Atlas.metric X = Soft.ref (bot2 X) by
      simp only [Soft.ref, Mer.atX, Atlas.metric, bot2_stack2], ← sub_sub]
  exact h.model hx d

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
