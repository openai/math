module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.PrefixEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Delivery

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.MarkerGrid
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleWinding
import OAI.Analysis.VectorCalculus.RayIntegrals

/-! # Tuning the depth

We choose the two transverse contractions of the windings. In the
heat calibrations they are different (to separate the diffusion axes);
in the other regimes they are the same. In a shear we also need to realize
a precise spatial period; we do this by choice of dilation.

Finally we package the loops for heat or quadratic calibrations,
or probes for reading.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Lens

open VortexWinding
open Symbol hiding Depth

namespace Tuning

variable (p : Cell) (r : Rig) (G Q S ρ : ℝ)

/-- Target expansion of the major axis of the inverse frame. -/
def D : Kind → ℝ
  | .heat => S ^ (100 : ℝ) * (p.V * p.h)
  | .weak => S ^ (100 : ℝ) * p.E ^ (-5 : ℝ) * (p.V * p.h)
  | .shear => √(r.scope * r.margin ^ 3 / ρ)
  | .quad => √(p.E ^ (0.2 : ℝ) / p.h)

/-- Target expansion of the minor axis; for heat and weak we leave
lots of room for selecting a single axis. -/
def E : Kind → ℝ
  | .heat | .weak => p.V * p.h * p.E ^ (-80 : ℝ)
  | k => D p r S ρ k

def dilation (M : ℝ) (k : Kind) : ℝ :=
  if k = .shear then ρ * M else r.scope * r.margin ^ 3

/-- Some convenient scalar facts. Here `G` is a geometric budget, `S` a
larger optical budget, `ρ` the target pitch (needed for the shear). -/
structure Numbers : Prop extends LensFund p r G Q S where
  pitch : p.h / G ≤ ρ ∧ ρ ≤ p.h * G

namespace Numbers
variable {p r G Q S ρ} (h : Numbers p r G Q S ρ)
include h

lemma purse : (type_of% h.facts) ∧ (type_of% h.radii) ∧ (type_of% h.pitch) :=
  ⟨h.facts, h.radii, h.pitch⟩

lemma D_le (k) : D p r S ρ k ≤ p.V ^ (0.4 : ℝ) := by
  cases k <;> simp only [D] <;> pay [h.purse]

lemma E_le (k) : E p r S ρ k ≤ D p r S ρ k := by
  cases k <;> first | exact le_rfl | simp only [E, D]; pay [h.purse]

lemma E_ge (k) : p.V ^ (0.3 : ℝ) ≤ E p r S ρ k := by
  cases k <;> unfold E <;> try unfold D
  all_goals pay [h.purse]

lemma aspect (k) : D p r S ρ k ≤ E p r S ρ k ^ 3 := by
  pay [h.purse, h.D_le k, h.E_ge k]

lemma E_one (k) : 1 ≤ E p r S ρ k := by pay [h.purse, h.E_ge k]

end Numbers

variable (k : Kind)

structure Specs (d : Spool Single) : Prop extends Numbers p r G d.Q S ρ where
  fit : d.w.Fit d.J d.P (D p r S ρ k) (E p r S ρ k)
  small : d.P ≤ r.margin
  dil_eq : d.δ = dilation r ρ (d.w.m ^ d.J) k

structure Calibrated (d : Spool Single) : Prop extends Specs p r G S ρ k d, d.Setup r

variable {p r G S ρ k} {d : Spool Single}

namespace Specs
variable (h : Specs p r G S ρ k d)
include h

/-- Longitudinal expansion. Each target is met within a factor `d.P`
(the coil budget); volume balance gives their product. -/
lemma both : d.w.m ^ d.J ∈ Icc (D p r S ρ k * E p r S ρ k)
    (d.P ^ 2 * (D p r S ρ k * E p r S ρ k)) := by
  rw [Single.m, mul_pow]
  constructor
  · pay [h.E_one k, h.E_le k, h.fit.d_pow.1, h.fit.e_pow.1]
  · pay [h.E_one k, h.E_le k, h.fit.d_pow.1, h.fit.e_pow.1, h.fit.d_pow.2, h.fit.e_pow.2,
      h.fit.one_le]

lemma extent : r.scope * r.margin ^ 3 ≤ d.δ ∧ d.δ ≤ r.scope * r.margin ^ 5 := by
  rw [h.dil_eq, dilation]
  split
  · subst k
    obtain ⟨a, b⟩ := h.both
    simp only [E, D] at a b
    exact ⟨by pay [h.purse, a], by pay [h.purse, h.small, a, b, h.fit.one_le]⟩
  · exact ⟨le_rfl, by pay [h.purse]⟩

lemma calibrate {C} (hc : Doorway C) (hc0 : 1 ≤ C) (hc1 : C ≤ r.margin) :
    Calibrated p r G S ρ k d := by
  have all := And.intro h.purse (And.intro h.extent (And.intro h.small h.fit.one_le))
  have ready : d.Ready := ⟨h.fit.toLaw, by pay [h.purse, h.budget],
    by pay [h.purse, h.budget, h.small], by pay [all],
    by pay [all, h.budget], by pay [all, h.budget]⟩
  exact ⟨h, ready.setup hc h.does (by pay [all]) (by pay [all]) (by pay [all])
    (by pay [all, hc0, hc1]) (by pay [all, hc0, hc1])⟩

lemma aspect : d.w.d ≤ d.w.e ^ 3 := h.fit.aspect (h.toNumbers.aspect k)

lemma full_le : d.w.m ^ d.J ≤ p.V := by
  pay [h.purse, h.D_le k, h.E_le k, h.E_one k, h.both.2, h.small, h.fit.one_le]

lemma round (hk : k = .shear ∨ k = .quad) : d.w.d = d.w.e := by
  apply h.fit.iso
  rcases hk with rfl | rfl <;> rfl

variable {j : ℕ}

lemma m_le_V (hj : j ≤ d.J) (O) : (d.depth j O).m ≤ p.V :=
  (pow_le_pow_right₀ h.fit.m_one hj).trans h.full_le

lemma deep (j O) : (d.depth j O).e ≤ p.V ^ (-0.1 : ℝ) ∨
    (d.depth j O).d⁻¹ / (p.V * p.h) ≤ p.E ^ (-100 : ℝ) := by
  have q : (d.depth j O).Ordered := ordered_wDepth h.fit.toBase _ _
  have ratio : (d.depth j O).d⁻¹ ≤ (d.depth j O).e⁻¹ ^ 3 := by
    rw [d.inv_d, d.inv_e, pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h.aspect) _
  rcases le_total (d.depth j O).e (p.V ^ (-0.1 : ℝ)) with a | a
  · exact .inl a
  · exact .inr (by pay [h.purse, a, ratio, q.pos, q.pos_e])

/-- Specially favorable longitudinal price in shear, thanks to
the calibrated physical pitch. -/
lemma shear_m (hj : j ≤ d.J) (O) :
    k = .shear → p.h * (d.depth j O).m ≤ S := by
  rintro rfl
  have qm : (d.depth j O).m ≤ d.w.m ^ d.J := pow_le_pow_right₀ h.fit.m_one hj
  have eq : d.δ = _ := h.dil_eq.trans (ite_eq_left rfl)
  pay [qm, eq, h.extent, h.purse, one_le_pow₀ h.fit.m_one (n := d.J)]

lemma safe (hj : j ≤ d.J) (O) {K : ℝ} (hle : S ^ (1000 : ℝ) ≤ K) :
    (d.depth j O).Safe p k K := by
  have dLe : (d.depth j O).d⁻¹ ≤ d.P * D p r S ρ k := by
    rw [d.inv_d]
    exact (pow_le_pow_right₀ h.fit.d_one hj).trans h.fit.d_pow.2
  have eLe : (d.depth j O).e⁻¹ ≤ d.P * E p r S ρ k := by
    rw [d.inv_e]
    exact (pow_le_pow_right₀ h.fit.e_one hj).trans h.fit.e_pow.2
  have mLe : (d.depth j O).m ≤ _ := (pow_le_pow_right₀ h.fit.m_one hj).trans h.both.2
  have facts := And.intro h.purse (And.intro h.small h.fit.one_le)
  refine ⟨ordered_wDepth h.fit.toBase _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hk
    apply inv_injective
    rw [d.inv_d, d.inv_e, h.round hk]
  · exact fun e => (h.shear_m hj O e).trans (by pay [h.purse, hle])
  · rintro rfl
    simp only [E, D] at mLe
    pay [facts, mLe, hle]
  · rintro (rfl | rfl) <;> simp only [E, D] at mLe <;> pay [facts, mLe, hle]
  · rintro (rfl | rfl) <;> simp only [D] at dLe <;> pay [facts, dLe, hle]
  · rintro (rfl | rfl) <;> simp only [E] at eLe <;> pay [facts, eLe, hle]
  · rintro rfl
    simp only [D] at dLe
    pay [facts, dLe, hle]

end Specs
end Tuning

open Tuning Filter

namespace RigScale

variable [Scale] {p : RepresentativeSequence Cell}
  {r : RepresentativeSequence Rig} {g s b : ℝ} (h : RigScale p r g s b)
include h

variable {ρ : RepresentativeSequence ℝ}
  (hp : Ev i, ρ i ∈ Icc ((p i).h / scalePower g i) ((p i).h * scalePower g i))
include hp

/-- Producing a lens for the pocket budget. Note the subpower cost of
the coil, later needed for quadrature. -/
lemma tune (k : Kind) :
    ∃ d : RepresentativeSequence (Spool Single), (fun i => (d i).P) ≼ 1 ∧
      Ev i, Calibrated (p i) (r i) (scalePower g i) (scalePower s i) (ρ i) k (d i) := by
  obtain ⟨C, hc0, hc⟩ := doorway
  have f : Ev i, Numbers (p i) (r i) (scalePower g i)
    (scalePower (s / 10 ^ 6) i) (scalePower s i) (ρ i) :=
    (h.fund.and hp).mono fun _ g => ⟨g.1, g.2⟩
  have poly : PolyGrowth (fun i => D (p i) (r i) (scalePower s i) (ρ i) k) := by
    refine h.poly.mono ?_
    filter_upwards [f] with i hi
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans_le ((hi.E_one k).trans (hi.E_le k)))]
    exact le_trans (by pay [hi.purse, hi.D_le k]) (le_abs_self (p i).V)
  obtain ⟨w, J, P, sm, fit⟩ := exists_coil _
    (fun i => E (p i) (r i) (scalePower s i) (ρ i) k)
    (f.mono (fun _ g => g.E_one k)) (f.mono (fun _ g => g.E_le k)) poly
  obtain ⟨z, hz, sc⟩ := h.margin
  let d (i) : Spool Single := ⟨w i, J i, P i, scalePower (s / 10 ^ 6) i,
    dilation (r i) (ρ i) ((w i).m ^ J i) k⟩
  refine ⟨d, sm, ?_⟩
  filter_upwards [f, fit, sm z hz, sc, h.margin_ge C] with i hi fi smi sci ci
  refine Specs.calibrate ⟨hi, fi, ?_, rfl⟩ hc hc0 ci
  rw [Pi.one_apply, abs_one, mul_one, Real.norm_eq_abs] at smi
  exact (le_abs_self (P i)).trans (smi.trans sci)

end RigScale

/-! ## The tuned excursion -/

namespace Spool

variable (d : Spool Single) (r : Rig)

def entrance (O : Axes) (σ : ℝ) : Motion :=
  Classical.epsilon fun E => Win r d.Q E ∧ d.Placed O σ E

def route (O : Axes) (σ : ℝ) := d.haul r (d.entrance r O σ)

def level (t : ℝ) := d.clock (returnTime fare (3 / 5) t)

/-- A loop: dwell rather than move at the tip. -/
def loop : Loop where
  run O σ := trip fare (3 / 5) (d.route r O σ) Motion.refl
  base t := d.depth (d.level t) (.refl ..)

lemma level_le (t) : d.level t ≤ d.J := d.clock_le _

lemma middle : Loop.middle = Icc (5 / 8 * fare) (1 - 5 / 8 * (1 - 3 / 5)) := by
  unfold Loop.middle fare
  congr 1 <;> norm_num

variable {d r} {t : ℝ}

lemma Ready.level_top (h : d.Ready) (ht : t ∈ Loop.tip) : d.level t = d.J :=
  h.clock_end (fare_good.top
    (Icc_subset_Icc (by norm_num [fare]) (by norm_num [fare]) ht)).ge

lemma Ready.level_zero (h : d.Ready) (ht : t ∉ Loop.middle) : d.level t = 0 :=
  h.clock_zero (le_of_not_ge fun h => (middle ▸ ht) ((fare_good.high (by norm_num)).mp h))

end Spool

namespace Tuning.Calibrated

variable {p : Cell} {r : Rig} {G S ρ : ℝ} {k : Kind} {d : Spool Single}
variable (h : Calibrated p r G S ρ k d)
include h

lemma scope_many : 1 ≤ (r.scope * r.margin) := by pay [h.purse]

lemma room : 16 * (r.scope * r.margin) < d.δ / 4 := by pay [h.purse, h.extent]

lemma cover : closedBall 0 (r.scope * r.margin) ⊆ d.aperture :=
  closedBall_subset_ball (by pay [h.scope_many, h.room])

lemma qS : d.Q ≤ S := by pay [h.large, h.budget]

lemma big : p.h⁻¹ ≤ p.V := by pay [h.purse]

variable {O : Axes} (hO : Proper O) (σ : ℝ)
include hO

lemma win_entry : Win r d.Q (d.entrance r O σ) :=
  (Classical.epsilon_spec (h.place O hO σ)).1

lemma placed_entry : d.Placed O σ (d.entrance r O σ) :=
  (Classical.epsilon_spec (h.place O hO σ)).2

lemma route_seal : r.Seal (d.Q ^ 3) (d.route r O σ) :=
  h.sealed h.good (h.win_entry hO σ)

lemma trip_seal {H : Motion} (hh : r.Seal d.Q H) :
    r.Seal S (trip fare (3 / 5) (d.route r O σ) H) :=
  Rig.Seal.mono h.good (fare_good.sealed h.good (h.route_seal hO σ)
    (Rig.Seal.mono h.good hh (by pay [h.large])))
      (by unfold fare; pay [h.large, h.budget])

lemma loop_seal : r.Seal S ((d.loop r).run O σ) :=
  h.trip_seal hO σ (Rig.Seal.mono h.good (Rig.Good.refl h.good) h.q1)

lemma dwell (t) : (d.loop r).run O σ t = d.route r O σ (returnTime fare (3 / 5) t) :=
  fare_good.dwell (h.route_seal hO σ).move t

lemma strong_loop (t) : ((d.loop r).depth O t).Strong (d.Q ^ 100) d.aperture
    ((d.loop r).run O σ) t (d.fwd (d.entrance r O σ) (d.level t))
    (d.back (d.entrance r O σ) (d.level t)) := by
  refine h.strong (h.placed_entry hO σ) (d.level_le t) ?_
  rw [h.dwell hO]
  exact h.snapshot (h.win_entry hO σ) _

omit hO

private lemma fed : (d.loop r).Fed (r.scope * r.margin) S d.J d.w := by
  intro t ht
  obtain ⟨post, u, b, eq⟩ := h.common ((fare_good.high (by norm_num)).mpr (Spool.middle ▸ ht))
  let f : Feeder := ⟨d.level t, d.δ⁻¹, post, u⟩
  refine ⟨f, ⟨d.level_le _, inv_pos.mpr h.dil, h.lo.trans h.qS,
    (inv_inv _).trans_le (h.hi.trans h.qS), b.mono h.qS⟩, ?_⟩
  intro O prop σ z hz
  have mem : O (z • unitVec 2) ∈ d.aperture :=
    h.cover (mem_closedBall_zero_iff.mpr (by simpa [norm_smul]))
  refine f.axis h.toBase prop ?_
  filter_upwards [isOpen_ball.mem_nhds mem] with x hx
  rw [h.dwell prop, Spool.route, eq _ (h.win_entry prop σ), Function.comp_apply,
    (h.placed_entry prop σ).chart h.toReady (mem_ball_zero_iff.mp hx).le, Feeder.showAt]
  simp only [f, inv_inv]
  rfl

private lemma target {a : ℝ} (e : D p r S ρ k = a * (p.V * p.h))
    (t) (ht : t ∈ Loop.tip) :
    a ≤ ((d.loop r).base t).d⁻¹ / (p.V * p.h) := by
  rw [le_div_iff₀ (by pay [h.purse]), ← e]
  simp only [Spool.loop, d.inv_d, h.level_top ht]
  exact h.fit.d_pow.1

lemma sound :
    (d.loop r).Sound p r k (r.scope * r.margin) S (S ^ (1000 : ℝ)) where
  path _ hO σ := h.loop_seal hO σ
  closed _ hO σ := fare_good.closed (h.route_seal hO σ).move
  basics _ hO σ t := (h.strong_loop hO σ t).basic h.cover (by pay [h.large, h.budget])
  view _ hO σ t := (h.strong_loop hO σ t).view
    ((h.good.supp (h.loop_seal hO σ)) t) h.cover (h.safe (d.level_le t) _ le_rfl)
    (by pay [h.purse]) (h.m_le_V (d.level_le t) _) h.big
    (by pay [h.large, h.budget]) (by pay [h.large, h.budget]) (h.shear_m (d.level_le t) _)
  shallow t ht := by
    change d.w.m ^ d.level t = _
    rw [h.level_zero ht, pow_zero]
  heat := by rintro rfl; exact h.target rfl
  weak := by rintro rfl; exact h.target rfl
  quad := by
    rintro rfl t ht
    simp only [Spool.loop, d.depth_m, h.level_top ht]
    have a := h.both.1
    simp only [E, D] at a
    pay [a, h.purse]
  deep _ := h.deep _ _
  axes O O' prop p' σ t ht z hz := by
    obtain ⟨_, -, eq⟩ := h.fed t ht
    exact (eq _ prop σ z hz).trans (eq _ p' σ z hz).symm

end Tuning.Calibrated

private lemma home_pitch [Scale] {p r g s b} (h : RigScale p r g s b) :
    Ev i, (p i).h ∈ Icc ((p i).h / scalePower g i) ((p i).h * scalePower g i) := by
  filter_upwards [h.numbers] with i hi
  exact ⟨by pay [hi.facts], by pay [hi.facts]⟩

/-- Lens loops with depth calibration and quadrature. -/
theorem RigScale.loop
    [Scale] {p : RepresentativeSequence Cell} {r : RepresentativeSequence Rig} {g s b : ℝ}
    (h : RigScale p r g s b) : ∀ k,
    ∃ (L : RepresentativeSequence Loop) (n : RepresentativeSequence ℕ),
      (Ev i, (L i).Sound (p i) (r i) k ((r i).aperture)
        (scalePower s i) (scalePower (1000 * s) i)) ∧ Marked L (fun i => (r i).aperture) s n := by
  intro k
  obtain ⟨d, sm, ok⟩ := h.tune (home_pitch h) k
  have poly : PolyGrowth (fun i => (d i).w.m ^ (d i).J) := by
    apply h.poly.mono
    filter_upwards [ok] with i hi
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hi.m_pos _)]
    exact hi.full_le.trans (le_abs_self _)
  have hs : 0 < s := (mul_pos (by positivity) h.pos).trans_le h.opt
  let L i := (d i).loop (r i)
  have aspect : Ev i, (d i).w.d ≤ (d i).w.e ^ 8 := by
    filter_upwards [ok] with i hi
    exact hi.aspect.trans (pow_le_pow_right₀ (by exact_mod_cast hi.e_one) (by decide))
  obtain ⟨n, grid⟩ := Marker.exists_grid
    (w := fun i => (d i).w) (J := fun i => (d i).J)
    hs sm poly (ok.mono fun _ g => g.toLaw) aspect
  refine ⟨L, n, ?_, grid.marked (Growth.refl _) (ok.mono fun _ g => g.fed)⟩
  filter_upwards [ok] with i hi
  rw [Asymptotic.Npow_mul_left_apply]
  exact hi.sound

/-! ## Probing -/

open scoped Topology

private lemma straight (w : Single) (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (O : Axes)
    (x : R3) (t : ℝ) {F : Motion}
    (h : ∀ᶠ y in 𝓝 x, F t y = δ • w.chart j (port δ O 0 y)) :
    F.D t x (O (unitVec 0)) = (w.L ^ j * w.X j) • unitVec 0 := by
  have l := (F.diff t x).hasFDerivAt.hasLineDerivAt (O (unitVec 0))
  have c : Tendsto (fun a : ℝ => x + a • O (unitVec 0)) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (hasDerivAt_add_smul (0 : ℝ) x (O (unitVec 0))).continuousAt.tendsto
  refine l.unique ((hasDerivAt_add_smul 0 (F t x) _).congr_of_eventuallyEq ?_)
  filter_upwards [c.eventually h] with a ha
  have circ_shift (p) (z : ℝ) : volumeCoordinates
    (p + z • unitVec 0) = volumeCoordinates p + z • unitVec 0 := by
    ext i
    fin_cases i <;> simp [unitVec, volumeCoordinates]
  rw [ha, h.self_of_nhds]
  simp only [port, zero_smul, add_zero, Single.chart, map_add, map_smul,
    O.symm_apply_apply]
  rw [smul_add, smul_smul δ⁻¹, turns_shift, circ_shift]
  rw [smul_add, smul_add, add_right_inj]
  simp only [smul_smul]
  rw [mul_left_comm δ, mul_left_comm δ, mul_inv_cancel_left₀ hδ.ne', ← mul_assoc, mul_comm _ a]

namespace Tuning.Calibrated

variable {p : Cell} {r : Rig} {G S : ℝ} {d : Spool Single}
variable (h : Calibrated p r G S p.h .shear d)
include h

private lemma probe_hold {O} (prop : Proper O) {t : ℝ} (ht : t ∈ Icc (1 / 3) (2 / 3))
    {x : R3} (hx : x ∈ d.aperture) :
    (d.loop r).run O 0 t x = d.δ • d.w.chart d.J (port d.δ O 0 x) := by
  have stop : d.time (d.J + 1) ≤ returnTime fare (3 / 5) t := calc
    _ ≤ 3 / 4 := h.time_fast
    _ ≤ _ := (fare_good.high (by norm_num)).mpr
      (Icc_subset_Icc (by norm_num [fare]) (by norm_num) ht)
  rw [h.dwell prop, Spool.route, Spool.haul,
    (h.schedule (h.win_entry prop 0)).after stop, h.endpoint _ _ le_rfl,
    (h.placed_entry prop 0).chart h.toReady (mem_ball_zero_iff.mp hx).le]

lemma probe :
    Probe p r G := by
  refine ⟨d.w.L ^ d.J * d.w.X d.J, ?_, ?_⟩
  · rw [Single.X, mul_pow]
    obtain ⟨dn, up⟩ := h.fit.d_pow
    rw [D] at dn up
    constructor
    · pay [up, dn, h.purse, h.small, h.one_le, h.pow_b_le,
        one_le_pow₀ h.L_one (n := d.J), one_le_pow₀ h.b_one (n := d.J)]
    · pay [dn, h.purse, h.small, h.one_le, h.pow_L_le,
        one_le_pow₀ h.b_one (n := d.J), one_le_pow₀ h.L_one (n := d.J)]
  intro j A sub a b dur
  obtain ⟨O, prop, e⟩ := choose_axes j
  have pos : 0 < b - a := by pay [dur, h.facts]
  have path := Rig.Seal.mono h.good (h.sound.path O prop 0)
    (by pay [h.facts] : S ≤ S ^ (1000 : ℝ))
  have fit : r.aperture ≤ r.seat := by unfold Rig.aperture; pay [h.radii, h.facts]
  obtain ⟨F, played, -, eq, closed, -⟩ := h.delivery path (by pay [h.facts])
    (sub.trans (closedBall_subset_closedBall fit))
    (fun t => ⟨_, Depth.View.view_mono h.size (h.sound.view O prop 0 t) le_rfl sub rfl⟩)
    (by pay [dur, h.facts] : (S ^ (10 ^ 16 : ℝ))⁻¹ ≤ b - a)
  refine ⟨_, played, closed (h.sound.closed O prop 0), fun t ht x hx => ?_⟩
  rw [← e]
  apply straight _ _ h.dil
  have less : ‖x‖ < p.L / 3 := by
    linarith only [mem_closedBall_zero_iff.mp (sub hx), fit, h.good.room, h.size.L_pos,
      h.good.work_min, h.good.support_min]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr less),
    isOpen_ball.mem_nhds (h.cover (sub hx))] with y hy hy'
  rw [eq _ _ (mem_ball_zero_iff.mp hy).le]
  exact h.probe_hold prop ⟨(le_div_iff₀ pos).mpr (by linarith [ht.1]),
    (div_le_iff₀ pos).mpr (by linarith [ht.2])⟩ hy'

end Tuning.Calibrated

/-- A loop at shear depth as a direction amplifier (readable by
the Jacobian). -/
theorem RigScale.probe
    [Scale] {p : RepresentativeSequence Cell} {r : RepresentativeSequence Rig} {g s b : ℝ}
    (h : RigScale p r g s b) :
    Ev i, Probe (p i) (r i) (scalePower g i) := by
  obtain ⟨_, -, tuned⟩ := h.tune (home_pitch h) .shear
  exact tuned.mono fun _ g => g.probe

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
