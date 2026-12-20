module

public import OAI.NumberTheory.BSD.C11.G.Analysis.Spec
import OAI.NumberTheory.BSD.C11.F.Resolve.Add
import OAI.NumberTheory.BSD.C11.F.Resolve.Energy
import OAI.NumberTheory.BSD.Prob.Energy.Area
import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints MeasureTheory Filter Plane
open scoped RealInnerProductSpace Topology

variable {β : Set.Ioc (0 : ℝ) 1} {X Y : Type*} [RankLat X] [RankLat Y]

namespace Plane

/-- Second component test of A. -/
def second (f : Bool) : Plane := (b^2) • basis (j f)

theorem second_nonneg (f) : 0 ≤ second f := by
  refine le_iff.mpr fun T hT => ?_
  rw [inner_zero_right, second, real_inner_smul_right T]
  exact mul_nonneg (sq_nonneg _) (inner_nonneg hT (basis_nonneg _))

end Plane

namespace Comparison

private theorem put_interp (D : PlaneDegree β X) (f : Bool) (t : ℝ) :
    (D.pp (A f)).put t ≤ (D.pp (B f)).put t + (1/20) * (D.pp (basis (i f))).put t := by
  have id l : (D.pp (A f)).d l = b^4 * (D.pp (B f)).d l +
      (1-b^4) * (D.pp (basis (i f))).d l := by
    rw [D.d_pp (A_pd _).nonneg, D.d_pp (B_pd _).nonneg, D.d_pp (basis_nonneg _),
      inner_A, inner_B, inner_basis]
    cash only unfold [b]
  apply Degree.put_le
  intro l hl
  rw [D.reg_pp] at hl
  rw [id, id]
  cash only [(D.pp (B f)).le_put hl t, (D.pp (basis (i f))).le_put hl t,
    (D.pp (B f)).put_nonneg t, (D.pp (basis (i f))).put_nonneg t] unfold [b]

variable {f : Bool} {K : ℝ} {D : PlaneDegree β X} {E : PlaneDegree β Y}
  (h : Comparison f K D E)

include h

private lemma top_eq {T : Plane} (hT : 0 ≤ T) :
    (D.pp T).d ⊤ = 0 := by rw [D.d_pp hT, h.dm, inner_zero_right]

/-- Calls at A compare losslessly in the critical range. -/
theorem call_A {t : ℝ} (ht : |t| ≤ K) :
    (D.pp (A f)).call t ≤ (E.pp (A f)).call t := by
  apply Degree.call_le
  intro l hl
  obtain ⟨m, u, v, hm, -, -, hr, hu, hv, ha, -⟩ := h.compare l hl
  apply le_trans _ ((E.pp (A f)).le_call hm t)
  rw [hr]
  cash only [ht, hu, hv, ha, len_nonneg u, len_le_total v]

/-- Hence also puts, once total degrees are known to match. -/
theorem put_A (he : (E.pp (A f)).d ⊤ = 0) {t : ℝ} (ht : |t| ≤ K) :
    (D.pp (A f)).put t ≤ (E.pp (A f)).put t := by
  rw [Degree.put_eq, Degree.put_eq, h.top_eq (A_pd _).nonneg, he, h.mass]
  gcongr
  exact h.call_A ht

/-- Before that, compare puts at B with a small rebound error. -/
theorem put_B {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ K) :
    (D.pp (B f)).put (-t) ≤ (E.pp (B f)).put (-t) +
      (1/20) * ((D.pp (second f)).call (K-t) + (D.pp (second f)).put (-(K-t))) := by
  apply Degree.put_le
  intro l hl
  obtain ⟨m, u, v, hm, hu, hv, hr, hu', hv', -, hB⟩ := h.compare l hl
  have hm' := (E.pp (B f)).le_put hm (-t)
  rw [← h.mass, hr] at hm'
  have id x : (D.pp (B f)).d x = (D.pp (A f)).d x +
      ((b⁻¹)^4-1) * (D.pp (second f)).d x := by
    rw [D.d_pp (B_pd _).nonneg, D.d_pp (A_pd _).nonneg, D.d_pp (second_nonneg _),
      inner_A, inner_B, second, real_inner_smul_left _ (D.dm _) _, inner_basis]
    cash only unfold [b]
  have u_bound : (D.pp (B f)).d u + t * len u ≤
      (1/20) * (D.pp (second f)).call (K-t) := by
    rw [id]
    cash only [hu', ht', len_nonneg u, (D.pp (second f)).le_call hu (K-t),
      (D.pp (second f)).call_nonneg (K-t)] unfold [b]
  have v_bound : (D.pp (B f)).d v - t * (total X - len v) ≤
      (1/20) * (D.pp (second f)).put (-(K-t)) := by
    rw [id]
    cash only [hv', ht, ht', len_le_total v, (D.pp (second f)).le_put hv (-(K-t)),
      (D.pp (second f)).put_nonneg (-(K-t)), h.top_eq (second_nonneg f)] unfold [b]
  rw [h.top_eq (B_pd _).nonneg]
  cash only [u_bound, v_bound, hB, hm']

end Comparison

/-! ### Resolution at all plane tests -/

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {s : Ω → Plane}
  {D : PlaneDegree β X} {y : Label X Ω}

/-- Plane score resolves a specified label at all tests. -/
def Renders (D : PlaneDegree β X) (y : Label X Ω) (s : Ω → Plane) : Prop :=
  ∀ T : Plane, 0 ≤ T → (D.pp T).Resolved y (fun z => ⟪T, s z⟫)

theorem Depicts.renders (h : Depicts D ν s) :
    ∃ y : Label X Ω, y.mass = ν ∧ Renders D y s := by
  obtain ⟨y,hν,hr⟩ := h
  refine ⟨y,hν,?_⟩
  suffices ∀ T : (twoInk β).Swatch, 0 ≤ T →
      (D.pp (T ())).Resolved y (fun z => ⟪T (), s z⟫) from
    fun T hT => this (sw β T) (sw_nonneg β hT)
  intro T hT
  induction T,hT using (twoInk β).test_induction with
  | probe k x =>
    cases k
    simpa only [Paint.probe_self, inner_outer] using hr x
  | add T Z h k ih ik =>
    simp_rw [Pi.add_apply, inner_add_left]
    apply ih.add' ik
    · simp
    · intro a _
      rw [D.d_pp (add_nonneg (h ()) (k ())), D.d_pp (h ()), D.d_pp (k ()), inner_add_left]

theorem Renders.reg (h : Renders D y s) (S) :
    D.reg (y.ev S) := (h 0 le_rfl).reg S

theorem Renders.event (h : Renders D y s) (hi : Integrable s y.mass) (S : Set Ω) :
    D.dm (y.ev S) = ∫ z in S, s z ∂y.mass := by
  apply Plane.eq_iff.mpr
  intro T hT
  rw [← D.d_pp hT, (h T hT).d_ev, integral_inner hi.restrict]

theorem Depicts.top (h : Depicts D ν s) (hi : Integrable s ν) :
    D.dm ⊤ = ∫ z, s z ∂ν := by
  obtain ⟨y,rfl,hy⟩ := h.renders
  simpa using hy.event hi Set.univ

/-- True once comparison has gone through to the divergent-penalty limit. -/
def Settled (f : Bool) (ν : Measure Ω) (s : Ω → Plane) : Prop :=
  (∫ z, s z ∂ν) = 0 ∧ MemLp (fun z => ⟪A f, s z⟫) 2 ν

/-- Sharp bound: half the A-score second moment. -/
def sharp (f : Bool) (ν : Measure Ω) (s : Ω → Plane) : ℝ :=
  (∫ z, ⟪A f, s z⟫ ^2 ∂ν) / 2

/-- Sufficient for a rough bound: the two one-sided moments. -/
def rough (f : Bool) (ν : Measure Ω) (s : Ω → Plane) : ℝ :=
  (∫ z, (max ⟪A f, s z⟫ 0)^2 ∂ν) / 2 +
  (∫ z, (max (-⟪B f, s z⟫) 0)^2 ∂ν) / 2

namespace Depicts

variable {f : Bool}

theorem settled_iff (h : Depicts D ν s) (hi : Integrable s ν) :
    Settled f ν s ↔ D.dm ⊤ = 0 ∧ (D.pp (A f)).Finite := by
  rw [h.top hi]
  obtain ⟨y,rfl,hy⟩ := h.renders
  rw [(hy _ (A_pd f).nonneg).finite_iff]
  rfl

theorem energy (h : Depicts D ν s) (f : Bool) :
    (D.pp (A f)).energy = sharp f ν s := by
  obtain ⟨y,rfl,hy⟩ := h.renders
  exact (hy _ (A_pd f).nonneg).energy_eq

theorem areas (h : Depicts D ν s) (hs : Sized f ν s) (K : ℝ) :
    (∫ t in Set.Ioc 0 K, (D.pp (A f)).call t) +
      (∫ t in Set.Ioc 0 K, (D.pp (B f)).put (-t)) ≤ rough f ν s := by
  obtain ⟨y,rfl,hy⟩ := h.renders
  exact add_le_add ((hy _ (A_pd f).nonneg).call_area_le hs.posA K)
    ((hy _ (B_pd f).nonneg).put_area_le hs.negB K)

end Depicts

/-! ### Integrate in the critical range -/

open Set

private theorem reverse_integral (g : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    (∫ t in Ioc 0 K, g (K - t)) = ∫ t in Ioc 0 K, g t := by
  simpa [intervalIntegral.integral_of_le hK] using
    intervalIntegral.integral_comp_sub_left (a := 0) (b := K) g K

private theorem part_le {d : Degree X} (hd : d.Finite) (K : ℝ) :
    d.tailPart 0 K ≤ d.energy := by
  rw [hd.energy_area]
  exact (show d.HasTail from Degree.finite_iff_area.mp hd).part_le 0 K

private theorem energy_eq {d : Degree X} (hd : d.Finite) {K : ℝ} (hK : 0 ≤ K) :
    d.energy = d.tailPart 0 K + d.tailEnergy K := by
  rw [hd.energy_area]
  exact (show d.HasTail from Degree.finite_iff_area.mp hd).split hK

private theorem add_area {f g h p q : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (hp : Continuous p) (hq : Continuous q)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t ∈ Ioc 0 K, f t ≤ g t + h t + (1/20) * (p t + q (K-t))) :
    (∫ t in Ioc 0 K, f t) ≤ (∫ t in Ioc 0 K, g t) + (∫ t in Ioc 0 K, h t) +
      (1/20) * ((∫ t in Ioc 0 K, p t) + ∫ t in Ioc 0 K, q t) := by
  have i {j : ℝ → ℝ} (hj : Continuous j) : IntegrableOn j (Ioc 0 K) :=
    hj.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have iq := i (hq.comp' (continuous_const (y := K) |>.sub continuous_id'))
  have ia := ((i hp).integrable.add iq).const_mul (1/20)
  erw [← reverse_integral q hK, ← integral_add (i hp) iq, ← integral_const_mul,
    ← integral_add (i hg) (i hh), ← integral_add ((i hg).add (i hh)) ia]
  exact setIntegral_mono_on (i hf) (((i hg).add (i hh)).add ia) measurableSet_Ioc hb

namespace Comparison

variable {f : Bool} {K : ℝ} {E : PlaneDegree β Y}
  (h : Comparison f K D E)

include h

private theorem wings {t : ℝ} (ht : t ∈ Ioc 0 K) :
    (D.pp (A f)).tailDensity t ≤
      (E.pp (A f)).call t + (E.pp (B f)).put (-t) +
      (1/20) * ((D.pp (basis (i f))).tailDensity t +
        (D.pp (second f)).tailDensity (K-t)) := by
  unfold Degree.tailDensity
  cash only [h.call_A ((abs_of_pos ht.1).le.trans ht.2), put_interp D f (-t),
    h.put_B ht.1.le ht.2, (D.pp (basis (i f))).call_nonneg t]

private theorem area (hK : 0 ≤ K) (hy : Depicts E ν s) (hs : Sized f ν s) :
    (D.pp (A f)).tailPart 0 K ≤ rough f ν s +
      (1/20) * ((D.pp (basis (i f))).tailPart 0 K + (D.pp (second f)).tailPart 0 K) := by
  refine le_trans ?_ (add_le_add_left (hy.areas hs K) _)
  exact add_area (Degree.continuous_tailDensity _) (Degree.continuous_call _)
    ((Degree.continuous_put _).comp continuous_neg) (Degree.continuous_tailDensity _)
    (Degree.continuous_tailDensity _) hK (fun _ ht => h.wings ht)

theorem energy_rough (hK : 0 ≤ K) (hy : Depicts E ν s) (hs : Sized f ν s)
    (hd : (D.pp (A f)).Finite) {C : ℝ}
    (hi : (D.pp (basis (i f))).Bound ((D.pp (A f)).energy + C))
    (hj : (D.pp (second f)).Bound ((D.pp (A f)).energy + C)) :
    (D.pp (A f)).energy ≤ (10*rough f ν s + C)/9 + 2*(D.pp (A f)).tailEnergy K := by
  cash only [h.area hK hy hs, energy_eq hd hK,
    (part_le hi.finite K).trans hi.energy_le,
    (part_le hj.finite K).trans hj.energy_le,
    (D.pp (A f)).tailEnergy_nonneg K]

theorem energy_sharp (hK : 0 ≤ K) (hy : Depicts E ν s) (hs : Sized f ν s)
    (hd : (D.pp (A f)).Finite) (good : Settled f ν s) :
    (D.pp (A f)).energy ≤ sharp f ν s + 2*(D.pp (A f)).tailEnergy K := by
  obtain ⟨he,hF⟩ := (hy.settled_iff hs.integrable).mp good
  have pe : (E.pp (A f)).d ⊤ = 0 := by rw [E.d_pp (A_pd _).nonneg, he, inner_zero_right]
  rw [energy_eq hd hK, ← hy.energy f]
  refine add_le_add (le_trans ?_ (part_le hF K)) ?_
  · apply setIntegral_mono_on (Degree.integrable_tailPart ..)
      (Degree.integrable_tailPart ..) measurableSet_Ioc
    intro t ht
    have ht' : |t| ≤ K := (abs_of_pos ht.1).le.trans ht.2
    exact add_le_add (h.call_A ht') (h.put_A pe (by rwa [abs_neg]))
  · cash only [(D.pp (A f)).tailEnergy_nonneg K]

end Comparison
end OAI.NumberTheory.BSD.C11.G
