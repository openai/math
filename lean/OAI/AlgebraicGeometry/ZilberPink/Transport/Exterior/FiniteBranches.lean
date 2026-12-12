module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.MatrixEvaluation
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.Blaschke

/-!
Disk diagonal: finite-index multivalued gate, branches differing
by main permutation conjugation. Make the dial reading single-valued;
after clearing poles by **scalar** Blaschke factors on the moving
operand. Thus only a horizontal cost in call comparisons.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds AnnularComparison
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT TensorArrays Real
open Matrix Equiv Filter _root_.Topology
open Rect Set Metric

variable (B : BlaschkeData)

section

variable (M E S : Type) [Fintype M] [Fintype E] [Fintype S]
  [DecidableEq M] [DecidableEq E] [DecidableEq S]
local notation "A" => Ax M E S
local notation "V" => Matrix A A ℂ

structure Orbit where
  power : ℕ
  gate : ℂ → V → Prop
  unit (z) : z ∈ B.field → ∀ u, gate z u → IsUnit u
  deck (z) : z ∈ B.field → ∀ u v, gate z u → gate z v →
    ∃ d : Perm M, (pm ℂ (turn d)).val * u = v * (pm ℂ (turn d)).val
  sheet (z) : z ∈ B.field →
    ∃ f : ℂ → V, ∃ s ∈ 𝓝[B.field] z, DifferentiableOn ℂ f s ∧ ∀ w ∈ s, gate w (f w)
  thin (f : ℂ → V) : (∀ z ∈ B.field, gate z (f z)) → ∀ a ∈ B.holes,
    Tendsto (fun z => (z - a) ^ power • f z) (𝓝[B.field] a) (𝓝 0)

namespace Orbit

open scoped Matrix.Norms.L2Operator

variable {B M E S} (p : Orbit B M E S)

def raw (z : ℂ) := Classical.epsilon (p.gate z)

lemma raw_spec {z} (hz : z ∈ B.field) : p.gate z (p.raw z) := by
  obtain ⟨f,_,hs,_,h⟩ := p.sheet z hz
  exact Classical.epsilon_spec ⟨_, h z (mem_of_mem_nhdsWithin hz hs)⟩

def weight (c z : ℂ) := c * (B.clear z) ^ p.power

lemma weight_ne {c z} (hc : c ≠ 0) (hz : z ∈ B.field) :
    p.weight c z ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (B.clear_ne hz))

end Orbit
end

variable [OperatorBounds] {B} {F : ThermalInput} {M E S : Safe F.C.mood} (x : Slide F E)
    {i : F.ι} (p : Orbit B (M i) (E i) (S i))

open Classical in
def dialAt (c z : ℂ) := if z ∈ B.field then
  dial M S x i (p.weight c z • p.raw z)
else 0

lemma dialAt_eq {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ B.field)
    {u} (hu : p.gate z u) :
    dialAt x p c z = dial M S x i (p.weight c z • u) := by
  have unit v (h : p.gate z v) : IsUnit (p.weight c z • v) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (p.weight_ne hc hz)).map _).mul
      (p.unit _ hz _ h)
  obtain ⟨d,eq⟩ := p.deck _ hz _ _ (p.raw_spec hz) hu
  rw [dialAt, ite_eq_left hz]
  apply dial_invariant x (A := (unit _ (p.raw_spec hz)).unit)
    (B := (unit _ hu).unit) (d := d)
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, IsUnit.unit_spec,
    IsUnit.unit_spec, Matrix.mul_smul, Matrix.smul_mul, eq])

open scoped Matrix.Norms.L2Operator

lemma dialAt_dsh {c z : ℂ} (hc : c ≠ 0) (hz : z ∈ B.field) :
    ∃ s ∈ 𝓝[disk] z, SubharmonicLimit (dialAt x p c) s := by
  have h : B.field ∈ 𝓝[disk] z := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds
      (B.holes.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2))
  obtain ⟨f,s,hs,df,hf⟩ := p.sheet z hz
  let t := s ∩ B.field
  refine ⟨t, inter_mem (nhdsWithin_le_of_mem h hs) h, ?_⟩
  have dw : DifferentiableOn ℂ (p.weight c) t := fun w hw =>
    ((B.clear_diff hw.2.1).pow _ |>.const_mul c).differentiableWithinAt
  have r : SubharmonicLimit (fun w => dial M S x i (p.weight c w • f w)) t :=
    read_dsh _ _ _ (dw.smul (df.mono inter_subset_left))
  exact r.congr fun w hw => dialAt_eq x p hc hw.2 (hf w hw.1)

lemma dialAt_shade {c} (hc : c ≠ 0) : SubharmonicData (dialAt x p c) where
  dsh z zi pos := by
    have hz : z ∈ B.field :=
      by_contra fun h => pos.ne' (by rw [dialAt, ite_eq_right h])
    have d := dialAt_dsh x p hc hz
    rw [nhdsWithin_eq_nhds.mpr (closedBall_mem_nhds_of_mem zi)] at d
    exact d
  usc z hz b hb := by
    by_cases a : z ∈ B.field
    · obtain ⟨s,hs,d⟩ := dialAt_dsh x p hc a
      exact nhdsWithin_le_of_mem hs (d.upperSemicontinuousOn z
        (mem_of_mem_nhdsWithin hz hs) b hb)
    have hl : z ∈ B.holes := by_contra fun h => a ⟨hz,h⟩
    have t := tendsto_const_nhds (x := c) |>.smul
      (B.clear_pole hl (p.thin _ (fun _ hz => p.raw_spec hz) z hl))
    simp only [smul_zero, smul_smul] at t
    have pos : 0 < b := by simpa [dialAt,a] using hb
    have u : UpperSemicontinuous (dial M S x i) := read_usc _ _ _
    have h := eventually_nhdsWithin_iff.mp
      (t.eventually (u 0 b (by simpa [dial,read_zero] using pos)))
    filter_upwards [nhdsWithin_le_nhds h] with w hw
    change dialAt x p c w < b
    rw [dialAt]; split
    · exact hw ‹_›
    · exact pos

local notation "X" => ax M E S

lemma jensen [FlagTests.PresentationLaws] (law : Strike.Laws) (hx : x.Fine)
    (orbs : ∀ i : F.ι, Orbit B (M i) (E i) (S i)) {τ : ℝ}
    (t : Tendsto (fun i => F.b.t i * (orbs i).power) F.b.U (𝓝 τ))
    (u : X ⇝ X) (hu : ∀ i, (orbs i).gate B.cp (u.mat i))
    (s : ℝ) (g : Circle → ℝ) (cg : Continuous g)
    (rim : ∀ (θ : F.ι → Circle) z, Tendsto θ F.b.U (𝓝 z) →
      ∃ v : X ⇝ X,
        call (lamp M S x.x) (run v (lamp M S x.x)) s = g z ∧
        ∀ i, (orbs i).gate (B.halo.turn (θ i)) (v.mat i)) :
    call (lamp M S x.x) (run u (lamp M S x.x)) (s + τ * B.dark) ≤
      inflation B.cp * ∫ θ, g θ ∂OAI.Analysis.Harmonic.circleMeasure := by
  let c (i) : ℂ := exp (-s / F.b.t i)
  have hc i : c i ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_ne_zero _)
  let w i := (orbs i).weight (c i)
  have ne i z (h : z ∈ B.field) : w i z ≠ 0 := (orbs i).weight_ne (hc i) h

  have eq i z (h : z ∈ B.field) : F.b.t i * log ‖w i z‖ =
      -s + F.b.t i * (orbs i).power * log ‖B.clear z‖ := by
    unfold w Orbit.weight
    rw [norm_mul,norm_pow, log_mul (norm_ne_zero_iff.mpr (hc i))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (B.clear_ne h))), log_pow]
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp,
      mul_add, mul_div_cancel₀ _ (F.b.t_pos i).ne', mul_assoc]
  refine compare_limit F.b.U B.halo _ (fun i => dialAt_shade x (orbs i) (hc i))
    B.cp_inside ?_ cg ?_ ?_
  · refine (dial_limit x law hx u _ _ (fun i => ne i _ B.cp_mem) ?_).congr
      (fun i => (dialAt_eq x _ (hc i) B.cp_mem (hu i)).symm)
    simp_rw [eq _ _ B.cp_mem]
    rw [BlaschkeData.dark, mul_neg, neg_add, neg_neg]
    exact tendsto_const_nhds.add (t.mul_const _)
  · intro z
    obtain ⟨_,e,_⟩ := rim _ z tendsto_const_nhds
    rw [← e]
    exact call_nonneg ..
  · intro θ z hz
    obtain ⟨v,e,h⟩ := rim _ _ hz
    rw [← e]
    refine (dial_limit x law hx v _ _ (fun i => ne i _ (B.rim_mem (B.halo.turn (θ i)))) ?_).congr
      (fun i => (dialAt_eq x _ (hc i) (B.rim_mem _) (h i)).symm)
    simp_rw [eq _ _ (B.rim_mem _), B.clear_rim, log_one, mul_zero, add_zero]
    exact tendsto_const_nhds

end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
