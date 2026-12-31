module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Formula
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Lighting the incident voltage tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open ZoomCalc
open scoped Matrix

open Elastic.Symbol Place Place.Voltage MvPolynomial

public class Boost [Request] [Design] [Quill] : Prop where
  bound (I : Finset Part) : totalDegree (Quill.optic I 0) ≤ cap

section
open scoped DesignGate

variable [Quill]

def cost (n : ℕ) : ℕ :=
  if h : 0 < 4*n then
    letI : NeZero (4*n) := ⟨h.ne'⟩
    Finset.univ.sup fun I : Finset (ZMod (4*n)) => totalDegree (Quill.optic I 0)
  else 0

@[design_gate]
public theorem boost [Request] : DesignGate Boost :=
  (DesignGate.gap (p := 14) (q := 17) (by decide) (by decide) (by decide) cost).mono fun h =>
    ⟨fun I => le_trans (by
      have hp : 0 < 4*c 14 := lt_of_lt_of_le (by decide) dims.big
      rw [cost, dite_eq_left hp]
      exact Finset.le_sup (f := fun I : Finset Part => totalDegree (Quill.optic I 0))
        (Finset.mem_univ I)) h⟩

theorem valid [Request] [Design] [Boost] [Zoom] : Surface.Valid slide :=
  fun i => le_trans (Finset.sup_mono (support_map_subset _ _)) (Boost.bound (side dims i))

end

section

variable {σ : Type}

def sample (w : σ → ℝ) (t : σ → Gen.V2 ℝ) : Sample σ ℝ :=
  Sample.make (fun i => -t i 1) (fun i => -t i 0) w

theorem velocity (w : σ → ℝ) (t) : (sample w t).velocity = t := by
  ext i j
  fin_cases j <;> exact neg_neg _

theorem sample_cont (w : σ → ℝ) : Continuous (sample w) := by
  rw [continuous_pi_iff]
  rintro ⟨i, j⟩
  fin_cases j
  · change Continuous (fun t : σ → Gen.V2 ℝ => -t i 1); fun_prop
  · change Continuous (fun t : σ → Gen.V2 ℝ => -t i 0); fun_prop
  · exact continuous_const (y := w i)

theorem bright [Quill] [Fintype σ] [DecidableEq σ] {I : Finset σ} {u w : σ → ℝ}
    (h : Gen.Bright I u w) (hi : 2 ≤ I.card) :
    eval (sample w (Gen.line u)) (Quill.optic I 0) ≠ 0 := by
  change aeval _ _ ≠ 0
  rw [Quill.eval_optic _ _ _ hi]
  apply mul_ne_zero
  · apply pow_ne_zero
    unfold Sample.denOptic
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro J hJ
      rw [← Sample.momenta_sq, velocity]
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact h.hard J hJ.1 trivial hJ.2
    · apply Finset.prod_ne_zero_iff.mpr
      intro J hJ
      rw [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact h.sep J (ssubset_iff_subset_ne.mpr ⟨hJ.1, hJ.2.2⟩) (Finset.card_pos.mp (by omega))
  · rw [Sample.optic, velocity]
    exact h.test

end

variable [Request] [Design]

/-- Indexing surface laws in ordinary momentum matrix rows;
the extra row is incidence on the first half. -/
def row : dims.Row .star → Fin 5
  | Sum.inl (_, i) => i.castSucc
  | Sum.inr _ => Fin.last 4

theorem row_inj : Function.Injective row := by
  rintro (⟨s, i⟩|a) (⟨t, j⟩|b) h
  · have : i = j := Fin.castSucc_injective 4 h
    have : s = t := Subtype.ext (Subsingleton.elim (α := Unit) _ _)
    subst_vars; rfl
  · exact (Fin.castSucc_ne_last i h).elim
  · exact (Fin.castSucc_ne_last j h.symm).elim
  · rw [Subsingleton.elim a b]

section Rows

variable [Zoom]

omit [Request] [Design] in
theorem pitch (v : Gen.V2 ℝ) (i) :
    Dim.pitch (K.real (-v 1)) (K.real (-v 0)) i = K.real (SW.Rosen.mom 1 v 1 i) := by
  rw [Dim.pitch, SW.Rosen.mom, one_smul]
  fin_cases i
  · exact (map_one _).symm
  · change -K.real (-v 0) = K.real (v 0)
    rw [map_neg, neg_neg]
  · change -K.real (-v 1) = K.real (v 1)
    rw [map_neg, neg_neg]
  · change (_ ^ 2 + _ ^ 2) / 2 = K.real (SW.Rosen.omega 1 v)
    simp [SW.Rosen.omega, dotProduct, Fin.sum_univ_two, EE.half, map_ofNat]
    ring

theorem mat (w : Part → ℝ) (t : Part → Gen.V2 ℝ) (r) (i : Leg .star) :
    Surface.mat (K.real ∘ sample w t) r i =
      K.real (Gen.liftKPlus dims.half t (row r) i) := by
  rw [Surface.mat, Dim.moment, Matrix.of_apply, ite_eq_left (by trivial),
      Gen.liftKPlus, Matrix.of_apply]
  rcases r with ⟨s, j⟩|a
  · erw [Sum.elim_inl, row, Fin.snoc_castSucc]
    dsimp only []
    rw [ite_eq_left (by rfl)]
    exact pitch _ _
  · erw [Sum.elim_inr, row, Fin.snoc_last]
    change (if (i : Part) ∈ dims.half then 1 else 0) = _
    split <;> simp

theorem regular (w : Part → ℝ) (t : Part → Gen.V2 ℝ)
    (hw : Gen.liftKPlus dims.half t *ᵥ w = 0)
    (hr : ∃ P : Matrix Part (Fin 5) ℝ, Gen.liftKPlus dims.half t * P = 1) :
    Surface.Regular (k := .star) (K.real ∘ sample w t) where
  size _ := Price.real _
  law := by
    ext r
    rw [Matrix.mulVec,
      show Surface.mat (k := .star) (K.real ∘ sample w t) r = _ from funext (mat w t r), dotProduct]
    change ∑ i : Part, _ * K.real (w i) = 0
    simp only [← map_mul, ← map_sum]
    change K.real ((Gen.liftKPlus dims.half t *ᵥ w) (row r)) = 0
    rw [hw, Pi.zero_apply, map_zero]
  rank := by
    rcases hr with ⟨P, h⟩
    refine ⟨Matrix.of (fun i r => K.real (P i (row r))), ?_, fun _ _ => Price.real _⟩
    ext r s
    rw [Matrix.mul_apply,
      show Surface.mat (k := .star) (K.real ∘ sample w t) r = _ from funext (mat w t r)]
    simp only [Matrix.of_apply, ← map_mul, ← map_sum]
    change K.real ((Gen.liftKPlus dims.half t * P) (row r) (row s)) = _
    simp only [h, Matrix.one_apply, row_inj.eq_iff]
    split <;> simp

end Rows

/-- Planar witness; scatter into full rank; incidence equation
always on the first side (equivalent by total momentum). -/
theorem witness [Zoom] [Quill] [Gen.Planar] (k : Fin 2) :
    ∃ q : dims.Coord .star → K, Surface.Regular q ∧
      Low 0 (eval q (slide k)) := by
  have half : dims.half.card = 2 * c 14 := by
    rw [Dim.card_half]
    change 4 * c 14 / 2 = _
    omega
  have other : dims.halfᶜ.card = 2 * c 14 := by
    rw [Finset.card_compl, half]
    simp only [Dim.Part, ZMod.card]
    change 4 * c 14 - _ = _
    omega
  have hi : 6 ≤ dims.half.card := by
    rw [Dim.card_half]
    have := dims.big
    omega
  have hj : 6 ≤ dims.halfᶜ.card := by omega
  obtain ⟨u, w, h⟩ := Gen.exists_optical (by rw [half]; exact even_two_mul _) hi
    (by rw [other]; exact even_two_mul _) hj
  have seed : eval (sample w (Gen.line u)) (Quill.optic (side dims k) 0) ≠ 0 := by
    rw [side]
    split
    · exact bright h.left (by omega)
    · exact bright h.right (by omega)
  have persist := ((continuous_eval (Quill.optic (side dims k) 0)).comp
    (sample_cont w)).continuousAt.eventually_ne seed
  obtain ⟨t, ⟨hw, hr⟩, hn⟩ := ((h.toGaps.liftPlus hi hj).and_eventually persist).exists
  refine ⟨_, regular w t hw hr, ?_⟩
  change Low 0 (eval (K.real ∘ sample w t) (map K.real (Quill.optic (side dims k) 0)))
  rw [← map_eval]
  exact (ExactPrice.real hn).low

public theorem testProvider [Quill] [Boost] [Gen.Planar] : TestLaw where
  valid := valid
  low b q h k := by
    obtain ⟨_, hr, hn⟩ := witness k
    simpa only [zero_add] using h k _ hr 0 hn

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Microwave.testProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
