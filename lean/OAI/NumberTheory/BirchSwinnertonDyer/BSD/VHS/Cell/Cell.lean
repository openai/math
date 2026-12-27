module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import Mathlib.Analysis.Analytic.Constructions

/-!
Canonical big-cell coordinates. Given a fixed basis g, recover a unipotent
strictly lowering change b from a nearby flag. Analytic dependence via
local factorization.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Cell

variable {w : ι → ℤ} {g b c : Matrix ι ι ℂ} {F : Fil ι}

local notation "M" => Matrix ι ι ℂ

private def Coord (w : ι → ℤ) (g : M) (F : Fil ι) (b : M) : Prop :=
  Frames w F (g*b) ∧ ∀ i j, w j ≤ w i → b i j = (1:M) i j

def chart (w : ι → ℤ) (g : M) (F : Fil ι) : M :=
  Classical.epsilon (Coord w g F)

private lemma unique (ug : IsUnit g) (hb : Coord w g F b) (hc : Coord w g F c) :
    b = c := by
  classical
  let u := (g*b)⁻¹ * (g*c)
  have e : b * u = c :=
    ug.mul_left_cancel (by rw [← mul_assoc]; exact mat_mul_cancel hb.1.isUnit _)
  suffices u1 : u = 1 by simpa [u1] using e
  ext k j
  by_contra hk
  let S := Finset.univ.filter (fun i => u i j ≠ (1:M) i j)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S w
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have ne := (Finset.mem_filter.mp hi).2
  have le : w j ≤ w i := by
    by_contra! lt
    have z : u i j = 0 := hb.1.transition hc.1 _ _ lt
    have neq := ne_of_apply_ne w lt.ne
    exact ne (by simp [z,neq])
  have vanish : ((b-1) * (u-1)) i j = 0 := by
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases h : u l j = (1:M) l j
    · simp [h]
    · simp [hb.2 _ _ (hm l (Finset.mem_filter.mpr ⟨hl,h⟩))]
  rw [sub_mul,mul_sub,mul_one,one_mul,e, Matrix.sub_apply,
      Matrix.sub_apply,hb.2 i j le,hc.2 i j le,sub_self,zero_sub,neg_eq_zero,
      Matrix.sub_apply,sub_eq_zero] at vanish
  exact ne vanish

private lemma eq_of (ug : IsUnit g) (hb : Coord w g F b) :
    chart w g F = b :=
  unique ug (Classical.epsilon_spec ⟨b,hb⟩) hb

lemma center (hg : Frames w F g) : chart w g F = 1 :=
  eq_of hg.isUnit ⟨by simpa,fun _ _ _ => rfl⟩

private lemma inverse_chart (w : ι → ℤ) :
    ∃ q : M → M, AnalyticAt ℂ q 1 ∧ q 1 = 1 ∧
      ∀ᶠ A in 𝓝 (1:M), ∀ {g : M}, IsUnit g → ∀ {F : Fil ι},
        Frames w F (g * A) →
          chart w g F = q A ∧ Frames w F (g * q A) := by
  obtain ⟨p,hp,hp1,-,ran,ev⟩ := IFT.factor (IFT.lower w)
    (fun A i j h => by rw [IFT.lower_apply,_root_.ite_eq_left h])
    (f := fun X => 1+X) (analyticAt_const.add analyticAt_id)
    (add_zero _) ((hasFDerivAt_id _).const_add _)
  refine ⟨fun A => 1 + p A, analyticAt_const.add hp, by simp [hp1], ?_⟩
  filter_upwards [ev] with A h
  intro g ug F hf
  have f := h.push ug
  rw [pushFil_colFil,← hf.flag] at f
  refine ⟨eq_of ug ⟨f,?_⟩, f⟩
  intro i j hij
  obtain ⟨L,e⟩ := ran A
  rw [e, Matrix.add_apply, IFT.lower_apply,_root_.ite_eq_right (not_lt_of_ge hij),add_zero]

/-- On any holomorphic germ whose center is in the neighborhood,
the chart gives bounded holomorphic frames. -/
theorem radius (w : ι → ℤ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {g : M}, IsUnit g →
      ∀ {F : ℂ → Fil ι} {z : ℂ}, HolFilAt w F z →
      (∃ A, Frames w (F z) (g*A) ∧ ‖A-1‖ < r) →
      AnalyticAt ℂ (fun t => chart w g (F t)) z ∧
        Frames w (F z) (g * chart w g (F z)) ∧ ‖chart w g (F z) - 1‖ ≤ 1/2 := by
  obtain ⟨q,hq,q1,ev⟩ := inverse_chart w
  have bd : ∀ᶠ A in 𝓝 (1:M), ‖q A - 1‖ ≤ 1/2 :=
    (hq.continuousAt.sub continuousAt_const).norm.eventually
      (ge_mem_nhds (by norm_num [q1]))
  obtain ⟨r,hr,mem⟩ := Metric.eventually_nhds_iff.mp
    (hq.eventually_analyticAt.and (bd.and ev))
  refine ⟨r,hr,?_⟩
  rintro g ug F z hF ⟨A,fA,bA⟩
  have d : dist A 1 < r := by rwa [dist_eq_norm]
  obtain ⟨g',e,a,o⟩ := hF.through fA
  let b := fun t => g⁻¹ * g' t
  have bz : b z = A := by dsimp [b]; rw [e,mat_inv_mul_cancel ug]
  have ab : AnalyticAt ℂ b z := analyticAt_const.mul a
  obtain ⟨ch,f⟩ := (mem d).2.2 ug fA
  refine ⟨?_, ch.symm ▸ f, by rw [ch]; exact (mem d).2.1⟩
  apply ((mem d).1.comp_of_eq ab bz).congr
  have tb : Tendsto b (𝓝 z) (𝓝 A) := bz ▸ ab.continuousAt
  filter_upwards [o,tb.eventually (Metric.isOpen_ball.eventually_mem d)] with t ot dt
  exact ((mem dt).2.2 ug (by rw [show g * b t = g' t from mat_mul_cancel ug _]; exact ot)).1.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cell
