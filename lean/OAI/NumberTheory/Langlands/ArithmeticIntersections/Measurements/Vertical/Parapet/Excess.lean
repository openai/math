module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Profile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Piecewise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaCells

/-!
# Minorizing a profile by cell-wise constant functions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable {d : Data p N L} {M : Model d}
variable {w v : d.W} {a : Apt N} {C D : Cell Plane} {t s b : ℝ}
variable {x x' : M.A w s} {y y' : M.A w t}
variable {q : Plane}

section

/-- Constant on leaves after some binary half-space cuts. -/
def Stair (B : Plane → ℝ) : Prop :=
  ∀ ⦃P⦄, Gluable P → ∀ {C : Cell Plane},
    (∀ E ≤ C, ∀ b, Set.EqOn B (fun _ => b) E → P E) → P C

lemma Stair.const (b : ℝ) : Stair (fun _ => b) :=
  fun {_} _ {_} h => h _ le_rfl b fun _ _ => rfl

open Classical in
lemma Stair.step {B : Plane → ℝ} (h : Stair B) (E : Cell Plane) (b : ℝ) :
    Stair (fun q => if q ∈ E then max b (B q) else B q) := by
  intro P hp C k
  refine h hp fun D hd r hr =>
    Cell.induction_decide {E} (fun U hu e => ?_) fun _ _ _ _ => hp
  rcases e E (by simp) with le|dj
  · exact k U (hu.trans hd) (max b r) fun _ hq => by simp [le hq, hr (hu hq)]
  · exact k U (hu.trans hd) r fun _ hq => by
      simp [Cell.disjoint_iff_notMem.mp dj hq, hr (hu hq)]

theorem minorants (hx : Grade x b) (a : Apt N) :
    ∃ B : ℕ → Plane → ℝ,
      (∀ n, Stair (B n) ∧ Measurable (B n) ∧ ∀ q, b ≤ B n q ∧ ↑(B n q) ≤ level a x q) ∧
      ∀ q (r : ℝ), ↑r < level a x q → ∀ᶠ n in atTop, r < B n q := by
  classical
  let I := {u : Cell Plane × ℝ // Grade ((M.cuts w s a).proj u.1 x) u.2}
  let U (i : I) := (i.val.1 : Set Plane) ×ˢ Set.Iio i.val.2
  obtain ⟨T,ct,he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun i => i.val.1.isOpen.prod isOpen_Iio)
  let i₀ : I := ⟨(⊤,b),by simpa using hx⟩
  obtain ⟨f,hf⟩ := (ct.insert i₀).exists_eq_range (Set.insert_nonempty ..)
  let C n := (f n).val.1
  let g n := (f n).val.2
  let B : ℕ → Plane → ℝ := Nat.rec (fun _ => b)
    (fun n B q => if q ∈ C n then max (g n) (B q) else B q)
  have next n q : B (n+1) q = if q ∈ C n then max (g n) (B n q) else B n q := rfl
  refine ⟨B,fun n => ?_,fun q r h => ?_⟩

  · induction n with
    | zero => exact ⟨Stair.const _,measurable_const,fun q => ⟨le_rfl,level_base hx a q⟩⟩
    | succ n ih =>
      refine ⟨ih.1.step _ _, .ite (C n).measurableSet (measurable_const.max ih.2.1) ih.2.1,
        fun q => ?_⟩
      rw [next]
      split
      · rename_i hq
        refine ⟨(ih.2.2 q).1.trans (le_max_right ..),?_⟩
        rw [WithTop.coe_max]
        exact max_le (level_ge hq (f n).property) (ih.2.2 q).2
      · exact ih.2.2 q
  · obtain ⟨_,lt,h'⟩ := WithTop.lt_iff_exists_coe_btwn.mp h
    obtain ⟨E,hq,hg⟩ := level_open h'
    have : (q,r) ∈ ⋃ i ∈ T, U i :=
      he ▸ Set.mem_iUnion.mpr ⟨⟨(_, _),hg⟩,hq,WithTop.coe_lt_coe.mp lt⟩
    obtain ⟨i,hi,hq,lt⟩ := Set.mem_iUnion₂.mp this
    obtain ⟨n,rfl⟩ := show i ∈ Set.range f from hf ▸ Set.mem_insert_of_mem _ hi
    have mono : Monotone (fun n => B n q) :=
      monotone_nat_of_le_succ fun n => by
        rw [next]; split
        · exact le_max_right ..
        · exact le_rfl
    refine (eventually_ge_atTop (n+1)).mono fun m hm => lt_of_lt_of_le ?_ (mono hm)
    change q ∈ C n at hq
    change r < g n at lt
    change r < B (n+1) q
    rw [next,ite_eq_left hq]
    exact lt_of_lt_of_le lt (le_max_left ..)

end

/-!
# Cost function for profile excess
-/

section

open Topology

/-- (f-u) positive part. -/
def excess (f : ℝ) (u : WithTop ℝ) : ℝ :=
  WithTop.recTopCoe 0 (fun z => (f-z)⁺) u

variable {f g r : ℝ} {u u' : WithTop ℝ}

@[simp] lemma excess_top : excess f ⊤ = 0 := rfl
@[simp] lemma excess_coe : excess f g = (f-g)⁺ := rfl

lemma excess_le : excess f u ≤ r ↔ ↑(f-r) ≤ u ∧ 0 ≤ r := by
  cases u
  · simp
  · rw [excess_coe,posPart_def,sup_le_iff,WithTop.coe_le_coe,sub_le_comm]

lemma excess_nonneg : 0 ≤ excess f u := (excess_le.mp le_rfl).2

lemma excess_anti (h : u ≤ u') (f) : excess f u' ≤ excess f u :=
  excess_le.mpr ⟨(excess_le.mp le_rfl).1.trans h,excess_nonneg⟩

lemma excess_zero (h : ↑f ≤ u) : excess f u = 0 :=
  le_antisymm (excess_le.mpr ⟨by simpa,le_rfl⟩) excess_nonneg

private lemma tendsto_excess {B : ℕ → ℝ}
    (h : ∀ n, ↑(B n) ≤ u) (k : ∀ b : ℝ, ↑b < u → ∀ᶠ n in atTop, b < B n) (f) :
    Tendsto (fun n => (f - B n)⁺) atTop (𝓝 (excess f u)) := by
  refine tendsto_order.2 ⟨fun _ hb => .of_forall (fun n => hb.trans_le (excess_anti (h n) f)),
    fun _ hb => ?_⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  have lt : ↑(f-r) < u := lt_of_lt_of_le
    (WithTop.coe_lt_coe.mpr (sub_lt_sub_left hr _)) (excess_le.mp le_rfl).1
  exact (k _ lt).mono fun n hn =>
    lt_of_le_of_lt (sup_le (sub_le_comm.mp hn.le) (excess_nonneg.trans hr.le)) hr'

def fee (a : Apt N) (x : M.A w s) (F : Plane → ℝ) (C : Cell Plane) : ℝ :=
  ∫ q in C, excess (F q) (level a x q) ∂(Λ Plane)

variable {F : Plane → ℝ}

lemma fee_nonneg : 0 ≤ fee a x F C :=
  integral_nonneg fun _ => excess_nonneg

lemma approximate (hc : ¬C.IsCentral) (hi : IntegrableOn F C (Λ Plane))
    (a : Apt N) (x : M.A w s) :
    IntegrableOn (fun q => excess (F q) (level a x q)) C (Λ Plane) ∧
    ∀ r, fee a x F C < r → ∃ B, Stair B ∧
      (∀ q, ↑(B q) ≤ level a x q) ∧

      IntegrableOn (fun q => (F q-B q)⁺) C (Λ Plane) ∧
      (∫ q in C, (F q-B q)⁺ ∂(Λ Plane)) < r := by
  let μ := (Λ Plane).restrict C
  obtain ⟨b,hx⟩ := exists_grade x
  obtain ⟨B,h,k⟩ := minorants hx a
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using Cell.Λ_lt_top hc⟩
  have int : Integrable (fun q => (F q-b)⁺) μ :=
    ((show Integrable F μ from hi).sub (integrable_const b)).pos_part
  let g n q := (F q-B n q)⁺
  have m n : AEStronglyMeasurable (g n) μ :=
    (hi.1.sub (h n).2.1.aestronglyMeasurable).sup aestronglyMeasurable_const
  have bd n : ∀ᵐ q ∂μ, ‖g n q‖ ≤ (F q-b)⁺ :=
    .of_forall fun q => by
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact excess_anti (WithTop.coe_le_coe.mpr ((h n).2.2 q).1) _
  have lim : ∀ᵐ q ∂μ, Tendsto (g · q) atTop (𝓝 (excess (F q) (level a x q))) :=
    .of_forall fun q => tendsto_excess (fun n => ((h n).2.2 q).2) (k q) _
  refine ⟨int.mono' (aestronglyMeasurable_of_tendsto_ae _ m lim)
    (.of_forall fun q => ?_), fun r hr => ?_⟩
  · rw [Real.norm_of_nonneg excess_nonneg]
    exact excess_anti (level_base hx ..) _
  · obtain ⟨n,h'⟩ := ((tendsto_integral_of_dominated_convergence _ m int bd lim).eventually
      (gt_mem_nhds hr)).exists
    exact ⟨B n,(h n).1,fun q => ((h n).2.2 q).2,int.mono' (m n) (bd n),h'⟩

end

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
