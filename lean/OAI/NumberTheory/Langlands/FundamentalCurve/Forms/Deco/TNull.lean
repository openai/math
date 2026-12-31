module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.QSym
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-!
# Null arrays for tensor symbols

Paper 3 §10. A finite sum of billed squares is specified inductively
(costs add, empty sum allowed). Thus no need to fix a finite indexing type
in the definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

open Analysis.Langlands

open CategoryTheory Sites HeckeLFunctions.Lift

variable {k : Type} [Field k] [Points k] {R S T : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {d'' : Deco T} {f : R ⟶ S} {g : S ⟶ T}

open Filter
open scoped Topology

/-- Finite sum of squares with a joint budget on tails and given total cost. -/
inductive PaidSq (d : Deco R) (b : Budget R) : Square ℝ d.O → ℝ → Prop
  | zero : PaidSq d b 0 0
  | sq {x : Symbol d} (c : ℝ) {s : ℝ} : 0 < s → b.Tail (𝟙 _) x s →
      PaidSq d b (c • Square.sq ℝ (Symbol.realize x)) (|c| * s^2)
  | add {x y s t} : PaidSq d b x s → PaidSq d b y t → PaidSq d b (x+y) (s+t)

namespace PaidSq

variable {b b' : Budget R} {x : Square ℝ d.O} {s : ℝ}

lemma nonneg (h : d.PaidSq b x s) : 0 ≤ s := by
  induction h with
  | zero => rfl
  | sq => exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  | add _ _ hx hy => exact add_nonneg hx hy

lemma mono (h : d.PaidSq b x s) (hb : b ≤ b') : d.PaidSq b' x s := by
  induction h with
  | zero => exact .zero
  | sq c hs h => exact .sq c hs (h.mono hb le_rfl)
  | add _ _ hx hy => exact hx.add hy

lemma smul (h : d.PaidSq b x s) (a : ℝ) : d.PaidSq b (a • x) (|a| * s) := by
  induction h with
  | zero => rw [smul_zero, mul_zero]; exact .zero
  | sq c hs h =>
    rw [smul_smul, ← mul_assoc, ← abs_mul]
    exact .sq _ hs h
  | add _ _ hx hy => rw [smul_add, mul_add]; exact hx.add hy

lemma sum {ι : Type*} {s : Finset ι} {x : ι → Square ℝ d.O} {e : ι → ℝ}
    (h : ∀ i ∈ s, d.PaidSq b (x i) (e i)) :
    d.PaidSq b (∑ i ∈ s, x i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

lemma map [HaveOmega k] (h : d.PaidSq b x s) (hf : d.Hom d' f) :
    d'.PaidSq (b.map f) (Square.map (hf.omap.restrictScalars ℝ) x) s := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | sq c hs h =>
    rw [map_smul, Square.map_sq, LinearMap.restrictScalars_apply, hf.omap_symbol]
    exact .sq _ hs (h.map (g := f) (f' := 𝟙 S) rfl hf)
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

end PaidSq


/-- Null array. -/
def TNull (d : Deco R) (x : ℕ → d.QSym) : Prop :=
  ∃ b : Budget R, b.Valid d ∧ ∃ (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ i, ∃ y, d.PaidSq b y (e i) ∧ d.qsym y = x i

namespace TNull

variable {x y : ℕ → d.QSym}

lemma zero : d.TNull 0 :=
  ⟨_, Budget.valid_bot d, fun _ => 0, tendsto_const_nhds, fun _ => ⟨_, .zero, map_zero _⟩⟩

lemma add (hx : d.TNull x) (hy : d.TNull y) : d.TNull (x + y) := by
  obtain ⟨_, ha, e, he, hx⟩ := hx
  obtain ⟨_, hb, u, hu, hy⟩ := hy
  refine ⟨_, ha.merge hb, fun i => e i + u i, by simpa only [add_zero] using he.add hu, fun i => ?_⟩
  obtain ⟨_, hx, hx'⟩ := hx i
  obtain ⟨_, hy, hy'⟩ := hy i
  exact ⟨_, (hx.mono (Budget.le_merge_left ..)).add (hy.mono (Budget.le_merge_right ..)),
    by rw [map_add, hx', hy', Pi.add_apply]⟩

lemma smul (hx : d.TNull x) (c : ℝ) : d.TNull (c • x) := by
  obtain ⟨_, ha, e, he, hx⟩ := hx
  refine ⟨_, ha, fun i => |c| * e i, by simpa only [mul_zero] using he.const_mul |c|, fun i => ?_⟩
  obtain ⟨_, hx, hx'⟩ := hx i
  exact ⟨_, hx.smul c, by rw [map_smul, hx', Pi.smul_apply]⟩

lemma map [HaveOmega k] (hx : d.TNull x) (hf : d.Hom d' f) :
    d'.TNull (fun i => hf.qmap (x i)) := by
  obtain ⟨_, ha, e, he, hx⟩ := hx
  refine ⟨_, ha.map hf, e, he, fun i => ?_⟩
  obtain ⟨_, hx, hx'⟩ := hx i
  exact ⟨_, hx.map hf, by rw [← hf.qmap_qsym, hx']⟩

end TNull

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
