module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Net
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Crossing
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Exchange

/-!
# Surface count: finite lower bound

We add graph constraints one by one. To bound the cost we restrict to
the new graph. There is a large cut (sections through `F j`) which would
cost nothing. Both this cut and the actual restrictions satisfy some
constraints at all crossings with the previous graphs. Bound the length
of their sum by charging at the crossings and then dividing.

An accounting device is to debit the determinant of a remaining cost
matrix by the cost bound after division, keeping exact track of all
crossing terms in a separate double sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)
  [C.Length] [C.Complete]
  (F : J → C.Cut) (b : J → Γ)
  [Fintype Λ]

/-- Remaining determinant sum -/
def capital (T : Finset J) : ℝ :=
  ∑ i, (p.rem A T i).det * len (g.lane.cut {i})

variable (c : J → ℝ)

/-- Free length -/
def credit (j : J) : ℝ :=
  c j + qval p.fee (p.dir j) * len (F j)

/-- Sum-term at crossings -/
def debit (j l : J) : ℝ := p.cross j l * len (F j ⊔ F l)

section
variable [C.Reg] [CodeFacts]

private lemma capital_diff [DecidableEq J] (hp : p.Positive A)
    {j T} (hj : j ∉ T) (G : Twist)
    (hd : G.deg = qval p.fee (p.dir j) - ∑ l ∈ T, p.cross j l) :
    (g.sec A (p.slope j) G).obj.rk =
      p.capital g A T - p.capital g A (insert j T) := by
  have eq (i) : G.deg + A.width i (p.slope j) = qval (p.rem A T i) (p.dir j) := by
    rw [hd, rem_dir]
  rw [Grid.sec, g.curve_rk _ _ _ G.isTwist (fun i ↦ (eq i).symm ▸ hp.rem_pos ..),
    capital, capital, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_add, eq, ← sub_mul, rem_det _ _ hj, Int.cast_sub, sub_sub_cancel]

private lemma lower_step [DecidableEq J] (hp : p.Positive A)
    {j T} (hj : j ∉ T) (hx : p.Crossings b (p.atGraph b j) (p.cross j))
    (hc : g.Lower A (p.slope j) (F j) (c j)) :
    len (p.netOn g A F b T) - len (p.netOn g A F b (insert j T)) ≤
      (p.capital g A T - p.capital g A (insert j T) + ∑ l ∈ T, p.debit F j l)
        - p.credit F c j := by
  let S := g.sec A (p.slope j) (p.diagonal b j)
  let X := p.netOn g A F b T
  let U := S.through (F j)
  obtain ⟨f,hf⟩ := p.restrict_diagonal g A b j
  let Y := f.arr.map X
  -- Cost in the restriction space
  refine le_trans (b := gap Y U) ?_ ?_
  · unfold Y
    rw [Arr.gap_map _ (by unfold X; wt), gap_eq]
    refine sub_le_sub_left (len_mono ((p.le_netOn ..).mpr ?_)) _
    let Z := X ⊓ f.arr.comap U
    have hz : Z ≤ (p.code g A).obj.full := inf_le_left.trans (p.netOn_le ..)
    refine ⟨hz,fun l hl z ↦ ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|hl
    · have hu : f.arr.map Z ≤ U := (Arr.map_le_iff_le_comap (by wt)).mpr inf_le_right
      rw [← hf]
      exact (through_iff (by wt)).mp hu z
    · exact ((p.code g A).valAt_mono inf_le_left _).trans (p.netOn_at g A F b hl z)
  rw [← gap_sup, gap_eq, inf_eq_right.mpr le_sup_right]
  refine sub_le_sub ?_ (hc.through (p.diagonal b j))
  -- Charge crossings
  have allSections : Y ⊔ U ≤ S.through V.full := by
    rw [through_full]
    unfold Y U S
    exact sup_le (by wt) (by wt)
  have atSites (l) (hl : l ∈ T) (z) (e : p.atGraph b j z = p.atGraph b l z) :
      S.valAt (Y ⊔ U) z ≤ F j ⊔ F l := by
    have hy : S.valAt Y z ≤ F l :=
      (hf X z).trans_le (by dsimp only; rw [e]; exact p.netOn_at g A F b hl z)
    rw [valAt, Arr.map_sup, sup_comm]
    exact sup_le_sup (S.valAt_through_le ..) hy
  obtain ⟨G,d,h⟩ := hx.cost T _ allSections atSites
  rw [through_full] at h
  rw [← p.capital_diff g A hp hj G d]
  exact h

private lemma netOn_lower (hp : p.Positive A)
    (hx : ∀ j, p.Crossings b (p.atGraph b j) (p.cross j))
    (hc : ∀ j, g.Lower A (p.slope j) (F j) (c j))
    (T : Finset J) :
    p.capital g A T + (∑ j ∈ T, p.credit F c j) -
      (∑ j ∈ T, ∑ l ∈ T, p.debit F j l) / 2 ≤ len (p.netOn g A F b T) := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp only [capital, rem_empty, Finset.sum_empty, add_zero, zero_div, sub_zero, netOn_empty]
    exact (p.rk g A hp).ge
  | @insert j T hj ih =>
    have h := p.lower_step g A F b c hp hj (hx j) (hc j)
    have diag : p.debit F j j = 0 := by simp [debit]
    have e : (∑ l ∈ T, p.debit F l j) = ∑ l ∈ T, p.debit F j l :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [debit, debit, cross_comm, sup_comm]
    simp only [Finset.sum_insert hj, diag, Finset.sum_add_distrib, e]
    linarith only [ih, h]

end

omit [Fintype I] [C.Complete] [C.Linear KB] in
private lemma credits_net :
    (∑ j, p.credit F c j) - (∑ j, ∑ l, p.debit F j l) / 2 =
      (∑ j, (c j + p.k * ((p.r j : ℝ)^2 + 1) * len (F j))) +
        (∑ j, ∑ l, p.cross j l * len (F j ⊓ F l)) / 2 := by
  have e (j) : p.credit F c j = (c j + p.k * ((p.r j : ℝ)^2 + 1) * len (F j)) +
      ∑ l, p.cross j l * len (F j) := by
    rw [credit, fee_dir, ← Finset.sum_mul]
    push_cast
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, add_sub_assoc, add_right_inj]
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_two]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [debit, cross_comm _ l j, ← mul_add, ← mul_add, len_val]

open Rand Filter

theorem lower [C.Reg] [CodeFacts] (hp : p.Positive A)
    (hc : ∀ j, g.Lower A (p.slope j) (F j) (c j)) :
    (∑ i, (core A p.x p.y p.k i).det * len (g.lane.cut {i})) +
      (∑ j, (c j + p.k * ((p.r j : ℝ)^2 + 1) * len (F j))) +
      (∑ j, ∑ l, p.cross j l * len (F j ⊓ F l)) / 2 ≤
      𝖤 (fun b ↦ len (p.net g A F b)) := by
  rw [add_assoc, ← p.credits_net F c, ← add_sub_assoc]
  refine le_trans (law.const _).ge (avg_mono (OAI.NumberTheory.RankCircuits.Mean.Bounded.const _)
    (bdd_len fun _ ↦ p.net_le ..) ?_)
  filter_upwards [eventually_all.mpr p.sure_cross_diag] with b hx
  simpa only [capital, rem_univ] using! p.netOn_lower g A F b c hp hx hc Finset.univ

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
