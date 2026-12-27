module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Flat
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Expect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import Mathlib.Algebra.Order.Star.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Grade

/-!
# Gram arithmetic on common flats

Restriction along any cut on a distributive flat respects addition;
therefore inner products on that flat are additive. This also gives
positivity of its Gram matrices.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open SharedCat MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

namespace IsFlatSet

variable {s : Set L} {f g h : Score L}

theorem restrict_add (hs : IsFlatSet s) (rf : RunsIn s f) (rg : RunsIn s g)
    {x : L} (hx : x ∈ s) :
    (f + g).restrict x = f.restrict x + g.restrict x := by
  refine le_antisymm (map_add_le_levels f g _ (isMap_restrict x) ?_) (restrict_add_ge f g x)
  intro a b
  ext
  simpa [inf_comm x] using hs.dist hx (rf a) (rg b)

theorem add_inner (hs : IsFlatSet s)
    (rf : RunsIn s f) (rg : RunsIn s g) (rh : RunsIn s h)
    (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    (f + g).inner h = f.inner h + g.inner h := by
  rw [inner_layer hf hh, inner_layer hg hh, inner_layer (hf.add hg) hh,
    ← integral_add (hf.integrable_layer hh) (hg.integrable_layer hh)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp [deg]
  rw [hs.restrict_add rf rg (rh t), trace_add (hf.l1.restrict _) (hg.l1.restrict _),
    trace_add hf.l1 hg.l1]
  split <;> ring

end IsFlatSet

variable {ι : Type*}

theorem IsFlatSet.represent {s : Set L} (hs : IsFlatSet s) (hc : IsClosed s)
    {f : ι → Score L} (hf : ∀ i, RunsIn s (f i)) (hL : ∀ i, (f i).L2)
    (t : Finset ι) (c : ι → ℝ) (hw : ∀ i, 0 ≤ c i) :
    ∃ v, RunsIn s v ∧ v.L2 ∧
      ∀ z, RunsIn s z → z.L2 → v.inner z = ∑ i ∈ t, c i * (f i).inner z := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,hs.zero,.zero,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨v,rv,hv,e⟩ := ih
    have r := hs.scale (hf i) (c i)
    have l := (hL i).scale (c i)
    refine ⟨_,hs.add hc r rv,l.add hv,fun z rz hz => ?_⟩
    rw [hs.add_inner r rv rz l hv hz, Finset.sum_insert hi, scale_inner _ _ (hw i), e z rz hz]

theorem Flat.posSemidef {f : ι → Score L} (hf : Flat f) (hL : ∀ i, (f i).L2) :
    (Matrix.of (fun i j => (f i).inner (f j))).PosSemidef := by
  constructor
  · ext i j
    simpa using inner_comm (f j) (f i)
  intro x
  obtain ⟨s,hs,hc,h⟩ := hf.closed
  obtain ⟨v,rv,hv,ev⟩ := hs.represent hc h hL x.support _ (fun i => posPart_nonneg (x i))
  obtain ⟨w,rw,hw,ew⟩ := hs.represent hc h hL x.support _ (fun i => negPart_nonneg (x i))
  have e (z : Score L) (rz : RunsIn s z) (hz : z.L2) :
      v.inner z - w.inner z = ∑ i ∈ x.support, x i * (f i).inner z := by
    rw [ev z rz hz, ew z rz hz, ← Finset.sum_sub_distrib]
    simp [← sub_mul]
  simp only [Finsupp.sum,Matrix.of_apply,star_trivial]
  calc
    0 ≤ v.d₂ w ^ 2 := sq_nonneg _
    _ = (v.inner v - w.inner v) - (v.inner w - w.inner w) := by
      rw [d₂_sq_inner hv hw, inner_comm w v]
      ring
    _ = _ := by
      rw [e _ rv hv, e _ rw hw, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, inner_comm (f i) v, inner_comm (f i) w, e _ (h i) (hL i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_comm (f j) (f i)]
      ring

open scoped BigOperators

theorem posSemidef_expect {I : Type*} [Fintype I] (f : ι → I → Score L)
    (hf : ∀ i, Flat (fun j => f j i)) (hL : ∀ j i, (f j i).L2) :
    (Matrix.of (fun j k => 𝔼 i, (f j i).inner (f k i))).PosSemidef := by
  have h : (∑ i, Matrix.of fun j k => (f j i).inner (f k i)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => (hf i).posSemidef (fun j => hL j i)
  convert h.smul (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity) using 1
  ext
  simp [Finset.expect_eq_sum_div_card,Matrix.sum_apply,div_eq_inv_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
