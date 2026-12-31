module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Diag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stroke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Heave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fold
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Natural

/-!
# Row actions on the high sheet and fold

Vertical stage-level preservation lifts to the raw folded balls.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Scale Filter DC

namespace Scale.Batch
variable (I : Batch)

theorem cap_rows {r s : HR} (z : Zrows I)
    (hz : ∀ p : Selector I, QP ((p.eval z).intReal * r / s)) :
    ∃ k : ℕ → ℤ, QP (uf.cls (fun n => (k n : ℝ)) * r / s) ∧
      ∀ n i, |z n i| ≤ k n := by
  have : ∀ n, ∃ i, ∀ j, |z n j| ≤ |z n i| :=
    fun n => Finite.exists_max (fun i => |z n i|)
  choose i hi using this
  let p : Selector I := ⟨Set.univ, Eventually.of_forall (fun _ => trivial), fun n _ => i n⟩
  refine ⟨fun n => |z n (i n)|, ?_, hi⟩
  have e : uf.cls (fun n => ((|z n (i n)| : ℤ) : ℝ)) = |(p.eval z).intReal| := by
    ultra [p.eval_eq z] with n hn
    rw [Int.cast_abs, hn trivial]
  rw [e]
  rcases le_total 0 (p.eval z).intReal with h | h
  · rw [abs_of_nonneg h]; exact hz p
  · rw [abs_of_nonpos h, neg_mul, neg_div]
    exact QP.neg (hz p)

theorem cap_mix (f : I.Mix) :
    ∃ k : ℕ → ℤ, QP' (fun n => (k n : ℝ)) ∧
      ∀ n j, (∑ᶠ i, |f.val n j i|) ≤ k n := by
  let z n j := ∑ i, |f.val n j i|
  obtain ⟨c, hc, h⟩ := f.2
  have q (p : Selector I) : QP ((p.eval z).intReal * 1 / 1) := by
    rw [mul_one, div_one]
    refine QP.of_abs_le (QP'.mul I.small hc) ?_
    ultra [p.large, p.eval_eq z, h] with n hn en cn
    rw [en hn]
    simp only [z, Int.cast_sum, Int.cast_abs]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ ∑ _ : I n, c n := Finset.sum_le_sum fun i _ => cn (p.pick n hn) i
      _ = _ := by simp
  obtain ⟨k, qk, hk⟩ := I.cap_rows z q
  rw [mul_one, div_one] at qk
  exact ⟨k, qk, fun n j => by
    rw [finsum_eq_sum_of_fintype]
    exact (le_abs_self (z n j)).trans (hk n j)⟩

end Scale.Batch

namespace Studio.Raw

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra w κ}
variable {U : Raw P b T} {x : ℕ}

/-- The naturality condition on rectangle gauges for a stroke. -/
structure Oars (U : Raw P b T) (t : Toll K x) (m : U.Pen) (g : Grid.Gauge U.system) : Prop where
  rows : g.Rows g (P.space b).rectDomain x
    (fun n δ f => δ = t.fee n ∧ f = m n)

theorem oars_full (t : Toll K x) (m : U.Pen) :
    U.Oars t m U.full :=
  ⟨full_rows (U := U) (V := U) x (fun n δ f => δ = t.fee n ∧ f = m n)⟩

namespace Clear
variable [Grid.Theory]
variable {I : Batch} (h : U.Clear I)
include h

theorem fold_diag {p : HR → Grid.Gauge U.system}
    (hp : ∀ r, (p r).RectRule) (he : Grid.Heave p)
    (z : Zrows I) {r s : HR} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hz : ∀ a : Selector I, QP ((a.eval z).intReal * r / s)) :
    U.fold I (p r) ≤ (U.fold I (p s)).comap (U.diag I z) := by
  obtain ⟨k, q, hk⟩ := I.cap_rows z hz
  have m : (p r).lift.Mult (p s).lift (fun n z => |z| ≤ k n) := he.mult_lift h.system hp hr hs k q
  exact fold_maps (fun y hy => h.sheet_mult (L := fun n z => |z| ≤ k n) (r := z) (hp r) m
    (Eventually.of_forall hk) hy (U.rep_diagLane z y))

theorem fold_diag_full (z : Zrows I) :
    U.fold I U.full ≤ (U.fold I U.full).comap (U.diag I z) := by
  refine fold_maps (fun y hy => ?_)
  obtain ⟨d, hd, hy⟩ := h.mem_sheet_full.mp hy
  exact h.mem_sheet_full.mpr ⟨d, hd, U.diagLane_w z d hy⟩

theorem fold_stroke {t : Toll K x} {m : U.Pen} (s : U.Stroke t m)
    {g : Grid.Gauge U.system} (hg : g.RectRule) (o : U.Oars t m g) :
    U.fold I g ≤ (U.fold I g).comap (U.strokeRaw I m) := by
  apply fold_maps
  refine h.sheet_rows (x := x) (L := fun n δ f => δ = t.fee n ∧ f = m n) h hg hg o.rows (t.cost_nonneg I) (t.drawCost I) ?_
  exact Eventually.of_forall (fun n _ => ⟨⟨rfl, rfl⟩, s n⟩)

theorem fold_mix (f : I.Mix) (m : Module.End T.target.R (U.ambient I))
    (hm : ∀ y, ∀ᶠ ω in T.env, ∀ j, T.rep (m y) ω j =
      ∑ i, f.val _ j i • T.rep y ω i)
    {g : Grid.Gauge U.system} (hg : g.RectRule)
    (hs : ∀ k : ℕ → ℤ, QP' (fun n => (k n : ℝ)) → g.Sums g (P.space b).rectDomain k) :
    U.fold I g ≤ (U.fold I g).comap (Lens.map m) := by
  obtain ⟨k, q, hk⟩ := I.cap_mix f
  apply fold_maps
  intro y hy
  change m y ∈ U.sheet I g
  refine h.sheet_sums hg hg (hs k q) (Eventually.of_forall hk) hy ?_
  simpa only [finsum_eq_sum_of_fintype] using hm y

end Clear
end Studio.Raw
end OAI.NumberTheory.Langlands.BlochKato.TP
