module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Using the aggregation laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Filter
open scoped Ac Topology

section

variable {R : Arith} {X Y : R.Bundle} {f : Mor X.obj Y.obj}

private theorem gen_epic (h : f.Epic) : (X.map Y f).Epic :=
  X.iso.inv_epic.seq ((R.exact.map_epic h).seq Y.iso.hom_epic)

/-- Generic epimorphisms between neutral bundles are already epimorphisms. -/
theorem neutral_epic (hX : X.Neutral) (hY : Y.Neutral) (he : (X.map Y f).Epic) :
    f.Epic := by
  have he' : (R.η.map f).Epic := by
    simpa [Arith.Bundle.map, Mor.seq_assoc] using
      X.iso.hom_epic.seq (he.seq Y.iso.inv_epic)
  have hz := R.exact.map_exact f.exact_range
  have i := (hX.obj.coker hY.obj f).isBundle
  exact f.exact_range.epic_iff.mpr (i.detectInto (hz.epic_iff.mp he'))

end

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {ι : I → Type}

theorem Grid.Good.bounded_cut {X : Grid R ι} (hX : X.Good U) (c : X.Cuts) :
    ∃ M : ℝ, ∀ᶠ i in U.f, ∀ j, (R i).rank (c i j).obj ≤ M := by
  obtain ⟨M,h⟩ := hX.bounded
  refine ⟨M, h.mono fun i hi j => le_trans ?_ (hi j)⟩
  rw [Arith.Bundle.rank, (R i).rank_exact (c i j).short]
  exact le_add_of_nonneg_right ((R i).rank_nonneg _)

namespace Agg.Laws

variable {A : Agg U R S ι} (l : A.Laws)
variable {X Y : Grid R ι} {c d : X.Cuts} {e : Y.Cuts}
  {b t : (A.bundle X).Cut} {u : (A.bundle Y).Cut}
  {σ : Perm ι} {f : X.Arrows Y}

include l

theorem eq (hc : A.Cut X c b) (hd : A.Cut X d t)
    (h : Most U.f fun i j => c i j = d i j) : b = t :=
  l.uniq (l.congr hc h) hd

theorem le (hc : A.Cut X c b) (hd : A.Cut X d t)
    (h : Most U.f fun i j => c i j ≤ d i j) : b ≤ t :=
  inf_eq_left.mp <| l.eq (l.inf hc hd) hc (h.mono fun _ _ => inf_eq_left.mpr)

theorem rank_le (hc : A.Cut X c b) {r : ℝ}
    (h : Most U.f fun i j => (R i).rank (c i j).obj ≤ r) : S.rank b.obj ≤ r := by
  have := A.finite
  have := A.nonempty
  obtain ⟨_, hb⟩ := hc.good.bounded_cut c
  exact h.limit_le hb (l.rank hc)

theorem le_rank (hc : A.Cut X c b) {r : ℝ}
    (h : Most U.f fun i j => r ≤ (R i).rank (c i j).obj) : r ≤ S.rank b.obj := by
  have := A.finite
  have := A.nonempty
  exact h.le_limit (Eventually.of_forall fun _ _ => Arith.rank_nonneg _ _) (l.rank hc)

theorem rank_eq (hc : A.Cut X c b) {r : ℝ}
    (h : Most U.f fun i j => (R i).rank (c i j).obj = r) : S.rank b.obj = r :=
  (l.rank_le hc (h.mono fun _ _ => Eq.le)).antisymm
    (l.le_rank hc (h.mono fun _ _ => Eq.ge))

theorem d_ge (hc : A.Cut X c b) {r : ℝ}
    (h : ∀ᶠ i in U.f, ∀ j, (r : EReal) ≤ (X i j).d (c i j)) :
    (r : EReal) ≤ (A.bundle X).d b := by
  rw [l.uniq hc hc.self]
  exact (l.lower hc.good c h).2

theorem push_eq (hc : A.Cut X c b) (he : A.Cut Y e u)
    (h : Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).push (c i j) = e i (σ i j)) :
    (A.mapG X Y σ f).push b = u :=
  l.uniq (l.push _ _ _ he.good hc h) he

theorem push_le (hc : A.Cut X c b) (he : A.Cut Y e u)
    (h : Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).push (c i j) ≤ e i (σ i j)) :
    (A.mapG X Y σ f).push b ≤ u := by
  rw [Mor.push_le_iff]
  let d i j := ((X i j).map (Y i (σ i j)) (f i j (σ i j))).pull (e i (σ i j))
  exact l.le hc (l.pull σ f d hc.good he (h.mono fun _ _ _ => rfl))
    (h.mono fun _ _ => Mor.push_le_iff.mp)

theorem ker (σ : Perm ι) (f : X.Arrows Y) (hX : X.Good U) (hY : Y.Good U) :
    A.Cut X
      (fun i j => ((X i j).map (Y i (σ i j)) (f i j (σ i j))).ker)
      (A.mapG X Y σ f).ker := by
  rw [← Mor.pull_bot]
  exact l.pull σ f _ hX (l.bot hY) (Most.all (Eventually.of_forall fun _ _ => Mor.pull_bot _))

theorem ker_eq (hc : A.Cut X c b) (hY : Y.Good U)
    (h : Most U.f fun i j =>
      ((X i j).map (Y i (σ i j)) (f i j (σ i j))).ker = c i j) :
    (A.mapG X Y σ f).ker = b :=
  l.eq (l.ker σ f hc.good hY) hc h

theorem epic (hX : X.Good U) (hY : Y.Good U)
    (h : Most U.f fun i j => (f i j (σ i j)).Epic) :
    (A.map X Y σ f).Epic := by
  apply neutral_epic (l.neutral hX) (l.neutral hY)
  rw [Mor.epic_iff_range, ← Mor.push_top]
  exact l.push_eq (l.top hX) (l.top hY) (h.mono fun i j h =>
    (Mor.push_top _).trans (gen_epic (X := X i j) (Y := Y i (σ i j)) h).range)

theorem square {Y' Z : Grid R ι} (σ τ σ' τ' : Perm ι)
    (f : X.Arrows Y) (g : Y.Arrows Z) (f' : X.Arrows Y') (g' : Y'.Arrows Z)
    (hX : X.Good U) (hY : Y.Good U) (hY' : Y'.Good U) (hZ : Z.Good U)
    (h : Most U.f fun i j =>
      let k := σ i j
      let k' := σ' i j
      let m := τ i k
      m = τ' i k' ∧ f i j k ≫ₐ g i k m = f' i j k' ≫ₐ g' i k' m) :
    A.map X Y σ f ≫ₐ A.map Y Z τ g = A.map X Y' σ' f' ≫ₐ A.map Y' Z τ' g' := by
  let υ i := (σ i).trans (τ i)
  let t : X.Arrows Z := fun i j m => f i j (σ i j) ≫ₐ g i (σ i j) m
  exact (l.map_seq σ τ υ f g t hX hY hZ (h.mono fun _ _ _ => ⟨rfl,rfl⟩)).trans
    (l.map_seq σ' τ' υ f' g' t hX hY' hZ (h.mono fun _ _ h => ⟨h.1.symm, h.2.symm⟩)).symm

end Agg.Laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
