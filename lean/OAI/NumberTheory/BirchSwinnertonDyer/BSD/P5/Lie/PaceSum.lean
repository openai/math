module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Pace estimate for sums over controlled families
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P4.Hol

variable {p : Nat.Primes} {O : Ops p} {I : Type} {u : I → ℝ}
  {A : I → Type} [∀ i, Fintype (A i)]

lemma Ops.Weight.sum_sigma [O.Laws] [O.Complete]
    {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    {X : ∀ i, A i → Matrix (a i) (b i) O.R}
    (hc : Moderate u (fun i => Fintype.card (A i)))
    (h : O.Tame (fun z : Sigma A => u z.1) (fun z => X z.1 z.2)) :
    O.Tame u (fun i => ∑ j, X i j) := by
  have s := P3.Vol.ScaledWeight.sum (w := 0) (T := 0) (F := fun i j => O.arrow (X i j)) hc h.arrow
  exact Weight.of_arrow (s.congr fun i => (map_sum ..).symm)

namespace Spine
variable {s : Log.Shape} {M : Type*} [Ring M] {S : Spine O M s} [S.Laws]

lemma over_sum {J : Type*} {k l : ℕ} (le : k ≤ l) (j)
    (t : Finset J) {f : J → Sec M} (h : ∀ i, S.toll k l (f i)) :
    S.over k l j (∑ i ∈ t, f i) = ∑ i ∈ t, S.over k l j (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, S.over_zero le]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, over_add (h a) _, ih]
    exact ⟨le, sum_mem fun i _ => (h i).2⟩

lemma Pace.sum_sigma [O.Laws] [O.Complete]
    {f : ∀ i, A i → Sec M} {d}
    (hc : Moderate u (fun i => Fintype.card (A i)))
    (h : S.Pace (fun z : Sigma A => u z.1) d (fun z => f z.1 z.2)) :
    S.Pace u d (fun i => ∑ j, f i j) := by
  refine ⟨fun i => sum_mem fun j _ => h.mem ⟨i,j⟩, fun k l hl => ?_⟩
  have e : k ≤ l := by omega
  simp_rw [over_sum e _ _ (fun j => h.toll hl ⟨_,j⟩)]
  refine Ops.Weight.sum_sigma ((hc.comp Prod.fst).mono (by unfold paced; growth_bound)) ?_
  exact (h.tame k l hl).reindex (fun z : Σ x : I × ℕ, A x.1 => (⟨z.1.1,z.2⟩,z.1.2))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Spine
