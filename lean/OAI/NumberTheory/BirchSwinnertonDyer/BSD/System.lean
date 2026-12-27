module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Polynomial moments as a weight system

Graded sums and the WSys interface for propagation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol.PMWeight

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  [∀ i, Linear ℝ (C i)] [∀ i, CostLinear ℝ (C i)]
  {A B : ∀ i, C i}
  {u w a b : I → ℝ} {J : I → Type*}
  {F : ∀ i, J i → Series (A i) (B i)}

/-- Unconditional convergence from graded decay. -/
lemma summable (G : Grading u J)
    (hf : PMWeight G.param (fun x => a x.1) (fun x => b x.1)
      (G.decay w) (fun x => F x.1 x.2)) (i : I) :
    Summable (F i) := by
  refine Formal.summable_iff.mpr fun n => Weight.summable
    (F := fun i j => F i j n) (w := fun i => max |a i| |b i| + w i) G ?_ i
  refine (hf.coeff_decay (n := fun _ => n) (Moderate.const ..) (fun _ => 0)).of_le ?_
  intro x
  simp [Grading.decay, add_sub_assoc]

omit [∀ i, CostLinear ℝ (C i)] in
/-- Uniformity over finite subsets of a graded sum. -/
lemma subsum (G : Grading u J)
    (hf : PMWeight G.param (fun x => a x.1) (fun x => b x.1)
      (G.decay w) (fun x => F x.1 x.2)) :
    PMWeight (fun s : Σ i, Finset (J i) => u s.1)
      (fun s => a s.1) (fun s => b s.1) (fun s => w s.1)
      (fun s => ∑ j ∈ s.2, F s.1 j) := by
  apply of_test
  intro K v r hu p hp hn
  let s k := (r k).1
  let H : Grading v (fun k => J (s k)) := (G.reindex s).mono hu
  have hw : Weight H.param (H.decay (fun k => w (s k)))
      (fun x => moment (F (s x.1) x.2) (p x.1)) := by
    refine ((hf.reindex (fun x : Σ k, J (s k) => ⟨s x.1, x.2⟩)).mono ?_).test
      (fun x => hp x.1) ?_
    · change Poly H.param (fun x => |u (r x.1).1| + ell (H.deg x.1 x.2))
      unfold Grading.param
      growth_bound
    · unfold Grading.param
      growth_bound
  refine ((Weight.subsum (w := fun k => w (s k)) (F := fun k j => moment (F (s k) j) (p k))
    H hw).reindex (fun k => ⟨k, (r k).2⟩)).congr ?_
  intro k
  simp [s, LinearMap.sum_apply]

/-- Graded sum estimate. -/
lemma tsum (G : Grading u J)
    (hf : PMWeight G.param (fun x => a x.1) (fun x => b x.1)
      (G.decay w) (fun x => F x.1 x.2)) :
    PMWeight u a b w (fun i => ∑' j, F i j) :=
  limit (l := fun _ => Filter.atTop)
    (G := fun i (s : Finset (J i)) => ∑ j ∈ s, F i j)
    (subsum G hf) (fun i => (summable G hf i).hasSum)

end BSD.P3.Vol.PMWeight

namespace BSD.Depth
open P3.Vol

universe w v u

variable (C : Type u) [Category.{v} C] [Preadditive C] [CostCat C] [Linear ℝ C]

/-- Weight system for polynomial moment tests.
The auxiliary labels represent support intervals. -/
abbrev pmSys : WSys.{w} (Formal C) (ℝᵒᵈ × ℝ) where
  Good u r w F := PMWeight u (fun i => (r i).1) (fun i => (r i).2) w F

instance [CostLinear ℝ C] : (pmSys C).Law := by
  constructor <;> simp only [Prod.fst_sum, Prod.snd_sum]
  · exact fun h e => PMWeight.reindex h e
  · exact fun h hu => PMWeight.mono h hu
  · exact fun h hr => PMWeight.relax h (fun i => (hr i).1) (fun i => (hr i).2)
  · exact fun h _ hp hw => PMWeight.of_le_add h hp hw
  · exact fun p hp hn => PMWeight.cases p hp hn
  · intros; exact PMWeight.zero
  · intros; exact PMWeight.id
  · exact fun h h' => PMWeight.add h h'
  · exact fun h => PMWeight.neg h
  · exact fun h h' => PMWeight.comp h h'
  · intro _ _ _ X r w F hn h
    exact PMWeight.chain (M := X)
      (a := fun i j => (r i j).1) (b := fun i j => (r i j).2) (w := w) (F := F) hn h
  · intro _ _ _ J u w r F d fin card h
    let G : Grading u J := ⟨d, fin, card⟩
    exact ⟨PMWeight.summable (a := fun i => (r i).1) (b := fun i => (r i).2)
      (w := w) (F := F) G h, PMWeight.tsum (F := F) G h⟩

instance (𝕜 : Type*) [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C] :
    (pmSys C).LawLinear 𝕜 := by
  constructor
  simp only
  exact fun h _ a ha => (PMWeight.smul h ha).of_le fun _ => (add_comm ..).le

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
