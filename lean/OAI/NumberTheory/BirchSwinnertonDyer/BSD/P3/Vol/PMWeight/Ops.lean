module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Impl.OpsImpl

/-!
# Finite sums and compositions

The composition rule adds both weight and support interval.
For chain products (polynomial length), a *joint* estimate on all
factors suffices.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Polynomial

namespace BSD.P3.Vol

namespace PMWeight

universe i₀
variable {I : Type i₀} {C : I → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)]
  {A B : ∀ i, C i}
  {u v w a b : I → ℝ} {F G : ∀ i, Series (A i) (B i)}

lemma sum {J : I → Type*} [∀ i, Fintype (J i)]
    {F : ∀ i, J i → Series (A i) (B i)}
    (hcard : Moderate u (fun i => Fintype.card (J i)))
    (hf : PMWeight (fun j : Sigma J => u j.1) (fun j => a j.1) (fun j => b j.1)
      (fun j => w j.1) (fun j => F j.1 j.2)) :
    PMWeight u a b w (fun i => ∑ j, F i j) := by
  exact Impl.sum (u := u) (a := a) (b := b) (w := w) (F := F) hcard hf

lemma sum_finset {J : I → Type*} {s : ∀ i, Finset (J i)}
    {F : ∀ i, J i → Series (A i) (B i)}
    (hcard : Moderate u (fun i => (s i).card))
    (hf : PMWeight (fun j : Σ i, {j // j ∈ s i} => u j.1) (fun j => a j.1) (fun j => b j.1)
      (fun j => w j.1) (fun j => F j.1 j.2)) :
    PMWeight u a b w (fun i => ∑ j ∈ s i, F i j) :=
  (sum (J := fun i => {j // j ∈ s i}) (F := fun i j => F i j) (by simpa) hf).congr
    (fun i => Finset.sum_attach (s i) _)

variable [∀ i, CostLinear ℝ (C i)]

lemma chain {n : I → ℕ} {M : ∀ i, Fin (n i + 1) → Formal (C i)}
    {a b w : ∀ i, Fin (n i) → ℝ}
    {F : ∀ i j, M i (src j) ⟶ M i (tgt j)}
    (hn : Poly u (fun i => n i))
    (hf : PMWeight (fun j : Σ i, Fin (n i) => u j.1)
      (fun j => a j.1 j.2) (fun j => b j.1 j.2)
      (fun j => w j.1 j.2) (fun j => F j.1 j.2)) :
    PMWeight u (fun i => ∑ j, a i j) (fun i => ∑ j, b i j)
      (fun i => ∑ j, w i j) (fun i => BSD.chain (X := M i) (F i)) := by
  exact Impl.chain (M := M) (a := a) (b := b) (w := w) (F := F) hn hf

lemma comp {a' b' : I → ℝ} {D : ∀ i, C i} {G : ∀ i, Series (B i) (D i)}
    (hf : PMWeight u a b w F) (hg : PMWeight u a' b' v G) :
    PMWeight u (fun i => a i + a' i) (fun i => b i + b' i) (fun i => w i + v i)
      (fun i => F i ≫ G i) := by
  exact Impl.comp hf hg

lemma mul {a' b' : I → ℝ} {F G : ∀ i, End (Formal.of (A i))}
    (hf : PMWeight u a b w (fun i => F i)) (hg : PMWeight u a' b' v (fun i => G i)) :
    PMWeight u (fun i => a i + a' i) (fun i => b i + b' i) (fun i => w i + v i)
      (fun i => F i * G i) :=
  ((hg.comp hf).relax (fun _ => (add_comm ..).le)
    (fun _ => (add_comm ..).le)).of_le (fun _ => (add_comm ..).le)

end PMWeight
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
