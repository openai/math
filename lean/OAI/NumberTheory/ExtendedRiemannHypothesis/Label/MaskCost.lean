module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.ReadEquiv
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice

/-!
# Price identities for finite additive reads

Invariance under label changes, swapping the order of two reads,
independence under tensor product with another context.

Also a raw-price lemma: if the signal can be written as a sum of
parts that are already available at their respective sites
(and at the origin), the cost of reading is exactly the baseline.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

variable {ι κ E F G H K : Type}
  [Finite ι] [Finite κ] [Finite E] [Finite F] [Finite G] [Finite H]
  [AddCommGroup G] [AddCommGroup H]
  [Field K] {v : AbsoluteValue K ℝ}

variable (p : PlanePrice v)

lemma baseline_nonneg (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    0 ≤ p.baseline G s :=
  p.center_nonneg _

@[simp]
lemma maskCost_center (V : View Plane E) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost V.center x s = p.maskCost V x s := by
  simp only [maskCost, ← V.center_read, center_center]

lemma maskCost_comap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (f : F → E) (hf : Function.Surjective f) :
    p.maskCost (V.comap f) (x ∘ f) s = p.maskCost V x s := by
  rw [maskCost, maskCost, View.read_comap,
    center_comap _ _ _ (Shares.mapBase_surjective hf x), center_comap _ _ _ hf]

lemma maskCost_swap (V : View Plane E) (x : E → G) (s : ι → Finset Plane)
    (y : E → H) (t : κ → Finset Plane) :
    p.maskCost V x s + p.maskCost (V.read x s) (fun a => y a.base) t =
      p.maskCost V y t + p.maskCost (V.read y t) (fun a => x a.base) s := by
  unfold maskCost
  rw [V.read_swap, center_comap_equiv]
  abel

lemma maskCost_prod_fst [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : E → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.1) s = p.maskCost V x s := by
  rw [maskCost, maskCost, V.read_prod, center_comap_equiv, center_prod, center_prod]
  abel

lemma maskCost_prod_snd [Nonempty ι] [Nonempty E] [Nonempty F]
    (V : View Plane E) (W : View Plane F) (x : F → G) (s : ι → Finset Plane) :
    p.maskCost (V.prod W) (fun a => x a.2) s = p.maskCost W x s := by
  rw [← maskCost_comap _ _ _ _ _ (Equiv.prodComm F E).surjective,
    show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact p.maskCost_prod_fst W V x s

variable [Nonempty ι]

lemma coe_baseline (G : Type) [AddCommGroup G] [Finite G] (s : ι → Finset Plane) :
    (↑(p.baseline G s) : WithBot ℝ) =
      p.cost ((⊥ : View Plane Unit).read (fun _ => (0 : G)) s) 1 := by
  rw [baseline, coe_center, View.center_read]
  have h : (⊥ : View Plane Unit).center = ⊥ := by ext; simp
  rw [h]

lemma cost_read_of_has (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h₀ : ∀ i, V.Has 0 (u i)) (h : ∀ i t, t ∈ s i → V.Has t (u i)) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  rw [coe_baseline, ← cost_tmul]
  refine p.cost_equiv _ (V.read_subtract x s u hu h₀ h).symm ?_
  exact fun _ => mul_one _

lemma cost_read_of_has_single (V : View Plane E) (T : E → K) (x : E → G)
    (s : ι → Finset Plane) (i : ι)
    (h₀ : V.Has 0 x) (h : ∀ t, t ∈ s i → V.Has t x) :
    p.cost (V.read x s) (T ∘ Shares.base) = p.cost V T + ↑(p.baseline G s) := by
  classical
  apply cost_read_of_has _ _ _ _ _ (fun j => if j = i then x else fun _ => 0)
  · intro e
    rw [finsum_eq_single _ i (by intro j hj; simp [hj]), ite_eq_left rfl]
  · intro j; split
    · exact h₀
    · exact V.has_const _ _
  · intro j t ht; split
    · subst j; exact h t ht
    · exact V.has_const _ _

lemma maskCost_eq_zero_of_has [Nonempty E] (V : View Plane E) (x : E → G)
    (s : ι → Finset Plane)
    (u : ι → E → G) (hu : ∀ e, ∑ᶠ i, u i e = x e)
    (h : ∀ i t, t ∈ s i → V.center.Has t (u i)) :
    p.maskCost V x s = 0 := by
  rw [maskCost, sub_eq_zero, sub_eq_iff_eq_add', ← WithBot.coe_eq_coe, WithBot.coe_add,
    coe_center, coe_center, View.center_read]
  exact p.cost_read_of_has V.center 1 x s u hu (fun _ => V.has_center_zero _) h

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
