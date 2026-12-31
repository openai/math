module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Prism

/-!
# Pulling receipt guarantees through a prism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Supply Cuisine Tide Anchor Origin

variable {I I' : Type} {M : Machine I} {M' : Machine I'}
variable [Serre.Available.{0}]
variable {U : UFrame I} {U' : UFrame I'} {L : Lamps M} {L' : Lamps M'}

/-- Prism comparison on two batch cells and their product.
Transfers the rectangular comparisons on a test domain. -/
structure Looking (U : UFrame I) (U' : UFrame I') (L : Lamps M) (L' : Lamps M')
    (A B : Batch M.N) (A' B' : Batch M'.N) where
  left : Prism (meal U L A) (meal U' L' A')
  right : Prism (meal U L B) (meal U' L' B')
  prism : Prism (meal U L (A.mul B)) (meal U' L' (A'.mul B'))
  domain : Sides L A → Sides L B → Prop
  mirrors : ∃ (tx : Sides L A → Sides L' A') (ty : Sides L B → Sides L' B'),
    (∀ X, left.sees (ballot _ _ _ X) (ballot _ _ _ (tx X))) ∧
    (∀ Y, right.sees (ballot _ _ _ Y) (ballot _ _ _ (ty Y))) ∧
    (∀ X Y, domain X Y → prism.sees (ballot _ _ _ (rect _ _ _ X Y))
      (ballot _ _ _ (rect _ _ _ (tx X) (ty Y))))

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {o : Origin l a}

variable {x y : Qty} {A B : Batch M.N} {A' B' : Batch M'.N}
variable {r s : Fleet l U L} {r' s' : Fleet l U' L'}

lemma Prism.split (k : Prism (meal U L A) (meal U' L' A'))
    (h : ∀ f, o.Valid f → k.sees (cut r x A f) (cut r' x A' f))
    (a : Split o r' x A') :
    Split o r x A where
  tiles hf π :=
    (k.eq_iff (h _ hf)
      (k.infs π.parts _ _ fun _ hi => h _ (hf.shrink (π.le hi)))).mpr (a.tiles hf π)
  length := by
    intro f hf π
    apply mul_left_cancel₀ k.pos.ne'
    rw [Finset.mul_sum, k.col (h f hf), ← a.length hf π]
    exact Finset.sum_congr rfl fun i hi => k.col (h _ (hf.shrink (π.le hi)))

namespace Looking

variable {t : Recipe U L (Plaque S)} {t' : Recipe U' L' (Plaque S)}
variable (k : Looking U U' L L' A B A' B')
variable (hx : ∀ f, o.Valid f → k.left.sees (cut r x A f) (cut r' x A' f))
variable (hy : ∀ f, o.Valid f → k.right.sees (cut s y B f) (cut s' y B' f))
variable (h : ∀ Ω, k.prism.sees (t.k (x+y) (A.mul B) Ω)
  (t'.k (x+y) (A'.mul B') Ω))
include k hx hy h

theorem base (g : Base o r' s' t' x y A' B')
    {Ω f j X Y} (d : k.domain X Y) (e : o.Offer Ω f j)
    (a : ballot U L A X = cut r x A f) (b : ballot U L B Y = cut s y B j) :
    t.k (x+y) (A.mul B) Ω ≤ ballot U L (A.mul B) (rect L A B X Y) := by
  obtain ⟨tx,ty,left,right,xy⟩ := k.mirrors
  exact (k.prism.order (h Ω) (xy X Y d)).mpr (g Ω f j e _ _
    ((k.left.eq_iff (left X) (hx f e.left)).mp a)
    ((k.right.eq_iff (right Y) (hy j e.right)).mp b))

theorem numeric {ε : ℝ} {Ω D} {μ μ' : Plaque S → ℝ}
    (e : Revenue (t.k (x+y) (A.mul B)) μ)
    (e' : Revenue (t'.k (x+y) (A'.mul B')) μ')
    (g : Numeric o r' s' x y A' B' D ((1-ε)*μ' Ω))
    (X : Pose l → Sides L A) (Y : Pose l → Sides L B)
    (d : ∀ i ∈ D, k.domain (X i.1) (Y i.2))
    (a : ∀ f, o.Valid f → ballot U L A (X f) = cut r x A f)
    (b : ∀ j, o.Valid j → ballot U L B (Y j) = cut s y B j) :
    (1-ε)*μ Ω ≤ len _
      (D.inf (fun i => ballot U L (A.mul B) (rect L A B (X i.1) (Y i.2)))).quot := by
  obtain ⟨tx,ty,left,right,xy⟩ := k.mirrors
  refine (mul_le_mul_iff_right₀ k.prism.pos).mp ?_
  rw [mul_left_comm, k.prism.price e e' h Ω,
    k.prism.col (k.prism.infs D
      (fun i => ballot _ _ _ (rect _ _ _ (X i.1) (Y i.2)))
      (fun i => ballot _ _ _ (rect _ _ _ (tx (X i.1)) (ty (Y i.2))))
      (fun i hi => xy _ _ (d i hi)))]
  exact g (fun f => tx (X f)) (fun f => ty (Y f))
    (fun f hf => (k.left.eq_iff (left _) (hx f hf)).mp (a f hf))
    (fun f hf => (k.right.eq_iff (right _) (hy f hf)).mp (b f hf))

end Looking

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
