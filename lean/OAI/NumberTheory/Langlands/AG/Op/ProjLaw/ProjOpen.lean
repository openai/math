module

public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw

/-!
# Open complement criterion for a projective law

Think `X` the base, `Y` a projective bundle with hyperplane `ξ`,
`W` the complement of an infinity-divisor `Z`.
For homotopy invariance of `W/X` it's enough that
* localization holds;
* on `W` the class `ξ` comes from the base (gives surjectivity);
* there is a class monic (up to sign) of top degree vanishing on `Z`
  (gives injectivity).

One way to get a class of the required shape: a linear recurrence,
as for Chern classes of a universal kernel.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Op.ProjLaw

variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
  {X Y Z W : C} {f : Y ⟶ X} {o : Op f} {ξ : A Y} {n : ℕ}
  {T P D U : C} [Good T] [Good P]
  {u : T ⟶ X} {v : P ⟶ Y} {p : P ⟶ T}

/-- Push formula for classes satisfying a monic recurrence. -/
lemma push_rec (h : ProjLaw o ξ (n+1)) (α : ℕ → A Y) (δ : A X)
    (hz : α 0 = 1)
    (hs : ∀ i, ∃ β : A X, α (i+1) + α i * (ξ + A.pull f δ) = A.pull f β)
    (s : IsPullback v p f u)
    {i j : ℕ} (hij : i+j ≤ n) (x : CH T) :
    push p (A.cap v (α i * ξ^j) (o.act s x)) =
      if i+j = n then (-1 : ℚ)^i • x else 0 := by
  have plain (r : ℕ) (hr : r ≤ n) :
      push p (A.cap v (ξ^r) (o.act s x)) = if r = n then x else 0 := by
    have b := (h.basis s).pair (i := r) (j := 0) (by omega) x
    simpa [projGet, projPut] using b
  have transfer (a : A X) (b : A Y) :
      push p (A.cap v (A.pull f a * b) (o.act s x)) =
        A.cap u a (push p (A.cap v b (o.act s x))) := by
    rw [map_mul, A.cap_push (h.proper.base s), A.cap_pull, s.w]
    rfl
  induction i generalizing j with
  | zero =>
    rw [hz, one_mul, plain j (by omega), zero_add, pow_zero, one_smul]
  | succ i ih =>
    obtain ⟨β, hb⟩ := hs i
    have step : α (i+1) * ξ^j = A.pull f β * ξ^j -
        (α i * ξ^(j+1) + A.pull f δ * (α i * ξ^j)) := by
      rw [← hb, add_mul, mul_add, add_mul,
        mul_assoc _ ξ, ← pow_succ', mul_comm _ (A.pull f δ),
        mul_assoc (A.pull f δ), add_sub_cancel_right]
    rw [step, map_sub, LinearMap.sub_apply, map_sub, map_add,
      LinearMap.add_apply, map_add, transfer, transfer, plain _ (by omega),
      ite_eq_right (by omega), map_zero, ih (by omega), ih (by omega),
      ite_eq_right (show i + j ≠ n by omega), map_zero, add_zero,
      show i+(j+1) = i+1+j by omega, pow_succ, mul_neg_one, neg_smul]
    split <;> simp

variable {z : Z ⟶ Y} {g : W ⟶ Y} {o' : Op g}
  {w : U ⟶ W} {q : U ⟶ P} {a : D ⟶ Z} {i : D ⟶ P}

/-- Pull to the open is injective if on the complement a suitable
monic expression vanishes. -/
lemma injective_to_open (h : ProjLaw o ξ (n+1)) (α : ℕ → A Y) (δ : A X)
    (hz : α 0 = 1)
    (hs : ∀ j, ∃ β : A X, α (j+1) + α j * (ξ + A.pull f δ) = A.pull f β)
    (hz' : BProper z) (van : A.pull z (α n) = 0)
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    (r : IsPullback a i z v)
    (loc : ∀ y, o'.act t y = 0 → ∃ d, push i d = y) :
    Function.Injective ((o'.act t).comp (o.act s)) := by
  have := hz'.rep r
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨d,hd⟩ := loc _ hx
  have H := h.push_rec α δ hz hs s (by exact Nat.le_refl (n + 0)) x
  rw [ite_eq_left (Nat.add_zero _), ← hd, A.cap_push (hz'.base r), ← r.w,
    pow_zero, mul_one, ← A.cap_pull, van, map_zero,
    LinearMap.zero_apply, map_zero, map_zero] at H
  have hne : (-1 : ℚ)^n ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [← inv_smul_smul₀ hne x, ← H, smul_zero]

/-- Conversely, surjectivity is easy by expanding. -/
lemma surjective_to_open [Good U] (h : ProjLaw o ξ n)
    (c : A X) (hc : A.pull g ξ = A.pull g (A.pull f c))
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    (loc : Function.Surjective (o'.act t)) :
    Function.Surjective ((o'.act t).comp (o.act s)) := by
  rintro x
  obtain ⟨y,rfl⟩ := loc x
  obtain ⟨b,rfl⟩ := (h.basis s).spanning y
  refine ⟨∑ j ∈ Finset.range n, A.cap u (c^j) (b j), ?_⟩
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearMap.comp_apply, A.act_cap, ← s.w, ← A.cap_pull, projPut, LinearMap.comp_apply,
    A.act_cap, A.act_cap, ← t.w, ← A.cap_pull, ← A.cap_pull]
  simp only [map_pow, hc]

end Op.ProjLaw
end OAI.NumberTheory.Langlands.AG
