module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Codes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank

/-!
# Encoding polynomial evaluations with matrix actions

`encodable` is a precomposition test. Closed under S-linear
combinations (if initial projection commutes). Whenever we can so
encode a `Code`, obtain a rank bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open LinearMap

variable {S : Type} [CommRing S]
  {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
  {I : Type}
  (ρ : S →+* Module.End E.R V)
  (r : I → Module.End E.R V)
  (p : Module.End E.R V)

local notation "D" => Module.End E.R V

/-- There is an encoder yielding read column f from initial p. -/
def encodable (f : I → S) : Prop :=
  ∃ a : D, ∀ i, r i * a = ρ (f i) * p

theorem encodable_rows (hp : ∀ c, Commute (ρ c) p)
    (x y : I → S) (k : ℕ)
    (h : ∀ m ≤ k, ∀ n ≤ k, encodable ρ r p (x ^ m * y ^ n)) :
    ∀ f ∈ rows x y k, encodable ρ r p f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, hm, n, hn, rfl⟩ := hf
    exact h m hm n hn
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    exact ⟨a+b, fun i => by rw [mul_add, ha, hb, Pi.add_apply, map_add, add_mul]⟩
  | smul c f _ hf =>
    obtain ⟨a, ha⟩ := hf
    refine ⟨a * ρ c, fun i => ?_⟩
    rw [← mul_assoc, ha, mul_assoc, ← (hp c).eq, ← mul_assoc,
      Pi.smul_apply, smul_eq_mul, mul_comm c, map_mul]

theorem encodable_rk [Fintype I]
    {x y : I → S} {k n : ℕ} {w : S}
    (h : Code x y k w n) (enc : ∀ f ∈ rows x y k, encodable ρ r p f)
    (hV : E.length V ≠ ⊤) :
    n * E.rk (ρ w * p : D) ≤ E.rk (pi r) := by
  obtain ⟨f,g,hf,hgf⟩ := h
  choose a ha using fun j => enc (f j) (hf j)
  let b (j : Fin n) : (I → V) →ₗ[E.R] V :=
    ∑ i : I, ρ (g j i) ∘ₗ proj i
  have key (j l : Fin n) :
      b j ∘ₗ pi r ∘ₗ a l = if j = l then (ρ w * p : D) else 0 := by
    dsimp only [b]
    calc
      _ = ∑ i : I, ρ (g j i) ∘ₗ r i ∘ₗ a l := by
        ext
        rw [comp_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        rfl
      _ = ∑ i, (ρ (g j i * f l i) * p : D) := by
        apply Finset.sum_congr rfl
        intro i _
        change ρ (g j i) * (r i * a l) = _
        rw [ha, map_mul, mul_assoc]
      _ = _ := by
        rw [← Finset.sum_mul, ← map_sum, hgf]
        split
        · rfl
        · rw [map_zero, zero_mul]

  have := E.rk_pack (U := fun _ => V) (V := fun _ => V) Finset.univ
    (pi r) a b (fun j _ l _ hjl => by rw [key, ite_eq_right hjl]) hV
  simpa only [key, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using this

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
