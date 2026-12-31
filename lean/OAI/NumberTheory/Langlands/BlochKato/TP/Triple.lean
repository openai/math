module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sheet
public import Mathlib.Data.Matrix.Mul

/-!
# Counting raw comparison triples

Arithmetic side of the test: triples (parameter, cocycle, local primitives).
Use compactness over the Galois group and sparse scalar counting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Duality Matrix

structure Triple (p : ℕ) [Fact p.Prime] (F G I J V : Type) (L : V → Type) where
  π : F → G
  act : F → Matrix I I ℤ_[p]
  loc : (v : V) → L v → F
  δ : (v : V) → L v → Matrix I J ℤ_[p]

namespace Triple

abbrev Entries (G I J V R : Type) := (J → R) × (G → I → R) × (V → I → R)

variable {p : ℕ} [Fact p.Prime] {F G I J V : Type} {L : V → Type}
variable [Mul G] [TopologicalSpace G] [Fintype I] [Fintype J]

variable (D : Triple p F G I J V L)

section

variable {R : Type} [CommRing R] (c : ℤ_[p] →+* R)

private abbrev keys (G I J V : Type) := J ⊕ (I × G) ⊕ V × I

private abbrev t (j : J) : keys G I J V := .inl j
private abbrev r (g : G) (i : I) : keys G I J V := .inr (.inl (i,g))
private abbrev y (v : V) (i : I) : keys G I J V := .inr (.inr (v,i))

private def sheet : Sheet p (keys G I J V) where
  J := (F × G × I) ⊕ ((Σ v, L v) × I)
  row
    | .inl (g,h,i) =>
      Finsupp.single (r (D.π g * h) i) 1 -
        ((∑ k, Finsupp.single (r h k) (D.act g i k)) +
          Finsupp.single (r (D.π g) i) 1)
    | .inr (⟨v,u⟩,i) =>
      Finsupp.single (r (D.π (D.loc v u)) i) 1 -
        ((∑ k, Finsupp.single (y v k) (D.act (D.loc v u) i k)) -
          Finsupp.single (y v i) 1 +
          ∑ j, Finsupp.single (t j) (D.δ v u i j))

private def pack : Entries G I J V R ≃ₗ[R] (keys G I J V → R) where
  toFun x := Sum.elim x.1 (Sum.elim (fun (i,g) => x.2.1 g i) (fun (v,i) => x.2.2 v i))
  invFun f := (fun j => f (t j), fun g i => f (r g i), fun v i => f (y v i))
  left_inv _ := rfl
  right_inv _ := funext fun
    | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  map_add' _ _ := funext fun
    | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  map_smul' _ _ := funext fun
    | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

structure Works (x : Entries G I J V R) : Prop where
  cont : Continuous x.2.1
  cocycle : ∀ g h, x.2.1 (D.π g * h) =
    ((D.act g).map c) *ᵥ x.2.1 h + x.2.1 (D.π g)
  primitive : ∀ v u, x.2.1 (D.π (D.loc v u)) =
    ((D.act (D.loc v u)).map c) *ᵥ x.2.2 v - x.2.2 v + ((D.δ v u).map c) *ᵥ x.1

private lemma works_iff
    [TopologicalSpace I] [TopologicalSpace J] [TopologicalSpace V]
    [DiscreteTopology I] [DiscreteTopology J] [DiscreteTopology V]
    (x : Entries G I J V R) :
    pack x ∈ D.sheet.solutions c ↔ D.Works c x := by
  have hc : Continuous (pack x) ↔ Continuous x.2.1 := by
    rw [continuous_sum_dom, continuous_sum_dom, and_iff_right continuous_of_discreteTopology,
      and_iff_left continuous_of_discreteTopology, continuous_prod_of_discrete_left,
      continuous_pi_iff]
    rfl
  rw [Sheet.mem_solutions, hc]
  constructor
  · rintro ⟨c,z⟩
    refine ⟨c, fun g h => ?_, fun v u => ?_⟩
    · ext i
      simpa only [sheet, map_sub, map_add, map_sum, Sheet.ev_single, map_one, one_mul,
        sub_eq_zero] using! z (.inl (g,h,i))
    · ext i
      simpa only [sheet, map_sub, map_add, map_sum, Sheet.ev_single, map_one, one_mul,
        sub_eq_zero] using! z (.inr (⟨v,u⟩,i))
  · intro h
    refine ⟨h.cont, ?_⟩
    rintro (⟨g,k,i⟩|⟨⟨v,u⟩,i⟩) <;>
      simp only [sheet, map_sub, map_add, map_sum, Sheet.ev_single, map_one, one_mul,
        sub_eq_zero]
    · exact congrFun (h.cocycle g k) i
    · exact congrFun (h.primitive v u) i

@[no_expose] def space : Submodule R (Entries G I J V R) :=
  letI : TopologicalSpace I := ⊥
  letI : TopologicalSpace V := ⊥
  letI : TopologicalSpace J := ⊥
  Submodule.map pack.symm.toLinearMap (D.sheet.solutions c)

theorem mem_space (x : Entries G I J V R) :
    x ∈ D.space c ↔ D.Works c x := by
  let : TopologicalSpace I := ⊥
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace J := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : DiscreteTopology V := ⟨rfl⟩
  let : DiscreteTopology J := ⟨rfl⟩
  rw [← works_iff]
  constructor
  · rintro ⟨f,h,rfl⟩
    simpa using h
  · intro h
    exact ⟨_, h, pack.symm_apply_apply _⟩

end

theorem slope [CompactSpace G] [Finite V]
    (fin : ∀ n, Finite (D.space (PadicInt.toZModPow n))) :
    FiniteDimensional ℚ_[p] (D.space PadicInt.Coe.ringHom) ∧
      Growth p (fun n => Nat.card (D.space (PadicInt.toZModPow n)))
        (Module.finrank ℚ_[p] (D.space PadicInt.Coe.ringHom)) := by
  let : TopologicalSpace I := ⊥
  let : TopologicalSpace V := ⊥
  let : TopologicalSpace J := ⊥
  let e {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
      (c : ℤ_[p] →+* R) : D.sheet.solutions c ≃ₗ[R] D.space c :=
    pack.symm.submoduleMap _
  obtain ⟨hc, h⟩ := D.sheet.slope (fun n => Finite.of_injective _ (e _).injective)
  refine ⟨FiniteDimensional.of_surjective (e _).toLinearMap (e _).surjective, ?_⟩
  simp_rw [← Nat.card_congr (e _).toEquiv, ← (e _).finrank_eq]
  exact h

end Triple
end OAI.NumberTheory.Langlands.BlochKato.TP
