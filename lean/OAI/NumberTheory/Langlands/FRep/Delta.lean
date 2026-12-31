module

public import OAI.NumberTheory.Langlands.FRep.Coefficient
public import OAI.NumberTheory.Langlands.GaloisBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.ScalarSimple

/-!
# Writing delta as a sum of matrix coefficients

For all finite groups of bounded order, a uniform finite extension over which
the delta function is a sum of rational matrix coefficients of simple
representations. Here we only ask that these particular coefficients are rational,
not that the representations descend.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {G : Type} [Group G]

/-- Expansion of delta via matrix coefficients rational over `k`. -/
def DeltaExpansion (σ : k →+* l) (G : Type) [Group G] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → G → l),
    (∀ i, ∃ S : FRep l G, S.Simple ∧ S.HasCoefficient (f i)) ∧
    (∀ i g, f i g ∈ Set.range σ) ∧
    (∑ i, f i 1) = 1 ∧ ∀ g ≠ 1, (∑ i, f i g) = 0

private lemma expansion {X : FRep k G} {f : G → k} (hx : X.Semisimple) (hf : X.HasCoefficient f) :
    ∃ (I : Type) (_ : Fintype I) (a : I → G → k),
      (∀ i, ∃ S : FRep k G, S.Simple ∧ S.HasCoefficient (a i)) ∧ ∀ g, (∑ i, a i g) = f g := by
  refine hx.induction (P := fun X => ∀ {f : G → k}, X.HasCoefficient f →
    ∃ (I : Type) (_ : Fintype I) (a : I → G → k),
      (∀ i, ∃ S : FRep k G, S.Simple ∧ S.HasCoefficient (a i)) ∧ ∀ g, (∑ i, a i g) = f g)
    ?_ ?_ ?_ hf
  · exact fun _ _ e ih _ h => ih (h.iso e.symm)
  · intro f hf
    have : f = 0 := by
      by_contra hn
      simpa using hf.dim_pos hn
    exact ⟨Empty, inferInstance, 0, fun i => i.elim, by simp [this]⟩
  · intro X _ hs _ ih f hf
    obtain ⟨b, c, hb, hc, rfl⟩ := hf.of_prod
    obtain ⟨I, _, a, ha, he⟩ := ih hc
    refine ⟨Unit ⊕ I, inferInstance, Sum.elim (fun _ => b) a, ?_, ?_⟩
    · rintro (_ | i)
      · exact ⟨X, hs, hb⟩
      · exact ha i
    · intro g; simp [Fintype.sum_sum_type, he]

lemma deltaExpansion_id [Finite G] [CharZero k] :
    DeltaExpansion (RingHom.id k) G := by
  classical
  let f := fun g : G => if g = 1 then (1 : k) else 0
  have hf : FiniteTranslates f := by unfold FiniteTranslates; infer_instance
  obtain ⟨_, _, _, ha, he⟩ := expansion (semisimple_of_finite _) (.of_translate hf)
  exact ⟨_, inferInstance, _, ha, fun _ _ => ⟨_, rfl⟩, by rw [he]; simp [f],
    fun g hg => by rw [he]; simp [f, hg]⟩

lemma DeltaExpansion.equiv {H : Type} [Group H] {σ : k →+* l} (h : DeltaExpansion σ G)
    (e : H ≃* G) : DeltaExpansion σ H := by
  obtain ⟨I, _, f, hs, hr, h₁, h₀⟩ := h
  refine ⟨I, inferInstance, fun i => f i ∘ e, ?_, fun i g => hr i (e g), ?_, ?_⟩
  · intro i
    obtain ⟨S, hs, v, L, h⟩ := hs i
    exact ⟨S.comp e.toMonoidHom, hs.comp_of_surjective e.surjective, v, L, fun g => h (e g)⟩
  · simpa
  · exact fun g hg => h₀ (e g) (by simpa using hg)

lemma DeltaExpansion.map {m : Type} [Field m] [IsAlgClosed l]
    {σ : k →+* l} (h : DeltaExpansion σ G) (τ : l →+* m) :
    DeltaExpansion (τ.comp σ) G := by
  obtain ⟨I, _, f, hs, hr, h₁, h₀⟩ := h
  refine ⟨I, inferInstance, fun i => τ ∘ f i, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨S, hs, hf⟩ := hs i
    exact ⟨_, hs.map τ, hf.map τ⟩
  · exact fun i g => let ⟨x, hx⟩ := hr i g; ⟨x, congrArg τ hx⟩
  · simpa using congrArg τ h₁
  · intro g hg; simpa using congrArg τ (h₀ g hg)

lemma deltaExpansion_algClosed [Finite G] [CharZero k] [IsAlgClosed k] (σ : k →+* l) :
    DeltaExpansion σ G := deltaExpansion_id.map σ

private lemma deltaFinite (G : Type) [Group G] [Finite G] :
    ∃ T : Set (AlgClosure ℚ), T.Finite ∧
      ∀ D : IntermediateField ℚ (AlgClosure ℚ), T ⊆ D → DeltaExpansion D.val.toRingHom G := by
  obtain ⟨I, _, f, hs, -, h₁, h₀⟩ := deltaExpansion_id (k := AlgClosure ℚ) (G := G)
  exact ⟨Set.range (Function.uncurry f), Set.finite_range _, fun D h =>
    ⟨I, inferInstance, f, hs, fun i g => ⟨⟨_, h ⟨(i,g), rfl⟩⟩, rfl⟩, h₁, h₀⟩⟩

lemma exists_uniform_delta (E : IntermediateField ℚ (AlgClosure ℚ)) [FiniteDimensional ℚ E]
    (n : ℕ) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ n → DeltaExpansion D.val.toRingHom G := by
  let I := (m : Fin (n+1)) × Subgroup (Equiv.Perm (Fin m.val))
  choose T ht h using fun i : I => deltaFinite i.2
  let A := IntermediateField.adjoin ℚ (⋃ i, T i)
  have (m : Fin (n+1)) : Finite (Subgroup (Equiv.Perm (Fin m.val))) :=
    Finite.of_injective _ SetLike.coe_injective
  have hf := Set.finite_iUnion ht
  have := hf.fintype
  have : FiniteDimensional ℚ A := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  refine ⟨E ⊔ A, le_sup_left, by infer_instance, ?_⟩
  intro G _ _ hc
  let e := (Finite.equivFin G).permCongrHom
  let f := e.toMonoidHom.comp (MulAction.toPermHom G G)
  have hf : Function.Injective f := e.injective.comp (show Function.Injective
    (MulAction.toPermHom G G) from fun x y h =>
      mul_one x ▸ mul_one y ▸ DFunLike.congr_fun h 1)
  let i : I := ⟨⟨_, Nat.lt_succ_of_le hc⟩, f.range⟩
  have sub : T i ⊆ (A : Set (AlgClosure ℚ)) :=
    (Set.subset_iUnion _ _).trans (IntermediateField.subset_adjoin ..)
  have le : A ≤ E ⊔ A := le_sup_right
  exact (h i (E ⊔ A) (fun _ hx => le (sub hx))).equiv (MonoidHom.ofInjective hf)

end OAI.NumberTheory.Langlands.FRep
