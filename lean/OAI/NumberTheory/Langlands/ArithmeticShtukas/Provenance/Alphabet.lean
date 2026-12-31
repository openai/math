module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

/-!
The list choices at a config.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

variable {F : Type} [Field F] [NumberField F] (g : Config F)


def factors (a : g.Emb) : F →ₐ[ℚ] AlgClosure ℚ :=
  g.split.emb.toRatAlgHom.comp a

lemma target_factor (a : F) :
    factors g g.σ₀ a = g.ι.emb g.ι.finite a := by
  have h := g.ι.emb_of_comp g.ι.finite g.split.base g.split.base.finite g.incl g.square a
  rwa [LField.base_emb] at h

lemma count_factors :
    Fintype.card g.Emb = Module.finrank ℚ F := by
  apply AlgHom.card_of_splits
  intro x
  rw [← minpoly.algHom_eq g.σ₀ g.σ₀.injective]
  exact Normal.splits inferInstance _

lemma factors_complete : Function.Bijective (factors g) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, (count_factors g).trans (AlgHom.card _ _ _).symm⟩
  intro a b hab
  ext x
  exact g.split.emb.injective (DFunLike.congr_fun hab x)

private def alphabet : Letter g.Emb ≃ g.Emb × Bool :=
  ⟨fun l => (l.factor,l.down), fun p => ⟨p.1,p.2⟩, fun _ => rfl, fun _ => rfl⟩

lemma size_list :
    g.d.N = 2 * g.n * g.d.L * Module.finrank ℚ F := by
  classical
  let := Fintype.ofEquiv _ (alphabet g).symm
  have c := Fintype.card_congr (alphabet g)
  rw [Fintype.card_prod, count_factors, Fintype.card_bool] at c
  have b := (Multiset.sum_count_eq_card (m := Multiset.ofList g.d.blocks)
    (fun _ _ => Finset.mem_univ _)).symm
  simp [g.d.count_blocks,c] at b
  unfold Lists.N
  rw [b]
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
