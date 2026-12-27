module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import Mathlib.GroupTheory.Index

/-!
# Component counts (definitions)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {K : Type} [RCLike K]

/-- Number of components, i.e. index of the image of the exponential.
Returns zero in case of infinite index. -/
def numComponents (G : GS K) : ℕ := G.exp.range.index

abbrev realComponents {R : Type} [CommRing R] [Algebra R ℝ] (G : GS R) : ℕ :=
  (G.bc (algebraMap R ℝ)).numComponents

lemma realComponents_eq_index {R : Type} [CommRing R] [Algebra R ℝ] (G : GS R) :
    G.realComponents = (G.expOver ℝ).range.index := rfl

lemma index_range_eq_of_equiv {A B A' B' : Type*}
    [AddGroup A] [AddGroup B] [AddGroup A'] [AddGroup B']
    (f : A →+ B) (g : A' →+ B')
    (e : A ≃+ A') (p : B ≃+ B')
    (h : ∀ x, p (f x) = g (e x)) :
    f.range.index = g.range.index := by
  rw [← AddSubgroup.index_map_equiv f.range p]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (h x).symm⟩
  · rintro ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective x'
    exact ⟨_, ⟨x, rfl⟩, h x⟩

lemma index_pi {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ i, AddCommGroup (B i)]
    (H : ∀ i, AddSubgroup (B i)) :
    (AddSubgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  let f := AddMonoidHom.pi fun i => (QuotientAddGroup.mk' (H i)).comp (Pi.evalAddMonoidHom B i)
  have hf : Function.Surjective f :=
    Function.Surjective.piMap fun i => QuotientAddGroup.mk'_surjective (H i)
  have he : AddSubgroup.pi Set.univ H = AddSubgroup.comap f ⊥ := by
    ext x
    change (∀ i ∈ Set.univ, x i ∈ H i) ↔ f x = 0
    rw [funext_iff]
    change _ ↔ ∀ i, (x i : B i ⧸ H i) = 0
    simp [QuotientAddGroup.eq_zero_iff]
  rw [he, AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_bot, Nat.card_pi]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
