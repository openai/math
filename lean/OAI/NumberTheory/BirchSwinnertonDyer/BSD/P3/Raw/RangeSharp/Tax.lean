module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Flood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Receipt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Vast

/-!
# Subtract comparison image

Simple length estimate; one more subtraction, now for actual final
quotients of all comparison cokernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

variable {A B : Type*} [Category* A] [Abelian A] [LengthInf A]
  [Category* B] [Abelian B]

def Light (F : A ⥤ B) (T : B) : Prop :=
  ∃ Z, elen Z ≠ ∞ ∧ Nonempty (F.obj Z ≅ T)

lemma Light.tax {F : A ⥤ B}
    [F.Full] [F.PreservesZeroMorphisms] [F.PreservesEpimorphisms]
    {T : B} (h : Light F T) (R : ℝ) :
    ∃ R₀ : ℝ, ∀ {Q}, elen Q ≠ ∞ → R₀ < (elen Q).toReal → ∀ f : T ⟶ F.obj Q,
      ∃ Q', elen Q' ≠ ∞ ∧ R < (elen Q').toReal ∧
        ∃ g : F.obj Q ⟶ F.obj Q', Epi g ∧ f ≫ g = 0 := by
  obtain ⟨Z,fin,⟨e⟩⟩ := h
  refine ⟨R + (elen Z).toReal, fun {Q} fq l f => ?_⟩
  obtain ⟨g, a⟩ := F.map_surjective (e.hom ≫ f)
  obtain ⟨fc, c⟩ := Price.cokernel ⟨fin,rfl⟩ ⟨fq,rfl⟩ g
  refine ⟨_, fc, (lt_sub_iff_add_lt.mpr l).trans_le c, F.map (cokernel.π g),
    inferInstance, ?_⟩
  rw [← cancel_epi e.hom, comp_zero, ← Category.assoc, ← a,
    ← F.map_comp, cokernel.condition, F.map_zero]

attribute [local instance] Abelian.hasFiniteBiproducts

lemma Rich.vast {C : Type*} [Category* C] [Abelian C]
    {F : A ⥤ C} [F.Full] [F.PreservesZeroMorphisms] [F.PreservesEpimorphisms]
    {G : C ⥤ B} [G.Full] [G.PreservesZeroMorphisms] [G.PreservesEpimorphisms]
    {J : Finset ℝ} {m : Canvas J} {n : Node} {L : Set ℝ} {w : Fits m n L}
    {X : n.Site L ⥤ C} (h : Rich F w X) (a : Fold G X)
    (ea : Epi (a.proj w.sun w.full.ge)) {T : B}
    (l : Light (F ⋙ G) T) (α : T ⟶ rim J a.faces) :
    Vast (F ⋙ G) α := by
  intro R
  obtain ⟨R₀,tax⟩ := l.tax R
  obtain ⟨Q,fin,len,q,t,e⟩ := h R₀
  obtain ⟨p,-,ep⟩ := t.win e a ea
  obtain ⟨Q',fin',len',b,eb,z⟩ := tax fin len (α ≫ p)
  change G.obj (F.obj Q) ⟶ _ at b
  have : Epi b := eb
  exact ⟨_,fin',len',p ≫ b,inferInstance, (Category.assoc ..).symm.trans z⟩

theorem Light.surge {F : A ⥤ B}
    [F.Full] [F.PreservesZeroMorphisms] [F.PreservesEpimorphisms]
    {I : Type*} [Fintype I] {X X' Y Y' P : B} {L L' : I → B} (l : Light F Y')
    {α : Y' ⟶ Y} {a : X' ⟶ X} {b : ∀ i, L' i ⟶ L i}
    {s : ∀ i, X ⟶ L i} {t : ∀ i, L i ⟶ Y}
    (d : Y ⟶ P) [Epi d] {u : ∀ i, L i ⟶ P} (δ : ∀ i, t i ≫ d = u i)
    {s' : ∀ i, X' ⟶ L' i} {t' : ∀ i, L' i ⟶ Y'} (σ : ∀ i, a ≫ s i = s' i ≫ b i) (τ : ∀ i, b i ≫ t i = t' i ≫ α)
    (h : ∀ R : ℝ, ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ p : P ⟶ F.obj Q, Epi p ∧ Flood s (fun i => u i ≫ p)) (R : ℝ) :
    ∃ Q, elen Q ≠ ∞ ∧ R < (elen Q).toReal ∧
      ∃ q : Y ⟶ F.obj Q, Epi q ∧ α ≫ q = 0 ∧
      (∀ i, Epi (t i ≫ q) ∧ b i ≫ t i ≫ q = 0 ∧ a ≫ s i ≫ t i ≫ q = 0) ∧
      HoldsBalance (fun i => s i ≫ t i ≫ q) := by
  obtain ⟨R₀,tax⟩ := l.tax R
  obtain ⟨Q,fin,len,p,e,f⟩ := h R₀
  obtain ⟨Q',fin',len',g,eg,z⟩ := tax fin len (α ≫ d ≫ p)
  let q := (d ≫ p) ≫ g
  have z : α ≫ q = 0 := (Category.assoc ..).symm.trans z
  have kill (i) : b i ≫ t i ≫ q = 0 := by rw [← Category.assoc,τ,Category.assoc,z,comp_zero]
  have f : Flood s (fun i => t i ≫ q) := by
    simp_rw [← δ, Category.assoc] at f
    simp_rw [q, ← Category.assoc (t _) (_ ≫ _)]
    exact f.post g
  refine ⟨Q',fin',len',q,by unfold q; infer_instance,z,
    fun i => ⟨f.epi i,kill i,?_⟩,f.balance⟩
  rw [← Category.assoc,σ,Category.assoc,kill,comp_zero]

theorem nonempty_support {L : Type*} [Nontrivial L] {S : Finset Nat.Primes}
    (h : Admissible S L) : S.Nonempty := by
  have := h.finite
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α:=L)).ne'
  exact ⟨⟨p,hp⟩,h _ d⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
