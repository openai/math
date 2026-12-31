module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Sprig

/-!
# Eventual conjugation of generators
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open Filter

variable {X Y : Type} [SmallCategory X] [SmallCategory Y]
  {G : Graph} {I : Type} {l : Filter I}

/-- Isomorphisms above vertices, natural eventually edge-by-edge. -/
def Shimmer (l : Filter I) (v w : G.Rep X) : Prop :=
  ∃ e : I → ∀ i, v.obj i ≅ w.obj i, ∀ ⦃i j⦄ (a : G.edge i j),
    ∀ᶠ t in l, v.map a ≫ (e t j).hom = (e t i).hom ≫ w.map a

namespace Shimmer

variable {u v w : G.Rep X}

lemma ofIso (e : u ≅ v) : Shimmer l u v :=
  ⟨fun _ => Graph.Rep.isoAt e, fun _ _ a => Eventually.of_forall fun _ => e.hom.naturality a⟩

lemma symm (h : Shimmer l u v) : Shimmer l v u := by
  obtain ⟨e,h⟩ := h
  refine ⟨fun t i => (e t i).symm, fun i j a => ?_⟩
  filter_upwards [h a] with t ht
  change _ ≫ (e t j).inv = (e t i).inv ≫ _
  rw [← cancel_epi (e t i).hom,← Category.assoc,← ht,Category.assoc,
    Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]

lemma trans (h : Shimmer l u v) (k : Shimmer l v w) : Shimmer l u w := by
  obtain ⟨e,h⟩ := h
  obtain ⟨f,k⟩ := k
  refine ⟨fun t i => e t i ≪≫ f t i, fun i j a => ?_⟩

  filter_upwards [h a,k a] with t ht kt
  rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,ht,Category.assoc,kt,Category.assoc]

lemma post (h : Shimmer l u v) (F : X ⥤ Y) :
    Shimmer l (u.post F) (v.post F) := by
  obtain ⟨e,h⟩ := h
  refine ⟨fun t i => F.mapIso (e t i), fun i j a => ?_⟩
  filter_upwards [h a] with t ht
  exact (F.map_comp _ _).symm.trans ((congrArg F.map ht).trans (F.map_comp _ _))

lemma reindex (h : Shimmer l u v) {J : Type} {L : Filter J} {f : J → I}
    (hf : Tendsto f L l) : Shimmer L u v := by
  obtain ⟨e,h⟩ := h
  exact ⟨fun t => e (f t), fun _ _ a => hf.eventually (h a)⟩

end Shimmer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
