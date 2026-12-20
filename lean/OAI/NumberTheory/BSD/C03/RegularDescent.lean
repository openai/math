module

public import OAI.NumberTheory.BSD.C03.LabelSpec

/-!
# Descent of specializing arrows

* Given a specializing inclusion (remains monic on specialization),
  any arrow to its domain is regular if its postcomposition is regular.
* Dually, given a specializing quotient, any arrow from its codomain is
  regular if its precomposition is regular.

In particular this descends the specialization of labels to subobjects
and quotients carrying intertwined labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Function AC

variable {A : AC}

namespace AC.SyncChart

variable {S : Stage} {Q : SyncChart A S} [Q.Good] {B D E : A.Bundle}
  {x y z : S.Obj} {l : Q.F.Link B.obj x} {m : Q.F.Link D.obj y}
  {n : Q.F.Link E.obj z}
  {f : B.fiber ⟶ₒ D.fiber} {f' : x ⟶ₒ y}

theorem exists_sync_of_vertical
    (h : ∀ a : y, ((0,a) : x ×ₒ y) ∈ Q.spec' (B ×ᵦ D) (l.prod m) f.graph → a = 0) :
    ∃ g, Q.Sync B D l m f g := by
  let U := Q.spec' (B ×ᵦ D) (l.prod m) f.graph
  have hk : U ⊓ (x.fst y).ker = ⊥ := by
    apply bot_unique
    rintro ⟨b,a⟩ ⟨hu, hb : b = 0⟩
    subst b
    have e := h _ hu
    subst a
    exact Cut.mem_bot.mpr rfl
  apply exists_sync_of_fst
  refine Q.eq_of_wt B l le_top ?_

  have r := wt_rank (Q := Q) (x.fst y) U
  rw [hk, SyncChart.wt_bot, add_zero] at r
  exact r.trans ((Q.wt_spec'_graph B D l m f 0).trans (by
    simpa [Hom.graphOn] using Q.wt_graphOn (0 : x ⟶ₒ y) ⊤))

theorem Sync.cancel_injective {j : D.fiber ⟶ₒ E.fiber} {j' : y ⟶ₒ z}
    (hj : Q.Sync D E m n j j') (hi : Injective j')
    {g' : x ⟶ₒ z} (h : Q.Sync B E l n (j ∘ₒ f) g') :
    ∃ f', Q.Sync B D l m f f' := by
  have hc : (B.fiber.id.prodMap j).map f.graph ≤ (j ∘ₒ f).graph :=
    Hom.map_le.mpr fun _ hu => congrArg j (Hom.mem_graph.mp hu)
  have h' := ((Q.sync_id B l).prodMap hj).respect' hc
  rw [h.eq] at h'
  apply exists_sync_of_vertical
  intro a ha
  have eq : g' 0 = j' a := h' ((x.id.prodMap j').map_mem ha)
  apply hi
  rw [← eq, map_zero, map_zero]

theorem Sync.cancel_surjective {i : E.fiber ⟶ₒ B.fiber} {i' : z ⟶ₒ x}
    (hi : Q.Sync E B n l i i') (hs : Surjective i')
    {g' : z ⟶ₒ y} (h : Q.Sync E D n m (f ∘ₒ i) g') :
    ∃ f', Q.Sync B D l m f f' := by
  have hc : (i.prodMap D.fiber.id).map (f ∘ₒ i).graph ≤ f.graph :=
    Hom.map_le.mpr fun _ hu => Hom.mem_graph.mpr (Hom.mem_graph.mp hu)
  have h' := (hi.prodMap (Q.sync_id D m)).respect' hc
  rw [h.eq] at h'
  apply exists_sync_of_fst
  apply top_unique
  intro a _
  obtain ⟨b, rfl⟩ := hs a
  exact (x.fst y).map_mem (h' ((i'.prodMap y.id).map_mem (g'.graph_mem b)))

theorem Sync.comp_iff_of_injective {j : D.fiber ⟶ₒ E.fiber} {j' : y ⟶ₒ z}
    (hj : Q.Sync D E m n j j') (hi : Injective j') :
    Q.Sync B E l n (j ∘ₒ f) (j' ∘ₒ f') ↔ Q.Sync B D l m f f' := by
  refine ⟨fun h => ?_, hj.comp⟩
  obtain ⟨g,hg⟩ := hj.cancel_injective hi h
  have he : f' = g := Hom.ext fun a => hi (DFunLike.congr_fun (h.unique (hj.comp hg)) a)
  exact he ▸ hg

theorem Sync.comp_iff_of_surjective {i : E.fiber ⟶ₒ B.fiber} {i' : z ⟶ₒ x}
    (hi : Q.Sync E B n l i i') (hs : Surjective i') :
    Q.Sync E D n m (f ∘ₒ i) (f' ∘ₒ i') ↔ Q.Sync B D l m f f' := by
  refine ⟨fun h => ?_, fun hf => hf.comp hi⟩
  obtain ⟨g,hg⟩ := hi.cancel_surjective hs h
  have he : f' = g := by
    ext a
    obtain ⟨b,rfl⟩ := hs a
    exact DFunLike.congr_fun (h.unique (hg.comp hi)) b
  exact he ▸ hg

end AC.SyncChart

variable [A.Tensor] {B D E : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}
  {j : D.fiber ⟶ₒ E.fiber} {i : E.fiber ⟶ₒ B.fiber}
  {v : A.Place} {P : A.Point}

theorem AC.Place.Regular.comp_iff_of_injective
    (hj : v.Regular D E j) (hi : ∀ t, Injective (v.rhom t D E j)) :
    v.Regular B E (j ∘ₒ f) ↔ v.Regular B D f :=
  ⟨fun h t => (hj.sync t).cancel_injective (hi t) (h.sync t), hj.comp⟩

theorem AC.Place.Regular.comp_iff_of_surjective
    (hi : v.Regular E B i) (hs : ∀ t, Surjective (v.rhom t E B i)) :
    v.Regular E D (f ∘ₒ i) ↔ v.Regular B D f :=
  ⟨fun h t => (hi.sync t).cancel_surjective (hs t) (h.sync t), fun hf => hf.comp hi⟩

theorem AC.Point.Regular.comp_iff_of_injective
    (hj : P.Regular D E j) (hi : Injective (P.rhom D E j)) :
    P.Regular B E (j ∘ₒ f) ↔ P.Regular B D f :=
  ⟨fun h => hj.sync.cancel_injective hi h.sync, hj.comp⟩

theorem AC.Point.Regular.comp_iff_of_surjective
    (hi : P.Regular E B i) (hs : Surjective (P.rhom E B i)) :
    P.Regular E D (f ∘ₒ i) ↔ P.Regular B D f :=
  ⟨fun h => hi.sync.cancel_surjective hs h.sync, fun hf => hf.comp hi⟩

namespace Label.Intertwines

variable {α : Type*} [MeasurableSpace α]
  {x : Label B.Cut α} {y : Label D.Cut α} (h : x.Intertwines f y)
include h

theorem atPoint_of_injective (hf : P.Regular B D f)
    (hi : Injective (P.rhom B D f)) (hy : y.AtPoint P D) :
    x.AtPoint P B := by
  refine atPoint_iff_regular.mpr fun s => (hf.comp_iff_of_injective hi).mp ?_
  rw [h.square]
  exact (hy.regular s).comp hf

theorem atPoint_of_surjective (hf : P.Regular B D f)
    (hs : Surjective (P.rhom B D f)) (hx : x.AtPoint P B) :
    y.AtPoint P D := by
  refine atPoint_iff_regular.mpr fun s => (hf.comp_iff_of_surjective hs).mp ?_
  rw [← h.square]
  exact hf.comp (hx.regular s)

theorem specializes_of_injective (hf : v.Regular B D f)
    (hi : ∀ t, Injective (v.rhom t B D f)) (hy : y.Specializes v D) :
    x.Specializes v B := by
  refine specializes_iff_regular.mpr fun s => (hf.comp_iff_of_injective hi).mp ?_
  rw [h.square]
  exact (hy.regular s).comp hf

theorem specializes_of_surjective (hf : v.Regular B D f)
    (hs : ∀ t, Surjective (v.rhom t B D f)) (hx : x.Specializes v B) :
    y.Specializes v D := by
  refine specializes_iff_regular.mpr fun s => (hf.comp_iff_of_surjective hs).mp ?_
  rw [← h.square]
  exact hf.comp (hx.regular s)

end Label.Intertwines
end OAI.NumberTheory.BSD
