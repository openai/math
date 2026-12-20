module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.ConnectedComponents.Neutral
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Limits
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.NumberTheory.Transcendence.AGp.GaloisDescent

/-!
# Fiberwise identity component

For smooth groups satisfying the same finiteness condition.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G : AGp S}

structure Core (G : AGp S) where
  C : AGp S
  i : C ⟶ G
  imm : IsOpenImmersion i.alg.hom
  range : Set.range i.alg.hom = SFT.neutral G.zeroHom
  good : C.Good

attribute [instance] Core.imm

private lemma range_sub {X : SFT S} [Smooth X.π] [GeometricallyConnected X.π]
    (z : SFT.base S ⟶ X)
    (f : X ⟶ G.alg) [IsOpenImmersion f.hom] (r : Set.range f.hom = SFT.neutral G.zeroHom)
    {R : Type} [CommRing R] {s : S.pt R} (x y : X.pt s) :
    ∃ w : X.pt s, G.run f w = G.run f x - G.run f y := by
  let d : X.prod X ⟶ G.alg :=
    G.ofPt (fun p => G.run f ((SFT.fst _ _).pt p) - G.run f ((SFT.snd _ _).pt p)) (by
      intros; simp)
  have pd : SFT.pair z z ≫ d = G.zeroHom := by
    apply G.run_ext
    intros; simp [d]
  have : GeometricallyConnected (X.prod X).π := by
    have : GeometricallyConnected (SFT.fst X X).hom :=
      MorphismProperty.of_isPullback (SFT.prod_pb X X).flip inferInstance
    rw [← (SFT.fst X X).over]
    exact GeometricallyConnected.comp _ _
  obtain ⟨g,hg⟩ := SFT.Hom.exists_lift_open (j := f) d
    ((SFT.range_neutral G.zeroHom _ d pd).trans_eq r.symm)
  exact ⟨g.pt (SFT.pairPt x y), by rw [← run_comp, hg]; simp [d]⟩

set_option maxHeartbeats 600000 in
theorem exists_core [Smooth G.alg.π] [IsNoetherian S] (h : G.alg.NearlyConnected) :
    Nonempty (Core G) := by
  obtain ⟨X,i,z,hi,r,_,sm,hg⟩ := SFT.exists_neutral G.zeroHom h
  let D {R : Type} [CommRing R] (s : S.pt R) : AddSubgroup (G.pt s) :=
    .ofSub (Set.range (G.run i)) ⟨_,z.pt (SFT.basePt s), rfl⟩ <| by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [← sub_eq_add_neg]
      exact range_sub z i r x y
  have hinj {R : Type} [CommRing R] (s : S.pt R) :
      Function.Injective (G.run (s := s) i) :=
    fun _ _ h => Subtype.ext (i.hom.pt_injective (congrArg pt.val h))
  let P : Presentation X := {
    fiber := fun s => D s
    grp := fun _ => inferInstance
    coord := fun s => Equiv.ofInjective _ (hinj s)
    act := fun {R R' _ _ s s'} φ w => ((G.map φ w).comp (D s).subtype).codRestrict (D s') (by
      rintro ⟨_,x,rfl⟩; exact ⟨_,run_transferPt i φ w x⟩)
    naturality := fun φ w x => Subtype.ext (run_transferPt i φ w x) }
  let K := P.obj
  have add : K.IsAdditive G i := by
    intro R _ s x y
    exact congrArg (fun t : D s => t.val) (map_add (P.equiv s) x y)
  let j := K.ofAlg G i add
  have hj : j.alg = i := ofAlg_alg (G := K) (H := G) i @add
  refine ⟨⟨K, j, ?_, ?_, sm, hg⟩⟩
  · exact (congrArg (fun a : K.alg ⟶ G.alg => IsOpenImmersion a.hom) hj).mpr hi
  · exact (congrArg
      (fun a : K.alg ⟶ G.alg => Set.range a.hom = SFT.neutral G.zeroHom) hj).mpr r

lemma Core.factor (C : Core G) {H : AGp S} (h : H.Good) (f : H ⟶ G) :
    ∃ g, g ≫ C.i = f := by
  have := h.geo
  obtain ⟨g,hg⟩ := SFT.Hom.exists_lift_open f.alg
    ((SFT.range_neutral _ _ _ (comm_alg_zeroHom f)).trans_eq C.range.symm)
  have a : H.IsAdditive C.C g := IsAdditive.of_comp g _ (alg_isAdditive C.i)
    (by rw [hg]; exact alg_isAdditive f)
  exact ⟨H.ofAlg C.C g @a, alg_injective (by rwa [comp_alg, ofAlg_alg])⟩

instance (C : Core G) : Mono C.i := by
  have : Mono C.i.alg := (SFT.forget S).mono_of_mono_map
    (inferInstanceAs (Mono C.i.alg.hom))
  exact mono_of_mono_alg C.i

lemma Core.lift_cart (C : Core G) {T : Scheme.{0}} {u : T ⟶ S} {H : AGp T}
    (a : Cart u H G) (h : H.Good) :
    ∃ b : Cart u H C.C, b.Comm a (𝟙 _) C.i := by
  have := h.geo
  let j := IsOpenImmersion.lift C.i.alg.hom a.alg.hom
    ((SFT.maps_neutral _ _ _ _ a.alg.over a.comm_zeroHom.eq).trans_eq C.range.symm)
  have e : j ≫ C.i.alg.hom = a.alg.hom := IsOpenImmersion.lift_fac ..
  have sq : IsPullback j (𝟙 _) C.i.alg.hom a.alg.hom :=
    .of_vert_isIso_mono ⟨by rw [e, Category.id_comp]⟩
  let c : SFT.Cart u H.alg C.C.alg :=
    ⟨j, by simpa using sq.paste_vert a.alg.pb⟩
  refine ⟨⟨c,?_⟩, ?_⟩
  · intro R _ s t hu x y
    have hp (z : H.pt s) : C.i.pt t (H.cartRaw C.C c hu z) = a.pt hu z := by
      apply pt.ext
      rw [← alg_val, cartRaw_val, ← Scheme.pt.pt_comp,
        show c.hom ≫ _ = _ from e]
      rfl
    exact pt_injective C.i t (by rw [hp,map_add,map_add,hp,hp])
  · change _ ≫ a.alg.hom = j ≫ C.i.alg.hom
    rw [e,id_alg,SFT.id_hom,Category.id_comp]

end OAI.NumberTheory.Transcendence.AGp
