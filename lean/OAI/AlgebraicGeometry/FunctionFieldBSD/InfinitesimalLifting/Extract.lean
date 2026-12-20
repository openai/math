module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Cube
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.JacIso

/-! # A flat graph lift is the graph of a lifted morphism. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Cb SFT

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}
    {X : SchFT S} {Y : SchFT R}

/-- Smoothness and properness for a closed subscheme lifting a smooth scheme. -/
lemma smoothProper [IsNoetherianRing R] {U : SchFT R}
    [IsProper Y.π] [Flat U.π] [Smooth X.π]
    (hp : Jac p) (f : U ⟶ Y) [IsClosedImmersion f.hom]
    (c : Cart (Sp.map p) X U) : Smooth U.π ∧ IsProper U.π := by
  have : IsProper U.π := by rw [← f.over]; infer_instance
  exact ⟨hp.smooth c.pb,inferInstance⟩

namespace Cb

lemma extract [IsNoetherianRing R] [Smooth Y.π] [IsProper Y.π]
    (hp : Jac p) (c : Cart (Sp.map p) X Y) (m : sq X ⟶ X)
    {U : SchFT R} [Flat U.π] (i : U ⟶ cube Y) [IsClosedImmersion i.hom]
    (a : Cart (Sp.map p) (sq X) U) (e : a.hom ≫ i.hom = graph c.over m) :
    ∃ (n : sq Y ⟶ Y) (r : U ≅ sq Y),
      (c.prod c).Comm c m n ∧ i = r.hom ≫ pair (𝟙 _) n := by
  have : Smooth X.π :=
    MorphismProperty.of_isPullback (P := @Smooth) c.pb inferInstance
  obtain ⟨sm,pr⟩ := smoothProper hp i a
  let f := i ≫ fst _ _
  have ef : a.hom ≫ f.hom = (c.prod c).hom := by
    rw [comp_hom, ← Category.assoc, e, graph_fst, square_cart]
  have := hp.isoId f a (c.prod c) ef
  let n := inv f ≫ i ≫ snd _ _
  have en : f ≫ n = i ≫ snd _ _ := IsIso.hom_inv_id_assoc ..
  refine ⟨n, asIso f, ?_, ?_⟩
  · unfold Cart.Comm
    rw [← ef, Category.assoc, ← comp_hom, en, comp_hom, ← Category.assoc, e, graph_snd]
  · exact prod_ext (by simp [f]) (by simp [en])

lemma lift_m [IsNoetherianRing R] [Smooth Y.π] [IsProper Y.π]
    (hp : Jac p) (c : Cart (Sp.map p) X Y) (m : sq X ⟶ X)
    (h : Liftable p (graph c.over m)) :
    ∃ n, (c.prod c).Comm c m n := by
  obtain ⟨U,i,a,e,hi,fl⟩ := h
  obtain ⟨n,_,hn,_⟩ := extract hp c m i a e
  exact ⟨n,hn⟩

end Cb

section

variable {V W U : Scheme.{0}} {f : V ⟶ W} {g : W ⟶ U} {h : V ⟶ U}
    {P P' : SFT V} {Q Q' : SFT W} {T T' : SFT U}

lemma factorCart (e : f ≫ g = h) (c : Cart h P T) (b : Cart g Q T) :
    ∃ a : Cart f P Q, a.hom ≫ b.hom = c.hom := by
  subst h
  exact ⟨⟨_, c.pb.of_right' b.pb⟩, b.pb.lift_fst ..⟩

lemma compProd {a : Cart f P Q} {b : Cart g Q T} {c : Cart h P T}
    {a' : Cart f P' Q'} {b' : Cart g Q' T'} {c' : Cart h P' T'}
    (e : a.hom ≫ b.hom = c.hom) (e' : a'.hom ≫ b'.hom = c'.hom) :
    (a.prod a').hom ≫ (b.prod b').hom = (c.prod c').hom :=
  (prod_pb _ _).hom_ext (by simp [e]) (by simp [e'])

lemma liftAcrossIso [IsIso f]
    (a : Cart f P Q) (a' : Cart f P' Q') (m : P ⟶ P') : ∃ n, a.Comm a' m n := by
  refine ⟨⟨inv a.hom ≫ m.hom ≫ a'.hom, ?_⟩, (IsIso.hom_inv_id_assoc ..).symm⟩
  rw [← cancel_epi a.hom]
  simp

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
