module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLiftImpl

/-!
# Infinitesimal lifting for smooth morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits AlgebraicGeometry

namespace BSD.Common

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace Arch

section

variable {A B C : CommRingCat.{0}} (i : B ⟶ C)
  (hi : Function.Surjective i.hom)
  (hn : IsNilpotent (RingHom.ker i.hom))

include hi hn

variable {X Y : Scheme.{0}}

lemma smoothLiftSection (p : X ⟶ Spec B) [Smooth p]
    (x : Spec C ⟶ X) (h : x ≫ p = Spec.map i) :
    ∃ z : Spec B ⟶ X, Spec.map i ≫ z = x ∧ z ≫ p = 𝟙 _ := by
  exact Impl.smoothLiftSection i hi hn p x h

lemma smoothLift (p : X ⟶ Y) [Smooth p]
    (x : Spec C ⟶ X) (y : Spec B ⟶ Y) (h : x ≫ p = Spec.map i ≫ y) :
    ∃ z : Spec B ⟶ X, Spec.map i ≫ z = x ∧ z ≫ p = y := by
  obtain ⟨z, hz, hy⟩ := smoothLiftSection i hi hn (pullback.snd p y)
    (pullback.lift _ _ h) (pullback.lift_snd _ _ _)
  refine ⟨z ≫ pullback.fst p y, ?_, ?_⟩
  · rw [← Category.assoc, hz, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp]

end

end Arch

namespace Sch

variable {X Y : Sch R} {f : R →+* S} {g : R →+* T}

lemma exists_lift (u : X ⟶ Y) [Smooth u.scheme.left]
    (i : S →+* T) (e : i.comp f = g)
    (hi : Function.Surjective i) (hn : IsNilpotent (RingHom.ker i))
    (x : X.pt g) (y : Y.pt f) (h : u.app g x = Y.map i e y) :
    ∃ z : X.pt f, X.map i e z = x ∧ u.app f z = y := by
  have hh := scheme_app u g x
  rw [h, Y.model.naturality] at hh
  obtain ⟨z, hz, hy⟩ := Arch.smoothLift (CommRingCat.ofHom i) hi hn u.scheme.left
    (X.model.equiv g x).left (Y.model.equiv f y).left (congrArg (fun t => t.left) hh)
  let z' : spOver f ⟶ X.scheme := Over.homMk z (by
    change @CategoryStruct.comp Scheme _ (Spec (CommRingCat.of S)) _ _ z X.scheme.hom = _
    rw [← Over.w u.scheme, ← Category.assoc, hy]
    exact Over.w (Y.model.equiv f y))
  refine ⟨(X.model.equiv f).symm z', (X.model.equiv g).injective ?_, (Y.model.equiv f).injective ?_⟩
  · rw [X.model.naturality, Equiv.apply_symm_apply]
    ext1
    exact hz
  · rw [← scheme_app, Equiv.apply_symm_apply]
    ext1
    exact hy

lemma surjective_map_nilpotent (X : Sch R) [Smooth X.scheme.hom]
    (i : S →+* T) (e : i.comp f = g)
    (hi : Function.Surjective i) (hn : IsNilpotent (RingHom.ker i)) :
    Function.Surjective (X.map i e) := by
  intro x
  obtain ⟨z, hz, hy⟩ := Arch.smoothLift (CommRingCat.ofHom i) hi hn X.scheme.hom
    (X.model.equiv g x).left (spMap f)
    ((Over.w (X.model.equiv g x)).trans (Over.w (spOverMap i e)).symm)
  let z' : spOver f ⟶ X.scheme := Over.homMk z hy
  refine ⟨(X.model.equiv f).symm z', (X.model.equiv g).injective ?_⟩
  rw [X.model.naturality, Equiv.apply_symm_apply]
  ext1
  exact hz

end Sch

namespace GS

variable {G H : GS R} {f : R →+* S} {g : R →+* T}

lemma exists_lift (u : G ⟶ H) [hu : Smooth u.scheme.left]
    (i : S →+* T) (e : i.comp f = g)
    (hi : Function.Surjective i) (hn : IsNilpotent (RingHom.ker i))
    (x : G.pt g) (y : H.pt f) (h : u.app g x = H.map i e y) :
    ∃ z : G.pt f, G.map i e z = x ∧ u.app f z = y :=
  have : Smooth u.space.scheme.left := hu
  Sch.exists_lift u.space i e hi hn x y h

lemma surjective_map_nilpotent (G : GS R) [G.IsSmooth]
    (i : S →+* T) (e : i.comp f = g)
    (hi : Function.Surjective i) (hn : IsNilpotent (RingHom.ker i)) :
    Function.Surjective (G.map i e) :=
  have : Smooth G.space.scheme.hom := inferInstanceAs (Smooth G.scheme.hom)
  Sch.surjective_map_nilpotent G.space i e hi hn

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
