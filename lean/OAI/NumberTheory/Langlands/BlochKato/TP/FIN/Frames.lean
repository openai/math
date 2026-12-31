module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Stile
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Setup

/-!# Column frames

For fast elaboration, prefer stating Frames between morphisms, instead
of applying the frame equation. Reduces cost of comparisons through L.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

variable {R : Type} [Ring R]

section

variable {X : Type} [AddCommGroup X] [Module R X]
    {Y : Type} [AddCommGroup Y] [Module R Y]
    {Z : Type} [AddCommGroup Z] [Module R Z]
    {U : Type} [AddCommGroup U] [Module R U]
    {V : Type} [AddCommGroup V] [Module R V]
    {W : Type} [AddCommGroup W] [Module R W]

def Frames (i : X ≃ₗ[R] U) (j : Y ≃ₗ[R] V) (f : X →ₗ[R] Y) (g : U →ₗ[R] V) : Prop :=
  ∀ x, j (f x) = g (i x)

def framed (i : X ≃ₗ[R] U) (j : Y ≃ₗ[R] V) (f : X →ₗ[R] Y) :=
  j.toLinearMap ∘ₗ f ∘ₗ i.symm.toLinearMap

lemma frames (i : X ≃ₗ[R] U) (j : Y ≃ₗ[R] V) (f : X →ₗ[R] Y) :
    Frames i j f (framed i j f) := by
  intro x
  simp [framed]

namespace Frames
variable {i : X ≃ₗ[R] U} {j : Y ≃ₗ[R] V} {k : Z ≃ₗ[R] W}
 {f : X →ₗ[R] Y} {g : U →ₗ[R] V}

lemma comp {p q} (b : Frames j k p q) (a : Frames i j f g) :
    Frames i k (p ∘ₗ f) (q ∘ₗ g) := by
  intro x
  rw [LinearMap.comp_apply, b (f x), a x]
  rfl


lemma map_range (a : Frames i j f g) :
    (LinearMap.range f).map j.toLinearMap = LinearMap.range g := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(a x).symm⟩
  · rintro ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := i.surjective u
    exact ⟨_,⟨_,rfl⟩,a x⟩

lemma range (a : Frames i j f g) (y) :
    y ∈ LinearMap.range f ↔ j y ∈ LinearMap.range g := by
  rw [← a.map_range]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨x,hx,e⟩
  have eq : x = y := j.injective e
  exact eq ▸ hx

lemma sup {p q} (a : Frames i j f g) (b : Frames k j p q) (y) :
    y ∈ LinearMap.range f ⊔ LinearMap.range p ↔
      j y ∈ LinearMap.range g ⊔ LinearMap.range q := by
  rw [← a.map_range, ← b.map_range, ← Submodule.map_sup]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨x,hx,e⟩
  have eq : x = y := j.injective e
  exact eq ▸ hx

lemma echoes {z z' w w'} (a : Frames i j f g) (b : Frames i i z z') (c : Frames j j w w')
    (h : Echoes z' w' g) : Echoes z w f := by
  intro x
  apply j.injective
  rw [a (z x), b x,c (f x), a x, h (i x)]

lemma gain {p : ℕ} {A : Gauge R p X} {B : Gauge R p Y}
    {C : Gauge R p U} {D : Gauge R p V}
    (a : Frames i j f g) (u : A.IsoBall C i.toLinearMap) (v : B.IsoBall D j.toLinearMap)

    (h : C.Gain D 0 g) : A.Gain B 0 f := by
  intro x hx
  apply (v.ball _).mp
  change j (f x) ∈ _
  rw [a x]
  exact h ((u x).mpr hx)

end Frames

lemma Echoes.comp {z : Module.End R X} {w : Module.End R Y} {v : Module.End R Z} {f g}
    (b : Echoes w v g) (a : Echoes z w f) :
    Echoes z v (g ∘ₗ f) := by
  intro x
  rw [LinearMap.comp_apply,a x,b (f x)]
  rfl

end

open Lab
open scoped LiftChain

namespace Ears

variable {I : Type} [Fintype I] {X Y U V : LiftChain R}
  {r : Ears I X U} {s : Ears I Y V} {f : X ⟶l Y}

lemma frames_across (g : U ⟶l V)
    (e : ∀ i, (s.read i).comp f = g.comp (r.read i)) (p : ℕ) :
    Frames (r.ear p) (s.ear p) (port p f) (across (port p g)) := by
  intro x
  funext i
  change _ = port p g (r.ear p x i)
  rw [ear_apply,ear_apply]
  exact port_square p (e i) x

lemma frames_play {M} (h : r.Plays s f M) (p : ℕ) :
    Frames (r.ear p) (s.ear p) (port p f) (duct p M) :=
  plays_down r s p h


lemma frames_glide {w : Ears I Y U} {A : Type} [CommRing A]
    {φ : A →+* (U ⟶l U)} {M}
    (h : r.Glide w φ f M) (p : ℕ) :
    Frames (r.ear p) (w.ear p) (port p f) (via ((pole p U).comp φ) M) :=
  glide_down r p w φ h

lemma framed_echoes {a b} (h : r.Follows s f a b) (p : ℕ) :
    Echoes (across (port p a)) (across (port p b))
      (framed (r.ear p) (s.ear p) (port p f)) := by
  intro x
  exact follows_down r s p h
    (x := (r.ear p).symm x) (y := (r.ear p).symm _)
    (by rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply])

end Ears

open Studio
namespace Frames

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] {W : Warp R D}
  {p : ℕ}
  {X : Type} [AddCommGroup X] [Module R X]
    {Y : Type} [AddCommGroup Y] [Module R Y]
    {Z : Type} [AddCommGroup Z] [Module R Z]

lemma lane {i j k L M N d e s} (a : ∀ m, (W.F m).CapTo i L d j M e)
    (b : ∀ m, (W.F m).CapTo j M e k N s) {U : LiftChain R}
    {f : W.cap k N s ⟶l U}
    {x : node p (W.cap i L d) ≃ₗ[R] X} {y : node p (W.cap k N s) ≃ₗ[R] Y}
    {z : node p U ≃ₗ[R] Z} {g h}
    (right : Frames y z (port p f) h)
    (left : Frames x y (port p (W.capMap fun m => (a m).trans (b m))) g) :
    Frames x z (port p (f.comp (W.capMap b)) ∘ₗ port p (W.capMap a)) (h ∘ₗ g) := by
  have q : (W.capMap b).comp (W.capMap a) =
      W.capMap fun m => (a m).trans (b m) := by
    ext m t
    exact (a m).map_trans (b m) t
  rw [port_comp,LinearMap.comp_assoc,←port_comp,q]
  exact right.comp left

lemma compound {U V T : LiftChain R}
    {x : node p U ≃ₗ[R] X} {y : node p V ≃ₗ[R] Y} {z : node p T ≃ₗ[R] Z}
    {f g h k} (right : Frames y z (port p h) k) (left : Frames x y (port p f) g) :
    Frames x z (port p (h.comp f)) (k ∘ₗ g) := by
  rw [port_comp]
  exact right.comp left

end Frames


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
