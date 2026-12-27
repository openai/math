module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace Sch

variable {R : Type} [CommRing R]

/-- Point functor over X. Identity and composition are automatic
under the relative representability condition. -/
structure RelFun (X : Sch R) where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  map {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f → pt g
  proj {S : Type} [CommRing S] {f : R →+* S} : pt f → X.pt f
  naturality {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x : pt f) :
    proj (map i h x) = X.map i h (proj x)

namespace RelFun

variable {X : Sch R} (F : X.RelFun)
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
  {f : R →+* S} {a : S →+* T} {b : S →+* U}

abbrev fiberPt (x : X.pt f) (a : S →+* T) :=
  { y : F.pt (a.comp f) // F.proj y = X.map a rfl x }

def fiberMap (x : X.pt f) (i : T →+* U) (h : i.comp a = b) (y : F.fiberPt x a) :
    F.fiberPt x b :=
  ⟨F.map i (right_whisker f h) y, by
    subst b; rw [F.naturality, y.2, X.map_map]⟩

/-- Representable after pullback to each affine test scheme. -/
def Representable : Prop :=
  ∀ {S : Type} [CommRing S] {f : R →+* S} (x : X.pt f),
    Nonempty (SchemeModel (fun a => F.fiberPt x a) (fun i h => F.fiberMap x i h))

def overSelf (y : F.pt f) : F.fiberPt (F.proj y) (.id S) :=
  ⟨y, (X.map_id _).symm⟩

namespace Representable

variable {F} (h : F.Representable)

@[instance_reducible] def fiber (x : X.pt f) : Sch S where
  pt := F.fiberPt x
  map := F.fiberMap x
  representable := h x

include h

lemma map_id (y : F.pt f) : F.map (.id S) (g := f) rfl y = y :=
  congrArg Subtype.val ((h.fiber _).map_id (F.overSelf y))

lemma map_map {g : R →+* T} {k : R →+* U}
    (i : S →+* T) (hi : i.comp f = g) (j : T →+* U) (hj : j.comp g = k) (y : F.pt f) :
    F.map j hj (F.map i hi y) = F.map (j.comp i) (ringHom_triangle hi hj) y := by
  subst g k
  exact congrArg Subtype.val ((h.fiber _).map_map i (g := i) rfl j rfl (F.overSelf y))

end Representable
end RelFun
end Sch

namespace SchemeModel

variable {R : Type} [CommRing R]
  {pt : ∀ {S : Type} [CommRing S], (R →+* S) → Type}
  {map : ∀ {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T}, (i : S →+* T) → i.comp f = g → pt f → pt g}

theorem of_equiv (X : Sch R)
    (e : ∀ {S : Type} [CommRing S] (f : R →+* S), pt f ≃ X.pt f)
    (he : ∀ {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x : pt f),
      e g (map i h x) = X.map i h (e f x)) :
    Nonempty (SchemeModel (@pt) (@map)) :=
  ⟨{ obj := X.scheme
     equiv := fun f => (e f).trans (X.model.equiv f)
     naturality := by intros; rw [Equiv.trans_apply, Equiv.trans_apply, he, X.model.naturality] }⟩

theorem of_bijective (X : Sch R)
    (e : ∀ {S : Type} [CommRing S] (f : R →+* S), pt f → X.pt f)
    (he : ∀ {S T : Type} [CommRing S] [CommRing T]
      {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (x : pt f),
      e g (map i h x) = X.map i h (e f x))
    (bij : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Bijective (e f)) :
    Nonempty (SchemeModel (@pt) (@map)) :=
  of_equiv X (fun f => Equiv.ofBijective _ (bij f)) he

end SchemeModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
