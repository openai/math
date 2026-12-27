module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy

/-!
# Evaluation of cover-net representatives

A `Vet` is a point over the given point.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {P : Canopy B X} {Q : Canopy B X'}
variable {f : X ⟶ X'} {x : B.pt X} {x' : B.pt X'}
variable {A : Type} [CommRing A]

@[ext]
structure Vet (P : Canopy B X) (x : B.pt X) where
  v : B.pt P.Y
  eqn : P.map v = x

instance : Nonempty (Vet P x) :=
  let ⟨v,h⟩ := P.surj x
  ⟨⟨v,h⟩⟩

namespace Vet

lemma pair_ok (v w : Vet P x) : P.map v.v = P.map w.v :=
  v.eqn.trans w.eqn.symm

def sendTo (l : P.Lift Q f) (h : B.map f x = x') (v : Vet P x) : Vet Q x' where
  v := l.g v.v
  eqn := by rw [l.w, v.eqn, h]

abbrev send (l : P.Lift Q f) (v : Vet P x) : Vet Q (B.map f x) :=
  v.sendTo l rfl

def sprig (v : Vet Q x') (h : B.map f x = x') : Vet (Q.base f) x where
  v := (Q.pb f).lift v.v x (v.eqn.trans h.symm)
  eqn := (Q.pb f).lift_snd ..

lemma up_sprig (v : Vet Q x') (h : B.map f x = x') :
    (Q.up f).g (v.sprig h).v = v.v :=
  (Q.pb f).lift_fst v.v x (v.eqn.trans h.symm)

def pair (v w : Vet P x) : Tuple P.map 1 := .pair v.v w.v (v.pair_ok w)

def triple (v w u : Vet P x) : Tuple P.map 2 := .triple _ _ _ (v.pair_ok w) (w.pair_ok u)

def tri (v w u : Vet P x) : Tuple P.map 2 :=
  Arrayed.over x ![⟨_,v.eqn⟩,⟨_,w.eqn⟩,⟨_,u.eqn⟩]

lemma triple_eq (v w u : Vet P x) : v.triple w u = v.tri w u :=
  Tuple.triple_eq rfl rfl rfl

lemma sprig_tri (v w u : Vet Q x') (e : B.map f x = x') :
    (Q.pb f).sprig (v.tri w u) x e =
      (v.sprig e).triple (w.sprig e) (u.sprig e) :=
  (Tuple.triple_eq rfl rfl rfl).symm

/-! ### Evaluation of Net cochains -/

def V₂ (a : P.net A) (v w u : Vet P x) : A :=
  Net.val a 2 (v.triple w u)

def V₁ (a : P.net A) (v w : Vet P x) : A :=
  Net.val a 1 (v.pair w)

lemma V₂_d (a : P.net A) (v w u : Vet P x) :
    v.V₂ ((P.net A).d a) w u = w.V₁ a u - v.V₁ a u + v.V₁ a w := by
  rw [V₂, Net.val_d_delta, Net.delta_one_two]
  rfl

section Trace

/-- A labeling of a fiber by some I. -/
structure Labels {I : Type} (B : Vista k) (f : X ⟶ X') (x' : B.pt X') (y : I → B.pt X) : Prop where
  inj : Injective y
  all : ∀ x, B.map f x = x' ↔ ∃ i, y i = x

variable {I : Type} {y : I → B.pt X} (hy : Labels B f x' y)

include hy
lemma Labels.eqn (i : I) : B.map f (y i) = x' := (hy.all _).mpr ⟨_,rfl⟩

lemma Labels.bijective : Bijective (fun i => (⟨y i, hy.eqn i⟩ : B.map f ⁻¹' {x'})) := by
  refine ⟨fun _ _ e => hy.inj (congrArg Subtype.val e), ?_⟩
  rintro ⟨x,h⟩
  obtain ⟨i,rfl⟩ := (hy.all _).mp h
  exact ⟨_,rfl⟩

variable (hf : f.IsEtCover)

include hf in
lemma Labels.finite : Finite I :=
  have : Finite (B.map f ⁻¹' {x'}) := ((hf.top B.emb).finite x').to_subtype
  Finite.of_injective _ hy.bijective.injective

lemma V₂_trace (a : (Q.base f).net A) (v w u : Vet Q x') :
    v.V₂ (Q.trace hf A a) w u =
      ∑ᶠ i, (v.sprig (hy.eqn i)).V₂ a (w.sprig (hy.eqn i)) (u.sprig (hy.eqn i)) := by
  rw [V₂, triple_eq, Canopy.trace, Net.val_trace]
  symm
  exact finsum_eq_of_bijective _ hy.bijective (fun i =>
    (congrArg _ (sprig_tri v w u (hy.eqn i))).symm)

end Trace

lemma V₁_trace (hf : f.IsEtCover) (a : (Q.base f).net A) (v w : Vet Q x') :
    v.V₁ (Q.trace hf A a) w =
      ∑ᶠ i : B.map f ⁻¹' {x'}, (v.sprig i.prop).V₁ a (w.sprig i.prop) := by
  let t : Tuple Q.map 1 := Arrayed.over x' ![⟨_,v.eqn⟩,⟨_,w.eqn⟩]
  rw [V₁, show v.pair w = t from Tuple.pair_eq rfl rfl, Canopy.trace, Net.val_trace]
  refine finsum_congr fun i => ?_
  rw [V₁]
  exact (congrArg _ (Tuple.pair_eq rfl rfl)).symm

lemma ext_V₁ (a a' : P.net A) (ha : (P.net A).Deg 1 a) (ha' : (P.net A).Deg 1 a')
    (h : ∀ (x : B.pt X) (v w : Vet P x), v.V₁ a w = v.V₁ a' w) :
    a = a' := by
  apply Net.ext_deg 1 ha ha'
  intro t
  have e := h t.x ⟨_, t.w 0⟩ ⟨_, t.w 1⟩
  unfold V₁ pair at e
  rwa [Tuple.pair_eq (t := t) rfl rfl] at e

end Vet
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
