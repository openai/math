module
public import OAI.NumberTheory.EllipticRank.HX.Little

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Little

variable {D : Scale}

/-- Tight cuts, with operations, enumeration, and length. Enumeration only
needs to cover tight cuts, output needn't be tight. -/
structure Plate (h : D ≤ G) (X : C.Obj) where
  Tight {A : Little.Wire D} : (on h X A).Sub → Prop
  length {A : Little.Wire D} : (on h X A).Sub → D.R

  tight_bot (A) : Tight (A := A) ⊥
  tight_top (A) : Tight (A := A) ⊤
  tight_inf {A} {U V : (on h X A).Sub} : Tight U → Tight V → Tight (U ⊓ V)
  tight_sup {A} {U V : (on h X A).Sub} : Tight U → Tight V → Tight (U ⊔ V)
  tight_image {A B} (f : Little.Arr A B) {U} : Tight U → Tight ((run h X f).image U)
  tight_preimage {A B} (f : Little.Arr A B) {V} : Tight V → Tight ((run h X f).preimage V)
  tight_pi {I : NSA.Obj.{0}} [D.Small I] [G.Small I] {W : I → Little.Wire D}
    (hw : Legal W) {U : ∀ i, (on h X (W i)).Sub} (hu : Legal U) (t : ∀ i, Tight (U i)) :
    Tight ((onPi h X W hw).hom.preimage (.pi U))

  legal_length : Legal (fun A U (_ : Tight U) => @length A U)
  length_bot (A) : @length A ⊥ = 0
  length_mono {A} {U V : (on h X A).Sub} :
    Tight U → Tight V → U ≤ V → length U ≤ length V
  length_modular {A} {U V : (on h X A).Sub} :
    Tight U → Tight V → length (U ⊓ V) + length (U ⊔ V) = length U + length V
  length_split {A B} (f : Little.Arr A B) {U} (t : Tight U) :
    length (U ⊓ (run h X f).ker) + length ((run h X f).image U) = length U

  /-- Taking format after FQ.Mill. -/
  browse (n : ℕ) (A : Little.Wire D) : ℕˢ → (on h X A).Sub
  legal_browse (n : ℕ) : Legal (browse n)
  enum_all {P : Probe} {A : P → Little.Wire D} (ha : Legal A)
    {U : ∀ p, (on h X (A p)).Sub} (hu : Legal U) (t : ∀ p, Tight (U p)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : P ⟶ᵢ ℕˢ, ∀ p, browse n (A p) (i p) = U p

namespace Plate
attribute [legal] legal_browse

variable {h : D ≤ G} {X : C.Obj}

/-- HX realization of a Plate. Zones arise from tight cuts with dimension given
  by length (so identifies cuts when each agrees in length with their meet).
  Surjectivity includes families over probes. -/
structure Strict (p : Plate h X) where
  K : HX D (Little.sig D)
  pass {A : Little.Wire D} : (on h X A).Sub → K.Zone A
  legal_pass : Legal (fun A U (_ : p.Tight U) => @pass A U)
  dim_pass {A} {U : (on h X A).Sub} (t : p.Tight U) :
    (pass U).dim = p.length U
  pass_inf {A} {U V : (on h X A).Sub} (t : p.Tight U) (v : p.Tight V) :
    pass (U ⊓ V) = pass U ⊓ pass V
  pass_image {A B} (f : Little.Arr A B) {U} (t : p.Tight U) :
    pass ((run h X f).image U) = (pass U).image f
  onto {P : Probe} {A : P → Little.Wire D} (ha : Legal A)
    {V : ∀ p, K.Zone (A p)} (hv : Legal V) :
    ∃ U : ∀ i, (on h X (A i)).Sub, Legal U ∧ (∀ i, p.Tight (U i)) ∧ ∀ i, pass (U i) = V i

/-- Target, for every plate. -/
def Theorem : Prop :=
  ∀ {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
    (p : Plate h X), Nonempty p.Strict

end Plate
end OAI.NumberTheory.RankCircuits.HX
