module

public import OAI.NumberTheory.EffectiveVojta.Transfer.StandardNumberField
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Operations

/-!
# Arithmetic in a many-sorted model: raw operations

Fix context-indexed number fields `K`, in the sense that `K c` is a
number field for each standard context `c`. In a model we have copies
of the number field and the places as `M.ty K`, `M.Place K`. We also have
a copy `M.Cost K` of the type of finitely supported functions on places,
internal real-valued.

These sorts have the evident operations; below we define them with the
model's primitives, stating no laws. For the theory see
`OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open Transfer

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)]

/-- To discuss field embeddings, we require there to be at least one in
each context. -/
class Embeds : Prop where
  nonempty : ∀ c, Nonempty (K c →+* L c)

instance : Embeds Fam.rat K where
  nonempty c := ⟨Rat.castHom (K c)⟩

namespace Fam

-- Hide the projection on K.tag in discrimination keys (for matching
-- instances/lemmas correct for arbitrary K against specific families),
-- while still using abbrev for the families below so that e.g.
-- K.cost c is reducibly RealWorld.Cost (K c).
def placeTag (K : Fam C) := Tag.join (tag% "NF.place") K.tag
def costTag (K : Fam C) := Tag.join (tag% "NF.cost") K.tag
def homTag (K L : Fam C) := Tag.join (tag% "NF.hom") (.join K.tag L.tag)

abbrev place : Fam C where
  tag := placeTag K
  ty c := OAI.NumberTheory.Transcendence.Arith.Place (K c)
  nonempty _ := ⟨.inf (Classical.ofNonempty)⟩

abbrev cost : Fam C where
  tag := costTag K
  ty c := RealWorld.Cost (K c)
  nonempty _ := ⟨0⟩

abbrev hom [Embeds K L] : Fam C where
  tag := homTag K L
  ty c := K c →+* L c
  nonempty := Embeds.nonempty

end Fam

namespace ManySortedModel

/-- Places. -/
abbrev Place := M.ty K.place

/-- Costs (internally finitely supported functions on places). -/
abbrev Cost := M.ty K.cost

/-- Internal ring homomorphisms. -/
abbrev Hom [Embeds K L] := M.ty (K.hom L)

/-- Internal degree over the (internal) rationals. -/
def degree : M.N :=
  M.fn .nat (.join (tag% "NF.degree") K.tag) fun c => Module.finrank ℚ (K c)

/-- Log of root discriminant. -/
def disc : M.R :=
  M.fn .real (.join (tag% "NF.disc") K.tag)
    fun c => Real.log |NumberField.discr (K c)| / Module.finrank ℚ (K c)

/-- Tame ramification charge, in log units. -/
def ram : M.Cost K :=
  M.fn K.cost (tag% "NF.ram") fun c => RealWorld.ram (K c)

/-- Cost imposed at archimedean places. -/
def arch (r : M.R) : M.Cost K :=
  M.fn (.real ⟶ₛ K.cost) (tag% "NF.arch") (fun c => RealWorld.arch (K c)) r

/-- Canonical embedding of internal rationals. -/
def ratHom : M.Hom .rat K :=
  M.fn (Fam.rat.hom K) (tag% "NF.ratHom") fun c => Rat.castHom (K c)

variable {K L}

/-- Absolute logarithmic height. -/
def height (x : M.ty K) : M.R :=
  M.fn (K ⟶ₛ .real) (tag% "NF.height") (fun _ => OAI.NumberTheory.Transcendence.Arith.height) x

/-- The log of the absolute value; logs vanish for zero. -/
def logAbs (x : M.ty K) : M.Cost K :=
  M.fn (K ⟶ₛ K.cost) (tag% "NF.logAbs") (fun _ => RealWorld.logAbs) x

/-- The truncated charge: where the log is nonzero, charge one step. -/
def hit (x : M.ty K) : M.Cost K :=
  M.fn (K ⟶ₛ K.cost) (tag% "NF.hit") (fun _ => RealWorld.hit) x

/-- Mean (weighted sum over places, infinite places totaling weight 1). -/
def mean (f : M.Cost K) : M.R :=
  M.fn (K.cost ⟶ₛ .real) (tag% "NF.mean") (fun _ => RealWorld.mean) f

/-- Cost on an internal set and zero outside. -/
def mask (p : M.ty (K.place ⟶ₛ .prop)) (d : M.Cost K) : M.Cost K :=
  M.fn ((K.place ⟶ₛ .prop) ⟶ₛ K.cost ⟶ₛ K.cost) (tag% "NF.mask")
    (fun _ => RealWorld.mask) p d

/-- Internal function made into a cost by restriction to the support of a cost. -/
def onSupport (d : M.Cost K) (f : M.ty (K.place ⟶ₛ .real)) : M.Cost K :=
  M.fn (K.cost ⟶ₛ (K.place ⟶ₛ .real) ⟶ₛ K.cost) (tag% "NF.onSupport")
    (fun _ => RealWorld.onSupport) d f

variable {M}

namespace Place

variable (v : M.Place K)

/-- Absolute value (later bundled as `v.abv`). -/
def value (x : M.ty K) : M.R :=
  M.fn (K.place ⟶ₛ K ⟶ₛ .real) (tag% "NF.value")
    (fun c (v : OAI.NumberTheory.Transcendence.Arith.Place (K c)) x => v.abv x) v x

/-- Flag for infinite places. -/
def IsInf : Prop :=
  M.fn (K.place ⟶ₛ .prop) (tag% "NF.IsInf") (fun _ => OAI.NumberTheory.Transcendence.Arith.Place.IsInf) v

/-- Residue characteristic (zero at infinity). -/
def prime : M.N :=
  M.fn (K.place ⟶ₛ .nat) (tag% "NF.prime") (fun _ => RealWorld.prime) v

/-- Log of the residue characteristic (zero at infinity). -/
def logP : M.R := M.log (M.ofNat v.prime)

/-- Value group step in log units (zero at infinity). -/
def step : M.R :=
  M.fn (K.place ⟶ₛ .real) (tag% "NF.step") (fun _ => OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step) v

/-- External property: residue characteristic bigger than any standard natural. -/
def Moving : Prop := ∀ n : ℕ, (n : M.N) < v.prime

end Place

namespace Cost

/-- Evaluation on places. -/
def eval (f : M.Cost K) (v : M.Place K) : M.R :=
  M.fn (K.cost ⟶ₛ K.place ⟶ₛ .real) (tag% "NF.eval")
    (fun c (f : RealWorld.Cost (K c)) v => f v) f v

instance : CoeFun (M.Cost K) (fun _ => M.Place K → M.R) where
  coe := eval

instance : SMul M.R (M.Cost K) where
  smul r f := M.fn (.real ⟶ₛ K.cost ⟶ₛ K.cost) (tag% "NF.smul") (fun _ => (· • ·)) r f

end Cost

namespace Hom

variable [Embeds K L]

/-- Action of an internal homomorphism. -/
def apply (f : M.Hom K L) (x : M.ty K) : M.ty L :=
  M.fn (K.hom L ⟶ₛ K ⟶ₛ L) (tag% "NF.apply")
    (fun c (f : K c →+* L c) x => f x) f x

instance : CoeFun (M.Hom K L) (fun _ => M.ty K → M.ty L) where
  coe := Hom.apply

/-- The opposite-direction map on places. -/
def comap (f : M.Hom K L) (v : M.Place L) : M.Place K :=
  M.fn (K.hom L ⟶ₛ L.place ⟶ₛ K.place) (tag% "NF.comap")
    (fun _ => OAI.NumberTheory.Transcendence.Arith.Place.comap) f v

/-- Pullback along the map on places. -/
def pull (f : M.Hom K L) (d : M.Cost K) : M.Cost L :=
  M.fn (K.hom L ⟶ₛ K.cost ⟶ₛ L.cost) (tag% "NF.pull") (fun _ => RealWorld.pull) f d

end Hom

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
