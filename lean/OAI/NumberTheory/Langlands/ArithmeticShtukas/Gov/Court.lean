module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Inc
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion

/-!
# Expanding a patch or dropping commitments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y : Ramp g.clock I} {A : Face} {i j : H.Pad U}

namespace Gov

abbrev Ground (H : Gov g W L) (U : UFrame I) :=
  (H.years I).Ground (⊤ : TempoBand U) (H.coupon I) g.dimensions

abbrev Stretch (H : Gov g W L) (U : UFrame I) :=
  (H.years I).Stretch (⊤ : TempoBand U) (H.coupon I) g.dimensions

namespace Noon

variable (h : H.Noon U q d)
include h

lemma ground (hx : d.Eligible U x) (ne : A.Nonempty) (sub : A ⊆ x.shape) :
    H.Ground U (H.bureau.patch d x) A x.shape :=
  ⟨(h.dawn hx).sunrise _, ne, sub⟩

lemma full (hx : d.Eligible U x) :
    H.Ground U (H.bureau.patch d x) x.shape x.shape :=
  h.ground hx hx.nonempty (by rfl)

lemma stretch (hx : d.Eligible U x) (hy : d.Eligible U y) (le : Ramp.LE U.f x y)
    (ne : A.Nonempty) (sub : A ⊆ x.shape) :
    H.Stretch U (H.bureau.patch d x) (H.bureau.patch d y) A x.shape y.shape :=
  ⟨h.ground hx ne sub, h.ground hy ne (sub.trans le.sub), le.sub,
    fun hu _ => (h.settled.ext hx hy le hu.toUnder).mp⟩

lemma expand (hx : d.Eligible U x) (hy : d.Eligible U y) (le : Ramp.LE U.f x y)
    (hi : (H.bureau.patch d x).Apt x.shape x.shape i) :
    (H.bureau.patch d y).Apt x.shape y.shape i :=
  (h.stretch hx hy le hx.nonempty (by rfl)).fits hi

lemma permits (k : H.Noon U q e) (op : H.bureau.Lets U d e x)
    (hx : d.Eligible U x) (hy : e.Eligible U x)
    (ne : A.Nonempty) (sub : A ⊆ x.shape) :
    H.Stretch U (H.bureau.patch d x) (H.bureau.patch e x) A x.shape x.shape :=
  ⟨h.ground hx ne sub, k.ground hy ne sub, by rfl,
    fun hu _ => op hu.toUnder⟩

end Noon

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
