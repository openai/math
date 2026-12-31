module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RUp.Relax
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Platform
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Realm relaxation along retreat
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]


variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {q : Fuel} {c e : County g K I}
variable {x y : Palette g.clock U} {n : ℕ} {A : Face} {i j : R.Pad U}

lemma County.Retreat.pal (u : c.Retreat e) (hx : c.district.Pal n x) :
    e.district.Pal n x :=
  ⟨hx.slots, hx.stars, fun a ha => u.color (hx.all a ha)⟩

namespace RUp

variable (h : RUp R q)
include h

lemma sub (u : c.Retreat e) :
    (R.realm U c.district n).Sub (R.realm U e.district n) where
  station {d x m} s := {
    pal := u.pal s.pal
    valid := s.valid
    time := s.time
    small a ha := by
      obtain ⟨b, hb, t⟩ := s.small a ha
      exact ⟨b, u.pal hb, t⟩
    top := s.top
    works := h.charter.drop (Eventually.of_forall u.drops) x.toRamp
      (Bureau.under s.toLayout) s.works
  }
  agree g := g

lemma at_retreat (u : c.Retreat e) (hi : R.At c.district n x i) :
    R.At e.district n x i := by
  rw [← hi.flat_eq]
  exact Gov.flat_at ((h.sub u).apt hi.platform_apt)

end RUp
end OAI.NumberTheory.Langlands.ArithmeticShtukas
