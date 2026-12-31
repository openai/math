module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Platform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle

/-!
# Era connection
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
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory Travel

variable {a b c : H.Stop U}

structure RushHour (H : Gov g W L) (D : Depot L) (U : UFrame I) (q : Fuel)
    (d : District g W I) : Prop extends H.Matinee D U q d where
  basic : D.BasicLaw
  plus : D.Plus

abbrev tram (H : Gov g W L) (D : Depot L) (U : UFrame I) :=
  (D.fleet U (H.years I)).tram

abbrev travel (H : Gov g W L) (D : Depot L) (d : District g W I) (n : ℕ) :=
  (H.tram D U).travel (H.realm U d n)

namespace RushHour

variable [Theme.GrowLaw] (h : H.RushHour D U q d)
include h

lemma valid (n) : (H.tram D U).Valid (H.realm U d n) :=
  (h.proud h.plus n).tram h.basic

lemma at_exists (hx : d.Pal n x) {t : Tempo U} (ht : t.Valid) :
    ∃ i, H.At d n x i ∧ i.tempo = t := by
  obtain ⟨_, u⟩ := (h.valid n).valid.has_stop hx ht 0
  exact ⟨_, flat_at u, rfl⟩

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
