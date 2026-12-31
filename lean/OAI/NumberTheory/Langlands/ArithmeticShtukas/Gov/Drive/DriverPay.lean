module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PaidHere
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
# Transport salaries along retreats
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

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {x y : Palette g.clock mainU} {n : ℕ} {i j : R.Pad mainU} {q : Fuel}
variable {p p' : AbsPlan g K} {v : Vista g K}

namespace Gov.Drive

variable (h : R.Drive D q)
include h

lemma salary_drop (u : County.Retreat (I := MainIdx) (.absolute p) (.absolute p'))
    (hi : R.Salaried p n x i) :
    R.Salaried p' n x i :=
  ⟨h.at_retreat u hi.toAt, u.ok (U := mainU) hi.ok, hi.tempo⟩

lemma plain (hi : R.Salaried p n x i) : R.PaidAt p.vista n x i :=
  h.salary_drop .plain hi

lemma central (ok : p.OK) :
    R.RushHour D mainU q (p.zone _) :=
  h.rush (c := .absolute p) ok

variable [Theme.GrowLaw]

lemma salary_exists [StandardLaw] (ok : p.OK) (hx : (p.zone _).Pal n x) :
    ∃ i, R.Salaried p n x i := by
  obtain ⟨i, hi⟩ := (h.central ok).here_exists hx StandardLaw.main_valid
  exact ⟨i, hi.salaried ok⟩

lemma through_plain (hi : R.Salaried p n x i) (hj : R.Salaried p n y j) :
    R.absThrough D p n x y i j = R.absThrough D p.vista.plain n x y i j :=
  h.through_drop hi.ok .plain hi.toAt hj.toAt (hi.sync hj).le

lemma inc_plain (hi : R.Salaried p n x i) (hj : R.Salaried p n y j) (le : x ≤ y) :
    R.absInc D p x y i j = R.absInc D p.vista.plain x y i j :=
  h.inc_drop hi.ok .plain hi.toAt hj.toAt le (hi.sync hj).le

end Gov.Drive
end OAI.NumberTheory.Langlands.ArithmeticShtukas
