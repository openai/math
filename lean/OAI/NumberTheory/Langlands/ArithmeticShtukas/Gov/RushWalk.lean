module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Triangle
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Expansion
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks

/-!
# First walking in the palette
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

omit [Serre.Available] in
private lemma enter_self {C N P : Type*} [Category* C] [Canvas P] [Preorder P]
    {T : Tram N C} {R : Realm U P N} {a : Travel.Stop U P N}
    (v : T.Valid R) (s : R.Apt a) :
    T.enter a.face a.face a.data = 𝟙 _ := by
  have : IsIso (T.enter a.face a.face a.data) :=
    v.enter_iso s s.active s.active le_rfl
  apply (cancel_mono (T.enter a.face a.face a.data)).mp
  rw [Category.id_comp]
  exact v.enter_comp s s.active s.active s.active le_rfl le_rfl

namespace RushHour

variable [Theme.GrowLaw] (h : H.RushHour D U q d)
include h

lemma inc_walk (hj : H.At d n x j) (i) :
    H.inc D d x x i j = D.walk (H.years I) (H.bureau.patch d x.toRamp)
      x.shape x.shape i j := by
  have eq : D.enter U (H.years I) x.shape x.shape j.data = 𝟙 _ :=
    enter_self (h.valid n) hj.platform_apt
  rw [inc, eq, Category.comp_id]

lemma inc_two {k} (hi : H.At d n x i) (hj : H.At d n x j) (hk : H.At d n y k)
    (le : x ≤ y) (t : i.tempo ≤ j.tempo) (u : j.tempo ≤ k.tempo) :
    H.inc D d x x i j ≫ H.inc D d x y j k = H.inc D d x y i k := by
  have s := h.stretch hi.pal.eligible hk.pal.eligible le hi.pal.eligible.nonempty subset_rfl
  rw [h.inc_walk hj, s.walk h.basic hi.apt hj.apt t]
  unfold inc
  rw [← Category.assoc,
    (s.right.tracks h.basic).comp (s.fits hi.apt) (s.fits hj.apt) (hk.lower_apt le.sub) t u]

end RushHour
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
