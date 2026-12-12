module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightLayers

/-!
# The full plate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G : QGrp}

abbrev Full (G : QGrp) := LieSubquotient (G := G) ⊤ ⊥

lemma exists_full (G : QGrp) : Nonempty G.Full :=
  plate_exists QSub.normal_top QSub.drop_bot.normal bot_le

namespace LieSubquotient

variable (p : G.Full)

lemma lift_π (X) : p.lift (p.π X) = X :=
  sub_eq_zero.mp <| by
    have h := p.lift_sub (X := X) (by rw [QSub.skin_top]; trivial)
    rwa [QSub.skin_bot,Submodule.mem_bot] at h

lemma π_inj : Function.Injective p.π := Function.LeftInverse.injective p.lift_π

lemma full_center (hc : G.Conn) (g) :
    p.rep g = 1 ↔ g ∈ Subgroup.center G := by
  rw [p.rep_eq_one,center_iff hc,QSub.skin_top]
  simp only [p.π_inj.eq_iff,Submodule.mem_top,true_implies]

lemma full_inj (hc : G.Conn) (hz : G.Centerless) : Function.Injective p.rep := by
  refine (injective_iff_map_eq_one p.rep.hom).mpr ?_
  intro g hg
  have h := (p.full_center hc g).mp hg
  rwa [hz,Subgroup.mem_bot] at h
