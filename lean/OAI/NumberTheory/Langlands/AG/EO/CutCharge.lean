module

public import OAI.NumberTheory.Langlands.AG.EOCut
public import OAI.NumberTheory.Langlands.AG.EO.Euler
public import OAI.NumberTheory.Langlands.AG.CArt

/-!
# Charge of a Cartier cut
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}
variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable (k) in
/-- Through charge, direct image along a Cartier cut is binding after the
Koszul charge. -/
class CutChargeAPI : Prop where
  charge_cPush {X : Space k} {G : GD X} {s : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp) (hu : Support G u)
    (x : WK (s.trace u) s.cutGD.steps)
    (y : EO (G.restrict (incl s.supp)) (ptMap (incl s.supp) ⁻¹' u))
    (e : restrictLocus s.cut_mem u y = charge x) :
    charge (WK.cPush s u x) = bind Set.Subset.rfl (charge (WK.koszE s Set.Subset.rfl)) y

export CutChargeAPI (charge_cPush)

variable [BMLaws (Space k)] [CycleAPI k]
variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
variable [ChargeAPI k] [WK.StackAPI k] [Orientation k] [StampChargeAPI k] [CutChargeAPI k]

lemma Leads.cPush {s : EStamp G} {u : Set X.Pt}
    (g : G.CanNet) (sharp : s.Sharp) (hu : Support G u)
    (x : WK (s.trace u) s.cutGD.steps)
    {y z : EO (G.restrict (incl s.supp)) (ptMap (incl s.supp) ⁻¹' u)}
    {i : ℤ} (h : Leads y i z)
    (e : restrictLocus s.cut_mem u y = charge x) :
    Leads (charge (WK.cPush s u x)) (1+i) (EO.bind Set.Subset.rfl (euler s Set.Subset.rfl) z) := by
  rw [charge_cPush g sharp hu x y e]
  exact (kosz_leads s.closed_supp Set.Subset.rfl).bind h hu s.support
    (hu.preimage (G.restrictMap _)) Set.Subset.rfl

end EO
end OAI.NumberTheory.Langlands.AG
