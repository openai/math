module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Curve

/-! Retained-place numbering has no effect on the setup. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Forms Sites HeckeLFunctions

variable {k : Type} [Field k] [HaveComponent k]
  {G : Ground} {D : Display k}

private def Reaches (α β : Approvals D) : Prop :=
  ∀ X, ∀ c ∈ α.approved X, ∃ e, c.select e ∈ β.approved X

omit [HaveComponent k] in
private lemma family_eq {a b : Deco.Family D} (h : ∀ X, a.dec X = b.dec X) : a = b := by
  cases a
  cases b
  exact (Deco.Family.mk.injEq ..).mpr (funext h)

private theorem setup_eq {P : Type} (L : Orders D P) (α : G.Retained → Approvals D)
    (h : ∀ o o', Reaches (α o) (α o')) (o o') :
    L.setup (α o) = L.setup (α o') := by
  refine congrArg (Lift.Setup.mk L) (family_eq fun X => Deco.Hom.antisymm ?_ ?_)
  · exact Approvals.mapping_select (.id D) (h o o') (fun _ => le_rfl) id X
  · exact Approvals.mapping_select (.id D) (h o' o) (fun _ => le_rfl) id X

private theorem rmk (m : TopologicalSpace.Compacts G.Pt → D.Patch) (o o' : G.Retained) :
    Reaches (Markings.approvals (m ∘ o.slot)) (Markings.approvals (m ∘ o'.slot)) := by
  intro X c hc
  obtain ⟨e,he⟩ := o'.embedding o
  refine ⟨e,Markings.select_mem (.id D) e ?_ X hc⟩
  intro n
  exact le_of_eq (congrArg m (he n))


variable (g : Game G k) (r : Bool)
  {A : Arena G} (s : Scores A g.R) (o o' : G.Retained)

private lemma c_reaches :
    Reaches (g.cMarks r s o).approvals (g.cMarks r s o').approvals :=
  rmk (g.yOrders r s true).patch o o'

public theorem xSetup_renumber : g.xSetup s o = g.xSetup s o' :=
  setup_eq _ _ (rmk (g.xOrders s).patch) _ _

public theorem cSetup_renumber : g.cSetup r s o = g.cSetup r s o' :=
  setup_eq _ _ (g.c_reaches r s) _ _

public theorem powerSetup_renumber (P) : g.powerSetup r s o P = g.powerSetup r s o' P := by
  refine setup_eq _ (fun x => g.powAp r s x _) ?_ o o'
  intro i j X c hc
  obtain ⟨n,hn⟩ := (mem_powAp ..).mp hc
  obtain ⟨e,he⟩ := g.c_reaches r s i j _ _ hn
  exact ⟨e,(mem_powAp ..).mpr ⟨n,he⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
