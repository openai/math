module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntegralLabel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Integral and categorical descent
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory.Langlands
open scoped Ac
open WireSys

variable (R : Arith) [R.NeutralTensor]

private theorem cyl (Y : R.N) {X : R.N} (p : Sb X) :
    R.nGen.sub ((tRight Y).sub p) = R.wires.ten.cyl Y (R.nGen.sub p) := by
  have h := R.nGenT.sub_tensor R.exact_nGen.rightExact p (⊤ : Sb Y)
  rw [AF.sub_top, Sb.tensor_top, Sb.tensor_top,
    show (R.nGenT.mul X Y).hom = aid (R.nGenT (X ⊗ₒ Y)) from rfl] at h
  erw [Mor.aid_push] at h
  rw [R.wires_cyl]
  exact h

def nGenEmb : (ofCategory R.N).Emb R.wires where
  app := R.nGen.sub
  app_sup := R.exact_nGen.sub_sup
  app_inf := R.exact_nGen.sub_inf
  app_bot := R.nGen.sub_bot
  app_top := R.nGen.sub_top
  app_map := R.exact_nGen.sub_push
  app_pre := R.exact_nGen.sub_pull
  app_cyl := R.cyl
  rk_app p := (R.scales_nGen.sb_mul p).trans (one_mul _)

theorem nGenEmb_app {X} (p : (ofCategory R.N).pred X) :
    R.nGenEmb p = R.nGen.sub p := by exact Eq.refl _

variable {R}

theorem nGenEmb_range {X : R.N} (x : R.wires.pred X) :
    (∃ p, R.nGenEmb p = x) ↔ R.wireDeg x = 0 :=
  R.exists_sub_nGen_iff X x

theorem DescentScope.neutral_attained [ClearAttainAPI] (s : R.DescentScope) :
    (ofCategory R.N).Attained := by
  obtain ⟨_, ec⟩ := s.1
  have := ec.full
  constructor
  intro X Y h p
  obtain ⟨x, hx, hd⟩ := ClearAttainAPI.descend s
    ((R.nGenEmb.mass_eq _).symm ▸ h) ((nGenEmb_range _).mp ⟨p,rfl⟩)
  obtain ⟨y, rfl⟩ := (nGenEmb_range x).mpr hx
  unfold replicaDist TensorPP.cyl13 TensorPP.cyl12 at hd
  rw [← Emb.app_cyl, Emb.dist_app, ← Emb.app_cyl, ← RawPP.Hom.app_map,
    ← RawPP.Hom.app_map, Emb.dist_app, ← R.nGenEmb.mass_eq] at hd
  exact ⟨y, hd⟩

attribute [local instance 90] polishSpace_of_lc
section
variable [ClearSplitAPI]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : R.N}

theorem DescentScope.integral_splits (s : R.DescentScope)
    {p : R.wires.Label (X ⊗ₒ X) G}
    (hp : R.wires.IsCocycle X p) (hi : (R.ofN (X ⊗ₒ X)).IntegralLabel p) :
    ∃ u, R.wires.Splits X p u ∧ (R.ofN X).IntegralLabel u := by
  rw [(R.neutral_ofN _).integralLabel_iff] at hi
  obtain ⟨u, hu, hd⟩ := ClearSplitAPI.splits s hp hi
  exact ⟨u, hu, ((R.neutral_ofN _).integralLabel_iff _).mpr hd⟩

theorem DescentScope.categorical_splits (s : R.DescentScope)
    {p : (ofCategory R.N).Label (X ⊗ₒ X) G} (hp : (ofCategory R.N).IsCocycle X p) :
    (ofCategory R.N).CanSplit X p := by
  obtain ⟨_, ec⟩ := s.1
  have := ec.full
  obtain ⟨u, hu, hd⟩ := ClearSplitAPI.splits s (hp.emb R.nGenEmb)
    (fun D => (nGenEmb_range _).mp ⟨p.cell D, rfl⟩)
  obtain ⟨v, rfl⟩ := R.nGenEmb.hasLabel_range.mp (show R.nGenEmb.range.HasLabel u from
    fun D => (nGenEmb_range _).mpr (hd D))
  exact ⟨v, R.nGenEmb.label_splits.mp hu⟩
end

theorem DescentScope.neutral_allSplit [ClearSplitAPI] (s : R.DescentScope) :
    (ofCategory R.N).AllSplit :=
  fun _ _ _ _ _ _ _ _ => s.categorical_splits

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
