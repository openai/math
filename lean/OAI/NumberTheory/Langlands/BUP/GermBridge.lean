module

public import OAI.NumberTheory.Langlands.BUP.GermVerdier
public import OAI.NumberTheory.Langlands.DG.GermFamily.HZero
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# BUP via germs

Supplement. Closure.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Limits Filter

attribute [local instance] law_closed DG.roofLaw

variable {I : Type}

public abbrev germFamily (U : UFrame I) (C : I → DGCat.{0}) : GermFamily :=
  ⟨I, U.f, C⟩

variable {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {K : BUP U C}

public lemma germBridgeValid (v : K.Valid)
    (neg : ∀ x : K.pre.Obj, (∀ᶠ i in U.f, IsZero (x.1 i)) → K.kernel x) :
    K.ViaGerms (germFamily U C).q := by
  let F := germFamily U C
  apply viaGerms K F.q v neg F.q_zmap_surjective
  intro x z
  have h : F.q.h.map (𝟙 x) = F.q.h.map 0 := z.eq_of_src _ _
  refine (F.of_q_h h).mono ?_
  intro i hi
  rw [(F.p i).h.map_id, (F.p i).h.map_zero] at hi
  exact (IsZero.iff_id_eq_zero _).mpr hi

public theorem germBridge (K : BUP U C) [U.CI] {s : Series U C} (m : K.Matches s) :
    K.ViaGerms (germFamily U C).q :=
  germBridgeValid m.valid (fun x e => (m.neg x.2).mpr (s.neg_isZero e))

public theorem germBridgeLarge (P : Prices C) :
    (large U C P).ViaGerms (germFamily U C).q :=
  germBridgeValid (Law.large U C P) (fun _ => (series U P).neg_isZero)

end OAI.NumberTheory.Langlands.BUP
