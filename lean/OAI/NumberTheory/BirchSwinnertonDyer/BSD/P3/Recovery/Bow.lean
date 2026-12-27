module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Scene.Curtain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Crush
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact

/-!
# Across all versions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Stars Raw P2 P4 Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

attribute [local instance_reducible] Ref.canon Ref.loc Place.loc

variable {C : Context} {S : Horizon} {F E : Level} {B : Block C}
    {D : Sheet C} {M : FRep (GalS ℚ S)}


namespace Scene

open Formal
open scoped NNReal

variable {v : Place ℚ} {N : FAb}

local notation "Φ" => castOut C
local notation "P" => QL S M v
local notation "X" => Post.X P
local notation "K" => Laur D B.J M v
local notation "tag" => Station.complexTag X D B.J

local notation "Lb" => Station.limitC X Child.b D
local notation "Kb" => Station.complexC X Child.b D B.J

local notation "Inc" => incl C
local notation "Ψ" => (Pro.const ⋙ Φ)

open Filter

local notation "eval" => Station.eval X D B.J

local notation "β" => Station.evalC X Child.b D B.J
local notation "δ" => Atlas.locDial (rational S) v

variable (size : 4 ≤ B.J.card)

include size in
private lemma inject :
    Mono (homologyMap β 1 ≫ homologyMap (tag).ba 1) := by
  have h : Mono (homologyMap eval 1) :=
    ((rational S).mono_laurentAlpha_iff D B.J M v 1).mp
      (mono_laurent v (fun _ N => laurent_zero D B size N v))
  have e := mapHomologyIso_hom_naturality Φ 1 eval
  have : Mono (homologyMap (((Φ).mapHomologicalComplex _).map eval) 1) :=
    mono_of_mono_fac e
  have : Finite ((X).ambient.homology 1) := finite_room ..
  have := D.cwTag_ba (X).ambient 1
  erw [← homologyMap_comp, ((X).eval_relates D B.J).ba, homologyMap_comp]
  infer_instance

variable (hv : v ∈ Splaces ℚ S) (corr : OpenBar D B M ⟨v,hv⟩)
include size corr

lemma iso_b : IsIso (homologyMap β 1) :=
  have := epi_b size hv corr
  have := inject (D:=D) (M:=M) (v:=v) size
  have := mono_of_mono (homologyMap β 1) (homologyMap (tag).ba 1)
  isIso_of_mono_of_epi _

lemma mono_ba : Mono (homologyMap (tag).ba 1) :=
  have := iso_b size hv corr
  (mono_comp_iff_of_isIso (homologyMap β 1) _).mp (inject size)

lemma iso_f : QuasiIsoAt ((X).evalC .f D B.J) 1 := by
  have := iso_b size hv corr
  have ne := Finset.card_pos.mp (by omega : 0 < B.J.card)
  have bf : IsIso (homologyMap (tag).bf 1) :=
    (tag).ses.les.isIso_g _
      (Night.tiny_laur δ M D B.live ne _ (by omega))
      (Night.tiny_laur δ M D B.live ne _ (by omega))
  erw [quasiIsoAt_iff_isIso_homologyMap, ← isIso_comp_left_iff
    (homologyMap (D.cwTag (X).ambient).bf 1), ← homologyMap_comp,
    ((X).eval_relates D B.J).bf, homologyMap_comp]
  infer_instance

lemma iso_a : IsIso ((rational S).laurentAlpha D B.J M v 1) :=
  ((rational S).isIso_laurentAlpha_iff ..).mpr
    ((quasiIsoAt_iff_isIso_homologyMap ..).mp
      (Night.actual_laur δ M D B.live (Finset.card_pos.mp (by omega))
        1 (by omega) (iso_f size hv corr)))

omit size corr in
lemma openBar_of_epi (e : Epi ((rational S).laurentAlpha D B.J M v 1)) :
    OpenBar D B M ⟨v,hv⟩ := by
  intro T s x
  have := (inflate_epi s M v 1).mpr e
  obtain ⟨a,rfl⟩ := surjective_ap ((rational T).laurentAlpha D B.J (Stable.inflateRep s M) v 1) x
  exact ⟨a,rfl⟩

end Scene

theorem polish (D : Sheet C) (B : Block C) (size : 4 ≤ B.J.card) :
    Polish D B.J where
  polish M v h := by
    have := Scene.iso_a (D:=D) (M:=M) size v.prop h
    infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
