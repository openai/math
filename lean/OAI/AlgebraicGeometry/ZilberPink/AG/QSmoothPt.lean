module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
public import OAI.AlgebraicGeometry.ZilberPink.AG.QLocal
import OAI.AlgebraicGeometry.ZilberPink.AG.QTwist
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# Smooth point and descent
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open MorphismProperty Filter

variable {X : Type} [Var X] [QForm X] {x : X}

lemma defined_smoothPt : Defined {x : X | SmoothPt x} := by
  intro σ x hx
  apply Scheme.Hom.SmoothAt.baseChange (twistCart σ X).pb
  rwa [twistCart_supp]

lemma SmoothPt.eventually_q (h : SmoothPt x) : ∀ᶠ y in qnhds x, SmoothPt y :=
  zo_smoothPt.mem_qnhds defined_smoothPt h

lemma prop_π_q_iff (P : MorphismProperty Scheme.{0}) [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P (qmodel X).π ↔ P (model X).π :=
  ⟨of_isPullback (qcart X).pb,
   of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
     (qcart X).pb.flip ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩⟩

lemma smooth_q_iff : Smooth (qmodel X).π ↔ Smooth (model X).π :=
  prop_π_q_iff @Smooth

lemma smoothPt_q_iff : (qmodel X).π.SmoothAt (qsupp x) ↔ SmoothPt x := by
  constructor
  · rw [qsupp_eq]
    exact Scheme.Hom.SmoothAt.baseChange (qcart X).pb
  · intro h
    let s := {x : X | SmoothPt x}
    have so' : ZO s := zo_smoothPt
    have : Fact (ZLC s) := ⟨so'.zlc⟩
    have : Fact (Defined s) := ⟨defined_smoothPt⟩
    have := smooth_q_iff.mpr (so'.smooth_iff.mpr (fun _ k => k))
    have := qmorph_val.openImm_arrow so'.openImm_val
    rw [← show Subtype.val (⟨x,h⟩ : s) = x from rfl, qmorph_val.qsupp]
    apply Scheme.Hom.SmoothAt.of_open
    rw [SFT.Hom.over]
    exact (qmodel _).π.smoothAt _

end OAI.AlgebraicGeometry.ZilberPink.AG
