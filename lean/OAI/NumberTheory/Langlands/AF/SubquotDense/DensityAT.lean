module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.SubquotDenseFamily.DenseFamily

/-!
# Extending natural transformations through a subquotient-dense functor

For F subquotient-dense, a natural transformation between restrictions along F
of exact functors H,K extends iff it preserves subobjects on the F X.
The extension is unique. In fact H need only be right exact and K left exact.
-/

namespace OAI.NumberTheory.Langlands.AF.SubquotDense

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} [Abel D] [Abel E]
  {F : AF C D} (d : F.SubquotDense) {H K : AF D E}
  {U V Y : D}

include d in
public theorem at_ext_of_half (eH : H.RightExact) (eK : K.LeftExact)
    {a b : AT H K} (h : ∀ X, a.app (F X) = b.app (F X)) : a = b :=
  SubquotDenseFamily.at_ext_of_half (F := F.obj) d eH eK h

include d in
public theorem at_ext (eH : H.Exact) (eK : K.Exact)
    {a b : AT H K} (h : ∀ X, a.app (F X) = b.app (F X)) : a = b :=
  d.at_ext_of_half eH.rightExact eK.leftExact h

include d in
/-- Lift a map after epic refinement by a subobject of some F X. -/
public theorem refine_epi (f : Mor U Y) {p : Mor V Y} (hp : p.Epic) :
    ∃ (X : C) (W : D) (i : Mor W (F X)) (u : Mor W U) (v : Mor W V),
      i.Monic ∧ u.Epic ∧ u ≫ₐ f = v ≫ₐ p :=
  SubquotDenseFamily.refine_epi (F := F.obj) d f hp

include d in
/-- Extend an AT through a subquotient-dense functor (mixed variance of exactness). -/
public theorem exists_at_of_half (eH : H.RightExact) (eK : K.LeftExact)
    (a : AT (F.seq H) (F.seq K))
    (ha : ∀ {X} (s : Sb (F X)), (a.app X).Sends (H.sub s) (K.sub s)) :
    ∃ b : AT H K, ∀ X, b.app (F X) = a.app X := by
  apply SubquotDenseFamily.exists_at_of_pairs (F := F.obj) d eH eK a.app
  intro X Y _ i j hi
  exact SubquotDenseFamily.lift_pair eK i j hi (bip.lift i j ≫ₐ (F.bipIso X Y).inv)
    (F.map bip.fst) (F.map bip.snd) (a.app _) (fun s => ha s)
    (by simp) (by simp) (a.natural _) (a.natural _)

include d

/-- Extend an AT through a subquotient-dense functor. -/
public theorem exists_at (eH : H.Exact) (eK : K.Exact)
    (a : AT (F.seq H) (F.seq K))
    (ha : ∀ {X} (s : Sb (F X)), (a.app X).Sends (H.sub s) (K.sub s)) :
    ∃ b : AT H K, ∀ X, b.app (F X) = a.app X :=
  d.exists_at_of_half eH.rightExact eK.leftExact a ha

public theorem ai_ext (eH : H.Exact) (eK : K.Exact)
    {a b : AI H K} (h : ∀ X, a.app (F X) = b.app (F X)) : a = b := by
  have : a.hom = b.hom := d.at_ext eH eK (by simp [h])
  exact AI.ext fun _ => congrArg (fun g => AT.app g _) this

/-- Extend an AI through a subquotient-dense functor. -/
public theorem exists_ai (eH : H.Exact) (eK : K.Exact)
    (a : AI (F.seq H) (F.seq K))
    (ha : ∀ {X} (s : Sb (F X)), (a.app X).hom.push (H.sub s) = K.sub s) :
    ∃ b : AI H K, ∀ X, b.app (F X) = a.app X := by
  obtain ⟨b,hb⟩ := d.exists_at eH eK a.hom (fun s => Mor.sends_iff_push.mpr (ha s).le)
  obtain ⟨c,hc⟩ := d.exists_at eK eH a.inv (by
    intro X s
    rw [← ha, Mor.sends_iff_push, AI.inv_app, ← Mor.seq_push]
    simp)
  have bc : b.seq c = AT.id H := d.at_ext eH eH (by simp [hb,hc])
  have cb : c.seq b = AT.id K := d.at_ext eK eK (by simp [hb,hc])
  exact ⟨⟨fun Y => ⟨b.app Y, c.app Y, congrArg (fun g => AT.app g Y) bc,
    congrArg (fun g => AT.app g Y) cb⟩, b.natural⟩, fun X => IsoA.ext (hb X)⟩

end OAI.NumberTheory.Langlands.AF.SubquotDense
