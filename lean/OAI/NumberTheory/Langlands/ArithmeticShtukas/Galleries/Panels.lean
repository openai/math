module

public import OAI.NumberTheory.Langlands.Sq.SqBasic
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Window-wise subplans in a measured category limit

Give window wires (an additive family over components), build the
limit plan admitting exactly families of subquotients of such
windows (single wire shared across components). Its limit category
is definitionally a Serre quotient per `ULPlan.cat`.

This module builds the plan and proves the object part, that
when the image windows are considered in the bigger category,
taking *all* subquotients there doesn't change the objects considered.
(A comparison on arrows will be separate.)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {P : ULPlan U C} {N : Ac.{0}}

/-- Indexed family of windows. -/
structure Panels (P : ULPlan U C) (N : Ac.{0}) where
  glass (i : I) : AF N (C i)
  ok (X : N) : P.ok (fun i => glass i X)

namespace Panels

variable (p : Panels P N)

/-- Subquotient relation. `Subq X Y` means Y is a subquotient of X,
via subobject of X with epimorphism onto Y. -/
def Subq {A : Ac} [Abel A] (X Y : A) : Prop :=
  ∃ (Z : A) (i : Mor Z X) (e : Mor Z Y), i.Monic ∧ e.Epic

section
variable {A : Ac} [Abel A] {X Y : A}

lemma subq_iff : Subq X Y ↔ Nonempty (Sq X Y) := by
  constructor
  · rintro ⟨_,i,e,a,b⟩
    exact ⟨Sq.span i e a b⟩
  · rintro ⟨s⟩
    exact ⟨_, s.hi.incl, s.proj, s.hi.incl_monic, s.proj_epic⟩

end

def Under (x : ∀ i, C i) : Prop :=
  ∃ X : N, ∀ i, Subq (p.glass i X) (x i)

/-- The plan of subquotients of windows. -/
def band : ULPlan U C where
  weight := P.weight
  ok := p.Under
  ok_zero := ⟨0, fun i => subq_iff.mpr ⟨Sq.mono 0 (by intro _ _ _; exact Subsingleton.elim ..)⟩⟩
  ok_bip := by
    rintro _ _ ⟨X,hX⟩ ⟨Y,hY⟩
    refine ⟨bip X Y, fun i => ?_⟩
    obtain ⟨x⟩ := subq_iff.mp (hX i)
    obtain ⟨y⟩ := subq_iff.mp (hY i)
    exact subq_iff.mpr ⟨(Sq.epi _ ((p.glass i).bipIso X Y).hom_epic).seq (x.prod y)⟩
  ok_monic := by
    rintro _ _ f h ⟨X,hX⟩
    refine ⟨X, fun i => ?_⟩
    obtain ⟨s⟩ := subq_iff.mp (hX i)
    exact subq_iff.mpr ⟨s.seq (.mono _ (h i))⟩
  ok_epic := by
    rintro _ _ f h ⟨X,hX⟩
    refine ⟨X, fun i => ?_⟩
    obtain ⟨s⟩ := subq_iff.mp (hX i)
    exact subq_iff.mpr ⟨s.seq (.epi _ (h i))⟩

lemma included (x : ∀ i, C i) : p.band.ok x → P.ok x := by
  rintro ⟨X,hX⟩
  choose z a b ha hb using hX
  exact P.ok_epic b hb (P.ok_monic a ha (p.ok X))

variable [Serre.Available.{0}]

/-- The object in limit corresponding to a wire. -/
abbrev glassObj (X : N) : P.cat := P.obj _ (p.ok X)

lemma subq (x : P.cat) (X : N)
    (h : ∀ i, Subq (p.glass i X) (x.rep i)) :
    Subq (p.glassObj X) x := by
  choose z a b ha hb using h
  let y : P.cat := P.obj z (P.ok_monic a ha (p.ok X))
  exact ⟨y, P.map y _ a, P.map y _ b, P.map_monic y _ (.of_forall ha),
    P.map_epic y _ (.of_forall hb)⟩

lemma lift_subq (x : P.cat) (X : N)
    (h : Subq (p.glassObj X) x) :
    ∃ y : P.cat, Nonempty (IsoA y x) ∧ ∀ i, Subq (p.glass i X) (y.rep i) := by
  obtain ⟨z, a, b, ha, hb⟩ := h
  -- Lift first the subobject.
  obtain ⟨s, hs⟩ := P.sub_surjective _ a.range
  have m i := (s i).incl_monic
  let z' := P.obj (fun i => (s i).obj) (P.ok_monic _ m (p.ok X))
  have m' := P.map_monic z' (p.glassObj X) (f := fun i => (s i).incl) (.of_forall m)
  let e := m'.iso ha (by
    rw [← P.sub_range, ← hs]
    exact P.sub_congr _ fun _ => Sb.range_incl _)
  -- Then the quotient.
  obtain ⟨k, hk⟩ := P.sub_surjective _ (e.hom ≫ₐ b).ker
  have g i := (k i).proj_epic
  let y := P.obj (fun i => (k i).quot) (P.ok_epic _ g (P.ok_rep z'))
  have g' := P.map_epic z' y (f := fun i => (k i).proj) (.of_forall g)
  refine ⟨y, ⟨g'.iso (e.hom_epic.seq hb) ?_⟩, fun i => ⟨_,_,_,m i,g i⟩⟩
  rw [← P.sub_ker, ← hk]
  exact P.sub_congr _ fun _ => Sb.ker_proj _

end Panels

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
