module

public import OAI.NumberTheory.Langlands.BUP.UltraPre
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.VerdierDef
import OAI.NumberTheory.Langlands.DG.DGCat.PiStable

/-!
# Bounded ultraproducts: category and price

Total constructions, using choice to keep assumptions/imports minimal.
The actual spec is under a match + countably incomplete ultrafilter,
see `UltraAPI`. Also works for certain unpriced variants, e.g. larger
category with phase bound but no mass bound.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Limits

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)

/-- The ultraproduct price spec over a candidate localization. -/
structure IsLimitPrice (s : Series U C) {D : DGCat.{0}} [Stable D]
    (F : Enh K.pre D) (P : Price D.triCat) : Prop where
  complete : P.Complete
  charge (X : K.pre.Obj) : P.Z (F.ob X) = s.Z X.1
  mass (X : K.pre.Obj) : P.mass (F.ob X) = s.mass X.1
  r (p) (X : K.pre.Obj) : P.r p (F.ob X) = s.r p X.1

private structure Data where
  D : DGCat.{0}
  stable : Stable D
  F : Enh K.pre D
  P : K.priced → Series U C → Price (@DGCat.triCat D stable)

attribute [local instance] Data.stable

private def good (m : Data K) : Prop :=
  IsVerdier K.kernel m.F ∧
    ∀ (s : Series U C) (h : K.Matches s), K.IsLimitPrice s m.F (m.P h.priced s)

private instance : Nonempty (Data K) := by
  let J : Empty → DGCat.{0} := Empty.elim
  let : ∀ i, Stable (J i) := fun i => i.elim
  let D := DGCat.pi J
  have all (X : D.Obj) : IsZero X :=
    (IsZero.iff_id_eq_zero X).mpr (DGCat.pi_hom_ext (fun i => i.elim))
  let F : Strict K.pre D := Strict.pi (fun i => i.elim)
  refine ⟨⟨D, inferInstance, F.enh, fun _ _ => ?_⟩⟩
  exact {
    High := fun _ _ => True
    Low := fun _ _ => True
    high_iso := by intros; trivial
    low_iso := by intros; trivial
    high_susp := fun _ => .rfl
    low_susp := fun _ => .rfl
    orth := fun _ _ _ => (all _).eq_of_src _ _
    high_mono := by intros; trivial
    low_mono := by intros; trivial
    exists_cut := fun _ X => by
      obtain ⟨_,_,t⟩ := D.triCat.cone (𝟙 X)
      exact ⟨_, _, trivial, trivial, _, _, t⟩
    bounded := fun _ => ⟨0,0,trivial,trivial⟩
    Z := fun _ => 0
    add := by simp
    sector := fun _ _ _ _ h => (h (all _)).elim
  }

private def data : Data K := Classical.epsilon (good K)

/-- The ultraproduct dg category. -/
def cat : DGCat.{0} := (data K).D

instance : Stable K.cat := (data K).stable

/-- Quotient functor. -/
def q : Enh K.pre K.cat := (data K).F

/-- Representative object map. -/
abbrev ob : K.pre.Obj → K.cat.Obj := K.q.ob

/-- Limit price. Only specified for `K.Matches s` and `U.CI`. -/
def price (s : Series U C) (h : K.priced := by exact True.intro) :
    Price K.cat.triCat :=
  (data K).P h s

/-- Special case for ordinary prices. -/
abbrev nowPrice (P : Prices C) (h : K.priced := by exact True.intro) :
    Price K.cat.triCat :=
  K.price (series U P) h

/-- Correctness of the ultraproduct. -/
structure Valid : Prop where
  pre_stable : Stable K.pre
  verdier : IsVerdier K.kernel K.q
  limit (s : Series U C) (h : K.Matches s) : K.IsLimitPrice s K.q (K.price s h.priced)

lemma valid_of_existence [Stable K.pre] {D : DGCat.{0}} [Stable D]
    {F : Enh K.pre D} (v : IsVerdier K.kernel F)
    (p : K.priced → ∃ s, K.Matches s)
    (w : ∀ s, K.Matches s → ∃ P, K.IsLimitPrice s F P) :
    K.Valid := by
  suffices h : good K (data K) from ⟨inferInstance, h.1, h.2⟩
  apply Classical.epsilon_spec
  have get (h : K.priced) (s : Series U C) :
      ∃ P : Price D.triCat, K.Matches s → K.IsLimitPrice s F P := by
    by_cases m : K.Matches s
    · obtain ⟨P,l⟩ := w s m
      exact ⟨P, fun _ => l⟩
    obtain ⟨t,a⟩ := p h
    obtain ⟨P,_⟩ := w t a
    exact ⟨P, fun k => (m k).elim⟩
  choose P g using get
  exact ⟨⟨D,inferInstance,F,P⟩, v, fun s m => g m.priced s m⟩

end OAI.NumberTheory.Langlands.BUP
