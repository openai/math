module

public import OAI.NumberTheory.BSD.C06.Match.Site
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.C04.RLim.Basic

/-!
# Composing extensions

Also the formal part of the simultaneous extension argument:
finite iteration and a compactness bound suffice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Site.Ext

variable {S : Site}

abbrev refl (S : Site) : S.Ext :=
  ⟨S, Strong.id S.A⟩

abbrev trans (f : S.Ext) (g : f.T.Ext) : S.Ext :=
  ⟨g.T, g.F.comp f.F⟩

theorem trans_refl (f : S.Ext) : f.trans (refl f.T) = f := rfl

theorem refl_trans (f : S.Ext) : (refl S).trans f = f :=
  congrArg (mk f.T) f.F.comp_id

theorem trans_assoc (f : S.Ext) (g : f.T.Ext) (h : g.T.Ext) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  congrArg (mk h.T) (h.F.comp_assoc g.F f.F).symm

/-- Scalability and shifts of the target can be supplied using
the strong map. -/
abbrev fromStrong {A : AC} [A.Tensor] [A.Dense] [A.Trimmed] [A.Tilted] [A.Ntensor]
    (F : Strong S.A A) : S.Ext where
  T := {
    A := A
    scalable := F.scalable
    shifts := fun s =>
      let ⟨_, hr, hs⟩ := S.shifts s
      ⟨_, (F.root _).rank_eq.trans hr, (F.root _).semistable_iff.mpr hs⟩
  }
  F := F

open Filter

universe v

variable {ι : Type v}

/-- Assemble an extension realizing `R` simultaneously, with an
auxiliary property `complete` ensured by the limit. -/
theorem simultaneous_of_compact (R : ι → S.Ext → Prop)
    (complete : S.Ext → Prop)
    (mono : ∀ i f g, R i f → R i (f.trans g))
    (one : ∀ i (f : S.Ext), ∃ g, R i (f.trans g))
    (compact : ∀ {J : Type v} (u : Ultrafilter J), UFree u →
      ∀ h : J → S.Ext, ∃ f, complete f ∧
        ∀ i, (∀ᶠ j in (u : Filter J), R i (h j)) → R i f) :
    ∃ f, complete f ∧ ∀ i, R i f := by
  classical
  have fin (s : Finset ι) : ∃ f, ∀ i ∈ s, R i f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨refl S, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨f,hf⟩ := ih
      obtain ⟨g,hg⟩ := one i f
      refine ⟨f.trans g, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hg
      · exact mono j f g (hf j h)
  choose h hh using fin
  let u : Ultrafilter (Finset ι × ℕ) := Ultrafilter.of atTop
  have le : (u : Filter (Finset ι × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have free : UFree u := by
    refine ⟨⟨Prod.snd, tendsto_atTop.2 fun n => le ?_⟩⟩
    exact (eventually_ge_atTop ((∅ : Finset ι), n)).mono fun j hj => hj.2
  obtain ⟨f,c,hf⟩ := compact u free fun j => h j.1
  refine ⟨f,c,fun i => hf i (le ?_)⟩
  exact (eventually_ge_atTop ({i}, 0)).mono fun j hj => hh j.1 i (hj.1 (by simp))

end OAI.NumberTheory.BSD.AC.Site.Ext
