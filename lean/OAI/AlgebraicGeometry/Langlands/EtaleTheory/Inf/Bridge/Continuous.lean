module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Beam.Hom.Directional

/-!
# Continuity on subrings
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
open CategoryTheory Riemann

variable {Ω : Type} [Field Ω] {R : Subring Ω} (D : Patch R)

abbrev Levels := {E : Patch R // E ≤ D ∧ FG R E.val}
abbrev low : Levels D := ⟨root R,D.property,FG.refl⟩

instance : IsFiltered (Levels D) where
  nonempty := ⟨low D⟩
  cocone_objs E F := by
    have g := E.property.2.sup F.property.2
    exact ⟨⟨⟨_,g.base⟩, sup_le E.property.1 F.property.1, g⟩,
      homOfLE (show E.val.val ≤ _ from le_sup_left),
      homOfLE (show F.val.val ≤ _ from le_sup_right), trivial⟩
  cocone_maps {_ _} _ _ := ⟨_,𝟙 _,Subsingleton.elim ..⟩

abbrev inj {D E : Patch R} (h : D ≤ E) : D.val →+* E.val :=
  Subring.inclusion h

lemma upper (E : Levels D) (s : Set D.val) (g : s.Finite) :
    ∃ F : Levels D, E ≤ F ∧ s ⊆ Set.range (inj F.property.1) := by
  have h := E.property.2.adjoin (g.image Subtype.val)
  refine ⟨⟨⟨_,h.base⟩, adj_le E.property.1 ?_, h⟩,adj_base,?_⟩
  · rintro _ ⟨y,_,rfl⟩; exact y.property
  · exact fun y m ↦ ⟨⟨_,adj_gens ⟨y,m,rfl⟩⟩,rfl⟩

namespace Beam

variable {D} {A B C : Beam R}

def Continuous (A : Beam R) : Prop :=
  ∀ D, CColim (fun {_ _ : Levels D} f ↦ A.r f.le)
    (fun E ↦ A.r E.property.1)

lemma continuous (A : Beam R)
    (lift : ∀ D i (x : (A.c D).X i), ∃ E : Levels D, ∃ y,
      (A.r E.property.1).f i y = x)
    (kill : ∀ D i (E : Levels D) (x : (A.c E.val).X i),
      (A.r E.property.1).f i x = 0 → ∃ F : Levels D, ∃ h : E ≤ F,
        (A.r (show E.val ≤ F.val from h)).f i x = 0) :
    A.Continuous :=
  fun D i ↦ {
    id _ := A.r_id _ _
    comp _ _ x := (A.r_r _ _ _ x).symm
    w _ := A.r_r _ _ _
    rep := lift D i
    kill x hx := by
      obtain ⟨F,h,e⟩ := kill D i _ x hx
      exact ⟨F,homOfLE h,e⟩ }

lemma ker (f : A.Hom B) (g : B.Hom C)
    (s : ∀ D, Cx.SES (f.app D) (g.app D))
    (b : B.Continuous) (c : C.Continuous) :
    A.Continuous := by
  apply continuous
  · intro D i x
    obtain ⟨E,y,h⟩ := (b D i).rep ((f.app D).f i x)
    have hz : (C.r E.property.1).f i ((g.app E.val).f i y) = 0 := by
      rw [g.comm,h,(s D i).exact.apply_apply_eq_zero]
    obtain ⟨F,j,k⟩ := (c D i).kill _ hz
    rw [g.comm] at k
    obtain ⟨z,e⟩ := ((s F.val i).exact _).mp k
    exact ⟨F,z,(s D i).inj (by rw [← f.comm,e,B.r_r,h])⟩
  · intro D i E x hx
    have hz : (B.r E.property.1).f i ((f.app E.val).f i x) = 0 := by
      rw [f.comm,hx,map_zero]
    obtain ⟨F,j,k⟩ := (b D i).kill _ hz
    exact ⟨F,j.le,(s F.val i).inj (by rw [map_zero,← f.comm]; exact k)⟩

lemma continuous_val (f : A.Hom B) (a : A.Continuous) (b : B.Continuous)
    (q : ∀ (V : ValuationSubring Ω) (m : R ≤ V.toSubring),
      (f.app ⟨_,m⟩).QI) : f.ValQI where
  inj D g V l i x hx := by
    let v : Patch R := ⟨_,D.property.trans l⟩
    let E : Levels v := ⟨D,l,g⟩
    have hz : (A.r E.property.1).H i x = 0 := by
      apply (q V v.property i).1
      rw [map_zero,← Cx.comm_H (f.comm _),hx,map_zero]
    obtain ⟨F,j,k⟩ := ((a v).H i).kill (i := E) _ hz
    exact ⟨F.val,F.property.1,F.property.2,j.le,k⟩
  surj D g V l i y := by
    let v : Patch R := ⟨_,D.property.trans l⟩
    let E : Levels v := ⟨D,l,g⟩
    obtain ⟨x,hx⟩ := (q V v.property i).2 ((B.r E.property.1).H i y)
    obtain ⟨F,z,rfl⟩ := ((a v).H i).rep x
    rw [← Cx.comm_H (f.comm _)] at hx
    obtain ⟨G,j,k,e⟩ := ((b v).H i).eventual (i := F) (j := E) hx
    rw [Cx.comm_H (f.comm _)] at e
    exact ⟨_,G.property.1,G.property.2,k.le,_,e⟩

end Beam
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
