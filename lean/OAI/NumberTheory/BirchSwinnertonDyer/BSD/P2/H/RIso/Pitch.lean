module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Pitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# Slope score comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

namespace RIso

lemma slide_lattice (S : Subobject X) (hs : liftCut S = ⊤) :
    lattice S hs ▷ᵣ pitch (S : A.C) = tone S :=
  Score.ext fun t => (level_tone hs t).symm

lemma slide_pitch_le [Bundle Y] {e : RIso X Y} (h : e.hom.Valid ⊤) :
    e ▷ᵣ pitch X ≤ pitch Y := by
  obtain ⟨p,hp⟩ := (RHom.valid_top_iff _).mp h
  intro t
  rw [level_slide, RIso.push, ← hp]
  exact push_pitch_le ..

lemma slide_pitch_eq [Bundle X] [Bundle Y] {e : RIso X Y} (h : e.Valid ⊤) :
    e ▷ᵣ pitch X = pitch Y :=
  le_antisymm (slide_pitch_le h.hom) (by simpa using e.slide_mono (slide_pitch_le h.symm.hom))

variable [Bundle X] [Bundle Y]

/-- The common lattice tone transports exactly. -/
lemma slide_tone_dom (e : RIso X Y) :
    e ▷ᵣ tone e.hom.dom = tone e.inv.dom := by
  have le {X Y : A.C} [Bundle X] [Bundle Y] (i : RIso X Y) : i ▷ᵣ tone i.hom.dom ≤ tone i.inv.dom := by
    intro t
    rw [level_slide, level_tone i.hom.lift_dom,RIso.push,RHom.push,pushCut,
      ← Subobject.push_comp, ← RHom.gen_forth]
    exact pitch_le_tone i.inv.lift_dom _ i.image_forth.le _
  exact le_antisymm (le e) (by simpa using e.slide_mono (le e.symm))

omit [Bundle Y] in
lemma d₁_tone_dom (f : RHom X Y) :
    (tone f.dom).d₁ (pitch X) = f.pole ⊤ := by
  rw [Score.d₁_of_le (l1_tone f.lift_dom) (l1_pitch _) (tone_le_pitch f.lift_dom),
    trace_pitch,trace_tone f.lift_dom,RHom.pole_def,Meter.top_index f.lift_dom]

/-- Transport error bound by pole plus inverse pole. -/
lemma d₁_pitch (e : RIso X Y) :
    (e ▷ᵣ pitch X).d₁ (pitch Y) ≤ e.hom.pole ⊤ + e.inv.pole ⊤ := by
  refine (Score.d₁_triangle ((l1_pitch X).slide e)
      (l1_tone e.inv.lift_dom) (l1_pitch Y)).trans ?_
  rw [d₁_tone_dom, ← slide_tone_dom, d₁_slide, Score.d₁_comm, d₁_tone_dom]

lemma d₁_pitch_self (e : RIso X X) :
    (e ▷ᵣ pitch X).d₁ (pitch X) ≤ 2 * e.hom.pole ⊤ := by
  simpa [e.pole_inv, two_mul] using e.d₁_pitch

lemma d₁_tone_self (e : RIso X X) (S : Subobject X) (hs : liftCut S = ⊤) :
    (e ▷ᵣ tone S).d₁ (tone S) ≤
      2 * ((lattice S hs).symm.conj e.hom).pole ⊤ := by
  rw [← d₁_conjIso_slide (lattice S hs).symm, ← slide_lattice S hs, slide_symm_slide]
  exact d₁_pitch_self _

lemma d₁_between {i : RIso X X'} {j : RIso Y Y'} {e : RIso X Y} {g : RIso X' Y'}
    (h : i.trans g = e.trans j) :
    (g ▷ᵣ i ▷ᵣ pitch X).d₁ (j ▷ᵣ pitch Y) ≤ e.hom.pole ⊤ + e.inv.pole ⊤ := by
  rw [← slide_trans,h,slide_trans,d₁_slide]
  exact d₁_pitch _

lemma d₁_on (i : RIso X X') (e : RIso X' X') :
    (e ▷ᵣ i ▷ᵣ pitch X).d₁ (i ▷ᵣ pitch X) ≤ 2 * (i.symm.conj e.hom).pole ⊤ := by
  rw [← d₁_conjIso_slide i.symm, slide_symm_slide]
  exact d₁_pitch_self _

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
