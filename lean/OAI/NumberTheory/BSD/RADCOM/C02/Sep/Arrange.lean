module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Swap

/-!
# Arranging stacks of tests

Isomorphisms commuting stacking with taking a trajectory.
Basic boundedness lemmas for boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QBox
open Sep.Fare
open scoped Classical

variable {A B E F I J : Type}

lemma mix_mono {x y : QBox A E} (h : x ≤ y) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) :
    x.mix g ≤ y.mix g :=
  le_of_columns fun c => (column_le h c).mix g

lemma shift_concat (x y : QBox A E) (t : ℝ) :
    (x.concat y).shift t = (x.shift t).concat (y.shift t) := by
  dsimp only [concat, shift]; congr 1; funext c; cases c <;> rfl

lemma mix_concat (x y : QBox A E) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) :
    (x.concat y).mix g = (x.mix g).concat (y.mix g) := by
  dsimp only [concat, mix]; congr 1; funext c; cases c <;> rfl

section

variable [Fintype I]

lemma iso_stack_concat (x y : I → QBox A E) :
    (stack I (fun i => (x i).concat (y i))).Iso
      ((stack I x).concat (stack I y)) (.refl _) (.refl _) := by
  refine ⟨Equiv.sigmaSumDistrib _ _, ?_, ?_⟩ <;>
    rintro ⟨i,c | c⟩ <;> intros <;> rfl

lemma iso_repeat_concat (x y : QBox A E) :
    ((x.concat y).repeatOn I).Iso
      ((x.repeatOn I).concat (y.repeatOn I)) (.refl _) (.refl _) :=
  iso_stack_concat (fun _ => x) (fun _ => y)

lemma iso_stack_trail {x : I → QBox A E} {x' : QBox B E} {e}
    (h : (stack I x).Iso x' e (.refl _))
    (y : I → QBox A E) (q : ℝ) :
    (stack I (fun i => trail (x i) (y i) q)).Iso
      (trail x' ((stack I y).perm e) q) e (.refl _) :=
  (iso_stack_concat x (fun i => (y i).shift (-q))).trans
    (h.concat (((stack I y).iso_perm e).shift _))

lemma iso_repeat_trail {x : QBox A E} {x' : QBox B E} {e}
    (h : (x.repeatOn I).Iso x' e (.refl _)) (y : QBox A E) (q : ℝ) :
    ((trail x y q).repeatOn I).Iso
      (trail x' ((y.repeatOn I).perm e) q) e (.refl _) :=
  iso_stack_trail h (fun _ => y) q

lemma stack_perm_inside (x : I → QBox A E) (p : A ≃ B) :
    stack I (fun i => (x i).perm p) = (stack I x).perm ((Equiv.refl _).prodCongr p) := rfl

lemma iso_twice [Fintype J] (x : QBox A E) :
    ((x.repeatOn J).repeatOn I).Iso (x.repeatOn (I × J))
      (Equiv.prodAssoc ..).symm (.refl _) := by
  refine ⟨⟨fun c => ⟨(c.1, c.2.1), c.2.2⟩, fun c => ⟨c.1.1, ⟨c.1.2, c.2⟩⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_⟩
  simp [repeatOn, stack, ite_and]

end

lemma has_nil (x : QBox A E) (t : ℝ) : x.Has (fun _ _ => 0) t :=
  ⟨fun _ => 0, by simp, by simp⟩

lemma Lit.repeatOn {x : QBox A E} (hx : x.Lit) (I : Type) [Fintype I] :
    (x.repeatOn I).Lit := by
  rintro ⟨i,a⟩
  obtain ⟨v, hv, k, hk⟩ := hx a
  refine ⟨fun jb l => if jb.1 = i then v jb.2 l else 0, has_stack ?_, k, ?_⟩
  · intro j; by_cases h : j = i
    · simpa only [ite_eq_left h]
    · simpa only [ite_eq_right h] using (has_nil x 0)
  · rintro ⟨j,b⟩; simp [hk, ite_and]

lemma Good.repeatOn {x : QBox A E} (hx : x.Good) (I : Type) [Fintype I] :
    (x.repeatOn I).Good :=
  good_stack (fun _ => hx)

def Dull (x : QBox A E) : Prop := ∀ c, x.s c ≤ 0

structure Range (x : QBox A E) (m : ℝ) : Prop where
  dull : x.Dull
  spreads : x.Spreads m

variable {x y : QBox A E} {m : ℝ}

lemma Spreads.major (h : x.Spreads m) (b : ∀ c, y.s c ≤ m) : y ≤ x :=
  le_of_columns fun c => (h _).down (b c)

lemma Dull.concat (hx : x.Dull) (hy : y.Dull) : (x.concat y).Dull := by
  rintro (c|c)
  · exact hx _
  · exact hy _

lemma Dull.units (hx : x.Dull) [Fintype A] [Fintype E] : x ≤ units A E :=
  (spreads_units A E).major hx

lemma Range.good (h : x.Range m) : x.Good := ⟨_, h.spreads⟩

lemma range_units (A E : Type) [Fintype A] [Fintype E] : (units A E).Range 0 :=
  ⟨fun _ => le_rfl, spreads_units A E⟩

lemma Range.units_le (hx : x.Range 0) [Fintype A] [Fintype E] :
    units A E ≤ x := hx.spreads.major (fun _ => le_rfl)

lemma Range.perm (h : x.Range m) (e : A ≃ B) : (x.perm e).Range m :=
  ⟨h.dull, h.spreads.perm _⟩

lemma Range.relabel (h : x.Range m) (e : E ≃ F) : (x.relabel e).Range m :=
  ⟨h.dull, h.spreads.relabel _⟩

lemma Range.mix (h : x.Range m) (g : (A → ℚ) ≃ₗ[ℚ] (B → ℚ)) : (x.mix g).Range m :=
  ⟨h.dull, h.spreads.mix _⟩

lemma dull_stack [Fintype I] {v : I → QBox A E} (h : ∀ i, (v i).Dull) :
    (stack I v).Dull := fun c => h c.1 c.2

lemma range_stack [Fintype I] {v : I → QBox A E} (h : ∀ i, (v i).Range m) :
    (stack I v).Range m :=
  ⟨dull_stack fun i => (h i).dull, spreads_stack fun i => (h i).spreads⟩

lemma Dull.repeatOn (h : x.Dull) (I : Type) [Fintype I] : (x.repeatOn I).Dull :=
  dull_stack fun _ => h

lemma Range.repeatOn (h : x.Range m) (I : Type) [Fintype I] : (x.repeatOn I).Range m :=
  range_stack fun _ => h

lemma Range.iso {e} {y : QBox B E} (h : x.Range m) (k : x.Iso y e (.refl _)) :
    y.Range m := by
  refine ⟨?_, (h.spreads.perm e).mono k.perm_relabel_le⟩
  obtain ⟨p,hp,_⟩ := k.symm
  exact fun c => (hp c).le.trans (h.dull _)

lemma Range.shift_le (hx : x.Range m) (hy : y.Range m) : x.shift m ≤ y :=
  hy.spreads.major fun c => by change x.s c + m ≤ m; linarith [hx.dull c]

end OAI.NumberTheory.BSD.RADCOM.QBox
