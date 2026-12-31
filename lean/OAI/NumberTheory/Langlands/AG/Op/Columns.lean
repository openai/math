module

public import OAI.NumberTheory.Langlands.External

/-!
# Finite Tate decomposition by a family of bivariant classes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Op

open Set _root_.CategoryTheory AG Space

open Function
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
  {X Y : Space k} {f : Y ⟶ X} {I J : Type} [Fintype I] [Fintype J]

structure Columns (α : I → Op f) : Prop where
  rep : BRep f
  bij {U V : Space k} [Good U] [Good V] {a : U ⟶ X} {b : V ⟶ Y} {g : V ⟶ U}
      (s : IsPullback b g f a) :
    Bijective (fun x : I → CH U => ∑ i, (α i).act s (x i))

namespace Columns
variable {α : I → Op f}

private lemma of_eq {A B : Type*} {f g : A → B} (h : Bijective f)
    (e : ∀ x, f x = g x) : Bijective g := (funext e) ▸ h

lemma reindex (h : Columns α) (e : J ≃ I) : Columns (fun j => α (e j)) where
  rep := h.rep
  bij {U V} _ _ _ _ _ s := by
    have w := (h.bij s).comp (Equiv.arrowCongr e (Equiv.refl (CH U))).bijective
    refine of_eq w fun x => ?_
    dsimp
    rw [← Equiv.sum_comp e]
    simp

lemma base {U V : Space k} {a : U ⟶ X} {b : V ⟶ Y} {g : V ⟶ U}
    (h : Columns α) (s : IsPullback b g f a) :
    Columns (fun i => (α i).base s) where
  rep := h.rep.base s
  bij t := by simpa only [base_act] using h.bij (t.paste_horiz s)

lemma comp {Z : Space k} {g : Z ⟶ Y} {f' : Z ⟶ X} {β : J → Op g}
    (h : Columns α) (h' : Columns β) (e : g ≫ f = f') :
    Columns (fun ij : I × J => (α ij.1).thenAs (β ij.2) e) where
  rep := e ▸ h'.rep.comp h.rep
  bij {U V} _ _ {a} _ _ s := by
    subst f'
    have t := pb.isPullback f a
    have := h.rep t
    obtain ⟨_,l,rfl⟩ := split_pb s t
    refine of_eq ((h'.bij l).comp ((Bijective.piMap (fun _ : J => h.bij t)).comp
      ((Equiv.arrowCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
        (Equiv.curry J I (CH U))).bijective)) (fun x => ?_)
    symm
    rw [Fintype.sum_prod_type_right]
    simp only [Function.comp_apply, Pi.map, map_sum,
      thenAs_act _ _ h.rep h'.rep t l rfl s]
    rfl

lemma outer {X' Y' : Space k} {f' : Y' ⟶ X'} {β : J → Op f'}
    (h : Columns α) (h' : Columns β) :
    Columns (fun ij : I × J => (α ij.1).outer (β ij.2)) :=
  (h.base (prod.map_fst_pb ..)).comp (h'.base (prod.map_snd_pb ..)) rfl

lemma equiv [Unique I] (h : BEquiv f) :
    Columns (fun _ : I => h.op) where
  rep := h.proper.rep
  bij _ _ _ _ _ _ {g} s := by
    simp only [Fintype.sum_unique]
    constructor
    · intro x y e
      dsimp at e
      have := congrArg (push g) e
      rw [h.push_op s, h.push_op s] at this
      funext i
      rw [Unique.eq_default i]
      exact this
    · exact fun y => ⟨fun _ => _, h.op_push s y⟩

lemma grade_iff [GradeLaw (Space k)]
    {U V : Space k} [Good U] [Good V] {a : U ⟶ X} {b : V ⟶ Y} {g : V ⟶ U}
    (h : Columns α) (s : IsPullback b g f a)
    (w : I → ℤ) (hw : ∀ i, (α i).HasDegree (w i)) (d : ℤ) (x : I → CH U) :
    (∑ i, (α i).act s (x i)) ∈ grade V d ↔ ∀ i, x i ∈ grade U (d + w i) := by
  constructor
  · intro hx
    have e : (fun i => gradeProj (grade U) (d+w i) (x i)) = x := by
      apply (h.bij s).injective
      dsimp only
      conv_rhs => rw [← (GradeLaw.split V).proj_self hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [add_sub_cancel_right] using
        (GradeLaw.split U).map_proj' (GradeLaw.split V) ((α i).act s) (· - w i)
          (by intro _ _ e; dsimp only at e; omega) (hw i s) (d+w i) (x i)
    intro i
    rw [← congrFun e i]
    exact (GradeLaw.split U).proj_mem ..
  · exact fun h => Submodule.sum_mem _ fun i _ => by simpa using hw i s (h i)

end Columns
end OAI.NumberTheory.Langlands.AG.Op
