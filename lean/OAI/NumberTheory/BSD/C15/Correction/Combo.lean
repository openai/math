module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.Lex.Grid
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.C15.Correction.Pencil
import OAI.NumberTheory.BSD.AG.Widths.Countable
import OAI.NumberTheory.BSD.C06.Lex.WidthMove
import OAI.NumberTheory.BSD.C06.Lex.WidthJoint
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.Cat.Mat.Scalars
import OAI.NumberTheory.BSD.C03.Degree
import OAI.NumberTheory.BSD.C03.Maps

/-!
# Finding a section isomorphism

Given a pencil acting from a bundle module to its shift by a width D, a
suitable linear combination of the two action arrows is injective at
every valid width. (Use a central scalar system with enough scalars.)
If on a grid the evaluations have rank and mass preserved by D, this
arrow is actually an isomorphism at every width.
-/

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj AG Function

variable [EncodeAPI] [stage.GradeAPI]
  {A : AC} {E : Geo} {J : Scope} (F : BLex (widthChart E J) A)
  {K : Type*} [Ring K] (k : A.C.Scalars K)
  {s t : MarkVal} {D : Width}

private lemma exists_combo_injective
    (hk : ∃ p : ℝ → K, Pairwise fun x y => IsUnit (p x - p y))
    (hD : GoodWidthIn J D) (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t) :
    ∃ r, ∀ W, GoodWidthIn J W →
      Injective (F.over.act W (W+D) s + k.act r (F.over.act W (W+D) t)) := by
  obtain ⟨p, hp⟩ := hk
  let I := {W // GoodWidthIn J W}
  have : Countable I := by unfold I; infer_instance
  let X (i : I) := F.over.eval i.val
  let d (i : I) : I := ⟨_, i.property.add hD⟩
  let g (s : MarkVal) (i : I) : X i ⟶ₒ X (d i) := F.over.act _ _ s
  have pencil : MonoPencil X d (fun x i => g s i + k.act (p x) (g t i)) := by
    refine MonoPencil.of_scalars (g s) (g t) ?_ ?_ (fun x i => k.map _ (p x))
      (fun x _ _ f => k.comm_apply f (p x)) ?_
    · intro i y
      exact (F.over.act_mul_add_apply _ hD hD hs ht y).symm.trans (by
        rw [mul_comm, F.over.act_mul_add_apply _ hD hD ht hs])
    · intro i y hs' ht'
      apply (F.over.jointMono_act_add _ hD hs ht hn).apply_eq_zero
      rintro (_ | _)
      · exact ht'
      · exact hs'
    · intro x y hne i
      rw [← _root_.map_sub]
      exact (scalar_bijective _ (hp hne)).1
  obtain ⟨x, hx⟩ := pencil.exists_good_of_free (fun i => F.free _)
  exact ⟨p x, fun W hW => hx ⟨W,hW⟩⟩

public lemma exists_combo_bijective [stage.SetupAPI] [LexCogenAPI]
    (hk : ∃ p : ℝ → K, Pairwise fun x y => IsUnit (p x - p y))
    (hD : GoodWidthIn J D) (hs : s ∈ marks E D) (ht : t ∈ marks E D) (hn : NoBase s t)
    {G : Set Width} (hG : IsGrid J G)
    (h : ∀ W ∈ G, (F.eval W).rank = (F.eval (W+D)).rank ∧
      (F.eval W).mass = (F.eval (W+D)).mass) :
    ∃ r, ∀ W,
      Bijective (F.over.act W (W+D) s + k.act r (F.over.act W (W+D) t)) := by
  obtain ⟨r, hr⟩ := F.exists_combo_injective k hk hD hs ht hn
  let f := F.over.shiftMap hD hs +
    (((F.over.shift hD).scalarExt k) r).comp (F.over.shiftMap hD ht)
  have he (W : Width) :
      F.over.act W (W+D) s + k.act r (F.over.act W (W+D) t) = f.eval W := by
    rw [← F.over.shiftMap_eval hD hs, ← F.over.shiftMap_eval hD ht]
    rfl
  refine ⟨r, fun W => ?_⟩
  rw [he]
  apply f.bijective_of_cogen _ (hG.cogen E) _ (.ofTag W)
  rintro ⟨V, hV⟩
  change Bijective (f.eval V)
  rw [← he]
  obtain ⟨hv, hm⟩ := h V hV
  have hi := hr V (hG.valid hV)
  exact ⟨hi, A.surjective_of_degree hi
    ((F.eval V).vol_obj.trans (hv.trans (F.eval _).vol_obj.symm)) hm.ge⟩

end OAI.NumberTheory.BSD.BLex
