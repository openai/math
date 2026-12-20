module

public import OAI.NumberTheory.BSD.C06.Lex.WidthAct
public import OAI.NumberTheory.BSD.Cat.Joint

/-!
# Marker pencils jointly monic and jointly epic
-/

public section

namespace OAI.NumberTheory.BSD.LexMod

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj AG

variable [EncodeAPI] [stage.GradeAPI] {E : Geo} {J : Scope} {C : Stage}
  (F : LexMod (widthChart E J) C) {U V : Width} {s t : MarkVal}

lemma jointMono_act_add (U : Width) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E V) (ht : t ∈ marks E V) (hn : NoBase s t) :
    JointMono (fun i : Bool => F.act U (U+V) (cond i s t)) := by
  refine .of_apply fun x hx => (F.lExact_pencil U hv hv hs ht hn).1 ?_
  rw [_root_.map_zero]
  exact Prod.ext (hx true) (hx false)

lemma jointMono_act_diff (h : GoodWidthIn J (V-U))
    (hs : s ∈ marks E (V-U)) (ht : t ∈ marks E (V-U)) (hn : NoBase s t) :
    JointMono (fun i : Bool => F.act U V (cond i s t)) := by
  have h' := F.jointMono_act_add U h hs ht hn
  rwa [add_sub_cancel] at h'

lemma jointMono_act (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E (V-U)) (ht : t ∈ marks E (V-U)) (hn : NoBase s t) :
    JointMono (fun i : Bool => F.act U V (cond i s t)) :=
  F.jointMono_act_diff (hv.sub hu) hs ht hn

lemma jointEpi_act_add (hv : GoodWidthIn J V)
    (hs : s ∈ marks E V) (ht : t ∈ marks E V) (hn : NoBase s t)
    (hac : F.IsAcyclic (U - V)) :
    JointEpi (fun i : Bool => F.act U (U+V) (cond i s t)) := by
  have epi := (F.short_pencil hac hv hv hs ht hn).2.2
  rw [sub_add_cancel] at epi
  intro c hc
  apply top_unique
  intro x _
  obtain ⟨p, rfl⟩ := epi x
  rw [Obj.Hom.desc_apply, act_neg, Obj.Hom.neg_apply]
  exact c.sg.add_mem
    (c.sg.neg_mem (hc false ((F.act U (U+V) t).range_mem _)))
    (hc true ((F.act U (U+V) s).range_mem _))

lemma jointEpi_act_diff (h : GoodWidthIn J (V-U))
    (hs : s ∈ marks E (V-U)) (ht : t ∈ marks E (V-U)) (hn : NoBase s t)
    (hac : F.IsAcyclic (U - (V-U))) :
    JointEpi (fun i : Bool => F.act U V (cond i s t)) := by
  have h' := F.jointEpi_act_add h hs ht hn hac
  rwa [add_sub_cancel] at h'

lemma jointEpi_act (hu : GoodWidthIn J U) (hv : GoodWidthIn J V)
    (hs : s ∈ marks E (V-U)) (ht : t ∈ marks E (V-U)) (hn : NoBase s t)
    (hac : F.IsAcyclic (U - (V-U))) :
    JointEpi (fun i : Bool => F.act U V (cond i s t)) :=
  F.jointEpi_act_diff (hv.sub hu) hs ht hn hac

end OAI.NumberTheory.BSD.LexMod
