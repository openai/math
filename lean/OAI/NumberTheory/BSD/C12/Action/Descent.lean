module

public import OAI.NumberTheory.BSD.C12.Action.Link
public import OAI.NumberTheory.BSD.C12.Amp.VB
public import OAI.NumberTheory.BSD.C06.XP.Base
import OAI.NumberTheory.BSD.C06.Decor.Base
import OAI.NumberTheory.BSD.C06.Split.LabelAction

/-!
# Reflection of actions; partial action after restricting an XP
-/

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG

variable {S : LexChart} {C D : Stage} [C.Full] [D.Full]
variable {F : LexMod S C} {G : LexMod S D}
variable {α : Type*} [MeasurableSpace α]

section
variable {P : AddFun C D} [P.Exact] [P.Faithful]

lemma Link.cellAct_iff (l : Link P F G)
    (hs : S.X.HasLines) (hf : F.Exact)
    {p : Cell F.base.Cut} {q : Cell G.base.Cut}
    (h : l.eventBaseLink.relCell p q) :
    G.CellAct q ↔ F.CellAct p := by
  unfold CellAct
  rw [← l.extends_map_iff l hs hf, h.proj.eq]

variable [P.Scaling]

lemma Link.act_iff (l : Link P F G)
    (hs : S.X.HasLines) (hf : F.Exact)
    {x : Label F.base.Cut α} {y : Label G.base.Cut α}
    (h : l.eventBaseLink.relLabel x y) :
    G.Act y ↔ F.Act x :=
  forall_congr' fun s => l.cellAct_iff hs hf (h.cell s)

variable (P)

lemma act_push_iff (hs : S.X.HasLines) (hf : F.Exact)
    (x : Label F.base.Cut α) :
    (F.push P).Act (P.label x) ↔ F.Act x :=
  (F.rootLink P).act_iff hs hf (x.rel_functor P)

end

variable [C.Tensor]

section
variable [C.TensorFlat] [C.TensorVol] {X : C.Obj}

lemma act_tensLeft_iff (hs : S.X.HasLines) (hf : F.Exact)
    (hv : 0 < X.vol) (x : Label F.base.Cut α) :
    (F.tensLeft X).Act (x.right X) ↔ F.Act x :=
  haveI := X.scales_tensLeft.faithful hv.ne'
  act_push_iff X.tensLeft hs hf x

lemma act_tensRight_iff (hs : S.X.HasLines) (hf : F.Exact)
    (hv : 0 < X.vol) (x : Label F.base.Cut α) :
    (F.tensRight X).Act (x.left X) ↔ F.Act x :=
  haveI := X.scales_tensRight.faithful hv.ne'
  act_push_iff X.tensRight hs hf x

end

namespace XP₂

variable {R T : LexChart} {K : LexMod R C} {H : LexMod T C}
  {p : AG.Hom T.X S.X} {q : AG.Hom T.X R.X}
  [Nonempty α]
  {z : Label H.base.Cut α}

variable (x : XP₂ p q F K H)

private lemma intertwines_restricted (hz : H.Act z) (hr : H.HomRank)
    (U U' : S.Obj) (V V' : R.Obj)
    (f : U.vb ⟶ᵥ U'.vb) (g : V.vb ⟶ᵥ V'.vb) :
    ((H.label z (.ofVB _)).iso (x.iso U V)).Intertwines
      (F.map U U' f ⊗ₕ K.map V V' g)
      ((H.label z (.ofVB _)).iso (x.iso U' V')) :=
  (Label.rel_iso ..).intertwines
    ((AddFun.Link.relHom_iff ..).mpr (x.naturality U U' V V' f g))
    (Label.rel_iso ..)
    (hz.intertwines hr _ _ _)

private lemma restricted_base (hz : H.Act z) (hr : H.HomRank) :
    ((H.label z (.ofVB _)).iso (x.iso S.baseObj R.baseObj)) = z.iso x.base := by
  rw [base, via, Label.iso_trans]
  congr 1
  have h := hz.mapIso hr T.baseObj (.ofVB _) (Line.basePartsFrame₂ p q).iso
  have he : H.label z T.baseObj = z := hz.label_base hr
  rw [he] at h
  exact h.symm

variable [C.TensorFlat]

/-- A label acting on the external product acts on the first
family with the second base attached. -/
lemma act_first (hz : H.Act z) (hr : H.HomRank) :
    (F.tensRight K.base).Act (z.iso x.base) := by
  refine Act.of_family
    (fun U => (H.label z (.ofVB _)).iso (x.iso U R.baseObj))
    (fun U U' f => ?_) (x.restricted_base hz hr)
  have h := x.intertwines_restricted hz hr U U' R.baseObj R.baseObj f (VB.id _)
  rw [map_id] at h
  exact h

lemma act_second (hz : H.Act z) (hr : H.HomRank) :
    (K.tensLeft F.base).Act (z.iso x.base) := by
  refine Act.of_family
    (fun V => (H.label z (.ofVB _)).iso (x.iso S.baseObj V))
    (fun V V' g => ?_) (x.restricted_base hz hr)
  have h := x.intertwines_restricted hz hr S.baseObj S.baseObj V V' (VB.id _) g
  rw [map_id] at h
  exact h

end XP₂
end OAI.NumberTheory.BSD.LexMod
