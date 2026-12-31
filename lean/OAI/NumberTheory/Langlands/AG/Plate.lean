module

public import OAI.NumberTheory.Langlands.AG.EO.Profile.Rect
public import OAI.NumberTheory.Langlands.AG.EO.Euler
import OAI.NumberTheory.Langlands.AG.GD.Transform.EQCTransform
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.StampDesc

/-!
# Lines and stamps on profiles
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Space _root_.CategoryTheory GD

variable {k : Type} [Field k] {X Y S T : Space k} {G : GD X} {H : GD Y}
variable {f g : X ⟶ Y} {F : G.Map H f} {F' : G.Map H g}

lemma EStamp.related_pull (r : Transform F F') (d : EStamp H) :
    (d.pull F).Same (d.pull F') := by
  let e := r.iso
  have hw : (EQC.pull F).map d.e ≫ e.hom.app _ = (EQC.pull F).map d.e := rfl
  exact ⟨e.app _, (e.hom.naturality d.e).symm.trans hw⟩

lemma EStamp.Same.reflect [Full : (EQC.pull F).IsEquivalence]
    {d d' : EStamp H} (h : (d.pull F).Same (d'.pull F)) :
    d.Same d' := by
  obtain ⟨i,e⟩ := h
  refine ⟨(EQC.pull F).preimageIso i, (EQC.pull F).map_injective ?_⟩
  erw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  exact e

namespace EO.Profile

/-- Agreement of a line on a profile (like `Sees`, without the stamp structure). -/
def Plate (P : Profile G S) (L : ELine G) (M : ELine (GD.discrete S)) : Prop :=
  Nonempty ((M.pull (pairToDiscrete P.cover)).sheaf ≅ (L.pull P.map).sheaf)

variable {P : Profile G S} {s : EStamp G} {d : EStamp (GD.discrete S)}
  {L : ELine G} {M : ELine (GD.discrete S)}

private theorem bridge (P : Profile G S) (b : T ⟶ S) :
    Nonempty (Transform
      ((pairToDiscrete (P.base b).cover).trans (fromDiscrete _ b))
      ((pairMap (pb.condition b P.cover).symm).trans (pairToDiscrete P.cover))) :=
  ⟨.ofEq (pb.condition ..) (congrArg ((pair (P.base b).cover).src ≫ ·) (pb.condition b P.cover))⟩

lemma Plate.base (e : P.Plate L M) (b : T ⟶ S) :
    (P.base b).Plate L (M.pull (fromDiscrete _ b)) := by
  obtain ⟨i⟩ := e
  obtain ⟨r⟩ := bridge P b
  exact ⟨(r.iso.app M.sheaf).trans ((EQC.pull _).mapIso i)⟩

lemma Sees.base (e : P.Sees s d) (b : T ⟶ S) :
    (P.base b).Sees s (d.pull (fromDiscrete _ b)) := by
  obtain ⟨r⟩ := bridge P b
  exact (d.related_pull r).trans (EStamp.Same.pull _ e)

lemma Plate.post (e : P.Plate L M) (F : G.Map H f)
    {K} (k : L.cls = (K.pull F : ELine G).cls) :
    (P.post F).Plate K M := by
  obtain ⟨i⟩ := e
  obtain ⟨j⟩ := (ELine.cls_eq_iff ..).mp k
  exact ⟨i.trans ((EQC.pull P.map).mapIso j)⟩

variable {a : S ⟶ X}

lemma Rect.tr (r : P.Rect a) :
    Nonempty (Transform P.map
      ((pairToDiscrete P.cover).trans (fromDiscrete G a))) := by
  obtain ⟨v,e,⟨t⟩⟩ := r
  have : v = P.cover ≫ a := e
  subst v
  exact ⟨t⟩

lemma Plate.rect (e : P.Plate L M) (r : P.Rect a) :
    M.cls = (L.pull (fromDiscrete G a)).cls := by
  obtain ⟨i⟩ := e
  obtain ⟨t⟩ := r.tr
  have := (pairToDiscrete_ff P.cover).pull_isEquivalence P.surj.fpqc
  exact ELine.cls_eq ((EQC.pull _).preimageIso (i.trans (t.iso.app _)))

lemma Sees.rect (e : P.Sees s d) (r : P.Rect a) :
    d.Same (s.pull (fromDiscrete G a)) := by
  obtain ⟨t⟩ := r.tr
  have := (pairToDiscrete_ff P.cover).pull_isEquivalence P.surj.fpqc
  exact EStamp.Same.reflect (EStamp.Same.trans e (s.related_pull t))

lemma Plate.unique (e : P.Plate L M) {N} (h : P.Plate L N) :
    M.cls = N.cls := by
  obtain ⟨i⟩ := e
  obtain ⟨j⟩ := h
  have := (pairToDiscrete_ff P.cover).pull_isEquivalence P.surj.fpqc
  exact ELine.cls_eq ((EQC.pull _).preimageIso (i.trans j.symm))

lemma Sees.plate (e : P.Sees s d) : P.Plate s.L d.L := ⟨e.choose⟩

end OAI.NumberTheory.Langlands.AG.EO.Profile
