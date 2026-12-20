module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Extend
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Definition
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Néron mapping property via horizontal maps
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

variable {B : Base} {X Y : SFT B.X}

/-- Horizontal fullness. -/
def HFull (Y : SFT B.X) : Prop :=
  ∀ (X : SFT B.X) [Smooth X.π] (f : Hor X Y),
    ∃ p : X ⟶ Y, Hor.ofHom p = f

section lifts
variable {T : Scheme.{0}} (t : T ⟶ B.X)
variable {R : Type} [CommRing R]

lemma horiz_lift (x : T.pt R) :
    Horiz (t.pt x) ↔ x ∈ Set.range (pullback.fst t B.η.hom).pt := by
  have pb := IsPullback.of_hasPullback t B.η.hom
  constructor
  · rintro ⟨a,e⟩
    exact ⟨_,pb.ptLift_fst x a e.symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(pb.pt_comm z).symm⟩

variable {t}
private def back (x : T.pt R) (h : Horiz (t.pt x)) :
    (pullback t B.η.hom).pt R :=
  ((horiz_lift _ _).mp h).choose

private lemma back_fst (x : T.pt R) (h : Horiz (t.pt x)) :
    (pullback.fst t B.η.hom).pt (back x h) = x :=
  ((horiz_lift _ _).mp h).choose_spec

end lifts

section
variable {T U V : Scheme.{0}} {t : T ⟶ B.X}
variable {g : pullback t B.η.hom ⟶ Y.X}

private def Ext (g : pullback t B.η.hom ⟶ Y.X) (j : U ⟶ T) (f : U ⟶ Y.X) : Prop :=
  f ≫ Y.π = j ≫ t ∧
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : U.pt R) z,
    j.pt x = (pullback.fst t B.η.hom).pt z → f.pt x = g.pt z

private lemma Ext.comp {j : U ⟶ T} {f : U ⟶ Y.X} (h : Ext g j f) (i : V ⟶ U) :
    Ext g (i ≫ j) (i ≫ f) := by
  refine ⟨by rw [Category.assoc,h.1,Category.assoc], ?_⟩
  intro _ _ _ x z e
  rw [Scheme.pt.pt_comp] at e ⊢
  exact h.2 _ _ e

private lemma Ext.unique {j : U ⟶ T} [Flat (j ≫ t)]
    {f f' : U ⟶ Y.X} (h : Ext g j f) (k : Ext g j f') : f = f' := by
  apply Scheme.Hom.ext_ptOs
  intro x
  let a (f : U ⟶ Y.X) (h : Ext g j f) : Y.pt ((j ≫ t).pt (U.ptOs x)) :=
    ⟨f.pt (U.ptOs x), by rw [← Scheme.pt.pt_comp,h.1]⟩
  change (a f h).val = (a f' k).val
  apply congrArg
  apply (dense_ptOs _ x).ext
  rintro R _ _ _ φ rfl u
  apply Subtype.ext
  rw [← Scheme.pt.pt_map, Scheme.pt.pt_comp] at u
  obtain ⟨z,e⟩ := (horiz_lift _ _).mp u
  change (f.pt _).map _ = (f'.pt _).map _
  rw [← Scheme.pt.pt_map, ← Scheme.pt.pt_map, h.2 _ _ e.symm,k.2 _ _ e.symm]

private lemma ext_id (f : T ⟶ Y.X) :
    Ext g (𝟙 T) f ↔ f ≫ Y.π = t ∧ pullback.fst t B.η.hom ≫ f = g := by
  rw [Ext, Category.id_comp]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply Scheme.Hom.ext_local_pt
    intro _ _ _ z
    rw [Scheme.pt.pt_comp]
    exact h _ _ (Scheme.pt.pt_id _)
  · intro e _ _ _ x z h
    rw [Scheme.pt.pt_id] at h
    rw [h, ← Scheme.pt.pt_comp,e]

private lemma ext_sft (hy : HFull Y)
    (hg : g ≫ Y.π = pullback.fst t B.η.hom ≫ t)
    (j : U ⟶ T) [IsSFT (j ≫ t)] [Smooth (j ≫ t)] :
    ∃ f, Ext g j f := by
  let X : SFT B.X := ⟨U,j ≫ t⟩
  have : Smooth X.π := inferInstanceAs (Smooth (j ≫ t))
  have over {R : Type} [CommRing R] {s : B.X.pt R} (x : X.pt s) :
      t.pt (j.pt x.val) = s := by rw [← Scheme.pt.pt_comp]; exact x.property
  let F : Hor X Y :=
    { app := fun hs x =>
        ⟨g.pt (back (t := t) (j.pt x.val) (by rwa [over])), by
          rw [← Scheme.pt.pt_comp,hg, Scheme.pt.pt_comp,back_fst,over]⟩
      natural := by
        intro _ _ _ _ _ _ _ _ φ h _ _ x
        apply Subtype.ext
        simp only [mv_val]
        rw [← Scheme.pt.pt_map]
        apply congrArg
        apply Scheme.Hom.pt_injective (pullback.fst t B.η.hom)
        rw [back_fst,Scheme.pt.pt_map,Scheme.pt.pt_map,back_fst] }
  obtain ⟨f,hf⟩ := hy X F
  refine ⟨f.hom, f.over, ?_⟩
  intro R _ _ x z e
  let u : X.pt (X.π.pt x) := ⟨x,rfl⟩
  have h : Horiz (X.π.pt x) := by
    change Horiz ((j ≫ t).pt x)
    rw [Scheme.pt.pt_comp,horiz_lift]
    exact ⟨_,e.symm⟩
  change ((Hor.ofHom f).app h u).val = _
  rw [hf]
  change g.pt (back _ _) = _
  apply congrArg
  apply Scheme.Hom.pt_injective (pullback.fst t B.η.hom)
  rw [back_fst]
  exact e

end

lemma HFull.mapping (hy : HFull Y) : NeronMapping B.η.hom Y.π := by
  intro T t _ g hg
  let C := T.affineCover
  have sft (i : C.I₀) : IsSFT (C.f i ≫ t) := by
    have : AlgebraicGeometry.IsNoetherian (C.X i) :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (C.f i ≫ t) }
    exact {}
  choose p hp using fun i => ext_sft hy hg (C.f i)
  let F := C.glueMorphisms p (by
    intro i j
    apply ((hp i).comp _).unique
    rw [pullback.condition]
    exact (hp j).comp _)
  have hF (i) : C.f i ≫ F = p i := C.ι_glueMorphisms _ _ i
  have h : Ext g (𝟙 _) F := by
    constructor
    · rw [Category.id_comp]
      apply C.hom_ext
      intro i
      rw [← Category.assoc,hF,(hp i).1]
    · intro R _ _ x z e
      rw [Scheme.pt.pt_id] at e
      obtain ⟨i,hi⟩ := C.exists_eq x.support
      obtain ⟨y,rfl⟩ := (x.mem_range_pt_iff (C.f i)).mpr hi
      rw [← Scheme.pt.pt_comp,hF]
      exact (hp i).2 _ _ e
  exact ⟨F,(ext_id F).mp h,fun f k => ((ext_id f).mpr k).unique h⟩

lemma hFull_of_mapping (h : NeronMapping B.η.hom Y.π) : HFull Y := by
  intro X _ f
  let T := pullback X.π B.η.hom
  let j : T ⟶ X.X := pullback.fst ..
  let t := j ≫ X.π
  let lift {R : Type} [CommRing R] (z : T.pt R) : X.pt (t.pt z) :=
    ⟨j.pt z,(Scheme.pt.pt_comp j X.π z).symm⟩
  have hh {R : Type} [CommRing R] (z : T.pt R) : Horiz (t.pt z) := by
    rw [show t = j ≫ X.π from rfl,Scheme.pt.pt_comp]
    exact (horiz_lift ..).mpr ⟨z,rfl⟩
  have : IsLocallyNoetherian T :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.π B.η.hom)
  obtain ⟨g, hg⟩ := Scheme.exists_hom_of_localPt
    (fun z => (f.app (hh z) (lift z)).val) (by
      intro R S _ _ _ _ z φ
      have eq : lift (z.map φ) = mv φ (Scheme.pt.pt_map t z φ).symm (lift z) :=
        Subtype.ext (Scheme.pt.pt_map ..)
      rw [eq,f.natural _ _ (hh z)]
      rfl) t Y.π (fun z => (f.app (hh z) (lift z)).property)
  have comm : g ≫ Y.π = t := by
    apply Scheme.Hom.ext_local_pt
    intro _ _ _ z
    rw [Scheme.pt.pt_comp,hg]
    exact (f.app (hh z) (lift z)).property
  obtain ⟨p,⟨hp,e⟩,_⟩ := h X.π g comm
  refine ⟨⟨p,hp⟩,Hor.ext ?_⟩
  intro R _ _ s hs x
  obtain ⟨z,hz⟩ := (horiz_lift X.π x.val).mp (by rwa [x.property])
  obtain rfl : s = t.pt z :=
    x.property.symm.trans ((congrArg X.π.pt hz.symm).trans (lift z).property)
  obtain rfl : x = lift z := Subtype.ext hz.symm
  apply Subtype.ext
  rw [← hg, ← e]
  exact (Scheme.pt.pt_comp _ p z).symm

lemma hFull_of_regular
    (h : ∀ (X : SFT B.X) [Smooth X.π] (f : Hor X Y) (x : X.X), f.Reg x) : HFull Y :=
  fun X _ f => f.exists_hom (h X f)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
