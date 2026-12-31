module

public import OAI.NumberTheory.Langlands.AG.Gr.Stadium
public import OAI.NumberTheory.Langlands.AG.Twist

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Local triviality along a torsor and smooth pure relative geometry -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [Field k] {X Y B P S : Space k}
  {q : Y ⟶ B} {t : S ⟶ Y} {s : S ⟶ P} {f : P ⟶ B}

private lemma shrink {U V : Space k} {i : V ⟶ Y} {v : V ⟶ U} (j : U ⟶ P)
    (h : IsPullback t s q f) (l : IsPullback i v q (j ≫ f)) :
    ∃ a, IsPullback a v s j ∧ a ≫ t = i := by
  let a := h.lift i (v ≫ j) (by rw [Category.assoc,l.w])
  have e : a ≫ t = i := h.lift_fst ..
  exact ⟨_,.of_right (by rw [e]; exact l) (h.lift_snd ..) h,e⟩


private lemma descend_smooth [Zariski Y] [Zariski B] (h : IsPullback t s q f)
    (surj : ZarSurj f) (hsm : Smooth s) : Smooth q := by
  obtain ⟨_,r,_⟩ := shrink (𝟙 P) h (by simpa using pb.isPullback q f)
  exact TargetLocal.of_surj Smooth (relZariski _) surj (hsm.base r)

private lemma descend_dim (h : IsPullback t s q f) (surj : ZarSurj f)
    {d} (hd : FibersPureDim s d) : FibersPureDim q d := by
  intro K hK T i v j l
  let := hK.toField
  obtain ⟨x,e⟩ := (surj (j.app (𝟙 K))).localRing
  rw [Space.map_id] at e
  have eq : ofPoint x ≫ f = j := by
    ext _ φ
    change f.app (P.map φ x) = _
    erw [f.naturality,e,← j.naturality]
    exact congrArg _ (Category.id_comp _)
  obtain ⟨_,r,_⟩ := shrink (ofPoint x) h (by rw [eq]; exact l)
  exact hd hK r

public lemma _root_.OAI.NumberTheory.Langlands.AG.ZarSurj.open_section [IsScheme B] (surj : ZarSurj f) (x : B.Pt) :
    ∃ (U : Space k) (j : U ⟶ P), OpenImm (j ≫ f) ∧ x ∈ Set.range (ptMap (j ≫ f)) := by
  obtain ⟨A,y,c,p,rfl⟩ := IsScheme.exists_chart x
  obtain ⟨s,hs,z,e⟩ := (surj y p).exists_away
  have eq : ofPoint z ≫ f = Spec.map (toAway s) ≫ ofPoint y := by
    ext _ φ
    change f.app (P.map φ z) = _
    erw [f.naturality,e,← Space.map_comp]
    rfl

  refine ⟨_,ofPoint z,?_⟩
  rw [eq]
  refine ⟨(openImm_toAway s).comp c,?_⟩
  obtain ⟨q,rfl⟩ : p ∈ Set.range (primeMap (toAway s)) := by rw [range_primeMap_toAway]; exact hs
  exact ⟨point (𝟙 _) q, (point_map ..)⟩

private lemma descend_ample [AmpleAPI] [Zariski Y] [IsScheme B] (h : IsPullback t s q f)
    (surj : ZarSurj f) (L : QC.Line Y) (a : RelAmple s (L.pull t)) :
    RelAmple q L := by
  apply RelAmple.of_local (relZariski _)
  intro x
  obtain ⟨_,j,o,m⟩ := surj.open_section x
  obtain ⟨_,r,e⟩ := shrink j h (pb.isPullback ..)
  exact ⟨_,_,o,m,by rw [←e]; exact a.base r⟩


private lemma fdim (sm : Smooth (toPt X)) (d : ℕ) :
    FibersPureDim (toPt X) d ↔ PureDim X d :=
  fibersPureDim_toPt_iff sm.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion d

variable [AmpleAPI] in
public lemma along_stadium [Zariski Y] (h : IsPullback t s q f)
    (surj : ZarSurj f) (b : Stadium B)
    (sm : Smooth s) (pure : ∃ d, FibersPureDim s d)
    (L : QC.Line Y) (a : RelAmple s (L.pull t)) :
    Stadium Y := by
  have := b.qp
  obtain ⟨_,amp⟩ := QP.exists_ample B
  obtain ⟨_,e⟩ := ((descend_ample h surj L a).eventually_ample amp).exists
  have sm := descend_smooth h surj sm
  refine ⟨qp_of_sm (sm.comp b.smooth) e,sm.comp b.smooth,?_⟩
  obtain ⟨d,dp⟩ := pure
  obtain ⟨n,np⟩ := b.pure
  exact ⟨_,(fdim (sm.comp b.smooth) _).mp ((descend_dim h surj dp).comp
    ((fdim b.smooth _).mpr np)
    sm.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion
    b.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion sm.flat)⟩


variable {G : Space k} [Gr G] {g : Ac G P}

public lemma Ac.IsTorsor.kernelSquare (ht : g.IsTorsor f) :
    IsPullback g.mor Space.prod.snd f f := by
  apply isPullback_of_app
  · ext; exact ht.inv _ _
  · rintro A ⟨x,u⟩ ⟨y,v⟩ eq (e : u = v)
    subst v
    exact Prod.ext (ht.free eq) rfl
  · intro A u v e
    obtain ⟨x,rfl⟩ := (ht.unique _ _ e.symm).exists
    exact ⟨(x,v),rfl,rfl⟩

public lemma Ac.IsTorsor.scheme [Zariski P] [IsScheme B] (ht : g.IsTorsor f)
    (sm : Smooth (toPt G)) : IsScheme P :=
  (descend_smooth ht.kernelSquare ht.surj (sm.base (Space.prod.isPullback G P))).representable.scheme

public lemma Ac.IsTwist.stadium [AmpleAPI] {a : Ac G X} [Zariski Y] {v : P ×ₛ X ⟶ Y}
    (h : g.IsTwist a f q v) (b : Stadium B) (x : Stadium X)
    {L : QC.Line Y} {N : QC.Line X} (amp : Ample N)
    (e : (N.pull Space.prod.snd).sheaf ≅ (L.pull v).sheaf) : Stadium Y := by
  obtain ⟨d,hd⟩ := x.pure
  have r := (Space.prod.isPullback P X).flip
  exact along_stadium h.pb.flip h.torsor.surj b (x.smooth.base r)
    ⟨_, ((fdim x.smooth d).mpr hd).base r⟩ L
    (((amp.relAmple (CompStable.id _)).base r).of_iso e)

end OAI.NumberTheory.Langlands.AG.Gr
