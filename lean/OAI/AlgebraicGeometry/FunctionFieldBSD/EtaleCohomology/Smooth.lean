module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Point.Params
public import OAI.NumberTheory.Transcendence.Deep.Et.Strict

/-! Smooth surjectivity on strictly henselian points. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Hensel
open CategoryTheory Limits _root_.AlgebraicGeometry IsLocalRing

variable {X Y : Scheme.{0}} {K : Type} [Field K] [IsSepClosed K]

lemma smooth_sep_hasSection (π : X ⟶ Sp K) [Smooth π] (x : X) :
    ∃ s, s ≫ π = 𝟙 _ := by
  have : Infinite K := by
    by_contra! h
    have : PerfectField K := inferInstance
    have : Infinite K := inferInstance
    exact _root_.not_finite K
  obtain ⟨U,hx,a,_,ha⟩ := (π.smoothAt x).exists_affineSpace
  let P := SFT.Params (ULift.{0} (Fin (π.rdim x))) K
  let b : U.toScheme ⟶ P.X := a ≫ (SFT.Params.affIso _ K).inv.hom
  have hb : b ≫ P.π = U.ι ≫ π :=
    (Category.assoc ..).trans
      ((congrArg (a ≫ ·) (SFT.Params.affIso _ K).inv.over).trans ha)
  let V : P.X.Opens := ⟨Set.range b,b.isOpenMap.isOpen_range⟩
  obtain ⟨p,hp,-⟩ := SFT.Params.exists_ratPt_mem_avoid (U := V)
    ⟨_,⟨⟨x,hx⟩,rfl⟩⟩ one_ne_zero
  obtain ⟨y,hy⟩ := hp
  obtain ⟨s,hs,-⟩ := Scheme.exists_fac_of_etale_of_isSepClosed b p.val.hom y
    (hy.trans (congrArg p.val.hom (Subsingleton.elim _ _)))
  refine ⟨s ≫ U.ι,?_⟩
  rw [Category.assoc, ← hb, ← Category.assoc, hs]
  exact (congrArg Scheme.pt.hom p.property).trans Sp.map_id

lemma smooth_sep_lift (f : X ⟶ Y) [Smooth f] (g : Sp K ⟶ Y)
    (h : g default ∈ Set.range f) : ∃ s, s ≫ f = g := by
  obtain ⟨x,-⟩ : default ∈ Set.range (pullback.snd f g) := by
    rw [Scheme.Pullback.range_snd]
    exact h
  obtain ⟨s,hs⟩ := smooth_sep_hasSection (pullback.snd f g) x
  exact ⟨s ≫ pullback.fst _ _, by
    rw [Category.assoc,pullback.condition,← Category.assoc,hs,Category.id_comp]⟩

variable {R : Type} [CommRing R] [StrictHenselian R]

lemma smooth_strict_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (h : g (closedPoint R) ∈ Set.range f) : ∃ s, s ≫ f = g := by
  obtain ⟨s,hs⟩ := smooth_sep_lift f (Sp.map (residue R) ≫ g)
    (by rw [Scheme.Hom.comp_apply,spMap_field_closed]; exact h)
  obtain ⟨t,ht,-⟩ := exists_lift f g s hs
  exact ⟨t,ht⟩

lemma smooth_strict_pt_surj (f : X ⟶ Y) [Smooth f] [Surjective f] :
    Function.Surjective (f.pt (A := R)) := by
  intro p
  obtain ⟨s,hs⟩ := smooth_strict_lift f p.hom (f.surjective _)
  exact ⟨⟨s⟩,Scheme.pt.ext hs⟩

end OAI.NumberTheory.Transcendence.Hensel
