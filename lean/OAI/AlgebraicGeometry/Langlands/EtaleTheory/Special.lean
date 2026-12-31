module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.Window
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Special fibers of sheets -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space IsLocalRing Polynomial
open scoped Ideal.Quotient

variable {R : Type} [CommRing R] [IsLocalRing R] {U : Spc}

structure Special (f : U ⟶ spec R) where
  space : Spc
  i : space ⟶ U
  g : space ⟶ spec (ResidueField R)
  sq : IsPullback i g f (sp (residue R))

namespace Sheet

variable (s : Sheet U) (f : U ⟶ spec R)

abbrev ideal : Ideal s.A := (maximalIdeal R).map (s.base f)
abbrev residueRing := s.A ⧸ s.ideal f
abbrev red : s.A →+* s.residueRing f := Ideal.Quotient.mk _

def residueBase : ResidueField R →+* s.residueRing f :=
  Ideal.quotientMap _ (s.base f) (Ideal.map_le_iff_le_comap.mp le_rfl)

lemma red_base (x) :
    s.residueBase f (residue R x) = s.red f (s.base f x) := rfl

lemma residueSquare :
    IsPullback (sp (s.red f)) (sp (s.residueBase f))
      (s.u ≫ f) (sp (residue R)) := by
  rw [← s.sp_base f]
  apply isPullback_of_app
  · rw [← sp_comp,← sp_comp]
    rfl
  · intro A a b e _
    refine CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => ?_)
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ConcreteCategory.congr_hom e x
  · intro A a b e
    change aff s.A ⟶ A at a
    change aff (ResidueField R) ⟶ A at b
    have w (x) : a (s.base f x) = b (residue R x) := ConcreteCategory.congr_hom e x
    have l : s.ideal f ≤ RingHom.ker a.hom.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change a _ = 0
      rw [w,show residue R x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact map_zero b.hom
    refine ⟨ofRingMap (Ideal.Quotient.lift _ a.hom.toRingHom (fun _ h => l h)),?_,?_⟩
    · rfl
    · refine CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => ?_)
      obtain ⟨x,rfl⟩ := residue_surjective x
      exact w x

variable {f} (D : Special f)

def inc : spec (s.residueRing f) ⟶ D.space :=
  D.sq.lift (sp (s.red f) ≫ s.u) (sp (s.residueBase f))
    ((Category.assoc ..).trans (s.residueSquare f).w)

lemma inc_g : s.inc D ≫ D.g = sp (s.residueBase f) := D.sq.lift_snd ..

lemma inc_square : IsPullback (sp (s.red f)) (s.inc D) s.u D.i := by
  refine .of_bot ?_ (D.sq.lift_fst ..).symm D.sq
  rw [inc_g]
  exact s.residueSquare _

abbrev special : Sheet D.space where
  A := s.residueRing f
  u := s.inc D
  op := s.op.base (s.inc_square D)

lemma special_through {K : Type} [Field K] (p : spec K ⟶ D.space) :
    (s.special D).Through p ↔ s.Through (p ≫ D.i) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.comp (s.red f), by rw [sp_comp,Category.assoc,(s.inc_square D).w]; rfl⟩
  · rintro ⟨_,e⟩
    let u := (s.inc_square D).lift _ _ e
    exact ⟨ringOfSpec u, by rw [sp_ringOfSpec]; exact (s.inc_square D).lift_snd ..⟩

variable {s} {t w : Sheet U}

lemma Cover.special (h : Cover s t) : Cover (s.special D) (t.special D) := by
  intro _ _ _
  rw [special_through,special_through]
  exact h _

lemma Link.lift_red (l : Link s t) :
    ∃ k : Link (s.special D) (t.special D),
      k.hom.comp (s.red f) = (t.red f).comp l.hom := by
  let sq := s.inc_square D
  have e : (sp (t.red f) ≫ sp l.hom) ≫ s.u = t.inc D ≫ D.i := by
    rw [Category.assoc,l.eqn,(t.inc_square D).w]
  refine ⟨⟨ringOfSpec (sq.lift _ _ e),?_⟩,?_⟩
  · rw [sp_ringOfSpec]
    exact sq.lift_snd ..
  apply sp_injective'
  change sp ((ringOfSpec (sq.lift _ _ e)).comp _) = _
  rw [sp_comp,sp_comp,sp_ringOfSpec,sq.lift_fst]

lemma Overlap.special {i : Link s w} {j : Link t w} (h : Overlap i j)
    (i' : Link (s.special D) (w.special D)) (j' : Link (t.special D) (w.special D)) :
    Overlap i' j' where
  both := by
    intro _ _ p
    rw [special_through,special_through,special_through]
    exact h.both

lemma Basic.special {x : s.A} (h : Basic s t x) :
    Basic (s.special D) (t.special D) (s.red f x) := by
  intro _ _ a
  rw [special_through, Category.assoc]
  change t.Through (sp a ≫ s.inc D ≫ D.i) ↔ _
  rw [← (s.inc_square D).w,← Category.assoc,← sp_comp,h]
  rfl

variable (s f)

def reval (x : s.A) : (ResidueField R)[X] →+* s.residueRing f :=
  eval₂RingHom (s.residueBase f) (s.red f x)

lemma reval_map (x : s.A) (p : R[X]) :
    s.reval f x (p.map (residue R)) = s.red f (s.eval f x p) := by
  change eval₂ _ _ _ = s.red f (eval₂ _ _ _)
  rw [eval₂_map,hom_eval₂]
  rfl

lemma reval_integral {x : s.A} (h : (s.eval f x).IsIntegral) :
    (s.reval f x).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (mapRingHom (residue R))
  have e : (s.reval f x).comp (mapRingHom (residue R)) =
      (s.red f).comp (s.eval f x) := RingHom.ext (s.reval_map f x)
  rw [e]
  exact .trans _ _ h (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)

end Sheet
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
