module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Palette.PaletteFull
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PointCycle.UniversalCore
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Universal cycle from diagonal palette
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Sh
set_option autoImplicit false

namespace PointCycle

variable {X Y U : Spc} (f : X ⟶ Y)

private def shadow (t : U ⟶ X) : pb f (t ≫ f) ⟶ pb f f :=
  pb.lift (pb.fst _ _) (pb.snd _ _ ≫ t) (pb.condition f (t ≫ f))

private lemma shadow_base (t : U ⟶ X) :
    IsPullback (shadow f t) (pb.snd _ _) (pb.snd _ _) t :=
  IsPullback.of_right (pb.isPullback f (t ≫ f)) rfl (pb.isPullback f f)

private lemma shadow_mark (t : U ⟶ X) :
    IsPullback t (mark f t) (diagonal f) (shadow f t) := by
  refine IsPullback.of_bot ?_ (pb.hom_ext rfl rfl) (shadow_base f t)
  change IsPullback t (𝟙 _) (𝟙 _) t
  exact IsPullback.of_vert_isIso ⟨rfl⟩

variable [ProperBC] [Concrete] [LynFacts] [CurveAPI] [CurveBeam] [CoverCompactAPI]
variable [CarouselTheory]

theorem painted {ℓ : ℕ} [Fact ℓ.Prime] [IsScheme Y]
    (inv : InvertibleOn Y ℓ)
    (a : Palette ℓ (diagonal (Lyn.π Y)))
    (test : ∀ (K : GeoFld) (t : spec K ⟶ Lyn Y) (u),
      IsPullback u (Lyn.π (spec K)) (pb.snd (Lyn.π Y) (Lyn.π Y)) t → a.Paints u) :
    Nonempty (PointCycle (Lyn.π Y) (inv.pull (Lyn.π _))) := by
  let v := Lyn.π Y
  have pv := (Lyn.facts Y).proper
  have := pv.finiteType.representable.scheme
  have sch {U' : Spc} [IsScheme U'] (t : U' ⟶ Y) : IsScheme (pb v t) :=
    (pv.base (pb.isPullback v t)).finiteType.representable.scheme
  refine ⟨Canon.make _ {
    bc := fun k => ProperBC.bc pv k inv
    local_bc := fun t _ _ k => ProperBC.bc (pv.base (pb.isPullback v t))
      (k.pull _) (inv.pull t)
    a := fun t => a.ink (shadow_mark v t)
    step := fun t => a.down (shadow v t)
    stable := fun t q => a.stable _ _ (h := shadow v (q.map t).x) (pb.hom_ext rfl rfl)
    onto := ?_ }⟩
  intro F U u hu q l n k
  let K : GeoFld := q.probe
  let t : spec K ⟶ Lyn Y := (q.map u).x
  let r := t ≫ v
  let m := (Lyn.pullback r).isoIsPullback _ _ (pb.isPullback v r)
  have hm : m.hom ≫ pb.snd v r = Lyn.π _ := by simp [m]
  have iv := inv.pull r
  obtain ⟨ζ,hζ⟩ := Mu.primitive_exists _ ((iv.pow (n+1)).atField (𝟙 (spec K)))
  have fin : FiniteMap (mark v t ≫ pb.snd v r) := .of_isIso (𝟙 _)
  refine a.onto (shadow_mark v t) iv m.hom hm fin
    ⟨(⟨K,𝟙 _⟩ : etale.Pt (spec K)).loc⟩ (test K t _ ?_)
    (pb.fst v r) hu ?_ n ((Mu.Basis.ofRoot ζ hζ).pull (pb.snd v r)) k l
  · exact (IsPullback.of_horiz_isIso (g := 𝟙 _) ⟨hm⟩).paste_horiz (shadow_base v t)
  · rintro _ ⟨x,rfl⟩
    exact ⟨ptMap q.x x,(ptMap_comp q.x u _).symm⟩

end PointCycle

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
