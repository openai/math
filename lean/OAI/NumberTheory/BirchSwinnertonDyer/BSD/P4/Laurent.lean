module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Press
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Round.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame

/-!
# Division on the Laurent stream
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

namespace Tide.Regular

variable {X : Tide V C} (rX : X.Regular) {q r : ℝ} (e : q ≤ r)
  (w : V)

include rX

lemma strict : ((X.inc e).localMap w).StrictIso := ⟨X.fits e w,rX e w⟩

def backBand : (X.X r).band w ⟶ (X.X q).band w :=
  have := (rX.strict e w).isIso
  inv ((X.inc e).localMap w)

lemma backBand_fits : (rX.backBand e w).Fits 1 :=
  have := (rX.strict e w).isIso
  (rX.strict e w).inv_fits

lemma backBand_app (k l) :
    (rX.backBand e w).app ((rX.backBand_fits e w).refl k) ((rX.backBand_fits e w).refl l)
    = rX.back e w k l := by
  have := (rX.strict e w).isIso
  symm
  have inst := rX e w k l
  apply IsIso.inv_eq_of_hom_inv_id
  exact Band.Hom.app_inv_cancel ..

end Tide.Regular


namespace XTide
open Depth DSeq BSD.P3.Vol
variable [CostCat C] {h : V → ℝ}

namespace Playback
variable {X : XTide v C} (D : Playback X) {q r : ℝ}

abbrev back (rX : X.Regular) (e : q ≤ r) (w : V) : X.L r w ⟶ X.L q w :=
  (rX.backBand e w).laurent ((D.atQ r).band w) ((D.atQ q).band w)

variable (rX : X.Regular) (e : q ≤ r) (w : V)

lemma back_drop : (D.back rX e w).Drop 0 :=
  (rX.backBand_fits e w).laurent_drop ..

@[reassoc (attr := simp)] lemma α_back : D.α e w ≫ D.back rX e w = 𝟙 _ := by
  have := (rX.strict e w).isIso
  simp [α,back,Tide.Regular.backBand]

@[reassoc (attr := simp)] lemma back_α : D.back rX e w ≫ D.α e w = 𝟙 _ := by
  have := (rX.strict e w).isIso
  simp [α,back,Tide.Regular.backBand]

end Playback

variable {I : Type} {u q r : I → ℝ} {c : ℝ}
  {X : I → XTide v C} {D : ∀ i, Playback (X i)}


namespace Divisible
variable (d : Divisible h u c X) (m : Playback.Good h u D)
  (mq : Poly u q) (mr : Poly u r) (e : q ≤ r)
  {w : I → V} (mw : Moderate u fun i => h (w i))

include d mq mr mw

lemma backBand (hw : ∀ i, w i ≠ v) :
    Band.MapTame (tameSys C) u fun i => (@d.regular i).backBand (e i) (w i) := by
  intro J z f mf
  have t := d.reindex f mf
  have a := mf.trans (mq.comp _)
  have b := mf.trans (mr.comp _)
  have c := (mw.comp f).mono mf
  exact Band.MapTest.of_strict ((t.tame.frame b).band c) ((t.tame.frame a).band c)
    (fun _ => Tide.Regular.backBand_fits _ _ _)
    fun mk ml => (t.band.here a b (fun _ => e _) c (fun _ => hw _) mk ml).congr
      fun _ => (Tide.Regular.backBand_app ..).symm

include m

lemma back (hw : ∀ i, w i ≠ v) :
    DSeq.Tame (tameSys C) u fun i => (D i).back (d.regular i) (e i) (w i) :=
  (d.backBand mq mr e mw hw).laurent ((m.coord mr).band mw) ((m.coord mq).band mw)
    (.one ..) (fun _ => Tide.Regular.backBand_fits _ _ _)


omit d mq mr mw m

private structure Wins {L R : I → DSeq C} (u : I → ℝ) (l : I → Label)
    (f : ∀ i, (L i).prop ⟶ (R i).prop) : Prop where
  iso (i) : IsIso (f i)
  price (g : ∀ i, (R i).prop ⟶ (L i).prop) (e : ∀ i, f i ≫ g i = 𝟙 _) :
    PWt u l 0 fun i => (g i).mat

private lemma wins {L R : I → DSeq C} {l : I → Label}
    {f : ∀ i, (L i).prop ⟶ (R i).prop} (g : ∀ i, (R i).prop ⟶ (L i).prop)
    (p : PWt u l 0 fun i => (g i).mat)
    (fg : ∀ i, f i ≫ g i = 𝟙 _) (gf : ∀ i, g i ≫ f i = 𝟙 _) :
    Wins u l f where
  iso i := ⟨g i,fg i,gf i⟩
  price k fk := p.congr fun i => congrArg _ (by
    rw [← Category.comp_id (g i),← fk i,← Category.assoc,gf,Category.id_comp])

include d m mq mr

private lemma here (hw : ∀ i, w i = v) :
    Wins u (fun i => label c (r i)) (fun i => (m.point i).step (e i) (w i)) := by
  have eq := funext hw
  subst w
  have p : Round h c u D q r := ⟨d,m,mq,mr,e⟩
  obtain ⟨g,hg⟩ := p.trace
  exact wins g hg.price hg.left hg.right


include mw

private lemma there (hw : ∀ i, w i ≠ v) :
    Wins u (fun i => label c (r i)) (fun i => (m.point i).step (e i) (w i)) := by
  have p := (d.back m mq mr e mw hw).pwt_drop_K (.const _ 0) _ (XTide.regular mr c)
    (fun i => by rw [mul_zero]; exact (D i).back_drop ..)
  exact wins (fun i => (p.pacts i).arrow) p
    (fun i => ofLiteralEq ((D i).α_back ..))
    (fun i => ofLiteralEq ((D i).back_α ..))

private lemma overall :
    Wins u (fun i => label c (r i)) (fun i => (m.point i).step (e i) (w i)) := by
  let a := Subtype.val (p := fun i => w i = v)
  let b := Subtype.val (p := fun i => w i ≠ v)
  have A := (d.reindex a (.refl _)).here (m.test a (.refl _)) (mq.comp _) (mr.comp _)
    (fun _ => e _) (w := w ∘ a) (fun i => i.2)
  have B := (d.reindex b (.refl _)).there (m.test b (.refl _)) (mq.comp _) (mr.comp _)
    (fun _ => e _) (mw.comp _) (fun i => i.2)
  constructor
  · intro i
    by_cases hw : w i = v
    · exact A.iso ⟨i,hw⟩
    · exact B.iso ⟨i,hw⟩
  · intro g fg
    exact DWt.glue (fun i => w i = v) (A.price _ (fun _ => fg _)) (B.price _ (fun _ => fg _))


/-- Uniform price on Laurent division (left inverse criterion). -/
lemma price (g : ∀ i, ((X i).L (r i) (w i)).prop ⟶ ((X i).L (q i) (w i)).prop)
    (fg : ∀ i, (m.point i).step (e i) (w i) ≫ g i = 𝟙 _) :
    PWt u (fun i => label c (r i)) 0 (fun i => (g i).mat) :=
  (d.overall m mq mr e mw).price g fg

end Divisible

namespace Full
variable {X : XTide v C} (d : Full h c X) {D : Playback X} (m : Playback.Nice h D)
  {q r : ℝ} (e : q ≤ r)

include d m

lemma step_iso (w) : IsIso (m.step e w) :=
  (d.overall m (.const _ q) (.const _ r) (fun _ => e) (.const _ (h w))).iso ()

lemma outBack {w} (hw : w ≠ v) :
    ∃ g, m.step e w ≫ g = 𝟙 _ ∧ g.mat.Drop 0 :=
  let drop := D.back_drop (d.regular ()) e w
  let f := (d.back m (.const _ q) (.const _ r) (fun _ => e)
    (.const _ (h w)) (fun _ => hw)).pacts () drop
  ⟨f.arrow, ofLiteralEq (D.α_back ..), drop⟩

end Full
end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
