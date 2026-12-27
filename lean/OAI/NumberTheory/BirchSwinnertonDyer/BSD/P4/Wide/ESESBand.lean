module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Splitting.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide

universe v₁ u₁
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {V I K : Type}

/-!
## Section SES implies band SES

By taking two high poles differing by a prescribed band, we
obtain the local splittings from section splittings. Conversely,
lower the threshold on sections using the splittings on bands.
-/

/-- A bump for a given band; even allowing empty bands. -/
structure LiftBump (q : ℝ) (v : V) (k l : ℝ) where
  a : Pole V
  b : Pole V
  ha : q ≤ deg a
  kl : k = -b v
  lu : max k l = -a v
  step : Bump v a b

namespace LiftBump
variable {q : ℝ} {v : V} {k l : ℝ} (t : LiftBump q v k l)

lemma hb : q ≤ deg t.b := t.ha.trans (deg_mono t.step.le)
lemma l_le : l ≤ -t.a v := (le_max_right ..).trans t.lu.le

def build [Nontrivial V] (q : ℝ) (v : V) (k l : ℝ) : LiftBump q v k l :=
  let a := raiseTo q (anchor 0 v (max k l)) (other v)
  have h : a v = -(max k l) :=
    ((raiseTo_bump ..).away (other_ne _).symm).symm.trans (anchor.same ..)
  ⟨a, anchor a v k, raiseTo_deg .., anchor.depth ..,
    by rw [h, neg_neg], .update (h.le.trans (neg_le_neg (le_max_left ..)))⟩

def read (X : Wide V C) (hx : X.ceil ≤ q) : X.E t.b ⟶ (X.band v).B k l :=
  X.read v l (hx.trans t.hb) t.kl.le

lemma tr_mono (X : Wide V C) :
    Mono ((X.band v).tr (le_refl k) t.l_le) := by
  suffices ∀ (m : ℝ) (hm : max k l = m), Mono ((X.band v).tr (le_refl k)
      ((le_max_right ..).trans hm.le)) from this _ t.lu
  intro m hm
  rcases le_total k l with h | h
  · have := hm.symm.trans (max_eq_right h)
    subst_vars
    simp
    infer_instance
  · exact ((X.band v).empty (hm.symm.trans (max_eq_left h)).le).mono _

def split {X : Wide V C} (F : X.Frame) (hx : X.ceil ≤ q) :
    Splitting (X.inc (hx.trans t.ha) t.step.le) (t.read X hx) :=
  let S := F.bump' (hx.trans t.ha) t.step t.kl rfl
  let e := F.lift (hx.trans t.ha) t.step t.kl t.l_le
  let p := (F.band v).prefix k t.l_le
  { r := S.r
    s := e.section_
    zero := by rw [read, Data.inc_read]; exact X.short_read _ _ _ t.l_le
    i_r := S.i_r
    s_p := e.id
    total := by
      have := t.tr_mono X
      have hh : (X.band v).tr (le_refl k) t.l_le ≫ p.section_ = 𝟙 _ := by
        rw [← cancel_mono ((X.band v).tr (le_refl k) t.l_le),
          Category.assoc, p.id, Category.comp_id, Category.id_comp]
      change _ + t.read X hx ≫ p.section_ ≫ S.s = _
      rw [read, ← X.read_tr v _ t.kl.le le_rfl t.l_le, Category.assoc,
        reassoc_of% hh]
      exact S.total }

end LiftBump

section Point
variable [Nontrivial V] {X Y Z : Wide V C}
variable {f : X ⟶ Y} {g : Y ⟶ Z}

def Epic.band (e : Epic f) (G : Y.Frame) (v : V) (k l : ℝ) :
    SplitEpi ((f.localMap v).app ((e.fits v).refl k) ((e.fits v).refl l)) :=
  let t := LiftBump.build e.ceil v k l
  Splitting.finishEpic (t.read X e.x) (t.split G e.y).right (e.split t.hb)
    (f.read_app' _ _ (e.fits.refl _) v t.kl.le t.kl.le _ _)

namespace ESES

variable (e : ESES f g) (F : X.Frame) (G : Y.Frame) (H : Z.Frame)

def band (v : V) (k l : ℝ) : Splitting
    ((f.localMap v).app ((e.first v).refl k) ((e.first v).refl l))
    ((g.localMap v).app ((e.second v).refl k) ((e.second v).refl l)) :=
  let t := LiftBump.build e.ceil v k l
  Splitting.finishRight (t.split F e.x) (t.split G e.y) (t.split H e.z)
    (e.split t.ha) (e.split t.hb)
    (by rw [Hom.inc_onE, Hom.onE_inc]) (by rw [Hom.inc_onE, Hom.onE_inc])
    (f.read_app' _ _ (e.first.refl _) v t.kl.le t.kl.le _ _)
    (g.read_app' _ _ (e.second.refl _) v t.kl.le t.kl.le _ _)

/-- Recover exactness on sections at any triple of highs, without
the extra threshold. -/
def full {a} (hx : X.High a) (hy : Y.High a) (hz : Z.High a) :
    Splitting (f.onE hx hy (e.first.refl a)) (g.onE hy hz (e.second.refl a)) :=
  let v := Classical.arbitrary V
  have h := raiseTo_bump e.ceil a v
  Splitting.finishLeft (F.bump hx h) (G.bump hy h) (H.bump hz h)
    (e.split (raiseTo_deg ..)) (e.band F G H v _ _)
    (by rw [Hom.inc_onE, Hom.onE_inc]) (by rw [Hom.inc_onE, Hom.onE_inc])
    (f.read_app _ _ (e.first.refl _) v _) (g.read_app _ _ (e.second.refl _) v _)

end ESES
end Point

variable {T : TameSys C} [T.Law] {h : V → ℝ} {u : I → ℝ}
variable {q : I → ℝ} {v : I → V} {k l : I → ℝ}

structure LiftBump.Small (h : V → ℝ) (u : I → ℝ)
    (t : ∀ i, LiftBump (q i) (v i) (k i) (l i)) : Prop where
  place : Moderate u (fun i => h (v i))
  left : Moderate u k
  right : Moderate u l
  a : SmallPole h u (fun i => (t i).a)
  b : SmallPole h u (fun i => (t i).b)

variable {X Y Z : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
variable {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame} {H : ∀ i, (Z i).Frame}

namespace LiftBump.Small

lemma build [Nontrivial V] (mq : Moderate u q) (mv : Moderate u (fun i => h (v i)))
    (mk : Moderate u k) (ml : Moderate u l) :
    Small h u (fun i => LiftBump.build (q i) (v i) (k i) (l i)) :=
  have ma := ((SmallPole.zero h u).anchor mv (mk.max ml)).raiseTo mq
    (moderate_other _ _ v)
  ⟨mv, mk, ml, ma, ma.anchor mv mk⟩

variable {t : ∀ i, LiftBump (q i) (v i) (k i) (l i)}
variable (mt : Small h u t)
include mt

omit [T.Law] in
lemma read (hX : Tame T h u X) (hx : ∀ i, (X i).ceil ≤ q i) :
    T.GoodMap u (fun i => (t i).read (X i) (hx i)) :=
  hX.here.read mt.place mt.b mt.left mt.right _ _

lemma split (hF : Frame.Tame T h u F) (hx : ∀ i, (X i).ceil ≤ q i) :
    Splitting.Tame T u (fun i => (t i).split (F i) (hx i)) :=
  ⟨(hF.here.bump' mt.place mt.a mt.b _ _ (fun i => (t i).kl) (fun _ => rfl)).r,
   hF.lift mt.place mt.a mt.b mt.right _ _ _ _⟩

end LiftBump.Small

variable [Nontrivial V]

lemma Epic.Tame.band {e : ∀ i, Epic (f i)} (he : Epic.Tame T h u e)
    (hX : Wide.Tame T h u X) (hG : Frame.Tame T h u G)
    (mv : Moderate u (fun i => h (v i))) (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap u (fun i => ((e i).band (G i) (v i) (k i) (l i)).section_) :=
  have mt := LiftBump.Small.build he.here.ceil mv mk ml
  (mt.split hG (fun i => (e i).y)).s.comp ((he.here.split mt.b _).comp (mt.read hX _))

namespace ESES.Tame

variable {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e)
variable (hF : Frame.Tame T h u F) (hG : Frame.Tame T h u G) (hH : Frame.Tame T h u H)
include he hF hG hH

lemma band (hg : MapTame T h u g)
    (mv : Moderate u (fun i => h (v i))) (mk : Moderate u k) (ml : Moderate u l) :
    Splitting.Tame T u (fun i => (e i).band (F i) (G i) (H i) (v i) (k i) (l i)) :=
  have mt := LiftBump.Small.build he.here.ceil mv mk ml
  ⟨(mt.split hG _).s.comp
      (((he.here.split mt.b _).r.sub ((hg.here.onE mt.b mt.b _ _ _).comp
        ((mt.split hH _).r.comp ((he.here.split mt.a _).s.comp
          ((hG.obj.here.inc mt.a mt.b _ _).comp (he.here.split mt.b _).r))))).comp
          (mt.read hF.obj _)),
   (mt.split hH _).s.comp ((he.here.split mt.b _).s.comp (mt.read hG.obj _))⟩

lemma full (hf : MapTame T h u f) (hg : MapTame T h u g)
    {a} (ma : SmallPole h u a)
    (hx : ∀ i, (X i).High (a i)) (hy : ∀ i, (Y i).High (a i)) (hz : ∀ i, (Z i).High (a i)) :
    Splitting.Tame T u (fun i => (e i).full (F i) (G i) (H i) (hx i) (hy i) (hz i)) :=
  let w (_ : I) := Classical.arbitrary V
  have mw : Moderate u (fun i => h (w i)) := .const u (h (Classical.arbitrary V))
  have mb := ma.raiseTo he.here.ceil mw
  have k := (mb.eval w).neg
  have l := (ma.eval w).neg
  have hi := he.here.split mb (fun _ => raiseTo_deg ..)
  have t := hF.here.bump mw ma mb hx (fun _ => raiseTo_bump ..)
  have bh := he.band hF hG hH hg mw k l
  ⟨((hG.obj.here.inc ma mb hy _).comp hi.r).comp t.r,
    ((hH.obj.here.inc ma mb hz _).comp (hi.s.sub ((((hi.s.comp
      (hG.obj.here.read mw mb k l _ _)).comp bh.r).comp t.s).comp
        (hf.here.onE mb mb _ _ (fun i => (e i).first.refl _))))).comp (hG.here.bump mw ma mb hy _).r⟩

end ESES.Tame
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
