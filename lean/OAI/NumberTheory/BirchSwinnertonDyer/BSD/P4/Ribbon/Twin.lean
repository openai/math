module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FatEpic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

structure Leg (C : Context) (X : Ribbon) where
  hx : X.Valid C
  v : Place ℚ
  b : ℝ → ℝ
  le : X.width ≤ b
  fixed : ∀ i, i ∉ X.leaves → b i = X.width i
  fat : (X.reset v b).Fat
  q : ℝ
  pay : (X.reset v b).resetFee v X.width ≤ q

namespace Leg

section
variable {X A : Ribbon}

variable (s : Leg C X)

abbrev Y := X.reset s.v s.b
abbrev R := s.Y.rectangle
abbrev roof := Finsupp.single s.v s.q
abbrev lower (a : Pole (Place ℚ)) := a - s.roof

lemma out (i) (hi : i ∉ X.star.face) : s.b i = X.width i :=
  s.fixed i fun h => hi ((X.mem_leaves).mp h).1
lemma hy : s.Y.Valid C := s.hx.reset _ _ s.out
lemma ay : s.Y.axes C ⊆ X.axes C := (live_reset _ _ _ s.out).subset
lemma hr : s.R.Valid C := s.fat.valid s.hy ∅

lemma ar : s.R.axes C ⊆ X.axes C := (live_keep ..).trans s.ay

lemma raise : X.Restrict s.Y := ⟨le_rfl,rfl,rfl,X.le_reset _ s.le⟩
lemma back : s.Y.Reset X s.v := (Reset.reset _ _ _ s.fixed).symm
lemma back_link : Link C s.Y X := s.back.link s.hy s.hx
lemma raise_link : Link C X s.Y := s.raise.link s.hx s.hy

lemma nn : 0 ≤ s.q := (resetFee_nonneg ..).trans s.pay

lemma linkAny (ha : A.Valid C) (r : A.Restrict s.Y) :
    Link C A X :=
  (r.link ha s.hy).trans s.back_link

lemma fitsAny (ha : A.Valid C) (r : A.Restrict s.Y) :
    (res C A X).Fits (s.Y.resetShift X s.v) := by
  rw [← (r.link ha s.hy).comp s.back_link, ← mul_one (s.Y.resetShift X s.v)]
  exact (r.fits ha s.hy).comp (s.back.fits s.hy s.hx)

lemma allowsAny (ha : A.Valid C) (r : A.Restrict s.Y) (a) :
    (res C A X).Allows (s.lower a) a := by
  apply (s.fitsAny ha r).allows
  rw [resetShift, Fee.shift_pay, lower]
  exact (add_le_add le_rfl (Finsupp.single_le_single.mpr s.pay)).trans
    (sub_add_cancel a s.roof).le

lemma overAny (ha : A.Valid C) (r : A.Restrict s.Y) {S}
    (ea : A.axes C ⊆ S) (ex : X.axes C ⊆ S) :
    (res C A X).Over (C.inBlock S) := by
  have ey := s.ay.trans ex
  rw [← (r.link ha s.hy).comp s.back_link]
  exact ((r.over ha s.hy).mono (C.inBlock_mono (Set.union_subset ea ey))).comp
    ((s.back.over s.hy s.hx).mono (C.inBlock_mono (Set.union_subset ey ex)))
    (ha.frame_over.mono (C.inBlock_mono ea))
    (s.hx.frame_over.mono (C.inBlock_mono ex))

lemma edge : s.R.Restrict s.Y := .keep ..
lemma edge_link : Link C s.R s.Y := s.edge.link s.hr s.hy

lemma link : Link C s.R X := s.linkAny s.hr s.edge

lemma allows (a) : (res C s.R X).Allows (s.lower a) a :=
  s.allowsAny s.hr s.edge a

lemma bump (a) : Bump s.v (s.lower a) a :=
  ⟨sub_le_self _ (Finsupp.single_nonneg.mpr s.nn), fun h => by simp [lower, roof,Ne.symm h]⟩

abbrev epic : Epic (res C s.R s.Y) := s.fat.epic s.hy ∅

/-- Reserve at the lowered pole. -/
def cost : ℝ := max ((X.wide C).ceil) s.epic.ceil

lemma le_cost : (X.wide C).ceil ≤ s.cost := le_max_left ..
lemma epic_le : s.epic.ceil ≤ s.cost := le_max_right ..
lemma rect_le : (s.R.wide C).ceil ≤ s.cost := s.epic.x.trans s.epic_le

variable {a : Pole (Place ℚ)}

def take (h : s.cost ≤ deg a) : (X.wide C).E a ⟶ (s.R.wide C).E a :=
  (res C X s.Y).onE (s.le_cost.trans h) (s.epic.y.trans <| s.epic_le.trans h)
    ((s.raise.fits s.hx s.hy).refl _) ≫ (s.epic.split (s.epic_le.trans h)).section_

lemma high (h : s.cost ≤ deg (s.lower a)) : (X.wide C).High a :=
  (s.le_cost.trans h).trans (deg_mono (s.bump a).le)

abbrev drop (h : s.cost ≤ deg (s.lower a)) : (s.R.wide C).E (s.lower a) ⟶ (X.wide C).E a :=
  (res C s.R X).onE (s.rect_le.trans h) (s.high h) (s.allows a)

lemma take_drop (h : s.cost ≤ deg (s.lower a)) :
    s.take h ≫ s.drop h = (X.wide C).inc (s.le_cost.trans h) (s.bump a).le := by
  have e := s.allowsAny s.hy (.refl _) a
  have k := s.epic_le.trans h
  unfold take drop
  rw [Category.assoc, Hom.congr_onE (s.edge_link.comp s.back_link).symm,
    ← Hom.onE_onE _ (s.epic.y.trans k) _ (s.epic.fits.refl _) e,
    (s.epic.split k).id_assoc, Hom.onE_onE,
    Hom.congr_onE (s.raise_link.cancel s.back_link)]
  exact Hom.onE_id ..

/-! A single leg suffices away from its place. -/

variable {w : Place ℚ}
lemma fine (hw : w ≠ s.v) : ((res C s.R X).localMap w).Fits 1 := by
  simpa only [resetShift_away _ _ hw] using s.fitsAny s.hr s.edge w

def band (hw : w ≠ s.v) (k l) :
    SplitEpi (((res C s.R X).localMap w).app ((s.fine hw).refl k) ((s.fine hw).refl l)) :=
  have j := s.raise.fits s.hx s.hy w
  have i := s.epic.fits w
  have g : ((res C s.Y X).localMap w).Fits 1 := by
    simpa only [resetShift_away _ _ hw] using s.back.fits s.hy s.hx w
  let e := s.epic.band (s.Y.frame C) w k l
  ⟨((res C X s.Y).localMap w).app (j.refl k) (j.refl l) ≫ e.section_, by
    have eq₁ : (res C s.R X).localMap w =
        (res C s.R s.Y).localMap w ≫ (res C s.Y X).localMap w := by
      rw [← Hom.localMap_comp, s.edge_link.comp s.back_link]
    have eq₂ : (res C X s.Y).localMap w ≫ (res C s.Y X).localMap w = 𝟙 _ := by
      rw [← Hom.localMap_comp, s.raise_link.cancel s.back_link, Hom.localMap_id]
    rw [Category.assoc, Band.Hom.congr_app eq₁,
      ← Band.Hom.app_app (i.refl k) (i.refl l) (g.refl k) (g.refl l),
      e.id_assoc, Band.Hom.app_app, Band.Hom.congr_app eq₂, Band.Hom.app_id_self]⟩
end

variable {X A : I → Ribbon} {a : I → Pole (Place ℚ)}

variable {s : ∀ i, Leg C (X i)}

/-- The additional geometric hypotheses besides control on X. -/
structure Basic (u : I → ℝ) (s : ∀ i, Leg C (X i)) : Prop where
  v : ExpLin u (fun i => (s i).v.sizeR)
  b : ExpLin (fun x : I × ℝ => u x.1) (fun x => (s x.1).b x.2)
  q : ExpLin u (fun i => (s i).q)
  gap : Gapped u (fun i => (s i).Y)

namespace Basic
variable (hs : Basic u s)
include hs

lemma lower (ha : SmallPole Place.sizeR u a) :
    SmallPole Place.sizeR u (fun i => (s i).lower (a i)) :=
  ha.sub (.single hs.v.moderate hs.q.moderate)

lemma Y_geo (hx : Geo u X) : Geo u (fun i => (s i).Y) :=
  hx.reset hs.v hs.b

lemma cost (hx : Geo u X) (card : ExpLin u (fun i => (X i).leaves.card)) :
    ExpLin u (fun i => (s i).cost) :=
  have g := hs.Y_geo hx
  (hx.ceil card C).max (((g.ceil card C).add (g.bonus card hs.gap)).congr
    fun _ => (Fat.epic_ceil ..).symm)

variable (hx : Ctrl C u X)
include hx

lemma Y : Ctrl C u (fun i => (s i).Y) :=
  hx.reset_of hs.v hs.b fun i => (s i).out

lemma R : Ctrl C u (fun i => (s i).R) :=
  (hs.Y hx).fat_keep (fun i => (s i).fat) _

lemma fat : Epic.Tame C.tame Place.sizeR u (fun i => (s i).epic) :=
  (hs.Y hx).fat_epic _ hs.gap _

lemma band {w : I → Place ℚ} (hw : ∀ i, w i ≠ (s i).v)
    {k l} (mw : Moderate u (fun i => (w i).sizeR)) (mk : Moderate u k) (ml : Moderate u l) :
    C.tame.GoodMap u (fun i => ((s i).band (hw i) (k i) (l i)).section_) :=
  (((restrict_tame hx (hs.Y hx) fun i => (s i).raise).here.localMap mw).app mk ml mk ml _ _).comp
    ((hs.fat hx).band (hs.R hx).tame (hs.Y hx).frame_tame mw mk ml)

lemma take (ha : SmallPole Place.sizeR u a) (h : ∀ i, (s i).cost ≤ deg (a i)) :
    Cheap C u (fun i => (X i).axes C) (fun i => (s i).take (a := a i) (h i)) := by
  refine ⟨?_, ((restrict_tame hx (hs.Y hx) fun i => (s i).raise).here.onE ha ha _ _ _).comp
    ((hs.fat hx).here.split ha _)⟩

  intro i
  let l := s i
  apply ((((l.raise.over l.hx l.hy).mono (C.inBlock_mono
    (Set.union_subset (Set.Subset.refl _) l.ay))).onE _ _ _)).comp
  exact fun _ _ => C.inBlock_mono l.ay (l.fat.epic_over l.hy _ _ _ _ _)

lemma resAny (ha : Ctrl C u A) (r : ∀ i, (A i).Restrict (s i).Y) :
    MapTame C.tame Place.sizeR u (fun i => res C (A i) (X i)) := by
  have hy := hs.Y hx
  have back i := (s i).back
  have eq := funext fun i => ((r i).link (ha.valid i) (hy.valid i)).comp (s i).back_link
  rw [← eq]
  exact (restrict_tame ha hy r).comp (reset_tame hy hx back)
    ha.frame_tame hx.frame_tame (.one ..) (reset_fee_tame hy hx back)
    (fun i => (r i).fits (ha.valid i) (hy.valid i))
    (fun i => (back i).fits (hy.valid i) (hx.valid i))

lemma forward : MapTame C.tame Place.sizeR u (fun i => res C (s i).R (X i)) :=
  hs.resAny hx (hs.R hx) fun i => (s i).edge

lemma drop (ha : SmallPole Place.sizeR u a) (h : ∀ i, (s i).cost ≤ deg ((s i).lower (a i))) :
    Cheap C u (fun i => (X i).axes C) (fun i => (s i).drop (h i)) := by
  refine ⟨?_,(hs.forward hx).here.onE (hs.lower ha) ha _ _ _⟩

  exact fun i => ((s i).overAny (s i).hr (s i).edge (s i).ar le_rfl).onE _ _ _

end Basic
end Leg
end BSD.P4.Ribbon


namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

structure Twin (C : Context) (X : Ribbon) where
  l : Leg C X
  r : Leg C X
  apart : l.v ≠ r.v

namespace Twin

section
variable {X : Ribbon} (s : Twin C X) {a : Pole (Place ℚ)}

def roof : ℝ := max s.l.cost s.r.cost + s.l.q + s.r.q
abbrev both (a : Pole (Place ℚ)) := s.l.lower (s.r.lower a)

lemma le_roof : (X.wide C).ceil ≤ s.roof :=
  s.l.le_cost.trans <| le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_max_left ..) s.l.nn) s.r.nn

variable (h : s.roof ≤ deg a)
include h

lemma both_pay : max s.l.cost s.r.cost ≤ deg (s.both a) := by
  simpa [roof, both, Leg.lower, Leg.roof, deg_sub, le_sub_iff_add_le] using h

lemma right : s.r.cost ≤ deg (s.r.lower a) :=
  ((le_max_right ..).trans (s.both_pay h)).trans (deg_mono (s.l.bump _).le)

lemma left : s.l.cost ≤ deg (s.l.lower a) :=
  ((le_max_left ..).trans (s.both_pay h)).trans
    (deg_mono (sub_le_sub (s.r.bump _).le le_rfl))

lemma full : (X.wide C).High a := s.le_roof.trans h

lemma high : (X.wide C).High (s.both a) :=
  s.l.le_cost.trans <| (le_max_left ..).trans (s.both_pay h)

omit h in
lemma k : -a s.l.v = -s.r.lower a s.l.v :=
  congrArg Neg.neg ((s.r.bump _).away s.apart).symm

omit h in
lemma m : -s.l.lower a s.l.v = -s.both a s.l.v := by
  change -((a - _) _) = -((s.r.lower a - _) _)
  rw [Finsupp.sub_apply, Finsupp.sub_apply, (s.r.bump _).away s.apart]

abbrev hL : (X.wide C).High (s.l.lower a) :=
  s.l.le_cost.trans (s.left h)

abbrev hR : (X.wide C).High (s.r.lower a) :=
  s.r.le_cost.trans (s.right h)

abbrev first (h : s.roof ≤ deg a) :=
  (X.frame C).bump (s.hL h) (s.l.bump _)

abbrev rear (h : s.roof ≤ deg a) :=
  (X.frame C).bump' (s.high h) (s.l.bump _) s.k s.m

def p (h : s.roof ≤ deg a) : (X.wide C).E a ⟶ (X.wide C).E (s.r.lower a) :=
  (X.wide C).read s.l.v _ (s.full h) le_rfl ≫ (s.rear h).s

abbrev rest (h : s.roof ≤ deg a) :=
  𝟙 _ - s.p h ≫ (X.wide C).inc (s.hR h) (s.r.bump _).le

def leftLift (h : s.roof ≤ deg a) : (X.wide C).E a ⟶ (s.l.R.wide C).E (s.l.lower a) :=
  s.rest h ≫ (s.first h).r ≫ s.l.take (s.left h)

def rightLift (h : s.roof ≤ deg a) : (X.wide C).E a ⟶ (s.r.R.wide C).E (s.r.lower a) :=
  s.p h ≫ s.r.take (s.right h)

/-- Joint splitting of the two rectangle maps. -/
lemma total : s.leftLift h ≫ s.l.drop (s.left h) +
    s.rightLift h ≫ s.r.drop (s.right h) = 𝟙 _ := by
  have zero : s.rest h ≫ (X.wide C).read s.l.v (-s.l.lower a s.l.v) (s.full h) le_rfl = 0 := by
    rw [rest, Preadditive.sub_comp, Category.id_comp, Category.assoc, Data.inc_read,
      p, Category.assoc, (s.rear h).s_p, Category.comp_id, sub_self]
  rw [leftLift, rightLift, Category.assoc, Category.assoc, Leg.take_drop,
    (s.first h).factor_i _ zero, Category.assoc, Leg.take_drop, rest, sub_add_cancel]

end

variable {X : I → Ribbon} {s : ∀ i, Twin C (X i)}

structure Basic (u : I → ℝ) (s : ∀ i, Twin C (X i)) : Prop where
  l : Leg.Basic u (fun i => (s i).l)
  r : Leg.Basic u (fun i => (s i).r)

namespace Basic

lemma roof (hs : Basic u s) (g : Geo u X)
    (card : ExpLin u (fun i => (X i).leaves.card)) :
    ExpLin u (fun i => (s i).roof) :=
  (((hs.l.cost g card).max (hs.r.cost g card)).add hs.l.q).add hs.r.q

private lemma bump' {Z : Ribbon} (hz : Z.Valid C) {v a b k l}
    (ha : (Z.wide C).High a) (hab : Bump v a b) (hk : k = -b v) (hl : l = -a v) :
    ((Z.frame C).bump' ha hab hk hl).Over (C.inBlock (Z.axes C)) := by
  subst k l
  exact hz.frame_over.bump ha hab

variable (hs : Basic u s) (hx : Ctrl C u X)
  {a : I → Pole (Place ℚ)} (ha : SmallPole Place.sizeR u a)
  (h : ∀ i, (s i).roof ≤ deg (a i))
include hs hx ha

private lemma p : Cheap C u (fun i => (X i).axes C) (fun i => (s i).p (h i)) :=
  have v := hs.l.v.moderate
  have r := hs.r.lower ha
  ⟨fun i => ((hx.valid i).wide_over.read _ _ _ _).comp (bump' (hx.valid i) _ _ _ _).s,
    (hx.tame.here.read v ha (ha.eval _).neg ((hs.l.lower ha).eval _).neg _ _).comp
      (hx.frame_tame.here.bump' v (hs.l.lower r) r _ _ _ _).s⟩

lemma rightLift :
    Cheap C u (fun i => (X i).axes C) (fun i => (s i).rightLift (h i)) :=
  (hs.p hx ha h).comp (hs.r.take hx (hs.r.lower ha) _)

lemma leftLift :
    Cheap C u (fun i => (X i).axes C) (fun i => (s i).leftLift (h i)) := by
  have top i := (s i).full (h i)
  have m := hs.l.lower ha
  refine ((Cheap.id (fun i => (hx.valid i).wide_over.E (top i)) (hx.tame.here.E ha top)).sub
    ((hs.p hx ha h).comp ?_)).comp (Cheap.comp ?_ (hs.l.take hx m (fun i => (s i).left (h i))))
  · exact ⟨fun i => (hx.valid i).wide_over.inc _ _,
      hx.tame.here.inc (hs.r.lower ha) ha _ _⟩
  · exact ⟨fun i => ((hx.valid i).frame_over.bump _ _).r,
      (hx.frame_tame.here.bump hs.l.v.moderate m ha _ _).r⟩

end Basic
end Twin

/-! ## Standard enlargement -/

section
variable {X : Ribbon}

def Leg.raiseAt (hx : X.Valid C) (v : Place ℚ) : Leg C X where
  hx := hx
  v := v
  b := X.raised
  le := X.le_raised
  fixed _ := X.raised_off
  fat := hx.fat_raise v
  q := X.raiseFee v
  pay := le_rfl

def Twin.standard (hx : X.Valid C) : Twin C X :=
  ⟨.raiseAt hx .two, .raiseAt hx (.infinite ()), by simp [Leg.raiseAt, Place.two]⟩

end

variable {X : I → Ribbon}

lemma Geo.raiseAt (hx : Geo u X) (card : ExpLin u (fun i => (X i).leaves.card))
    (valid : ∀ i, (X i).Valid C) {v : I → Place ℚ} (hv : ExpLin u (fun i => (v i).sizeR)) :
    Leg.Basic u (fun i => .raiseAt (valid i) (v i)) :=
  ⟨hv, hx.raised, hx.raiseFee card hv, hx.gapped_raise (fun i => (valid i).pos) _⟩

lemma Geo.twin (hx : Geo u X) (card : ExpLin u (fun i => (X i).leaves.card))
    (valid : ∀ i, (X i).Valid C) :
    Twin.Basic u (fun i => .standard (valid i)) :=
  ⟨hx.raiseAt card valid (.const ..), hx.raiseAt card valid (.const ..)⟩

lemma Ctrl.twin (hx : Ctrl C u X) : Twin.Basic u (fun i => .standard (hx.valid i)) :=
  hx.toGeo.twin hx.leaves_card.expLin hx.valid

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
