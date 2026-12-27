module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Eliminate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Reach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Covering a system at high enough poles

At sufficiently wide poles the sections of the target are covered
(up to one fee) by finitely many sources at the same pole. This is
the shape obtained, for instance, by raising leaf widths at one place,
activating from a singleton and coming back, and likewise at endpoints
built as split quotients.

Here we descend all the gauge estimates through such covers. For band
estimates use a cover at any auxiliary place.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]


structure Cover {J : Type} (X : J → XTide v C) (Y : XTide v C) where
  post (j : J) : (X j).toTide ⟶ Y.toTide
  bill : ℝ → ℝ
  src (j : J) (q) : ((X j).X q).ceil ≤ bill q
  tgt (q) : (Y.X q).ceil ≤ bill q
  place : V
  raise : Pole V → Pole V
  mono : Monotone raise
  bump (a) : Bump place a (raise a)
  allows (j : J) (q a) : ((post j).app q).Allows a (raise a)

namespace Cover
open Tide

section Pointwise
variable {J : Type} {X : J → XTide v C} {Y : XTide v C}
variable (c : Cover X Y)

def Respects (A : ∀ j, (X j).toTide.Atlas) (B : Y.toTide.Atlas) : Prop :=
  ∀ j, (A j).Respects B (c.post j)

variable {q r : ℝ} {a b : Pole V}

theorem highX (h : c.bill q ≤ deg a) (j : J) : ((X j).X q).High a :=
  (c.src j q).trans h

theorem highY (h : c.bill q ≤ deg a) : (Y.X q).High a :=
  (c.tgt q).trans h

theorem rise (h : c.bill q ≤ deg a) : (Y.X q).High (c.raise a) :=
  (c.highY h).mono (c.bump a).le

def app (h : c.bill q ≤ deg a) (j : J) :
    ((X j).X q).E a ⟶ (Y.X q).E (c.raise a) :=
  ((c.post j).app q).onE (c.highX h j) (c.rise h) (c.allows _ _ _)

@[reassoc]
theorem alpha_app (h : q ≤ r) (hq : c.bill q ≤ deg a) (hr : c.bill r ≤ deg a) (j : J) :
    (X j).alpha h (c.highX hq j) (c.highX hr j) ≫ c.app hr j =
      c.app hq j ≫ Y.alpha h (c.rise hq) (c.rise hr) :=
  (c.post j).alpha_onE ..

@[reassoc]
theorem inc_app (ha : c.bill q ≤ deg a) (hab : a ≤ b) (j : J) :
    ((X j).X q).inc (c.highX ha j) hab ≫ c.app (ha.trans (deg_mono hab)) j =
      c.app ha j ≫ (Y.X q).inc (c.rise ha) (c.mono hab) := by simp [app]

variable {w : V}

theorem away (hw : w ≠ c.place) (j : J) (q k : ℝ) :
    (((c.post j).app q).localMap w).Allows k k := by
  let a := anchor 0 w k
  have := c.allows j q a w
  rw [← (c.bump a).away hw, ← anchor.depth] at this
  exact this

def bandApp (hw : w ≠ c.place) (j : J) (q k l : ℝ) :
    (((X j).X q).band w).B k l ⟶ ((Y.X q).band w).B k l :=
  (((c.post j).app q).localMap w).app (c.away hw ..) (c.away hw ..)


@[reassoc]
theorem alphaBand_bandApp (hw : w ≠ c.place) (j : J) (h : q ≤ r) (k l : ℝ) :
    (X j).alphaBand h w k l ≫ c.bandApp hw j r k l =
      c.bandApp hw j q k l ≫ Y.alphaBand h w k l := by
  have e := congrArg (fun m => m.localMap w) ((c.post j).comm h)
  simp only [Wide.Hom.localMap_comp] at e
  simp only [alphaBand, bandApp, Band.Hom.app_app]
  rw [Band.Hom.congr_app e]

@[reassoc]
theorem back_bandApp (rX : ∀ j, (X j).Regular) (rY : Y.Regular)
    (hw : w ≠ c.place) (j : J) (h : q ≤ r) (k l : ℝ) :
    (@rX j).back h w k l ≫ c.bandApp hw j q k l =
      c.bandApp hw j r k l ≫ rY.back h w k l := by
  have := rX j h w k l
  rw [← cancel_epi ((X j).alphaBand h w k l)]
  simp [alphaBand_bandApp_assoc]

structure Lift [Fintype J] (ha : c.bill q ≤ deg a) where
  s (j : J) : (Y.X q).E a ⟶ ((X j).X q).E a
  total : ∑ j, s j ≫ c.app ha j = (Y.X q).inc (c.highY ha) (c.bump a).le


namespace Lift
open CategoryTheory.Preadditive
variable {c} [Fintype J]

@[reassoc]
theorem band {ha : c.bill q ≤ deg a} (L : c.Lift ha)
    (hw : w ≠ c.place) {k} (hk : k ≤ -a w) (l) :
    ∑ j, L.s j ≫ ((X j).X q).read w l (c.highX ha j) hk ≫ c.bandApp hw j q k l =
      (Y.X q).read w l (c.highY ha) hk := by
  have hk' : k ≤ -(c.raise a) w := by rw [← (c.bump a).away hw]; exact hk
  rw [← (Y.X q).inc_read (c.highY ha) (c.bump a).le w l hk',
    ← L.total, sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Category.assoc, bandApp,
    Wide.Hom.read_app' _ _ (c.rise ha) (c.allows _ _ _) w hk hk']
  rfl

theorem back {ha : c.bill r ≤ deg a} (L : c.Lift ha)
    (rX : ∀ j, (X j).Regular) (rY : Y.Regular) (h : q ≤ r)
    (hw : w ≠ c.place) {k l} (hk : k ≤ -a w)
    (p : SplitEpi ((Y.X r).read w l (c.highY ha) hk)) :
    p.section_ ≫ (∑ j, L.s j ≫ ((X j).X r).read w l (c.highX ha j) hk ≫
      (@rX j).back h w k l ≫ c.bandApp hw j q k l) =
      rY.back h w k l := by
  simp only [c.back_bandApp rX rY, ← Category.assoc]
  rw [← sum_comp]
  simp only [Category.assoc]
  rw [L.band, p.id_assoc]

theorem read {A : ∀ j, (X j).toTide.Atlas} {B : Y.toTide.Atlas}
    {t : ℝ} {ht : c.bill t ≤ deg a} (L : c.Lift ht)
    (H : c.Respects A B) (h : q ≤ r) (hr : c.bill r ≤ deg a)
    {f : ∀ j, ((X j).X t).E a ⟶ ((X j).X r).E a}
    (hf : ∀ j, f j ≫ ((A j).read h).atE r (c.highX hr j) =
      ((A j).read h).atE t (c.highX ht j)) :
    (∑ j, L.s j ≫ f j ≫ c.app hr j) ≫ (B.read h).atE r (c.rise hr) =
      (B.read h).atE t (c.highY ht) := by
  rw [← Form.inc_atE _ t (c.highY ht) (c.bump a).le, ← L.total, sum_comp, sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have eq₁ := (H j h).atE_map r (c.highX hr j) (c.rise hr) (c.allows _ _ _)
  have eq₂ := (H j h).atE_map t (c.highX ht j) (c.rise ht) (c.allows _ _ _)
  simp only [app, Category.assoc, Atlas.read]
  rw [← eq₁, ← eq₂, ← Category.assoc (f j), hf]

theorem shrink {ha : c.bill r ≤ deg a} (L : c.Lift ha)
    (h : q ≤ r) (hb : c.bill q ≤ deg b) (hab : a ≤ b)
    (f : ∀ j, ((X j).X r).E a ⟶ ((X j).X q).E b) :
    ∑ j, L.s j ≫ (((X j).X r).inc (c.highX ha j) hab -
      f j ≫ (X j).alpha h (c.highX hb j) ((c.highX ha j).mono hab)) ≫
      c.app (ha.trans (deg_mono hab)) j =
    (Y.X r).inc (c.highY ha) (hab.trans (c.bump b).le) -
      (∑ j, L.s j ≫ f j ≫ c.app hb j) ≫
        Y.alpha h (c.rise hb) (c.rise (ha.trans (deg_mono hab))) := by
  rw [← (Y.X r).inc_inc _ (c.bump a).le (c.mono hab), ← L.total, sum_comp, sum_comp]
  simp only [sub_comp, c.inc_app ha hab, Category.assoc,
    c.alpha_app h hb, comp_sub, Finset.sum_sub_distrib]

end Lift
end Pointwise

variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
variable {X : ∀ i, J i → XTide v C} {Y : I → XTide v C}

section
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

structure Check (c : ∀ i, Cover (X i) (Y i)) : Prop where
  card : Moderate u (fun i => Fintype.card (J i))
  bill {q} (mq : Poly u q) : Moderate u (fun i => (c i).bill (q i))
  small {a} (ma : SmallPole h u a) : SmallPole h u (fun i => (c i).raise (a i))
  app {q a} (mq : Poly u q) (ma : SmallPole h u a)
      (ha : ∀ i, (c i).bill (q i) ≤ deg (a i)) :
    T.GoodMap (fun p : Sigma J => u p.1) (fun p => (c p.1).app (ha p.1) p.2)
  bandApp {q} (mq : Poly u q) {w : I → V} (mw : Moderate u (h ∘ w))
      (hw : ∀ i, w i ≠ (c i).place) {k l} (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodMap (fun p : Sigma J => u p.1)
      (fun p => (c p.1).bandApp (hw p.1) p.2 (q p.1) (k p.1) (l p.1))
  lift {q a} (mq : Poly u q) (ma : SmallPole h u a)
      (ha : ∀ i, (c i).bill (q i) ≤ deg (a i)) :
    ∃ l : ∀ i, (c i).Lift (ha i),
      T.GoodMap (fun p : Sigma J => u p.1) (fun p => (l p.1).s p.2)

structure Firm (c : ∀ i, Cover (X i) (Y i)) : Prop where
  bill (q : ℝ) : Poly u (fun i => (c i).bill q)
  tight {a} (ma : TightPole u a) : TightPole u (fun i => (c i).raise (a i))

end

variable {T : TameSys C} {h : V → ℝ} {u : I → ℝ}
variable {c : ∀ i, Cover (X i) (Y i)}
variable {q r : I → ℝ} {a b : I → Pole V}

variable {rX : ∀ i j, (X i j).Regular} {rY : ∀ i, (Y i).Regular}
variable {A : ∀ i j, (X i j).toTide.Atlas} {B : ∀ i, (Y i).toTide.Atlas}

namespace Check

section
variable [T.Law]

theorem back (hc : Check T h u c)
    (hx : Tame T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) (hy : Tame T h u Y)
    (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    {w : I → V} (mw : Moderate u (h ∘ w))
    (hw : ∀ i, w i ≠ (c i).place) {k l} (mk : Moderate u k) (ml : Moderate u l)
    (hb : T.GoodMap (fun p : Sigma J => u p.1)
      (fun p => (@rX p.1 p.2).back (hqr p.1) (w p.1) (k p.1) (l p.1))) :
    T.GoodMap u (fun i => (@rY i).back (hqr i) (w i) (k i) (l i)) := by
  obtain ⟨a,ma,ha,hr,hk,p,mp⟩ := (hy.frame mr).exists_lift mw mk ml (hc.bill mr)
  obtain ⟨L,mL⟩ := hc.lift mr ma ha
  refine TameSys.GoodMap.congr ?_ (fun i => (L i).back (@rX i) (rY i) (hqr i) (hw i) (hk i).le (p i))
  refine mp.comp (.sum hc.card (mL.comp (((hx.here.frame (mr.comp _)).obj.read
    (mw.comp _) (ma.comp _) (mk.comp _) (ml.comp _) _ _).comp (hb.comp ?_))))
  exact hc.bandApp mq mw hw mk ml


theorem cheap (hc : Check T h u c)
    (hR : ∀ i, (c i).Respects (A i) (B i)) (hy : Test T h u Y)
    {t : I → ℝ} (mr : Poly u r) (mt : Poly u t) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    {aq : High Y q a} {ar : High Y r a} (at_ : High Y t a) (hab : a ≤ b)
    (hr : ∀ i, (c i).bill (r i) ≤ deg (b i)) (ht : ∀ i, (c i).bill (t i) ≤ deg (b i))
    (g : CanGoBack T u hqr aq ar (fun i => (hab i).trans ((c i).bump _).le))
    (cheapX : Cheap T (fun p : Sigma J => u p.1) (fun p => A p.1 p.2) (fun p => hqr p.1)
      (fun p => (c p.1).highX (hr p.1) p.2) (fun p => (c p.1).highX (ht p.1) p.2)) :
    Cheap T u B hqr ar at_ := by
  obtain ⟨e,me⟩ := g
  obtain ⟨L,mL⟩ := hc.lift mt mb ht
  obtain ⟨f,mf,hf⟩ := cheapX
  refine ⟨_, ((hy.frame mt).obj.inc ma mb at_ hab).comp
    ((TameSys.GoodMap.sum (f:=fun i j => (L i).s j ≫ f ⟨i,j⟩ ≫ (c i).app (hr i) j)
      hc.card (mL.comp (mf.comp (hc.app mr mb hr)))).comp me),
    fun i => ?_⟩
  rw [Category.assoc, Category.assoc, q_read, (L i).read (hR i) (hqr i) (hr i)
    (f:=fun j => f ⟨i,j⟩) (fun j => hf ⟨i,j⟩),
    Form.inc_atE]


theorem fixedStep (hc : Check T h u c) (fc : Firm u c)
    (hR : ∀ i, (c i).Respects (A i) (B i)) (hy : Test T h u Y)
    (by_ : FixedBandTest T u rY)
    (sx : FixedStepTest T (fun p : Sigma J => u p.1) (fun p => A p.1 p.2)) :
    FixedStepTest T u B := by
  apply fixedStepTest_of_anchor hy by_
  intro q r t hqr hrt
  let b i := Finsupp.single v (max ((c i).bill q) (max ((c i).bill r) ((c i).bill t)))
  have mb : TightPole u b := .single v ((fc.bill q).max ((fc.bill r).max (fc.bill t)))
  have hq i : (c i).bill q ≤ deg (b i) := by rw [deg_single]; exact le_max_left ..
  have hr i : (c i).bill r ≤ deg (b i) := by rw [deg_single]; exact le_max_of_le_right (le_max_left ..)
  have ht i : (c i).bill t ≤ deg (b i) := by rw [deg_single]; exact le_max_of_le_right (le_max_right ..)
  refine ⟨b, mb, (fun i => (c i).highY (hq i)), (fun i => (c i).highY (hr i)),
    (fun i => (c i).highY (ht i)), ?_⟩
  exact hc.cheap hR hy (.const ..) (.const ..) _ (mb.small h) (mb.small h) _ le_rfl hr ht
    (FixedBandTest.canGoBack by_ hy hqr mb (fc.tight mb) (fun i => (c i).highY (hq i)) _ _)
    (sx hqr hrt (mb.comp _) (fun p => (c p.1).highX (hq p.1) p.2) _ _)


theorem flexStep (hc : Check T h u c)
    (mw : Moderate u (fun i => h (c i).place)) (hw : ∀ i, (c i).place ≠ v)
    (hR : ∀ i, (c i).Respects (A i) (B i)) (hy : Test T h u Y)
    (by_ : FlexBandTest T h u rY)
    (sx : FlexStepTest T h (fun p : Sigma J => u p.1) (fun p => A p.1 p.2)) :
    FlexStepTest T h u B := by
  intro q r t mq mr mt hqr hrt a ma aq ar at_
  let b i := raiseTo (max ((c i).bill (q i)) (max ((c i).bill (r i)) ((c i).bill (t i))))
    (a i) (c i).place
  have mb : SmallPole h u b :=
    ma.raiseTo ((hc.bill mq).max ((hc.bill mr).max (hc.bill mt))) mw
  have hq i : (c i).bill (q i) ≤ deg (b i) := le_trans (le_max_left ..) (raiseTo_deg ..)
  have hr i : (c i).bill (r i) ≤ deg (b i) :=
    le_trans (le_max_of_le_right (le_max_left ..)) (raiseTo_deg ..)
  have ht i : (c i).bill (t i) ≤ deg (b i) :=
    le_trans (le_max_of_le_right (le_max_right ..)) (raiseTo_deg ..)
  exact hc.cheap hR hy mr mt hqr ma mb at_ (fun i => (raiseTo_bump ..).le) hr ht
    (FlexBandTest.bump by_ hy mq mr hqr ma (hc.small mb) aq ar mw hw
      (fun i => (raiseTo_bump ..).trans ((c i).bump _)))
    (sx (mq.comp _) (mr.comp _) (mt.comp _) _ (fun p => hrt p.1) (mb.comp _)
      (fun p => (c p.1).highX (hq p.1) p.2) _ _)
end

open BSD.P3.Vol
variable [CostCat C] {K : I → ℝ}

theorem shrink (hc : Check (tameSys C) h u c) (hw : ∀ i, (c i).place ≠ v)
    (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (ha : ∀ i, (c i).bill (r i) ≤ deg (a i)) (hb : ∀ i, (c i).bill (q i) ≤ deg (b i))
    (hab : a ≤ b)
    (shrinkX : Shrinks (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)
      (fun p => hqr p.1) (fun p => K p.1)
      (fun p => (c p.1).highX (ha p.1) p.2) (fun p => (c p.1).highX (hb p.1) p.2)
      (fun p => hab p.1)) :
    Shrinks u Y hqr K (fun i => (c i).highY (ha i))
      (fun i => (c i).rise (hb i)) (fun i => (hab i).trans ((c i).bump _).le) := by
  obtain ⟨L,mL⟩ := hc.lift mr ma ha
  obtain ⟨f,mf⟩ := shrinkX
  refine ⟨_, ScaledWeight.congr ?_ (fun i =>
    (L i).shrink (hqr i) (hb i) (hab i) (fun j => f ⟨i,j⟩))⟩
  refine ScaledWeight.sum hc.card ?_
  have me := hc.app mr mb (fun i => (ha i).trans (deg_mono (hab i)))
  refine (mL.weight.comp (mf.comp me.weight)).of_le (fun p => ?_)
  simp [← ((c p.1).bump _).away (hw p.1).symm]


theorem down {hqr : q ≤ r} {a' b' : I → Pole V}
    {ha : High Y r a} {hb : High Y q b} (hab : a ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') (hab' : a' ≤ b')
    (eqA : ∀ i, a i v = a' i v) (eqB : ∀ i, b i v = b' i v)
    (m : (tameSys C).GoodMap u (fun i => ((Y i).X _).inc (ha i) (haa i)))
    (g : CanGoBack (tameSys C) u hqr hb (ha.mono hab) hbb)
    (s : Shrinks u Y hqr K (ha.mono haa) (hb.mono hbb) hab') :
    Shrinks u Y hqr K ha hb hab := by
  obtain ⟨e,me⟩ := g
  obtain ⟨f,mf⟩ := s
  refine ⟨fun i => ((Y i).X _).inc (ha i) (haa i) ≫ f i ≫ (e i).p, ?_⟩
  refine ((m.weight.comp (mf.comp me.weight)).of_le ?_).congr (fun i => ?_)
  · simp [eqA, eqB]
  · simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, (e i).back,
      Data.inc_inc_assoc]
    rw [← Data.inc_inc _ _ (hab i) (hbb i), Category.assoc, (e i).j_q, Category.comp_id]


theorem charge (hc : Check (tameSys C) h u c)
    (mw : Moderate u (fun i => h (c i).place)) (hw : ∀ i, (c i).place ≠ v)
    (hy : Test (tameSys C) h u Y) (by_ : FlexBandTest (tameSys C) h u rY)
    {d} (sx : ChargeTest h (fun p : Sigma J => u p.1) d (fun p => X p.1 p.2)) :
    ChargeTest h u d Y := by
  intro q r mq mr hqr a b ma mb ha hb hab
  let a' i := raiseTo (max ((c i).bill (q i)) ((c i).bill (r i))) (a i) (c i).place
  let b' i := a' i ⊔ b i
  have ma' : SmallPole h u a' := ma.raiseTo ((hc.bill mq).max (hc.bill mr)) mw
  have mb' : SmallPole h u b' := ma'.sup mb
  have haa i : Bump (c i).place (a i) (a' i) := raiseTo_bump ..
  have hbb i : Bump (c i).place (b i) ((c i).raise (b' i)) := by
    refine Bump.trans ?_ ((c i).bump _)
    refine ⟨le_sup_right, fun {w} hne => ?_⟩
    change b i w = max (a' i w) _
    rw [← (haa i).away hne, max_eq_right (hab i w)]
  refine down hab (fun i => (haa i).le) (fun i => (hbb i).le)
    (fun i => le_trans le_sup_left ((c i).bump _).le)
    (fun i => (haa i).away (hw i).symm) (fun i => (hbb i).away (hw i).symm)
    ((hy.frame mr).obj.inc ma ma' ha _)
    (FlexBandTest.bump by_ hy mq mr hqr mb (hc.small mb') hb _ mw hw hbb) ?_
  exact hc.shrink hw mr hqr ma' mb'
    (fun i => le_trans (le_max_right ..) (raiseTo_deg ..))
    (fun i => le_trans (le_trans (le_max_left ..) (raiseTo_deg ..)) (deg_mono le_sup_left))
    (fun _ => le_sup_left)
    (sx (mq.comp _) (mr.comp _) _ (ma'.comp _) (mb'.comp _) _ _ _)

end Check
end Cover
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
