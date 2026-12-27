module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Cover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Service

/-!
# Pushing forward gauge estimates
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

universe w u₁
variable {D : Type u₁} [Category.{w} D] [Preadditive D]
variable {I : Type} {u : I → ℝ} {T : TameSys C} {S : TameSys D} {h : V → ℝ}


variable (F : C ⥤ D) [F.Additive]

theorem Tide.Regular.push_back {X : Tide V C} (rX : X.Regular) {q r} (hqr : q ≤ r)
    (w : V) (k l) :
    back (rX.push F) hqr w k l = F.map (rX.back hqr w k l) := by
  have := rX.push F hqr w k l
  rw [← cancel_epi ((X.push F).alphaBand hqr w k l),
    alphaBand_back, push_alphaBand, ← F.map_comp, alphaBand_back, F.map_id]
  rfl

namespace XTide

section
variable {F} (p : T.Preserves S F)
variable {X : I → XTide v C} {rX : ∀ i, (X i).Regular}
variable {A : ∀ i, (X i).toTide.Atlas}
include p

section

theorem FixedBandTest.push (H : FixedBandTest T u rX) (hx : Test T h u X) :
    FixedBandTest S u (X:=fun i => (X i).push F) (fun i => (@rX i).push F) := by
  intro q r hqr w hw k l mk ml
  refine TameSys.GoodMap.congr ?_ (fun i => ((@rX i).push_back F ..).symm)
  have g t := ((hx.frame (Poly.const u t)).obj.band (v:=fun _ => w) (.const ..)).B
    mk.moderate ml.moderate
  exact p.map (g r) (g q) (H hqr w hw mk ml)

theorem FlexBandTest.push (H : FlexBandTest T h u rX) (hx : Test T h u X) :
    FlexBandTest S h u (X:=fun i => (X i).push F) (fun i => (@rX i).push F) := by
  intro q r mq mr hqr w mw hw k l mk ml
  refine TameSys.GoodMap.congr ?_ (fun i => ((@rX i).push_back F ..).symm)
  exact p.map (((hx.frame mr).obj.band mw).B mk ml)
    (((hx.frame mq).obj.band mw).B mk ml) (H mq mr hqr mw hw mk ml)

end

theorem Cheap.push {q r t : I → ℝ} {a} {hqr : q ≤ r}
    {hr : High X r a} {ht : High X t a}
    (H : Cheap T u A hqr hr ht) (hx : Test T h u X)
    (mr : Poly u r) (mt : Poly u t) (ma : SmallPole h u a) :
    Cheap S u (X:=fun i => (X i).push F) (fun i => (A i).push F) hqr hr ht := by
  obtain ⟨f,mf,hf⟩ := H
  refine ⟨_, p.map ((hx.frame mt).obj.E ma ht) ((hx.frame mr).obj.E ma hr) mf, ?_⟩
  simp [← F.map_comp, hf]

theorem FixedStepTest.push (H : FixedStepTest T u A) (hx : Test T h u X) :
    FixedStepTest S u (X:=fun i => (X i).push F) (fun i => (A i).push F) := by
  intro q r t hqr hrt a ma hq hr ht
  exact (H hqr hrt ma hq hr ht).push p hx (.const ..) (.const ..) (ma.small h)

theorem FlexStepTest.push (H : FlexStepTest T h u A) (hx : Test T h u X) :
    FlexStepTest S h u (X:=fun i => (X i).push F) (fun i => (A i).push F) := by
  intro q r t mq mr mt hqr hrt a ma hq hr ht
  exact (H mq mr mt hqr hrt ma hq hr ht).push p hx mr mt ma

theorem FixedBand.push (H : FixedBand T u rX) (hx : Tame T h u X) :
    FixedBand S u (X:=fun i => (X i).push F) (fun i => (@rX i).push F) :=
  fun _ _ r e => FixedBandTest.push p (H r e) (hx r e)

theorem FixedStep.push (H : FixedStep T u A) (hx : Tame T h u X) :
    FixedStep S u (X:=fun i => (X i).push F) (fun i => (A i).push F) :=
  fun _ _ r e => FixedStepTest.push p (H r e) (hx r e)

theorem FlexBand.push (H : FlexBand T h u rX) (hx : Tame T h u X) :
    FlexBand S h u (X:=fun i => (X i).push F) (fun i => (@rX i).push F) :=
  fun _ _ r e => FlexBandTest.push p (H r e) (hx r e)

theorem FlexStep.push (H : FlexStep T h u A) (hx : Tame T h u X) :
    FlexStep S h u (X:=fun i => (X i).push F) (fun i => (A i).push F) :=
  fun _ _ r e => FlexStepTest.push p (H r e) (hx r e)

theorem Anchored.push (H : Anchored T u A) (hx : Test T h u X) :
    Anchored S u (X:=fun i => (X i).push F) (fun i => (A i).push F) where
  K hqr := p.obj (H.K hqr)
  witness hqr := by
    obtain ⟨a,ma,hq,hr,g⟩ := H.witness hqr
    obtain ⟨s,ms⟩ := g.lift
    have mo := (hx.frame (.const ..)).obj.E (ma.small h) hr
    exact ⟨a,ma,hq,hr,p.map mo (H.K hqr) g.π, fun i => (s i).map F, p.map (H.K hqr) mo ms⟩

theorem Service.push [S.Law] (H : Service T h u A) :
    Service S h u (X:=fun i => (X i).push F) (fun i => (A i).push F) where
  regular i := Tide.Regular.push F (H.regular i)
  tame := H.tame.push p
  tight := H.tight.push F
  band := FixedBand.push p H.band H.tame
  step := FixedStep.push p H.step H.tame
  anchored := H.anchored.push p H.tame.here

end

section
variable [T.Law] (P : Pack C) [T.Packs P]
variable {X : I → XTide v C}

theorem Test.layer (hx : Test T h u X) (tx : Tight u X) (q r : ℝ) :
    T.GoodObj u (fun i => (X i).layer P q r) :=
  (hx.berth tx P (min_le_right q r)).1

variable {F P} (p : T.Preserves S F)

include p in
theorem Pilot.anchored (hx : Test T h u X) (tx : Tight u X) (l : ∀ i, (X i).Pilot P F) :
    Anchored S u (X:=fun i => (X i).push F) (fun i => (l i).atlas) where
  K _ := p.obj (hx.layer P tx _ _)
  witness {q r} hqr := by
    obtain ⟨mk,mg,ms⟩ := hx.berth tx P (min_le_right q r)
    let b i := (X i).berth' P hqr
    let a i := (b i).pole
    let s i := (X i).berthSplitting P (min_le_right q r)
    have ma : TightPole u a := tx.berthPole (min q r) r
    have me := (hx.frame (.const ..)).obj.E (ma.small h) (fun i => (b i).hr)
    have mi := p.map mk me ms.s
    refine ⟨a,ma,fun i => (b i).hq,fun i => (b i).hr,(p.map me mk mg).congr
      (fun i => ((l i).eq hqr).symm), (fun i => ⟨F.map (s i).s, ?_⟩), mi⟩
    change _ ≫ ((l i).read hqr).atE r (b i).hr = _
    erw [(l i).eq, ← F.map_comp]
    exact (congrArg F.map (s i).s_p).trans (F.map_id _)

end

namespace Cover

section
variable {J : Type} {X : J → XTide v C} {Y : XTide v C}
variable (c : Cover X Y)

@[instance_reducible]
def push : Cover (fun j => (X j).push F) (Y.push F) where
  post j := (c.post j).push F
  bill := c.bill
  src := c.src
  tgt := c.tgt
  place := c.place
  raise := c.raise
  mono := c.mono
  bump := c.bump
  allows j q a := (c.allows j q a).push F _ _

theorem push_app {q a} (ha : c.bill q ≤ deg a) (j : J) :
    (c.push F).app ha j = F.map (c.app ha j) :=
  (c.post j).push_onE F q _ _ (c.allows j q a)

theorem push_bandApp {w} (hw : w ≠ c.place) (j : J) (q k l) :
    (c.push F).bandApp hw j q k l = F.map (c.bandApp hw j q k l) :=
  (((c.post j).app q).localMap w).push_app F _ _ (c.away hw ..) (c.away hw ..)

variable {c} {A : ∀ j, (X j).toTide.Atlas} {B : Y.toTide.Atlas}

theorem Respects.push (H : c.Respects A B) :
    (c.push F).Respects (fun j => (A j).push F) (B.push F) :=
  fun j => Tide.Atlas.Respects.push F (H j)


def Lift.push [Fintype J] {q a} {ha : c.bill q ≤ deg a} (L : c.Lift ha) :
    (c.push F).Lift ha where
  s j := F.map (L.s j)
  total := by
    simp only [push_app]
    simp_rw [← F.map_comp]
    rw [← F.map_sum, L.total]
    rfl

end

variable {J : I → Type} [∀ i, Fintype (J i)]
variable {X : ∀ i, J i → XTide v C} {Y : I → XTide v C}
variable {c : ∀ i, Cover (X i) (Y i)}

omit [∀ i, Fintype (J i)] in
theorem Firm.push (hc : Firm u c) :
    Firm u (fun i => (c i).push F) :=
  ⟨hc.bill, hc.tight⟩

variable {F} (p : T.Preserves S F) [T.Law]
include p

theorem Check.push (hc : Check T h u c)
    (hx : Test T h (fun p : Sigma J => u p.1) (fun p => X p.1 p.2)) (hy : Test T h u Y) :
    Check S h u (fun i => (c i).push F) where
  card := hc.card
  bill := hc.bill
  small := hc.small
  app mq ma ha := (p.map ((hx.frame (mq.comp _)).obj.E (ma.comp _)
        (fun z => (c z.1).highX (ha z.1) z.2))
    (((hy.frame mq).obj.E (hc.small ma) (fun i => (c i).rise (ha i))).reindex Sigma.fst)
    (hc.app mq ma ha)).congr fun _ => (push_app ..).symm
  bandApp mq _ mw hw _ _ mk ml :=
    (p.map (((hx.frame (mq.comp _)).obj.band (mw.comp _)).B (mk.comp _) (ml.comp _))
      ((((hy.frame mq).obj.band mw).B mk ml).reindex Sigma.fst)
      (hc.bandApp mq mw hw mk ml)).congr fun _ => (push_bandApp ..).symm
  lift mq ma ha := by
    obtain ⟨L,mL⟩ := hc.lift mq ma ha
    exact ⟨(fun i => (L i).push F), p.map
      (((hy.frame mq).obj.E ma (fun i => (c i).highY (ha i))).reindex Sigma.fst)
      ((hx.frame (mq.comp _)).obj.E (ma.comp _)
        (fun z => (c z.1).highX (ha z.1) z.2)) mL⟩

end Cover
end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
