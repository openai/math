module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Atlas.Subdivide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Eliminate

/-!
# Fixed-cutoff service

All estimates relative to strongly priced gauges. We suppose only
that the chosen gauges are well-priced at an anchor for each fixed
step, without reference to our particular berth construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀

open CategoryTheory Wide Tide BSD.Bound

variable {I J V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ) {X : I → XTide v C}
    (A : ∀ i, (X i).toTide.Atlas)

variable {q r : ℝ}

/-- Layer split is well-priced at this point. -/
structure GoodAt (hqr : q ≤ r) {a : I → Pole V}
    (hr : High X (fun _ => r) a) : Prop where
  π : T.GoodMap u (fun i => ((A i).read hqr).atE r (hr i))
  lift : ∃ s : ∀ i, SplitEpi (((A i).read hqr).atE r (hr i)),
    T.GoodMap u (fun i => (s i).section_)

/-- Gauges are well-priced, as verified at a single tight anchor. -/
structure Anchored : Prop where
  K {q r : ℝ} (hqr : q ≤ r) : T.GoodObj u (fun i => (A i).K hqr)
  witness {q r : ℝ} (hqr : q ≤ r) : ∃ a, TightPole u a ∧ High X (fun _ => q) a ∧
    ∃ hr : High X (fun _ => r) a, GoodAt T u A hqr hr


structure Arrival : Prop where
  regular : ∀ i, (X i).Regular
  tame : Tame T h u X
  tight : Tight u X
  band : FixedBand T u regular
  anchored : Anchored T u A

/-- Full fixed-cutoff gauges. The `Arrival` portion suffices to price
the upper-end reading and splitting, independently of reading at later stages. -/
structure Service : Prop extends Arrival T h u A where
  step : FixedStep T u A

variable {T u A h} [T.Law]

namespace Anchored

theorem reindex (ha : Anchored T u A) (s : J → I) :
    Anchored T (u ∘ s) (fun j => A (s j)) where
  K hqr := (ha.K hqr).reindex s
  witness hqr := by
    obtain ⟨a,ma,hq,hr,g⟩ := ha.witness hqr
    obtain ⟨t,mt⟩ := g.lift
    exact ⟨_, ma.comp s, fun j => hq (s j), fun j => hr (s j),
      g.π.reindex s, fun j => t (s j), mt.reindex s⟩

theorem mono (ha : Anchored T u A) {w} (e : Poly w u) : Anchored T w A where
  K hqr := (ha.K hqr).mono e
  witness hqr := by
    obtain ⟨a,ma,hq,hr,g⟩ := ha.witness hqr
    obtain ⟨t,mt⟩ := g.lift
    exact ⟨_, ma.mono e, hq, hr, g.π.mono e, t, mt.mono e⟩

end Anchored


namespace Service

theorem reindex (H : Service T h u A) (s : J → I) :
    Service T h (u ∘ s) (fun j => A (s j)) where
  regular j := H.regular (s j)
  tame := H.tame.reindex s
  tight := H.tight.reindex s
  band := H.band.reindex s
  step := H.step.reindex s
  anchored := H.anchored.reindex s

theorem mono (H : Service T h u A) {w} (e : Poly w u) :
    Service T h w A where
  regular := H.regular
  tame := H.tame.mono e
  tight := H.tight.mono e
  band := H.band.mono e
  step := H.step.mono e
  anchored := H.anchored.mono e

end Service

namespace Arrival

variable (H : Arrival T h u A)
include H

theorem goodAt_iff {a b} (ma : TightPole u a) (mb : TightPole u b)
    (hqr : q ≤ r) (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a)
    (hab : a ≤ b) :
    GoodAt T u A hqr hr ↔ GoodAt T u A hqr (hr.mono hab) := by
  obtain ⟨e,me⟩ := FixedBandTest.canGoBack H.band.here H.tame.here hqr ma mb hq hr hab
  have mi := (H.tame.here.frame (.const ..)).obj.inc (ma.small h) (mb.small h) hr (fun i => hab i)
  constructor
  · rintro ⟨mp,s,ms⟩
    exact ⟨(me.comp mp).congr (fun _ => q_read ..),
      (fun i => ⟨(s i).section_ ≫ ((X i).X _).inc (hr i) (hab i), by simp⟩), ms.comp mi⟩

  · rintro ⟨mp,s,ms⟩
    exact ⟨(mi.comp mp).congr (fun _ => Form.inc_atE ..),
      (fun i => ⟨(s i).section_ ≫ (e i).q, by rw [Category.assoc, q_read]; exact (s i).id⟩),
      ms.comp me⟩

theorem goodAt (hqr : q ≤ r) {a} (ma : TightPole u a)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a) :
    GoodAt T u A hqr hr := by
  obtain ⟨b,mb,bq,br,g⟩ := H.anchored.witness hqr
  exact (H.goodAt_iff ma (ma.sup mb) hqr hq hr le_sup_left).mpr
    ((H.goodAt_iff mb (ma.sup mb) hqr bq br le_sup_right).mp g)

omit [T.Law] in
theorem exists_high (q r : ℝ) :
    ∃ a, TightPole u a ∧ High X (fun _ => q) a ∧ High X (fun _ => r) a :=
  ⟨_, H.tight.berthPole q r, fun i => (X i).high_left _ _, fun i => (X i).high_right _ _⟩



/-- The upper-end reading. -/
theorem upper (hqr : q ≤ r) {a} (ma : TightPole u a)
    (hr : High X (fun _ => r) a) :
    T.GoodMap u (fun i => ((A i).read hqr).atE r (hr i)) := by
  obtain ⟨b,mb,bq,br⟩ := H.exists_high q r
  have mc := ma.sup mb
  have mi := (H.tame.here.frame (.const ..)).obj.inc (ma.small h) (mc.small h) hr
    (fun i => (show a ≤ a ⊔ b from le_sup_left) i)
  have mg := H.goodAt hqr mc (bq.mono le_sup_right) (br.mono le_sup_right)
  exact (mi.comp mg.π).congr (fun _ => Form.inc_atE ..)

end Arrival

namespace Service

variable (H : Service T h u A)
include H

theorem read (hqr : q ≤ r) {t : ℝ} {a} (ma : TightPole u a)
    (ht : High X (fun _ => t) a) :
    T.GoodMap u (fun i => ((A i).read hqr).atE t (ht i)) := by
  obtain ⟨b,mb,bq,br⟩ := H.exists_high q r
  have mc := ma.sup mb
  have cq : High X (fun _ => q) (a ⊔ b) := bq.mono le_sup_right
  have cr : High X (fun _ => r) (a ⊔ b) := br.mono le_sup_right
  have ct : High X (fun _ => t) (a ⊔ b) := ht.mono le_sup_left
  have mi := (H.tame.here.frame (.const ..)).obj.inc (ma.small h) (mc.small h) ht
    (fun i => (show a ≤ a ⊔ b from le_sup_left) i)
  have mr := (H.goodAt hqr mc cq cr).π
  suffices m : T.GoodMap u (fun i => ((A i).read hqr).atE t (ct i)) from
    (mi.comp m).congr (fun _ => Form.inc_atE ..)
  rcases le_total t r with htr | hrt
  · exact ((H.tame.here.alpha (.const ..) (.const ..) (fun _ => htr) (mc.small h) ct cr).comp mr).congr
      (fun _ => Form.alpha_atE ..)
  · obtain ⟨f,mf,hf⟩ := H.step.here hqr hrt mc cq cr ct
    exact (mf.comp mr).congr hf

theorem proj {q' r'} (hqr : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    T.GoodMap u (fun i => (A i).proj hqr h' hq hr) := by
  obtain ⟨a,ma,aq,ar⟩ := H.exists_high q r
  obtain ⟨s,ms⟩ := (H.goodAt hqr ma aq ar).lift
  exact (ms.comp (H.read h' ma ar)).congr (fun i => by
    rw [← (A i).read_proj hqr h' hq hr, ← Category.assoc, (s i).id, Category.id_comp])


end Service

namespace Arrival

variable (H : Arrival T h u A)
include H

theorem descent (hqr : q ≤ r) {a} (ma : TightPole u a)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a)
    {Y : I → C} {f : ∀ i, (A i).K hqr ⟶ Y i}
    (hf : T.GoodMap u (fun i => ((A i).read hqr).atE r (hr i) ≫ f i)) :
    T.GoodMap u f := by
  obtain ⟨s,ms⟩ := (H.goodAt hqr ma hq hr).lift
  exact (ms.comp hf).congr (fun i => by rw [← Category.assoc, (s i).id, Category.id_comp])

end Arrival

namespace Service

variable (H : Service T h u A)
include H

theorem map_at {X' : I → XTide v C} {A' : ∀ i, (X' i).toTide.Atlas}
    (H' : Service T h u A') (hqr : q ≤ r)
    {f : ∀ i, (X i).toTide ⟶ (X' i).toTide}
    (hf : ∀ i, ((A i).step hqr).Respects ((A' i).step hqr) (f i))
    {a b} (ma : TightPole u a) (mb : TightPole u b)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a)
    (hb : High X' (fun _ => r) b)
    (hab : ∀ i, ((f i).app r).Allows (a i) (b i))
    (m : T.GoodMap u (fun i => ((f i).app r).onE (hr i) (hb i) (hab i))) :
    T.GoodMap u (fun i => (hf i).map) :=
  H.descent hqr ma hq hr ((m.comp (H'.read hqr mb hb)).congr
    (fun i => ((hf i).atE_map _ _ _ (hab i)).symm))

end Service


/-- Local split normalized by the Betti detection probe. -/
def sectionSplitting (X : XTide v C) {hqr : q ≤ r}
    (S : X.toTide.Step hqr) {a} (hq : (X.X q).High a) (hr : (X.X r).High a) :
    Splitting (X.alpha hqr hq hr) (S.read.atE r hr) where
  r := (X.archProbe hqr hq hr).retraction
  s := lift (S.splits hq hr) (X.archProbe hqr hq hr).retraction
  zero := (S.splits hq hr).ses.zero
  i_r := (X.archProbe hqr hq hr).id
  s_p := lift_p ..
  total := by rw [p_lift _ (X.archProbe hqr hq hr).id]; abel

theorem Arrival.sectionSplitting (H : Arrival T h u A) (hqr : q ≤ r)
    {a} (ma : TightPole u a)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a) :
    Splitting.Tame T u (fun i => (X i).sectionSplitting ((A i).step hqr) (hq i) (hr i)) := by
  have mr := H.tame.here.archProbe H.tight hqr ma hq hr
  refine ⟨mr, H.descent hqr ma hq hr ?_⟩
  have mo := (H.tame.here.frame (.const ..)).obj.E (ma.small h) hr
  exact (mo.id.sub (mr.comp (H.tame.here.alpha (.const ..) (.const ..)
    (fun _ => hqr) (ma.small h) hq hr))).congr fun i =>
      (p_lift _ ((X i).archProbe hqr (hq i) (hr i)).id).symm



theorem Service.inject (H : Service T h u A)
    {q' r'} (hqr : q ≤ r) (h' : q' ≤ r') (hq : q ≤ q') (hr : r' ≤ r) :
    T.GoodMap u (fun i => (A i).inject hqr h' hq hr) := by
  obtain ⟨a,ma,qa,q'a⟩ := H.exists_high q q'
  obtain ⟨b,mb,q'b,r'b⟩ := H.exists_high q' r'
  obtain ⟨s,ms⟩ := (H.goodAt hq ma qa q'a).lift
  obtain ⟨t,mt⟩ := (H.goodAt h' mb q'b r'b).lift
  have mx := mt.comp (H.read hqr mb r'b)
  exact (mx.sub (mx.comp ((H.proj hqr hq le_rfl (h'.trans hr)).comp
    (ms.comp (H.read hqr ma q'a))))).congr fun i =>
      ((A i).inject_eq hqr h' hq hr _ _ (s i) (t i)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
