module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ProbeTame

/-!
# Gauge change by band elimination

Moderately priced deformation retractions across increases of pole.
Single place increase: only requires a price for the inverse on those
bands. Arbitrary increases of tight poles: with fixed cutoffs and
fixed-support polynomial pole prices.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide Tide

variable {I V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
variable {X : I → XTide v C} {q r : I → ℝ} {a b : I → Pole V}
variable (T : TameSys C) (u : I → ℝ)

/-- Can eliminate excess, with controlled `.q`. -/
def CanGoBack (hqr : q ≤ r) (hq : High X q a) (hr : High X r a) (hab : a ≤ b) : Prop :=
  ∃ e : ∀ i, Excess ((X i).alpha (hqr i) (hq i) (hr i))
      ((X i).alpha (hqr i) ((hq i).mono (hab i)) ((hr i).mono (hab i)))
      (((X i).X _).inc (hq i) (hab i)) (((X i).X _).inc (hr i) (hab i)),
    T.GoodMap u (fun i => (e i).q)

theorem High.mono (hq : High X q a) (hab : a ≤ b) : High X q b :=
  fun i => (hq i).mono (hab i)

private theorem changeExcess {A B D E : C} {f : A ⟶ D} {g : B ⟶ E}
    {i i' : A ⟶ B} {j j' : D ⟶ E} (e : Excess f g i j) (h : i = i') (k : j = j') :
    ∃ d : Excess f g i' j', e.q = d.q := by
  subst i' j'
  exact ⟨e,rfl⟩

variable {T u} [T.Law] {h : V → ℝ}


theorem CanGoBack.trans {c : I → Pole V} {hqr : q ≤ r} {hq : High X q a} {hr : High X r a}
    {hab : a ≤ b} {hbc : b ≤ c} (e : CanGoBack T u hqr hq hr hab)
    (d : CanGoBack T u hqr (hq.mono hab) (hr.mono hab) hbc) :
    CanGoBack T u hqr hq hr (hab.trans hbc) := by
  obtain ⟨e,he⟩ := e
  obtain ⟨d,hd⟩ := d
  let tr (i : I) := (e i).trans (d i)
  choose g hg using fun i => changeExcess (tr i)
    (((X i).X _).inc_inc (hq i) (hab i) (hbc i)) (((X i).X _).inc_inc (hr i) (hab i) (hbc i))
  exact ⟨g, (hd.comp he).congr hg⟩

theorem Test.bump (hx : Test T h u X) (rX : ∀ i, (X i).Regular)
    (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (hq : High X q a) (hr : High X r a) {w : I → V}
    (mw : Moderate u (h ∘ w)) (hb : ∀ i, Bump (w i) (a i) (b i))
    (hback : T.GoodMap u (fun i =>
      (@rX i).back (hqr i) (w i) (-b i (w i)) (-a i (w i)))) :
    CanGoBack T u hqr hq hr (fun i => (hb i).le) := by
  refine ⟨fun i => Excess.bump (hqr i) (hb i) (hq i) (hr i)
    (((X i).frame _).bump _ (hb i)) (((X i).frame _).bump _ (hb i)) (rX i ..), ?_⟩
  have hbr := hr.mono (fun i => (hb i).le)
  have hall := ((hx.frame mr).obj.E mb hbr).id
  refine (hall.sub ?_).comp ((hx.frame mr).bump mw ma mb hr hb).r
  exact ((hx.frame mr).obj.read mw mb (mb.eval w).neg (ma.eval w).neg hbr _).comp
    (hback.comp (((hx.frame mq).bump mw ma mb hq hb).s.comp (hx.alpha mq mr hqr mb _ hbr)))


variable {rX : ∀ i, (X i).Regular}

theorem FlexBandTest.bump (H : FlexBandTest T h u rX) (hx : Test T h u X)
    (mq : Poly u q) (mr : Poly u r) (hqr : q ≤ r)
    (ma : SmallPole h u a) (mb : SmallPole h u b)
    (hq : High X q a) (hr : High X r a) {w : I → V}
    (mw : Moderate u (h ∘ w)) (hw : ∀ i, w i ≠ v)
    (hb : ∀ i, Bump (w i) (a i) (b i)) :
    CanGoBack T u hqr hq hr (fun i => (hb i).le) :=
  hx.bump rX mq mr hqr ma mb hq hr mw hb
    (H mq mr hqr mw hw (mb.eval w).neg (ma.eval w).neg)

theorem FixedBandTest.canGoBack (H : FixedBandTest T u rX) (hx : Test T h u X)
    {q r : ℝ} (hqr : q ≤ r) (ma : TightPole u a) (mb : TightPole u b)
    (hq : High X (fun _ => q) a) (hr : High X (fun _ => r) a) (hab : a ≤ b) :
    CanGoBack T u (fun _ => hqr) hq hr hab := by
  refine ma.induction mb (P := fun b => ∀ e : a ≤ b, CanGoBack T u (fun _ => hqr) hq hr e)
    (fun _ => ?_) ?_ hab hab
  · exact hx.bump rX (.const ..) (.const ..) _ (ma.small h) (ma.small h) _ _
      (w := fun _ => v) (.const ..) (fun _ => .refl ..)
      (H.back hx hqr v (ma.eval v).neg (ma.eval v).neg)

  · intro w c d mc md hac hb ih _
    exact (ih hac).trans (hx.bump rX (.const ..) (.const ..) _ (mc.small h) (md.small h) _ _
      (w := fun _ => w) (.const ..) hb (H.back hx hqr w (md.eval w).neg (mc.eval w).neg))


@[reassoc]
theorem q_read {X₀ : XTide v C} {q r t : ℝ} {hqr : q ≤ r} (S : X₀.toTide.Step hqr)
    {a b} {hqt : q ≤ t} {hq : (X₀.X q).High a} {ht : (X₀.X t).High a} {hab : a ≤ b}
    (e : Excess (X₀.alpha hqt hq ht) (X₀.alpha hqt (hq.mono hab) (ht.mono hab))
      ((X₀.X _).inc hq hab) ((X₀.X _).inc ht hab)) :
    e.q ≫ S.read.atE t ht = S.read.atE t (ht.mono hab) := by
  rw [← S.read.inc_atE t ht hab]
  exact e.q_j_comp _ (by simp)

variable {hqr : q ≤ r} {A : ∀ i, (X i).toTide.Atlas} {t : I → ℝ}

theorem Cheap.down {hq : High X q a} {hr : High X r a} {ht : High X t a} {hab : a ≤ b}
    (cb : Cheap T u A hqr (hr.mono hab) (ht.mono hab))
    (E : CanGoBack T u hqr hq hr hab)
    (mc : T.GoodMap u (fun i => ((X i).X _).inc (ht i) (hab i))) :
    Cheap T u A hqr hr ht := by
  obtain ⟨f,mf,hf⟩ := cb
  obtain ⟨e,me⟩ := E
  refine ⟨_, mc.comp (mf.comp me), fun i => ?_⟩
  rw [Category.assoc, Category.assoc, q_read, hf, Form.inc_atE]


theorem Cheap.up {hq : High X q a} {hr : High X r a} {ht : High X t a}
    {hab : a ≤ b} {hqt : q ≤ t} (ca : Cheap T u A hqr hr ht)
    (E : CanGoBack T u hqt hq ht hab)
    (mc : T.GoodMap u (fun i => ((X i).X _).inc (hr i) (hab i))) :
    Cheap T u A hqr (hr.mono hab) (ht.mono hab) := by
  obtain ⟨f,mf,hf⟩ := ca
  obtain ⟨e,me⟩ := E
  refine ⟨_, me.comp (mf.comp mc), fun i => ?_⟩
  rw [Category.assoc, Category.assoc, Form.inc_atE, hf, q_read]

theorem fixedStepTest_of_anchor (hx : Test T h u X) (H : FixedBandTest T u rX)
    (anchor : ∀ {q r t : ℝ} (hqr : q ≤ r), r ≤ t →
      ∃ a, TightPole u a ∧ High X (fun _ => q) a ∧
      ∃ (hr : High X (fun _ => r) a) (ht : High X (fun _ => t) a),
        Cheap T u A (fun _ => hqr) hr ht) :
    FixedStepTest T u A := by
  intro q r t hqr hrt b mb hq hr ht
  obtain ⟨a,ma,aq,ar,at_,c⟩ := anchor hqr hrt
  have md := ma.sup mb
  refine Cheap.down ?_ (H.canGoBack hx hqr mb md hq hr le_sup_right)
    ((hx.frame (.const ..)).obj.inc (mb.small h) (md.small h) _ _)
  exact c.up (H.canGoBack hx (hqr.trans hrt) ma md aq at_ le_sup_left)
    ((hx.frame (.const ..)).obj.inc (ma.small h) (md.small h) _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
