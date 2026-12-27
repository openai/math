module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Launch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RowsRow

/-!
# Two-sided returns through long prefixes
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

open XTide

namespace Chart

variable {X : Shore R}

/-- Recover Laurent through the given prefix when the layer gap vanishes.
A criterion on *all* columns into the Betti stream. -/
def Rescue (A : X.Chart) (h : q ≤ r) (m : ℤ) (f : X.skyB ⟶ X.skyL q) : Prop :=
  ∀ ⦃Z : Cloud R⦄ (s : Z ⟶ X.skyB), s ≫ A.row h = 0 →
    Through m ((s ≫ f) ≫ X.skyBeta q) s

variable {A : X.Chart} {h : q ≤ r} {m : ℤ}

lemma Rescue.left {f} (u : Rescue A h m f) (d : A.Azure) :
    Through m (X.skyBeta q ≫ f) (𝟙 _) :=
  X.beta_through q m (by rw [Category.id_comp]; exact u _ (d.beta_row h))

variable (h : q ≤ r)

/-- Split exactness in the sky; the no-ζ section. -/
lemma lift_gap (hq : (X.X q).High a) (hr : (X.X r).High a) {Z : Cloud R}
    (s : Z ⟶ X.skyE r a) (g : s ≫ A.look h hr = 0) :
    ∃ k, k ≫ X.shunt h hq hr = s :=
  ((A.push (low R)).step h |>.splits hq hr).ses.kernel s g

/-- If a section matches the row and prefix (on tail inputs),
then a shunt retraction and reefTrim give a rescue. -/
lemma rescue_step
    (hq : (X.X q).High a) (hr : (X.X r).High a)
    (lift : X.skyB ⟶ X.skyE r a)
    (match_row : lift ≫ A.look h hr = A.row h)
    (match_head : Through m (X.kill q) (lift ≫ X.opn hr))
    (ret : X.skyE r a ⟶ X.skyE q a)
    (eq : X.shunt h hq hr ≫ ret = 𝟙 _) :
    Rescue A h m (X.reefTrim q 0 + lift ≫ ret ≫ X.flare hq) := by
  intro Z s gap
  obtain ⟨k,hk⟩ := lift_gap h hq hr (s ≫ lift) (by rw [Category.assoc,match_row,gap])
  have e : (s ≫ lift) ≫ ret = k := by rw [← hk, Category.assoc, eq, Category.comp_id]
  rw [Preadditive.comp_add,Preadditive.add_comp, ← Category.assoc s lift,
      ← Category.assoc (s ≫ lift),e,Category.assoc k, ← opn,
      ← X.shunt_opn h hq hr, ← Category.assoc k,hk,
      Category.assoc,Category.assoc,← Preadditive.comp_add]
  have u := (Through.refl m (X.reefTrim q 0 ≫ X.skyBeta q)).add match_head.symm
  rw [kill,add_sub_cancel ..] at u
  simpa using u.pre s


lemma rescue_row (d : A.Azure)
    (J : Slip m) (hq : (X.X q).High J.base) (hr : (X.X r).High J.base)
    {f} (w : A.Buoy h hr m f)
    (ret : X.skyE r J.pole ⟶ X.skyE q J.pole)
    (eq : X.shunt h (J.high hq) (J.high hr) ≫ ret = 𝟙 _) :
    Rescue A h m
      (X.reefTrim q 0 +
        ((X.kill q ≫ X.boat J hr) +
          (X.kill q - (X.kill q ≫ X.boat J hr) ≫ X.opn (J.high hr)) ≫
            f ≫ X.liftPole hr J.bump.le) ≫
          ret ≫ X.flare (J.high hq)) := by
  have a := X.boat_through J hr (X.kill_above q)
  rw [← Category.assoc] at a
  apply rescue_step h (J.high hq) (J.high hr) _ _ _ ret eq
  · rw [Preadditive.add_comp, Category.assoc _ (f ≫ _), Category.assoc f, liftPole_look,
        d.buoy h w a.above, Preadditive.sub_comp,
        Category.assoc _ (X.opn _), d.opn_row, add_sub_cancel]
    rw [kill, Preadditive.sub_comp, Category.assoc,d.beta_row,Limits.comp_zero,
        Category.id_comp,sub_zero]
  · refine a.trans (through_iff.mpr ?_)
    have s : (m:ℝ) ≤ -J.base arch := (le_max_right ..).trans J.stop.le
    rw [Preadditive.add_comp,Preadditive.add_comp,eq_comm, add_eq_left]
    simp only [Category.assoc,X.liftPole_opn_assoc,(X.opn_above hr s).post_early,Limits.comp_zero]


end Chart


variable {I : Type} {u : I → ℝ} {X : I → Shore R} {p : ∀ i, (X i).QPilot}

lemma Breeze.shunt_ret (g : Breeze u X)
    {q r} (mq : Poly u q) (mr : Poly u r) (h : q ≤ r)
    {a} (ma : SmallPole Place.sizeR u a) (hq : Room X q a) (hr : Room X r a) :
    ∃ f : ∀ i, (X i).skyE (r i) (a i) ⟶ (X i).skyE (q i) (a i),
      Bill u 1 f ∧ ∀ i, (X i).shunt (h i) (hq i) (hr i) ≫ f i = 𝟙 _ := by
  have w := FlexBandTest.probe g.crosswind.here g.tame.spindrift.here mq mr h ma hq hr
  have wm := (DSeq.Tame.coreMap trivial trivial w).mixed_drop (.const ..)
    (fun _ => DSeq.coreMap_drop _)
  let f (i) : (X i).skyE (r i) (a i) ⟶ (X i).skyE (q i) (a i) := (wm.macts i).arrow
  refine ⟨f,Bill.one.mpr wm,fun i => MatSystem.hom_ext ?_⟩
  rw [MatSystem.mat_comp,mat_shunt]
  have e := ((X i).spindrift.probe (X i).spindrift_regular (h i) (hq i) (hr i)).id
  have e' := congrArg DSeq.coreMap e
  rw [← DSeq.coreMap_comp,DSeq.coreMap_id] at e'
  exact congrArg DSeq.Hom.mat e'


lemma Clear.rescue (d : Clear u p) {s} (ms : Poly u s) (h : ∀ i, q ≤ s i)
    {m : I → ℤ} (mm : Short u s m) :
    ∃ (c : ℝ) (f : ∀ i, (X i).skyB ⟶ (X i).skyL q),
      1 ≤ c ∧ Bill u (fun i => fee c (s i)) f ∧
      ∀ i, (p i).chart.Rescue (h i) (m i) (f i) := by
  let J i := Jetty.wide (other_ne arch) 0 (m i)
    (max ((X i).X q).ceil ((X i).X (s i)).ceil)
  have mq := Poly.const u q
  have mj : CheapSlip u J := Jetty.price _ (.const ..) (mm.moderate ms)
    ((d.tame.frame mq).obj.here.ceil.max (d.tame.frame ms).obj.here.ceil)
  have hq : Room X (fun _ => q) (fun i => (J i).base) :=
    fun _ => (le_max_left ..).trans (Jetty.wide_deg ..)
  have hr : Room X s (fun i => (J i).base) :=
    fun _ => (le_max_right ..).trans (Jetty.wide_deg ..)
  have hq' i := (J i).high (hq i)
  have hr' i := (J i).high (hr i)
  have p₀ : Poly u fun i => (J i).pole arch :=
    (Poly.const _ 0).congr fun i => by simpa using congrArg Neg.neg (J i).start
  obtain ⟨c,f,hc,mf,w⟩ := d.buoy mq ms h mj.base hq hr mm (fun i => by
    rw [← (J i).stop,Int.cast_zero,max_eq_right (Int.cast_nonneg (mm.nonneg i))])
  obtain ⟨ret,price,e⟩ := d.breeze.shunt_ret mq ms h mj.pole hq' hr'

  have k := moderate_fee ms c
  have x := (d.tame.kill q).up k
  have y := x.comp (d.tame.boat ms mj mm hr hc)
  have z := x.sub (y.comp ((d.tame.opn ms mj.pole hr' p₀).up k))
  have inc := d.tame.liftPole ms mj.base mj.pole hr (fun i => (J i).bump.le)
  have l := y.add (z.comp (mf.comp (inc.up k)))
  have r := (price.comp (d.tame.flare mq mj.pole hq' p₀)).up k
  refine ⟨c,_,hc,((d.tame.reefTrim q 0).up k).add (l.comp r),?_⟩
  exact fun i => Chart.rescue_row (h i) (d.point i).azure (J i) (hq i) (hr i) (w i) _ (e i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
