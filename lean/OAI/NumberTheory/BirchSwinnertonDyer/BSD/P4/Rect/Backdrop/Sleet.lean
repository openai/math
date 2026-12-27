module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Chill.Chill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Star
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen.Frost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Clout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Width enlargement and two-way strong prices
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

open P3.Stars

variable {C : Context} {ι J : Type} {u : ι → ℝ}

/-! ## Changes of step packets: price and cancellation -/
section

/-- To price an arrow, it's enough to price it after this one. -/
def Checks (u : ι → ℝ) {X Y : ι → QA C} (f : ∀ i, X i ⟶ Y i) : Prop :=
    ∀ ⦃Z : ι → QA C⦄ ⦃g : ∀ i, Y i ⟶ Z i⦄,
      (hard C).GoodMap u (fun i => f i ≫ g i) → (hard C).GoodMap u g

variable {D E : ι → Backdrop C} {s t : ι → Scene}

namespace Chill

variable (x : Chill u D s) (y : Chill u E t)
variable (b : ∀ i, D i ≤ E i) (e : ∀ i, Elem (s i) (t i))
variable (Y : Primary) (I : Slab)

include b e in
lemma aim (i : ι) : ((D i).ribbon (s i)).Steer ((E i).ribbon (t i)) :=
  ⟨(Aster.uniform_le ..).mpr (e i).le, b i, (e i).root⟩

abbrev steer (i : ι) : (D i).road Y (x.here i) ⟶ (E i).road Y (y.here i) :=
  Ribbon.Valid.steer _ _ (aim b e i) Y

lemma toll (i : ι) (q : ℝ) : ((steer x y b e Y i).app q).Fits 1 :=
  Ribbon.Valid.steer_free _ _ (aim b e i) _ _

abbrev ember (i : ι) :=
  fly (b i) Y (.turn ((e i).pass (le_refl I)))

@[reassoc] lemma spark (i : ι) {a}
    (hd : ((D i).wide Y (s i) I.hi).High a)
    (he : ((E i).wide Y (t i) I.hi).High a) :
    (D i).see Y (s i) I I.hi hd ≫ ember b e Y I i =
      (payQ C).map (((steer x y b e Y i).app I.hi).onE hd he
        ((toll x y b e Y i I.hi).refl a)) ≫
        (E i).see Y (t i) I I.hi he := by
  refine (see_switch Y (b i) (e i).le (Aster.canSwitch_same (e i).root le_rfl)
    hd he ((toll x y b e Y i I.hi).refl a) le_rfl (.turn ((e i).pass (le_refl I)))
    (.refl _)).trans ?_
  rw [fly_id, Category.comp_id]

  rfl

abbrev Top (D : ι → Backdrop C) (s : ι → Scene) (Y : Primary)
    (q : ℝ) (a : ι → Wide.Pole (Place ℚ)) : Prop :=
  ∀ i, ((D i).wide Y (s i) q).High (a i)

include x y

lemma price :
    (hard C).GoodMap u (ember b e Y I) := by
  obtain ⟨a,ma,ha,ha'⟩ := (x.fair Y).service.exists_high I.lo I.hi
  obtain ⟨d,md,_,hd⟩ := (y.fair Y).service.exists_high I.lo I.hi
  have mx := ma.sup md
  have hx : Top D s Y I.hi (a ⊔ d) := ha'.mono le_sup_left
  have hy : Top E t Y I.hi (a ⊔ d) := hd.mono le_sup_right
  have g := x.ctrl.good_steer y.ctrl (aim b e) Y
  have mg := (paysHard C).map_all ((g.steady.app (.const ..)).here.onE
    (mx.small Place.sizeR) (mx.small Place.sizeR) hx hy
    (fun i => (toll x y b e Y i I.hi).refl _))
  exact x.test Y I mx (ha.mono le_sup_left) hx
    ((mg.comp (y.see Y I _ mx hy)).congr
      fun i => (x.spark y b e Y I i (hx i) (hy i)).symm)

lemma catches {a d}
    (ma : TightPole u a) (md : TightPole u d) (da : d ≤ a)
    (hx : Top D s Y I.hi a) (hl : Top E t Y I.lo d) (hy : Top E t Y I.hi d)
    {f : ∀ i, ((E i).wide Y (t i) I.hi).E (d i) ⟶ ((D i).wide Y (s i) I.hi).E (a i)}
    (mf : C.tame.GoodMap u f)
    (hf : ∀ i, f i ≫ ((x.steer y b e Y i).app I.hi).onE
        (hx i) ((hy i).mono (da i)) ((toll x y b e Y i I.hi).refl _) =
      ((E i).wide Y (t i) I.hi).inc (hy i) (da i)) :
    Checks u (ember b e Y I) := by
  intro Z g mg
  apply y.test Y I md hl hy
  refine (((paysHard C).map_all mf).comp ((x.see Y I _ ma hx).comp mg)).congr (fun i => ?_)
  rw [x.spark_assoc y b e Y I i (hx i) ((hy i).mono (da i)), ← Category.assoc,
      ← (payQ C).map_comp, hf, inc_see_assoc]

lemma reset {v} (r : ∀ i, ((D i).ribbon (s i)).Reset ((E i).ribbon (t i)) v) :
    Checks u (ember b e Y I) := by
  have g := x.ctrl.good_dropBack y.ctrl r Y
  have mf := y.ctrl.tightDrop x.geo y.geo v
  obtain ⟨c,mc,_,hc⟩ := (x.fair Y).service.exists_high I.lo I.hi
  obtain ⟨d,md,hl,hy⟩ := (y.fair Y).service.exists_high I.lo I.hi
  let k i := ((E i).ribbon (t i)).dropCost ((D i).ribbon (s i)) v
  let a := (c ⊔ d) ⊔ (d + k)
  have ma : TightPole u a := (mc.sup md).sup (md.add mf)
  have da : d ≤ a := le_sup_of_le_left le_sup_right
  have hx : Top D s Y I.hi a := hc.mono (le_sup_of_le_left le_sup_left)
  apply x.catches y b e Y I ma md da hx hl hy
    ((g.steady.app (.const ..)).here.onE (md.small Place.sizeR) (ma.small Place.sizeR) hy hx
      (fun i => (g.flat i I.hi).allows (by rw [Fee.shift_pay]; exact le_sup_right)))
  intro i
  rw [Hom.onE_onE]
  refine (Hom.congr_onE ?_ _ _ _).trans (Hom.onE_id _ _ (da i))
  rw [← Calm.comp_app]
  unfold steer
  rw [Ribbon.Valid.dropBack_steer, Calm.id_app]

lemma ignite (f : ∀ i, ((E i).ribbon (t i)).Fat)
    (g : Ribbon.Gapped 0 (fun i => (E i).ribbon (t i)))
    (l : ∀ i, (((E i).ribbon (t i)).keep ∅).Steer ((D i).ribbon (s i))) :
    Checks u (ember b e Y I) := by
  have z := y.ctrl.fat_keep f (fun _ => ∅)
  let ep i := (y.ctrl.valid i).beacon (f i) Y I.hi
  obtain ⟨c,mc,_,hc⟩ := (x.fair Y).service.exists_high I.lo I.hi
  obtain ⟨d,md,hd,_⟩ := (y.fair Y).service.exists_high I.lo I.hi
  let p i := Finsupp.single (.infinite () : Place ℚ) (ep i).ceil
  let a := (c ⊔ d) ⊔ p
  have ma : TightPole u a := (mc.sup md).sup (.single _ (y.ctrl.beacon_poly Y y.geo f g I.hi))
  have hx : Top D s Y I.hi a := hc.mono (le_sup_of_le_left le_sup_left)
  have hl : Top E t Y I.lo a := hd.mono (le_sup_of_le_left le_sup_right)
  have hp i : (ep i).ceil ≤ deg (a i) := by
    apply le_trans _ (deg_mono (show p i ≤ a i from le_sup_right))
    exact (deg_single ..).symm.le
  have sec := (y.ctrl.beacon Y f (g.afford (.const ..)) (.const _ I.hi)).here.split
    (ma.small Place.sizeR) hp
  have adj := ((z.good_steer x.ctrl l Y).steady.app (.const ..)).here.onE
    (ma.small Place.sizeR) (ma.small Place.sizeR) (fun i => (ep i).x.trans (hp i)) hx

    (fun i => (Ribbon.Valid.steer_free (z.valid i) (x.ctrl.valid i) (l i) Y I.hi).refl _)
  apply x.catches y b e Y I ma ma le_rfl hx hl (fun i => (ep i).y.trans (hp i))
    (sec.comp adj)
  intro i
  rw [Category.assoc, Hom.onE_onE, Data.inc_refl]
  refine Eq.trans ?_ ((ep i).split (hp i)).id
  refine congrArg (fun k => ((ep i).split (hp i)).section_ ≫ k) (Hom.congr_onE ?_ _ _ _)
  rw [← Calm.comp_app]
  unfold steer
  rw [Ribbon.Valid.steer_steer]

end Chill

lemma one_le {G : Type} [Group G] (s t : Aster ℝ G)
    (sub : s.face ⊆ {s.root}) (m : s.root ∈ t.face) : s ≤ t := by
  have n : s.face ⊆ t.face := sub.trans (Finset.singleton_subset_iff.mpr m)
  exact ⟨n, fun _ h => ⟨fun _ a => h.1 _ (n a), fun _ l =>
    (l.2 (Finset.mem_singleton.mp (sub l.1))).elim⟩⟩

lemma one_elem (s : Scene) : Elem (Aster.single s.root) s :=
  ⟨one_le _ _ le_rfl s.root_mem, rfl⟩

lemma one_steer (D : Backdrop C) (s : Scene) :
    ((D.ribbon s).keep ∅).Steer (D.ribbon (Aster.single s.root)) := by
  refine ⟨one_le _ _ ?_ (Finset.mem_singleton_self _), le_rfl, rfl⟩
  intro j hj
  simp [Ribbon.keep] at hj ⊢
  exact hj.2

lemma Chill.one (x : Chill u D s) : Chill u D (fun i => Aster.single (s i).root) := by
  have g := x.geo
  have g' : Ribbon.Geo 0 (fun i => (D i).ribbon (Aster.single (s i).root)) := by
    refine ⟨g.bases, (Spoke.Ctrl.zero _).congr (fun _ => ?_),
      g.coeff, g.scale, g.inv_scale⟩
    symm
    apply Ribbon.edge_of_notMem
    rw [Ribbon.mem_leaves]
    exact fun l => l.2 (Finset.mem_singleton.mp l.1)
  have h i : Here C (Aster.single (G:=Unit) (s i).root).face :=
    Set.Subset.trans ((one_elem (s i)).le.1) (x.here i)
  exact ⟨g', x.ctrl.of_axes (g'.mono (.const ..)) (fun i => (D i).ribbon_valid (h i))
    (fun i => (D i).foot_mono (one_elem (s i)).le.1)⟩

end

/-!
## Increasing leaf widths by a constant pin
-/

open Clout (port)

namespace Boost
variable (D : Backdrop C) {s : Scene} {m : ℝ}
    (hs : Here C s.face) (hm : 0 ≤ m)

lemma sub : (D.ribbon s).leaves ⊆ s.face :=
  fun _ hj => ((D.ribbon s).mem_leaves.mp hj).1

abbrev grow : Backdrop C :=
  Clout.grow D (Set.Subset.trans (sub D) hs) hm

lemma same : D.SameOff (grow D hs hm) s.face :=
  ⟨fun j hj => Clout.same_off _ _ _ j (fun h => hj (sub D h)), Clout.pin _ _ _⟩

lemma reset : (D.ribbon s).Reset ((grow D hs hm).ribbon s) port where
  star := rfl
  coeff := rfl
  fixed _ h := (Clout.off _ _ _ h).symm
  shift j := by
    change _ = D.base j + ((Clout.newBase D (D.ribbon s).leaves m j).width - D.width j) • _
    rw [Clout.width, add_sub_cancel_left]
    rfl

lemma growth (j) (hj : j ∈ (D.ribbon s).leaves) :
    m ≤ (grow D hs hm).width j :=
  Clout.growth _ _ _ _ hj

lemma rises : D ≤ grow D hs hm := Clout.rises _ _ _

end Boost

variable {D : ι → Backdrop C} {s : ι → Scene} {m : ℝ}

lemma geo_after (x : Chill u D s) (hm : 0 ≤ m) :
    Ribbon.Geo 0 (fun i => (Boost.grow (D i) (x.here i) hm).ribbon (s i)) where
  edges := x.geo.edges
  coeff := x.geo.coeff
  scale := x.geo.scale
  inv_scale := x.geo.inv_scale
  bases := by
    refine (x.geo.bases.add ((Controlled.const _ (m • P2.Pole.atBase port)).ite
      (.const _ ((0:ℝ) • P2.Pole.atBase port))
      (fun ij => ij.2 ∈ ((D ij.1).ribbon (s ij.1)).leaves))).congr (fun ij => ?_)
    change _ = Clout.newBase _ _ _ _
    unfold Clout.newBase Clout.shift
    split <;> rfl

lemma frozen_after (d : Frozen u D) (x : Chill u D s) (hm : 0 ≤ m) :
    Frozen u (fun i => Boost.grow (D i) (x.here i) hm) :=
  d.clout _ (x.ctrl.face_card.of_le' (fun i => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card (Boost.sub _))) hm

variable {B : ι → Plate}

structure Roomy (n : ℕ) (D : ι → Backdrop C) (s : ι → Scene) (B : ι → Plate) : Prop where
  fat (i) : ((D i).ribbon (s i)).Fat
  gap : Ribbon.Gapped 0 (fun i => (D i).ribbon (s i))
  fresh (i) (I) : (D i).PaidFresh n (.single (s i).root I) (B i)

lemma bounded_mass (x : Chill u D s) :
    ∃ k : ℝ, ∀ i j, j ∈ ((D i).ribbon (s i)).leaves →
      (((D i).ribbon (s i)).star.spoke j).mass + 1 ≤ k := by
  obtain ⟨k,_,hk⟩ := x.geo.edges.mass
  refine ⟨Real.exp k, fun i j hj => ?_⟩
  have h := Real.exp_le_exp.mpr ((le_abs_self _).trans (hk (i,j)))
  simp only [exp_ell, Ribbon.edge_of_mem _ hj, Pi.zero_apply, abs_zero, add_zero, mul_one] at h
  rw [add_comm]
  exact (add_le_add le_rfl (le_abs_self _)).trans h

lemma roomy_after (n : ℕ) (x : Chill u D s) (b : Plate.Frozen C u B)
    (e : ∀ i, (s i).face = (B i).face) :
    ∃ m, ∃ hm : 0 ≤ m, Roomy n (fun i => Boost.grow (D i) (x.here i) hm) s B := by
  obtain ⟨k,hk⟩ := bounded_mass x
  obtain ⟨S,hS,span⟩ := b.range
  obtain ⟨z,hz⟩ := (hS.image (fun I => (n:ℝ) * max 0 (Real.exp I.hi - Real.exp I.lo))).bddAbove

  obtain ⟨m, hm⟩ := exists_gt (max 0 (max z k))
  rw [max_lt_iff, max_lt_iff] at hm
  let X i := (Boost.grow (D i) (x.here i) hm.1.le).ribbon (s i)
  have gap i j (hj : j ∈ (X i).leaves) :
      1 ≤ (X i).width j - ((X i).star.spoke j).mass := by
    rw [le_sub_iff_add_le, add_comm]
    exact ((hk _ _ hj).trans hm.2.2.le).trans (Boost.growth _ (x.here i) hm.1.le _ hj)
  refine ⟨m,hm.1.le,⟨fun i j hj => sub_pos.mp (zero_lt_one.trans_le (gap _ _ hj)), ?_, ?_⟩⟩
  · refine (ExpLin.const _ 1).of_le' ?_
    rintro ⟨⟨i,j⟩,hj⟩
    have h := gap i j hj
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
    exact inv_le_one_of_one_le₀ h
  · intro i I j hj off
    have mem : j ∈ (X i).leaves :=
      (Ribbon.mem_leaves _).mpr ⟨(e i).symm ▸ hj,
        fun c => off (Finset.mem_singleton.mpr c)⟩
    have w := Boost.growth (D i) (x.here i) hm.1.le _ mem
    exact ((hz ⟨_,span _ _ hj,rfl⟩).trans_lt hm.2.1).trans_le w

/-!
## Comparing prices via activation or rise

To price transfers between two packets at a given backdrop we use
two auxiliary transfers. First the packets at singletons. Then
the packets at full face, compared after activating from these
singletons: this works at sufficient widths. Finally rise from
smaller widths is both priced and checks prices.
-/

structure Spread (u : ι → ℝ) {X Y : ι → QA C} (f : ∀ i, X i ⟶ Y i) : Prop where
  good : (hard C).GoodMap u f
  check : Checks u f

lemma Spread.of_lift {X Y : ι → QA C} {f : ∀ i, X i ⟶ Y i}
    (m : (hard C).GoodMap u f)
    (l : ∃ g, (hard C).GoodMap u g ∧ ∀ i, g i ≫ f i = 𝟙 _) :
    Spread u f :=
  let ⟨_,mg,h⟩ := l
  ⟨m, fun _ _ p => (mg.comp p).congr (fun i => by rw [← Category.assoc,h,Category.id_comp])⟩

def Transit (u : ι → ℝ) (D : ι → Backdrop C) (Y : Primary) (p q : ι → Packet) : Prop :=
  ∀ c : ∀ i, Contact Y.height (p i) (q i),
    (hard C).GoodMap u (fun i => (D i).go Y (c i))

def Both (u : ι → ℝ) (D : ι → Backdrop C) (Y : Primary) (p q : ι → Packet) : Prop :=
  Transit u D Y p q ∧ Transit u D Y q p

section

variable {E : ι → Backdrop C} {p q p' q' : ι → Packet} {Y : Primary}

lemma via_activation (a : ∀ i, Contact Y.height (p' i) (p i)) (b : ∀ i, Contact Y.height (q' i) (q i))
    (x : Spread u (fun i => (D i).go Y (a i)))
    (y : Spread u (fun i => (D i).go Y (b i)))
    {c : ∀ i, Contact Y.height (p' i) (q' i)} (h : (hard C).GoodMap u (fun i => (D i).go Y (c i))) :
    Transit u D Y p q :=
  fun _ => x.check ((h.comp y.good).congr
    (fun i => ((D i).go_go ..).trans ((D i).go_go ..).symm))

structure Gratis (u : ι → ℝ) {X Y : ι → QA C} (g : ∀ i, X i ≅ Y i) : Prop where
  hom : (hard C).GoodMap u (fun i => (g i).hom)
  inv : (hard C).GoodMap u (fun i => (g i).inv)

lemma via_rise (b : ∀ i, D i ≤ E i)
    {cp : ∀ i, (D i).SameOff (E i) (p i).face}
    {cq : ∀ i, (D i).SameOff (E i) (q i).face}
    (x : Gratis u (fun i => riseIso (b i) Y (p i) (cp i)))
    (y : Gratis u (fun i => riseIso (b i) Y (q i) (cq i)))
    (h : Transit u E Y p q) : Transit u D Y p q := by
  intro c
  refine (((x.hom.comp (h c)).comp y.inv)).congr (fun i => ?_)
  rw [riseIso_hom, rise_go, Category.assoc,
    ← riseIso_hom _ _ _ (cq i), Iso.hom_inv_id, Category.comp_id]

end

section
variable (d : Frozen u D) (Y : Primary) (I : Slab)
    (x : Chill u D s)
    (b : Plate.Frozen C u B)
    (e : ∀ i, (s i).face = (B i).face)
    (k : ∀ i, (B i).slab (s i).root = I)

include d b x e k in
lemma roomy_case (r : Roomy Y.height D s B) :
    Both u D Y (fun i => .step (s i) I) (fun i => .cell (B i)) := by
  let p i := (s i).root
  let t i : Scene := Aster.single (p i)
  have st i : Elem (t i) (s i) := one_elem _
  have ms : Spread u (fun i => (D i).turn Y ((st i).pass (le_refl I))) :=
    ⟨x.one.price x (fun _ => le_rfl) st Y I,
     x.one.ignite x (fun _ => le_rfl) st Y I r.fat r.gap (fun i => one_steer _ _)⟩
  let A i := Plate.single (p i) I
  have mem i : p i ∈ (B i).face := e i ▸ (s i).root_mem
  have l i : A i ≤ B i :=
    ⟨Finset.singleton_subset_iff.mpr (mem i), fun _ hj => by
      rw [Finset.mem_singleton.mp hj, k]; exact le_rfl⟩
  have a : Plate.Frozen C u A :=
    .single u (fun i => b.here i (mem i)) Set.finite_range_const
  have mc : Spread u (fun i => (D i).act Y (l i)) :=
    .of_lift (d.act Y a b l) (d.lift_act Y a b l (fun i => r.fresh i I))

  have f i : Thick Y.height (t i) (A i) := thick_single _ _
  have g i : Gen (t i) (A i) := gen_single _ _
  exact ⟨via_activation (fun i => .turn ((st i).pass le_rfl)) (fun i => .act (l i))
      ms mc (c:=fun i => .showCell (f i)) (d.showCell Y a p f),
    via_activation (fun i => .act (l i)) (fun i => .turn ((st i).pass le_rfl))
      mc ms (c:=fun i => .skim (g i)) (d.skim Y a p g)⟩

include x in
lemma comp_step {E} (y : Chill u E s)
    (h : ∀ i, D i ≤ E i)
    (same : ∀ i, (D i).SameOff (E i) (s i).face)
    (r : ∀ i, ((D i).ribbon (s i)).Reset ((E i).ribbon (s i)) port) :
    Gratis u (fun i => riseIso (h i) Y (.step (s i) I) (same i)) := by
  have l i : Elem (s i) (s i) := ⟨le_rfl, rfl⟩
  refine ⟨x.price y h l Y I, ?_⟩
  apply x.reset y h l Y I r
  exact ((x.step Y (I:=fun _ => I) Set.finite_range_const).id).congr
    (fun i => (riseIso (h i) Y (.step (s i) I) (same i)).hom_inv_id.symm)

include d b x e k in
lemma regular_case :
    Both u D Y (fun i => .step (s i) I) (fun i => .cell (B i)) := by
  obtain ⟨_,hm,r⟩ := roomy_after Y.height x b e
  have d' := frozen_after d x hm
  have y := d'.chill x.here x.ctrl.face_card (geo_after x hm)
  have z := roomy_case d' Y I y b e k r
  have h i := Boost.rises (D i) (x.here i) hm
  have same i := Boost.same (D i) (x.here i) hm
  have sameB i : (D i).SameOff _ (B i).face :=
    (congrArg ((D i).SameOff _) (e i)).mp (same i)
  have s' := comp_step Y I x y h same (fun i => Boost.reset _ _ _)
  have c' : Gratis u (fun i => riseIso (h i) Y (.cell (B i)) (sameB i)) :=
    ⟨d.rise Y d' b h sameB, d.rise_inv Y d' b h sameB⟩
  exact ⟨via_rise h s' c' z.1, via_rise h c' s' z.2⟩
end

/-!
## Varying slabs
-/

section
variable (d : Frozen u D) (Y : Primary) (b : Plate.Frozen C u B)
    (g : Ribbon.Geo 0 (fun i => (D i).ribbon (s i)))
    (e : ∀ i, (s i).face = (B i).face)
include d b g e

lemma fixed_slabs {I : ι → Slab} (k : ∀ i, (B i).slab (s i).root = I i)
    (L : Slab) (h : I = fun _ => L) :
    Both u D Y (fun i => .step (s i) (I i)) (fun i => .cell (B i)) := by

  subst I
  have x := d.chill
    (fun i => Set.Subset.trans (Finset.coe_subset.mpr (e i).le) (b.here i))
    (b.card.congr (fun i => by rw [e])) g
  exact regular_case d Y L x b e k

lemma crossings :
    Both u D Y (fun i => .step (s i) ((B i).slab (s i).root))
      (fun i => .cell (B i)) := by
  let I i := (B i).slab (s i).root
  have hf : (Set.range I).Finite := b.slab (fun i => e i ▸ (s i).root_mem)
  have := hf.to_subtype
  have loc : Locally (fun f =>
      Both (u ∘ f) (D ∘ f) Y (fun j => .step (s (f j)) (I (f j))) (fun j => .cell (B (f j)))) := by
    refine (Locally.cases (Set.rangeFactorization I)).mono ?_
    rintro _ _ f ⟨L,k⟩
    exact fixed_slabs (s:=s ∘ f) (d.reindex f) Y (b.reindex f) (g.comp f)
      (fun _ => e _) (fun _ => rfl) L.val (funext (fun j => congrArg Subtype.val (k j)))
  exact ⟨fun c => .locally (loc.mono (fun f h => h.1 (fun j => c (f j)))),
    fun c => .locally (loc.mono (fun f h => h.2 (fun j => c (f j))))⟩

end

variable (d : Frozen u D) (Y : Primary) (b : Plate.Frozen C u B)
    (g : Ribbon.Geo 0 (fun i => (D i).ribbon (s i)))
include d b g

public theorem showCell_any_impl (t : ∀ i, Thick Y.height (s i) (B i)) :
    (hard C).GoodMap u (fun i => (D i).showCell Y (t i)) := by
  exact (crossings d Y b g (fun i => (t i).face)).1 (fun i => .showCell (t i))

public theorem skim_any_impl (t : ∀ i, Gen (s i) (B i)) :
    (hard C).GoodMap u (fun i => (D i).skim Y (t i)) := by
  exact (crossings d Y b g (fun i => (t i).face)).2 (fun i => .skim (t i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
