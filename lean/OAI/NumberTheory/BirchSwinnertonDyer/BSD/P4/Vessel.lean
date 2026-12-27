module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup.Swell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre
import Mathlib.NumberTheory.Bertrand

/-!
# Vessels on ribbons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-!
## Low objects of ribbons, allowing growing stars

Here are the raw objects, defined with no choice of window, layout
or arity bound. At any low pole they have a cup, hence the action
`Cup.send`. We also spell out:

* model-prefix calibration and estimates;
* mixed HL and LL splittings and estimates.

The estimate interface `Hull` is just the frame estimate for the
ribbon, plus the standard closure properties for the tameness
system in use. We supply it for the usual estimates on ordinary
controlled families, and also pointwise for support (so on a Unit
family all arrows etc. have support in the designated block).
-/

namespace BSD.P4.Ribbon

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Cup

attribute [local instance] WX.inf_plc

variable {C : Context}

section
variable {x : Ribbon} {a : Pole (Place ℚ)} (hx : x.Valid C) (ha : (x.wide C).Low a)

include hx ha in
lemma Valid.available : Available (x.wide C) a := by
  obtain ⟨W,i,c⟩ := hx.block.exists_cover
  obtain ⟨p,h⟩ := c.lays hx
  let cap : W.Cap := ⟨fun _ => a,PoleCtrl.const ..⟩
  exact ⟨_,⟨h.pointCup ((h.records.low cap).mpr fun _ => ha) i⟩⟩

abbrev home (x : Ribbon) (C : Context) (a) :=
  Spout.home (x.wide C) a (.infinite default)

/-- Raw low model. -/
def vessel (x : Ribbon) (ha : (x.wide C).Low a) : Raw C.R.A :=
  (x.home C a).low (x.frame C) ha (Spout.home_high ..) (Raw.pack _)

def Valid.lowCup : (x.wide C).Cup a (x.vessel ha) :=
  (x.home C a).grail (x.frame C) ha (Spout.home_high ..) _ (hx.available ha)

end

variable {I : Type} {u : I → ℝ} {X : I → Ribbon} {T : TameSys (Raw C.R.A)}

structure Hull (C : Context) (T : TameSys (Raw C.R.A)) (u : I → ℝ) (X : I → Ribbon) : Prop where
  valid : ∀ i, (X i).Valid C
  frame : Frame.Tame T Place.sizeR u (fun i => (X i).frame C)
  law : T.Law
  packs : T.Packs (Raw.pack _)

lemma Ctrl.hull (h : Ctrl C u X) : Hull C C.tame u X :=
  ⟨h.valid,h.frame_tame,inferInstance,inferInstance⟩

lemma Valid.hull {x : Ribbon} (h : x.Valid C) :
    Hull C (Raw.supportSys (C.inBlock (x.axes C))) (0 : Unit → ℝ) (fun _ => x) :=
  ⟨fun _ => h,h.frame_over.tame,inferInstance,inferInstance⟩

lemma Hull.sound (h : Hull C T u X)
    {a} (ma : SmallPole Place.sizeR u a) (ha : ∀ i, ((X i).wide C).Low (a i)) :
    Sound T Place.sizeR u (fun i => (h.valid i).lowCup (ha i)) :=
  have := h.law
  have := h.packs
  Sound.grail h.frame.here ma (Spout.small_home h.frame.here ma (.const ..)) ha
    (fun _ => Spout.home_high ..) _ _

namespace MixedLow

-- Auxiliary place exceeding the height. Cf. also [Speed](Ribbon/Speed.lean).
lemma spare_exists (s : Finset (Place ℚ)) :
    ∃ v ∉ s, |Place.sizeR v| ≤ 2 * (placeHeight Place.sizeR s + 1) := by
  let n := placeHeight Place.sizeR s + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (placeHeight_nonneg ..)
  obtain ⟨p,hp,h,h'⟩ := Nat.exists_prime_lt_and_le_two_mul _ (Nat.floor_pos.mpr hn).ne'
  have l : placeHeight Place.sizeR s < p := (lt_add_one _).trans (Nat.lt_of_floor_lt h)
  let v : Place ℚ := .finite ⟨p,hp⟩
  have e : |Place.sizeR v| = (p:ℝ) := abs_of_nonneg (Nat.cast_nonneg p)
  refine ⟨v, fun m => l.not_ge (e ▸ abs_le_placeHeight _ m), ?_⟩
  rw [e]
  have : (p:ℝ) ≤ 2 * ⌊n⌋₊ := by exact_mod_cast h'
  exact this.trans (by gcongr; exact Nat.floor_le (by linarith))

section
variable {s : Finset (Place ℚ)} {a b : Pole (Place ℚ)} {x : Ribbon}
  (hx : x.Valid C) (ha : (x.wide C).Low a) (ab : a ≤ b) (hs : Covers s a b)

def swell (x : Ribbon) (C : Context) (ab : a ≤ b) (hs : Covers s a b) :
    Swell (x.wide C) s a b :=
  ⟨ab,hs,_,(spare_exists s).choose_spec.1⟩

def upper (hb : (x.wide C).High b) :
    Splitting ((x.wide C).readAll (Raw.pack _) s a hb)
      ((hx.lowCup ha).pourAll (Raw.pack _) s ab) :=
  (swell x C ab hs).upper _ _ (x.frame C) ha hb

def lower (hb : (x.wide C).Low b) :
    Splitting ((hx.lowCup ha).pourAll (Raw.pack _) s ab)
      ((hx.lowCup ha).rise (hx.lowCup hb) ab) :=
  (swell x C ab hs).lower _ _ (x.frame C) ha hb _

end

variable {a b : I → Pole (Place ℚ)} {s : I → Finset (Place ℚ)}
  (ha : ∀ i, ((X i).wide C).Low (a i))
  (ab : ∀ i, a i ≤ b i) (hs : ∀ i, Covers (s i) (a i) (b i))

theorem tame (h : Hull C T u X) (ma : SmallPole Place.sizeR u a)
    (mb : SmallPole Place.sizeR u b) (ms : SmallSet Place.sizeR u s) :
    T.GoodMap u (fun i => ((h.valid i).lowCup (ha i)).pourAll (Raw.pack _) (s i) (ab i)) ∧
    (∀ hb : ∀ i, ((X i).wide C).High (b i),
      Splitting.Tame T u (fun i => upper (h.valid i) (ha i) (ab i) (hs i) (hb i))) ∧
    (∀ hb : ∀ i, ((X i).wide C).Low (b i),
      T.GoodMap u (fun i =>
        ((h.valid i).lowCup (ha i)).rise ((h.valid i).lowCup (hb i)) (ab i)) ∧
      Splitting.Tame T u (fun i => lower (h.valid i) (ha i) (ab i) (hs i) (hb i))) :=
  have := h.law
  have := h.packs
  have m : Swell.Small Place.sizeR u (fun i => swell (X i) C (ab i) (hs i)) :=
    ⟨ma,mb,ms,((Moderate.const u 2).mul (ms.moderate.add (.const _ 1))).of_le'
      (fun _ => (spare_exists _).choose_spec.2)⟩
  have g := h.sound ma ha
  ⟨g.pourAll h.frame _ m ha,g.upper h.frame _ m ha,
    fun hb => ⟨g.rise (h.sound mb hb) h.frame ma mb ab,g.lower h.frame _ m ha hb (h.sound mb hb)⟩⟩

end MixedLow

open Laurent

/-- Laurent parameters at one ribbon. -/
structure Pitch where
  s : Finset (Place ℚ)
  ne : s.Nonempty
  coord : Pole (Place ℚ)
  factor : Dilation
  depth : ℤ

namespace Pitch
open Depth DSeq

variable (p : Pitch) {x : Ribbon}

abbrev frame (x : Ribbon) (C : Context) := (x.frame C).rescale p.factor

abbrev model (x : Ribbon) (C : Context) :=
  (p.frame x C).model (Raw.pack _) p.s p.coord p.ne

abbrev head (x : Ribbon) (C : Context) := (p.model x C).H

abbrev nominal := fill p.s p.coord (-(p.depth:ℝ))

abbrev pole := p.factor.pole p.nominal

lemma low (g : p.head x C ≤ p.depth) : (x.wide C).Low p.pole :=
  (low_rescale ..).mp ((deg_mono (fill_mono _ _ (neg_le_neg
    (Int.cast_le (R:=ℝ) |>.mpr g)))).trans (radius_low _ _ p.ne))

variable (hx : x.Valid C) (g : p.head x C ≤ p.depth)

abbrev pitchedCup :=
  (hx.lowCup (p.low g)).rescale p.factor (p := p.nominal) rfl

/-- Calibration in smooth coordinates. -/
def tune : (p.model x C).Y.head p.depth ≅ core (x.vessel (p.low g)) :=
  (p.pitchedCup hx g).calibrate (p.model x C) (p.frame x C) g

lemma puncture_tune (v : p.s) {k : ℤ} (hk : (k:ℝ) ≤ p.depth) :
    (p.model x C).punctureOut v k p.depth ≫ (p.tune hx g).hom =
      coreMap ((p.pitchedCup hx g).pour v (at_fill v) hk) :=
  (p.pitchedCup hx g).puncture_calibrate ..

end Pitch

open Depth

theorem Hull.tune {p : I → Pitch} (h : Hull C T u X)
    (g : ∀ i, (p i).head (X i) C ≤ (p i).depth)
    (ms : SmallSet Place.sizeR u (fun i => (p i).s))
    (mc : SmallPole Place.sizeR u (fun i => (p i).coord))
    (mf : Dilation.Soft u (fun i => (p i).factor))
    (md : Moderate u (fun i => (p i).depth)) :
    DSeq.Tame T u (fun i => ((p i).tune (h.valid i) (g i)).hom) ∧
    DSeq.Tame T u (fun i => ((p i).tune (h.valid i) (g i)).inv) :=
  have := h.law
  have := h.packs
  have ht := h.frame.rescale mf
  have a := h.sound (mf.pole (mc.fill ms md.neg)) (fun i => (p i).low (g i))
  (a.rescale mf (p := fun i => (p i).nominal) (fun _ => rfl)).calibrate
    (ht.model (Raw.pack _) ms mc (fun i => (p i).ne)) ht md g

end BSD.P4.Ribbon

/-!
## Closing the comparison

In layouts the raw vessel recovers the low slot representation,
pointwise and literally up to a canonical tame, supported ISO
`invoice`. It respects connecting maps and slot actions; moreover
our two calibrations to the prefix agree via this ISO.

With a light budget we can therefore represent slot H¹ *concretely*
by the smooth vessel itself.
-/

namespace BSD.P4.WX

open Log Wide Cup

attribute [local instance] inf_plc

namespace Pose.Lays

variable {C : Context} {W : WX C} {p q : W.Pose} {X Y : W.α → Ribbon} {a b : W.Cap}
  (hx : p.Lays X) (ha : hx.wireBox.Low a)

include ha in
lemma reaches (i) : ((X i).wide C).Low (a i) := (hx.records.low _).mp ha i

abbrev bottle (i) := (X i).vessel (hx.reaches ha i)

abbrev bottleCup (i) := (hx.valid i).lowCup (hx.reaches ha i)

def invoice (i) : (hx.cup ha).raw i ≅ hx.bottle ha i :=
  (hx.pointCup ha i).compare (hx.bottleCup ha i)

lemma invoice_tame :
    C.tame.GoodMap W.b.u (fun i => (hx.invoice ha i).hom) ∧
    C.tame.GoodMap W.b.u (fun i => (hx.invoice ha i).inv) :=
  have m := a.poleCtrl.smallPole
  (hx.sound ha).compare (hx.ctrl.hull.sound m (hx.reaches ha)) hx.ctrl.frame_tame m

abbrev bottleSupport (W : WX C) (i) := C.R.palette.live (W.support i)

lemma bottle_over (i) :
    Sound (supportTest W i) Place.sizeR (0 : Unit → ℝ) (fun _ => hx.bottleCup ha i) :=
  Ribbon.Hull.sound
    ⟨fun _ => hx.valid i,hx.supportFrame i,inferInstance,inferInstance⟩
    (.const ..) _

lemma invoice_over (i) :
    (hx.invoice ha i).hom.over (bottleSupport W i) ∧
    (hx.invoice ha i).inv.over (bottleSupport W i) :=
  have m := (hx.sound_over ha i).compare (hx.bottle_over ha i) (hx.supportFrame i) (.const ..)
  ⟨m.1 (),m.2 ()⟩

lemma pot_invoice {v : W.Plc} {k l : W.Depth} (s : v.Shot a b k l) (i) :
    (hx.records.pot ha s).raw i ≫ (hx.invoice ha i).hom =
      (tap s i).sip (hx.bottleCup ha i) := by
  rw [← hx.tap_sip ha s i]
  exact sip_compare ..

lemma rise_invoice (hb : hx.wireBox.Low b) (ab : a ≤ b) (i) :
    (hx.records.valid.cupRise ha hb ab).raw i ≫ (hx.invoice hb i).hom =
      (hx.invoice ha i).hom ≫ (hx.bottleCup ha i).rise (hx.bottleCup hb i) (ab i) := by
  have c := hx.records.carries_rise ha i hb ab
  rw [c.unique ((hx.pointCup ha i).carries_send (hx.pointCup hb i) c.allows)]
  exact compare_send ..

open SharedCat in
lemma sail_invoice (hy : q.Lays Y) (hb : hy.wireBox.Low b)
    {d} {f : Sat hx.sys hy.sys d} {r m} (h : hx.Sail hy r m f) (pay : W.Pays r a b) (i) :
    (hx.sailCup hy f ha hb).raw i ≫ (hy.invoice hb i).hom =
      (hx.invoice ha i).hom ≫ (hx.bottleCup ha i).send (hy.bottleCup hb i)
        ((h.onE pay).allows i) := by
  have c := h.carries ha hb pay i
  rw [c.unique ((hx.pointCup ha i).carries_send (hy.pointCup hb i) c.allows)]
  exact compare_send ..

variable (l : W.b.Light)

def bottleVP : W.vp :=
  VP.concrete (hx.bottle ha) (fun i => (hx.bottle_over ha i).obj ())
    ((Raw.goodObjs_iff l).mpr (hx.ctrl.hull.sound a.poleCtrl.smallPole (hx.reaches ha)).obj)

lemma bottle_concrete : (hx.bottleVP ha l).IsConcrete := rfl

def invoiceVP : hx.cup ha ≅ hx.bottleVP ha l where
  hom :=
    ⟨_,fun i => (hx.invoice_over ha i).1,
      (VP.good_iff_goodMap l (hx.records.valid.cupU_concrete ha) (hx.bottle_concrete ha l)).mpr
        (hx.invoice_tame ha).1⟩
  inv :=
    ⟨_,fun i => (hx.invoice_over ha i).2,
      (VP.good_iff_goodMap l (hx.bottle_concrete ha l) (hx.records.valid.cupU_concrete ha)).mpr
        (hx.invoice_tame ha).2⟩
  hom_inv_id := VP.Hom.ext (fun i => (hx.invoice ha i).hom_inv_id)
  inv_hom_id := VP.Hom.ext (fun i => (hx.invoice ha i).inv_hom_id)

/-- Literal smooth coordinates representing Čech H¹. -/
def bottleRep : P2.RepBy (hx.wireBox.hOne a) (hx.bottleVP ha l) :=
  (hx.records.valid.cupRep ha).post (hx.invoiceVP ha l)

lemma bottle_rel : (hx.records.valid.cupRep ha).Rel (hx.bottleRep ha l)
    (𝟙 _) (hx.invoiceVP ha l).hom :=
  P2.RepBy.rel_post ..

end Pose.Lays

namespace Flute.Note
open Laurent Cup BSD.Depth BSD.Depth.DSeq
variable {C : Context} {W : WX C} {p : W.Pose} {X : W.α → Ribbon}
  {s : Finset (Place ℚ)} {g : Flute W s}
  (n : g.Note X) (hx : p.Lays X)

abbrev pitch (i : W.α) : Ribbon.Pitch where
  s := s
  ne := g.nonempty
  coord := g.c i
  factor := g.unit i
  depth := n.d i

lemma scale_invoice (i) :
    (n.scale hx i).hom ≫ coreMap (hx.invoice (n.low hx) i).hom =
      ((n.pitch i).tune (hx.valid i) (n.ge i)).hom := by
  let v : s := ⟨_,g.nonempty.choose_spec⟩
  let M := g.model X i
  have d := puncture_post M (n.ge i) v
  have := (M.punctureSplit (g.frame X i) d).ses.epi
  apply (cancel_epi (M.punctureOut v (start (g.rack X i).ceil (n.pole i) v) _)).mp

  have hk := Int.cast_le (R:=ℝ) |>.mpr d.le
  rw [← Category.assoc,n.puncture_scale hx i v hk,coreMap_comp]
  refine Eq.trans ?_ ((n.pitch i).puncture_tune (hx.valid i) (n.ge i) v hk).symm
  apply congrArg coreMap
  exact rise_edge (hx.pointCup (n.low hx) i) (hx.bottleCup (n.low hx) i) le_rfl _ _ _

end Flute.Note
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
