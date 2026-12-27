module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.SailBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Cup.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.FrameModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.RawPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lambda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Polish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Calibre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Width

/-!
# Slot actions and Laurent calibration in layouts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

/-!
## Sail on the low slots

In the same wire layout, take two laid families and a motion certified
by a Sail over a Sat. The same "advance and take the chart
arrow" rule used for high sections also gives natural action on our
low degree ones. We verify the square with the marker boundary,
hence the Carries relation at all points of the layout.
-/

namespace BSD.P4.WX

open Log P2 SharedCat

variable {C : Context} {W : WX C}

-- As in FullMotion (`hom_eq_π`), before applying sections:
lemma Box.SendsG.cut_chart {g : Glass C.R} {x : W.Box} {p}
    (h : x.SendsG g (x.cut p)) :
    h.chart = (QSlot.π (x.slotG g) [p]).app x.d := by
  let π := QSlot.π (W.XG g x.w) x.ps
  change ((show x.SendsG g ⟨⟨x.w,p :: x.ps⟩,x.d⟩ from h)).chart = _
  rw [Box.SendsG.chart_eq_res_same, ← cancel_epi (π.app x.d), QSlot.π_res_app, QSlot.π_cons]
  have e : QSlot.π (x.slotG g) [p] = QSlot.singleπ _ p := Category.id_comp _
  rw [e]
  rfl

namespace WireBox

variable (x : W.WireBox)
variable {a b a' b' : W.Cap} {k l k' l' : W.Depth} {v : W.Plc}

abbrev trunk (a) := x.base.slot.obj (x.level a)
abbrev twig (v a t) := (x.bark v t).obj (x.level a)

abbrev grow (ab : a ≤ b) : x.trunk a ⟶ x.trunk b :=
  x.base.slot.map (homOfLE (x.level_mono ab))

abbrev branchOut (v a t) : x.trunk a ⟶ x.twig v a t :=
  (QSlot.π x.base.slot [x.mark v t]).app (x.level a)

lemma eq_branchOut (v a t) : (x.refinesER v t (le_refl a)).leafChart = x.branchOut v a t :=
  Box.SendsG.cut_chart (x := x.boxE a) (p := x.mark v t) (x.refinesER v t le_rfl).sends

lemma eq_grow (ab : a ≤ b) : (x.refinesE ab).leafChart = x.grow ab :=
  Box.SendsG.chart_eq_map (t := x.base.toTray) (a := x.level a) (b := x.level b) (x.refinesE ab).sends

namespace Records
variable {x} {y : W.WireBox} {X Y : W.α → TreeWire C}
variable (hx : x.Records X) (hy : y.Records Y)

lemma square_pot
    (ha : x.Low a) (ha' : y.Low a')
    (s : v.Shot a b k l) (s' : v.Shot a' b' k' l')
    (f : x.trunk a ⟶ y.trunk a')
    (g : x.trunk b ⟶ y.trunk b')
    (h : x.twig v b (l-k) ⟶ y.twig v b' (l'-k'))
    (hf : f ≫ y.grow s'.le = x.grow s.le ≫ g)
    (hg : g ≫ y.branchOut v _ _ = x.branchOut v _ _ ≫ h)
    {m : Actions X Y v}
    (hh : hx.OnR hy v l l' s.start s'.start m (W.slotΓ.map h)) :
    hx.pot ha s ≫ hx.valid.cupMap hy.valid ha ha' f = hh.onB.lifts.hom ≫ hy.pot ha' s' := by
  symm
  refine (hh.onB.lifts.rel.comp (hy.pot_rel ha' s')).unique ?_
  rw [hx.valid.delta_natural hy.valid s s' f g h]
  · exact (hx.pot_rel ha s).comp (hx.valid.cupMap_rel ..)
  · rw [eq_grow,eq_grow]; exact hf
  · rw [eq_branchOut,eq_branchOut]; exact hg
  · exact Iso.hom_inv_id_assoc ..

end Records
end WireBox

namespace Pose.Lays
variable {p q : W.Pose} {X Y : W.α → Ribbon}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable {d} (f : Sat hx.sys hy.sys d)
variable {a b a' b' : W.Cap} {k l k' l' : W.Depth} {v : W.Plc}

abbrev cup (ha : hx.wireBox.Low a) := hx.records.valid.cupU ha

abbrev sailChart (a a') :
    hx.sys.obj (hx.top a) ⟶ hy.sys.obj (hy.top a') :=
  (f.advance (hx.gain hy a a')).app _ _ (hx.gain_exact hy a a')

abbrev sailMark (v b b' t u) :
    (hx.sysR v t).obj (hx.top b) ⟶ (hy.sysR v u).obj (hy.top b') :=
  ((f.advance (hx.gain hy b b')).snip (W.pin p.root v t) (W.pin q.root v u)).app
    _ _ (hx.gain_exact hy b b')

/-- Degree one of the advanced arrow, in coordinates. -/
abbrev sailCup (ha : hx.wireBox.Low a) (ha' : hy.wireBox.Low a') :
    hx.cup ha ⟶ hy.cup ha' :=
  hx.records.valid.cupMap hy.records.valid ha ha' (hx.sailChart hy f a a')

namespace Sail
variable {hx hy f} {r} {m : Moves X Y}
variable (h : hx.Sail hy r m f)
variable (ha : hx.wireBox.Low a) (ha' : hy.wireBox.Low a')
variable (pay : W.Pays r a a')

include h pay

lemma square_pot
    (s : v.Shot a b k l) (s' : v.Shot a' b' k' l')
    (pay' : W.Pays r b b') :
    hx.records.pot ha s ≫ hx.sailCup hy f ha ha' =
      (h.onR pay' s.start s'.start (pay.depth s.stop s'.stop)).onB.lifts.hom ≫
        hy.records.pot ha' s' := by
  refine hx.records.square_pot hy.records ha ha' s s'
    (hx.sailChart hy f a a') (hx.sailChart hy f b b')
    (hx.sailMark hy f v b b' _ _) ?_ ?_ (h.onR pay' s.start s'.start (pay.depth s.stop s'.stop))
  · exact ((h.paid pay).agrees₂ (h.paid pay') f).square
      (homOfLE (hx.top_mono s.le)) (homOfLE (hy.top_mono s'.le))
      (hx.gain_exact hy a a') (hx.gain_exact hy b b')
  · exact ((h.snipsR pay' s.start s'.start (pay.depth s.stop s'.stop)).comm
      _ _ (hx.gain_exact hy b b')).symm

lemma carries (i : W.α) :
    (hx.records.pointCup ha i).Carries (hy.records.pointCup ha' i) (m i)
      ((hx.sailCup hy f ha ha').raw i) := by
  refine hx.records.carries _ _ hy.records _ _ _ ((h.onE pay).allows i) ?_
  intro v b k s
  obtain ⟨c,p⟩ := h.funded b
  let k' := -v.get (a' ⊔ c)
  have le : k' ≤ -v.get a' := neg_le_neg (v.get_mono le_sup_left)
  have s' := Places.Shot.put (neg_neg _).symm le
  have z : W.DepthPay r v k k' := (p.weaken le_rfl le_sup_right).depth s.start (neg_neg _).symm
  have p' := pay.set z
  rw [s.set_eq] at p'
  refine ⟨_,_,s',h.allows z i,?_⟩
  exact congrArg (VP.eval i).map (h.square_pot ha ha' pay s s' p')

end Sail
end Pose.Lays
end BSD.P4.WX

/-!
## Low slots in prefix coordinates

Our setup will allow any nonempty fixed finite set of open places,
and the usual control in a layout. You can use physical units (rescale
by 1) or the depth scale of your choice with dilation factors controlled
above and below.

The comparison is pointwise in exact Laurent coordinates. Both
directions have support and ordinary tame estimates. At layout
level the cohomology is represented in concrete coordinates; think
of the comparison as a choice of packing for the Y prefix.
-/

namespace BSD.P4.WX

open Log P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Laurent Cup

local instance inf_plc : Infinite (Place ℚ) :=
  Infinite.of_injective (fun q : Nat.Primes => Place.finite (ratPlace q))
    (fun _ _ h => Place.finite.inj h)

variable {C : Context} {W : WX C} {a b : W.Cap} {p : W.Pose} {X : W.α → Ribbon}
  {v : W.Plc} {k l : W.Depth}

abbrev tap (s : v.Shot a b k l) (i : W.α) : Spout (a i) :=
  ⟨v i, b i, s.bump i, k i, l i,
    congrArg (fun d : W.Depth => d i) s.start',
    congrArg (fun d : W.Depth => d i) s.stop'⟩

namespace Pose.Lays
variable (hx : p.Lays X) (ha : hx.wireBox.Low a)

abbrev pointCup (i : W.α) : ((X i).wide C).Cup (a i) ((hx.cup ha).raw i) :=
  hx.records.pointCup ha i

lemma tap_sip (s : v.Shot a b k l) (i) :
    (tap s i).sip (hx.pointCup ha i) = (hx.records.pot ha s).raw i :=
  hx.records.pour_raw ha i s

private lemma eligible :
    ∃ (v : W.Plc) (b : W.Cap) (k l : W.Depth),
      v.Shot a b k l ∧ hx.wireBox.High b :=
  let v : W.Plc := .const _ .two
  ⟨_,_,_,_, v.shotBump _ _, v.high_bump _ _⟩

lemma sound :
    Sound C.tame Place.sizeR W.b.u (hx.pointCup ha) := by
  obtain ⟨v,b,k,l,s,hb⟩ := eligible (a:=a) hx
  have g := hx.records.valid.cupU_concrete ha
  have f := hx.strictB v k l
  obtain ⟨z⟩ := hx.records.pot_upper ha hb s
  refine Sound.of_one (q := tap s) hx.ctrl.frame_tame.here a.poleCtrl.smallPole
    ⟨v.ctrl.moderate,b.poleCtrl.smallPole⟩ ((hx.records.high _).mp hb)
    g.goodObj ?_ ?_ (z.s.good.goodMap g f)
  · exact ((hx.records.pot ha s).good.goodMap f g).congr (fun i => (hx.tap_sip ha s i).symm)
  · intro i
    rw [hx.tap_sip ha s i]
    exact congrArg (VP.eval i).map z.s_p

abbrev supportTest (W : WX C) (i : W.α) :=
  Raw.supportSys (C.R.palette.live (W.support i))

include hx in
lemma supportFrame (i : W.α) :
    Frame.Tame (supportTest W i) Place.sizeR (0 : Unit → ℝ) (fun _ => (X i).frame C) :=
  ((hx.valid i).frame_over.mono (C.R.palette.live.mono (W.spread_subset i (hx.axes i)))).tame

lemma sound_over (i : W.α) :
    Sound (supportTest W i) Place.sizeR (0 : Unit → ℝ) (fun _ => hx.pointCup ha i) := by
  obtain ⟨v,b,k,l,s,hb⟩ := eligible (a:=a) hx
  obtain ⟨z⟩ := hx.records.pot_upper ha hb s
  refine Sound.of_one (q := fun _ => tap s i) (hx.supportFrame i).here (.const ..)
    ⟨.const ..,.const ..⟩ (fun _ => (hx.records.high _).mp hb i)
    (fun _ => (hx.cup ha).over i) ?_ (s := fun _ => z.s.raw i) ?_ (fun _ => z.s.over i)
  · intro _
    rw [hx.tap_sip ha s i]
    exact (hx.records.pot ha s).over i
  · intro _
    rw [hx.tap_sip ha s i]
    exact congrArg (VP.eval i).map z.s_p

end Pose.Lays

/-- Laurent parameters in this layout, not depending on arity. -/
structure Flute (W : WX C) (s : Finset (Place ℚ)) where
  nonempty : s.Nonempty
  c : W.Cap
  unit : W.α → Wide.Dilation
  up : ExpLin W.b.u (fun i => (unit i).s)
  down : ExpLin W.b.u (fun i => (unit i).s⁻¹)

namespace Flute

variable {s : Finset (Place ℚ)} (g : Flute W s) (hx : p.Lays X)

/-- Physical units. -/
def physical (hs : s.Nonempty) (c : W.Cap) : Flute W s :=
  ⟨hs,c,fun _ => 1,.const ..,.const ..⟩

abbrev rack (X : W.α → Ribbon) (i : W.α) :=
  ((X i).wide C).rescale (g.unit i)

abbrev frame (X : W.α → Ribbon) (i) : (g.rack X i).Frame :=
  ((X i).frame C).rescale (g.unit i)

abbrev model (X : W.α → Ribbon) (i) :=
  (g.frame X i).model (Raw.pack _) s (g.c i) g.nonempty

lemma soft : Wide.Dilation.Soft W.b.u g.unit :=
  ⟨g.up.moderate,g.down.moderate⟩

/-- Depth at or beyond the Laurent head. -/
structure Note (g : Flute W s) (X : W.α → Ribbon) where
  d : W.α → ℤ
  ge : ∀ i, (g.model X i).H ≤ d i
  small : ExpLin W.b.u (fun i => (d i:ℝ))

private lemma down_exp {f : W.α → ℝ} (mf : ExpLin W.b.u f) :
    ExpLin W.b.u (fun i => (g.unit i).down (f i)) :=
  (mf.mul g.down).congr (fun i => by rw [Dilation.down_eq,div_eq_mul_inv])

include hx in
lemma head_small : ExpLin W.b.u (fun i => ((g.model X i).H:ℝ)) :=
  expLin_radius (X:=g.rack X)
    (g.down_exp (hx.wireBox.ceil.expLin.congr hx.records.ceil))
    (g.down_exp (hx.wireBox.floor.expLin.congr hx.records.floor)) _ g.c.poleCtrl.expLin

/-- In particular, the head itself fits. -/
abbrev head (g : Flute W s) (hx : p.Lays X) : g.Note X where
  d i := (g.model X i).H
  ge _ := le_rfl
  small := g.head_small hx

namespace Note
variable {g} (n : g.Note X)

abbrev pole (i) := fill s (g.c i) (-(n.d i:ℝ))

lemma ctrl : PoleCtrl W.b.u n.pole := by
  have m := (PoleCtrl.const W.b.u (fill s 0 1)).smul n.small.neg
  refine g.c.poleCtrl.piece m ?_
  intro i v
  by_cases e : v ∈ s
  · right; simp [pole,e]
  · left; exact fill_notMem _ _ _ e

/-- The physical cap for the note. -/
def cap : W.Cap :=
  ⟨fun i => (g.unit i).pole (n.pole i),
    (n.ctrl.smul g.up).congr (fun i => ((g.unit i).pole_eq _).symm)⟩

lemma low : hx.wireBox.Low n.cap :=
  (hx.records.low _).mpr fun i =>
    (low_rescale (g.unit i) ((X i).wide C)).mp
      ((deg_mono (fill_mono s (g.c i) (neg_le_neg (Int.cast_le (R:=ℝ) |>.mpr (n.ge i))))).trans
        (radius_low (g.rack X i) (g.c i) g.nonempty))

open BSD.Depth BSD.Depth.DSeq

abbrev boxCup := hx.cup (n.low hx)

abbrev localCup (i) : (g.rack X i).Cup (n.pole i) ((n.boxCup hx).raw i) :=
  (hx.pointCup (n.low hx) i).rescale (g.unit i) rfl

/-- Calibration of the Laurent prefix by literal matrices. -/
def scale (i) : (g.model X i).Y.head (n.d i) ≅ core ((n.boxCup hx).raw i) :=
  (n.localCup hx i).calibrate (g.model X i) (g.frame X i) (n.ge i)

lemma puncture_scale (i) (v : s) {k : ℤ} (hk : (k:ℝ) ≤ n.d i) :
    (g.model X i).punctureOut v k (n.d i) ≫ (n.scale hx i).hom =
      coreMap ((n.localCup hx i).pour v (at_fill v) hk) :=
  (n.localCup hx i).puncture_calibrate ..

lemma scale_tame :
    DSeq.Tame C.tame W.b.u (fun i => (n.scale hx i).hom) ∧
    DSeq.Tame C.tame W.b.u (fun i => (n.scale hx i).inv) :=
  have f := hx.ctrl.frame_tame.rescale g.soft
  ((hx.sound (n.low hx)).rescale (p := n.pole) g.soft (fun _ => rfl)).calibrate
    (f.model _ (.const ..) g.c.poleCtrl.smallPole (fun _ => g.nonempty))
    f n.small.moderate n.ge

open Pose.Lays SharedCat

lemma scale_supported (i) :
    DSeq.Tame (supportTest W i) (0 : Unit → ℝ) (fun _ => (n.scale hx i).hom) ∧
    DSeq.Tame (supportTest W i) (0 : Unit → ℝ) (fun _ => (n.scale hx i).inv) :=
  have μ : Wide.Dilation.Soft (0 : Unit → ℝ) (fun _ => g.unit i) := ⟨.const ..,.const ..⟩
  have f := (hx.supportFrame i).rescale μ
  ((hx.sound_over (n.low hx) i).rescale (p := fun _ => n.pole i) μ (fun _ => rfl)).calibrate
    (f.model _ (.const ..) (.const _ _ (g.c i)) (fun _ => g.nonempty))
    f (.const ..) (fun _ => n.ge i)

variable {g' : Flute W s} {q : W.Pose} {Y : W.α → Ribbon}
  {hx} {hy : q.Lays Y}

/-- Laurent quotient action agrees on prefixes with Čech H¹. -/
lemma scale_sail
    (n' : g'.Note Y) {d} {f : Sat hx.sys hy.sys d} {r m}
    (h : hx.Sail hy r m f) (pay : W.Pays r n.cap n'.cap) (i) :
    (g.model X i).actY (g'.model Y i) ((m i).rescale (g.unit i) (g'.unit i)) ≫
        (g'.model Y i).Y.proj _ ≫ (n'.scale hy i).hom =
      (g.model X i).Y.proj _ ≫ (n.scale hx i).hom ≫
        coreMap ((hx.sailCup hy f (n.low hx) (n'.low hy)).raw i) := by
  apply Cup.Carries.calibrate
  exact (h.carries _ _ pay i).rescale _ _ rfl rfl

end Note
end Flute
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
