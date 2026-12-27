module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Receipt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Plane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bill

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 _root_.CategoryTheory CategoryTheory BSD.Bound Log

variable {I J : Type} {C : Context} {u : I → ℝ}

namespace Wicker
open Spindle Counter

abbrev Plies (C : Context) (u : I → ℝ) (s : I → Set ℝ) :=
  VP C.R.plot (.quick u) (fun i => C.inBlock (s i))

variable {s : I → Set ℝ} {M N : Plies C u s}

@[reducible] def flick (f : M ⟶ N) : RawArrow M.raw N.raw :=
  fun i => (silk C).map (f.raw i)

lemma flick_comp {L} (f : M ⟶ N) (g : N ⟶ L) (i) :
    flick (f ≫ g) i = flick f i ≫ flick g i :=
  (silk C).map_comp ..

lemma flick_split {f : M ⟶ N} {g : N ⟶ M} (e : f ≫ g = 𝟙 _) (i) :
    flick f i ≫ flick g i = 𝟙 _ := by
  rw [← flick_comp,e]
  exact (silk C).map_id ..

lemma over (f : M ⟶ N) (i) : (flick f i).over (circle C (s i)) :=
  silk_over (f.over i) .rfl

lemma stamp (b : M.IsConcrete) (d : N.IsConcrete) (f : M ⟶ N) :
    Stamp u s (flick f) :=
  let g := C.R.W.plotA_quick ((VP.good_iff_concrete b d _).mp f.good)
  ⟨over f, .of_lin ⟨silk_ordinary g.1,silk_afford g.2⟩⟩

lemma slim (b : M.IsConcrete) : SlimRaw u M.raw :=
  Budget.quick_fits.mp ((VP.good_iff_concrete b b _).mp (VP.Hom.good (𝟙 M))).row

structure Bundle (M : Plies C u s) where
  disk : Plies C u s
  paid : disk.IsConcrete
  put : M ⟶ disk
  run : disk ⟶ M
  id : put ≫ run = 𝟙 _
  put_ord : Ordinary u (flick put)
  run_ord : Ordinary u (flick run)

namespace Bundle

variable (x : Bundle M) (y : Bundle N)

@[reducible] def meter : Meter u s M.raw :=
  ⟨_,_,_,flick_split x.id,x.disk.over,slim x.paid,⟨over _,x.put_ord⟩,⟨over _,x.run_ord⟩,
    (stamp x.paid x.paid (x.run ≫ x.put)).congr (flick_comp _ _)⟩

lemma fare (f : M ⟶ N) : x.meter.Fare y.meter (flick f) :=
  (stamp x.paid y.paid (x.run ≫ f ≫ y.put)).congr (fun i => by rw [flick_comp,flick_comp])

lemma seat {f : M ⟶ N} {g} (h : g ≫ f = 𝟙 _) : x.meter.HasSeat y.meter (flick f) :=
  ⟨_, y.fare x _, flick_split h⟩

lemma ret {f : M ⟶ N} {g} (h : f ≫ g = 𝟙 _) : x.meter.HasRetract y.meter (flick f) :=
  ⟨_, y.fare x _, flick_split h⟩

@[reducible] def plain (b : M.IsConcrete) : Bundle M :=
  ⟨M,b,𝟙 _,𝟙 _,Category.id_comp _, (stamp b b _).deal.ordinary,(stamp b b _).deal.ordinary⟩

lemma idle (b : M.IsConcrete) : Idle (plain b).meter :=
  ⟨stamp b b _, stamp b b _⟩

end Bundle

structure Settings (C : Context) (u : I → ℝ) (s : I → Set ℝ) (X : I → Ribbon) : Prop where
  solo (i) : Capture.Solo C (X i)
  root (i) : (X i).star.root ∈ s i
  ctrl : Ribbon.Ctrl C u X

namespace Settings
variable {X : I → Ribbon} (t : Settings C u s X)

@[reducible] def F : Capture.Plane C where
  α := I
  b := .quick u
  X := X
  solo := t.solo
  ctrl := t.ctrl.mono (Budget.quick_speed _)
  support i := C.model.spread (s i)
  pool i := by
    rw [← C.model.spread_singleton]
    exact C.model.spread_mono (Set.singleton_subset_iff.mpr (t.root i))

abbrev records := t.F.ts.records

variable {K : ℝ} {p : I → Place ℚ} {k l : I → ℝ} {a : I → Capstone.Pole}

@[reducible] def pin (mp : Near u p) : t.F.W.Plc :=
  ⟨p,mp.mono (Budget.quick_speed _)⟩

@[reducible] def edge (mk : ExpLin u k) : t.F.W.Depth :=
  ⟨k,mk.mono (Budget.quick_speed _)⟩

@[reducible] def clip (ma : Wide.PoleCtrl u a) : t.F.W.Cap :=
  ⟨a,ma.mono (Budget.quick_speed _)⟩

@[reducible] def B (mp : Near u p) (mk : ExpLin u k) (ml : ExpLin u l) : Plies C u s :=
  t.records.B (t.pin mp) (t.edge mk) (t.edge ml)

lemma concrete (mp : Near u p) (mk : ExpLin u k) (ml : ExpLin u l) :
    (t.B mp mk ml).IsConcrete :=
  t.F.ts.strictB ..

@[reducible] def bar (mp : Near u p) (mk : ExpLin u k) (ml : ExpLin u l) : Bundle (t.B mp mk ml) :=
  .plain (t.concrete mp mk ml)

variable (h : Fresh C (undress X) u K a)

lemma high : t.F.ts.wireBox.High (t.clip h.small) :=
  (t.records.high _).mpr h.high

@[reducible] def E : Plies C u s :=
  t.records.E _ (t.high h)

@[reducible] def read (mp : Near u p) (ml : ExpLin u l) :
    t.E h ⟶ t.B mp (h.exp (p:=p)) ml :=
  t.records.read (t.pin mp) (t.edge ml) (t.high h) le_rfl

variable {b : I → Capstone.Pole}

lemma detect (r : Spent C (undress X) u K b)
    (mp : Near u p) (le : ∀ i, Wide.Bump (p i) (b i) (a i)) :
    IsSplitMono (t.read h mp (r.exp (p:=p))) :=
  t.records.detect_isSplitMono ((t.records.low (t.clip r.small)).mpr r.low) (t.high h) le

theorem bundle : Nonempty (Bundle (t.E h)) := by
  have x : Ribbon.Ctrl C u (undress X) := t.ctrl.tag (.const ..)
  have mp := small u
  obtain ⟨b,r,le⟩ := h.lower x mp
  have ml := r.exp (p:=highPlace)
  have c := t.concrete mp (h.exp (p:=highPlace)) ml
  obtain ⟨⟨g⟩⟩ := t.detect h r mp le
  refine ⟨⟨_,c,t.read h mp ml,g.retraction,g.id,h.ordinary x mp ml,h.via x r mp le ?_⟩⟩
  exact (stamp c c (g.retraction ≫ t.read h mp ml)).deal.ordinary.congr (flick_comp _ _)

@[reducible] def tr {k' l' : I → ℝ} (mp : Near u p)
    (mk : ExpLin u k) (mk' : ExpLin u k') (ml : ExpLin u l) (ml' : ExpLin u l') (e : k' ≤ k) (g : l' ≤ l) :
    t.B mp mk ml ⟶ t.B mp mk' ml' :=
  t.records.tr (t.pin mp) (k:=t.edge mk) (l:=t.edge ml) (k':=t.edge mk') (l':=t.edge ml') e g

def desk (K : ℝ) : Desk C (undress X) u K s where
  plinth h := (t.bundle h).some.meter
  bar mp _ _ mk ml := (t.bar mp mk ml).meter
  tr mp _ _ _ _ mk ml mk' ml' e g :=
    (t.bar mp mk ml).fare (t.bar mp mk' ml') (t.tr mp mk mk' ml ml' e g)
  ret mp _ _ _ mk ml mk' e g :=
    (t.bar mp mk ml).ret (t.bar mp mk' ml) (f:=t.tr mp mk mk' ml ml e le_rfl)
      (t.records.splits_band (t.pin mp)
        (k:=t.edge mk') (l:=t.edge mk) (m:=t.edge ml) e g).some.i_r
  read h p mp _ ml := (t.bundle h).some.fare (t.bar mp (h.exp (p:=p)) ml) (t.read h mp ml)
  seat h r p mp bump := (t.bundle h).some.seat (t.bar mp (h.exp (p:=p)) (r.exp (p:=p)))
    (f:=t.read h mp (r.exp (p:=p)))
    (t.records.splits_bump (v:=t.pin mp) (b:=t.clip h.small) (t.high r) bump).some.s_p
  detect h r p mp bump := (t.bundle h).some.ret (t.bar mp (h.exp (p:=p)) (r.exp (p:=p)))
    (f:=t.read h mp (r.exp (p:=p)))
    (t.detect h r mp bump).exists_splitMono.some.id
  idle mp _ _ mk ml := Bundle.idle (t.concrete mp mk ml)

end Settings
end Wicker

open Counter

public theorem desk_solo {s : I → Set ℝ} {X : I → Ribbon}
    (x : Ribbon.Ctrl C u X) (f : ∀ i, Capture.Solo C (X i)) (r : ∀ i, (X i).star.root ∈ s i)
    (K : ℝ) : Nonempty (Desk C (undress X) u K s) :=
  ⟨Wicker.Settings.desk ⟨f,r,x⟩ K⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
