module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.WidthReset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.FatEpic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Descend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Weight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable {I : Type} {u : I → ℝ} {c : ℝ} {fixed : Prop}

open Anvil XTide P3.Vol


namespace EntryPrices

lemma tame {x : I → R.W.AQ} (h : R.W.plotAQ.Tame (.basic u) x)
    (c : Clearance u (fun i d => d • x i ∈ R.W.iAQ)) :
    R.W.plot.Tame (.basic u) (fun i => R.W.aqΛ (x i)) := by
  apply R.W.plot_tame_basic_iff.mpr
  refine ⟨(R.W.plotAQ_tame_iff_weight.mp h).1, ?_⟩
  obtain ⟨p,k⟩ := c
  refine ⟨p, fun t ht => ?_⟩
  obtain ⟨d,hd,e,g⟩ := k t (zero_le_one.trans ht)
  refine ⟨d,hd,?_,fun i hi => ?_⟩
  · apply le_trans _ (Real.exp_le_exp.mpr e)
    rw [exp_ell,abs_of_nonneg (by positivity)]
    linarith
  · have r : (d • (R.W.act (R.W.aqΛ (x i))).coeHom).Integral := by
      change Lat.Hom.Integral ((d • (R.W.act (R.W.aqΛ (x i))) : End R.W).coeHom)
      rw [← map_nsmul, ← map_nsmul]
      exact g i hi
    exact r.denom_eq_zero.trans_le zero_le


variable {X Y : I → Raw R.W.AQ} {f : ∀ i, X i ⟶ Y i}

lemma deck (h : Good u f) (c : Strong u f) :
    R.W.tameΛ.strong.GoodMap u (fun i => (Raw.baseChange R.W.aqΛ).map (f i)) := by
  constructor
  · apply Raw.goodMap
    refine ⟨h.row,h.col,tame h.tame ((c.reindex Sigma.fst).imp (fun ij d _ g => ?_))⟩
    rcases ij with ⟨i,y,x⟩
    let e : (X i ⟶ Y i) →+ _ := {
      toFun := fun k => k.matrix y x
      map_zero' := rfl
      map_add' := fun _ _ => rfl}
    change d • e (f i) ∈ _
    rw [← map_nsmul]
    exact g y x
  · refine c.imp fun i d _ g => ?_
    rw [← Functor.map_nsmul]
    exact g

lemma water (h : Good u f) :
    (tameSys _).GoodMap u (fun i => (Ban.evalRaw R.W.archAQ).map (f i)) := by
  exact Ban.scaledWeight_evalRaw h.col h.row (R.W.plotAQ_tame_iff_weight.mp h.tame).1


end EntryPrices

variable {X : I → Shore R}

lemma shrink_of_entry {q r : I → ℝ} (t : Shore.Tame u X) (mr : Poly u r)
    {e : q ≤ r} {a b} (ma : SmallPole Place.sizeR u a) (mb : SmallPole Place.sizeR u b)
    {ha : High (fun i => (X i).toXTide) r a} {hb : High (fun i => (X i).toXTide) q b}
    {g : a ≤ b} (s : Shrink c u X e ha hb g) :
    Shrinks u (fun i => (X i).spindrift) e (fun i => budget c (r i)) ha hb g := by
  obtain ⟨f,hf⟩ := s
  have da := (Raw.goodObj_iff.mp ((t.here.frame mr).obj.E ma ha)).row
  have db := (Raw.goodObj_iff.mp ((t.here.frame mr).obj.E mb (ha.mono g))).row
  let F := Ban.evalRaw (RingHom.id (End R.W.arch))
  refine ⟨fun i => F.map (f i), ?_⟩

  have k (i) :
      (X i).spindrift.alpha (e i) (hb i) ((ha i).mono (g i)) =
        F.map ((archRaw R).map ((X i).alpha (e i) (hb i) ((ha i).mono (g i)))) :=
    (X i).push_alpha (realA R) _ _ _
  let d i := (archRaw R).map (((X i).X _).inc (ha i) (g i)) -
        f i ≫ (archRaw R).map ((X i).alpha (e i) (hb i) ((ha i).mono (g i)))
  refine ScaledWeight.congr (F:=fun i => F.map (d i)) (Ban.scaledWeight_evalRaw (F:=d) (ρ:=RingHom.id _) da db hf) ?_
  intro i
  dsimp only [d]
  rw [F.map_sub, F.map_comp, k]
  rfl

lemma move_back (Z : Shore R) {D : Type*} [Category* D] [Preadditive D]
    (F : Raw R.W.AQ ⥤ D) [F.Additive]
    {q r : ℝ} (h : q ≤ r) (v k l) :
    F.map (Tide.Regular.back Z.regular h v k l) =
      Tide.Regular.back (Tide.Regular.iter F Z.regular) h v k l := by
  have := Tide.Regular.iter F Z.regular h v k l
  erw [← cancel_epi ((Z.toTide.push (rat R ⋙ F)).alphaBand h v k l)]
  erw [Tide.Regular.alphaBand_back, Tide.push_iter_alphaBand, ← F.map_comp,
    Tide.Regular.alphaBand_back, F.map_id]
  rfl


lemma Width.tight_ell (h : Shore.Width (ell ∘ u) X) :
    Tight u (fun i => (X i).toXTide) where
  ceil q := (h.here (.const _ q)).1.poly_ell
  floor q := (h.here (.const _ q)).2.poly_ell

end BSD.P4.Shore

namespace BSD.P4.Ribbon.Ctrl
open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Anvil XTide

variable {C : Context} {I : Type} {u : I → ℝ} {fixed : Prop}
variable {X : I → Ribbon} (hx : Ctrl C u X)

lemma shore_tight (g : Geo 0 X) (Y : Primary) :
    Tight u (fun i => (hx.valid i).tide Y) :=
  Width.tight_ell (X:=fun i => (hx.valid i).shore Y)
    ((g.mono (.const ..)).tide_width hx.valid hx.leaves_card.expLin_ell Y)


lemma unary_cargo (single : ∀ i, (X i).leaves = ∅) (fg : fixed → Geo 0 X) (Y : Primary) :
    Cargo u (fun i => (hx.valid i).pilot Y) C.rate fixed := by
  let Z i := (hx.valid i).shore Y
  have t : Shore.Tame u Z := hx.shore_tame Y
  have h := hx.prices single Y
  let A := Raw.baseChange C.R.W.aqΛ
  let B := P3.Vol.Ban.evalRaw C.R.W.archAQ
  have d : FixedBandTest C.R.W.tameΛ.strong u
      (X:=fun i => (Z i).deck) (fun i => (Z i).deck_regular) := by
    intro q r e v hv k l mk ml
    exact (EntryPrices.deck
      (h.band (.const ..) (.const ..) _ (.const ..) (fun _ => hv) mk.moderate ml.moderate)
      (strong_band hx.valid Y e v hv mk ml)).congr (fun i => move_back (Z i) A e v _ _)
  have w : FlexBandTest (P3.Vol.tameSys _) Place.sizeR u
      (X:=fun i => (Z i).spindrift) (fun i => (Z i).spindrift_regular) := by
    intro q r mq mr e v mv hv k l mk ml
    exact (EntryPrices.water (h.band mq mr e mv hv mk ml)).congr
      (fun i => move_back (Z i) B (e i) (v i) _ _)
  refine ⟨t, fun b => hx.shore_tight (fg b) Y, fun _ => d, fun f => ?_, w, ?_, ?_⟩
  · apply fixedStepTest_of_anchor t.deck.here d
    intro q r z e b
    have g := fg f
    obtain ⟨D,s⟩ := h.fixed (g.base _) g.scale g.inv_scale e b
    let a := Finsupp.single (.infinite () : Place ℚ) D
    obtain ⟨l,m,n,f,mf,sf,hf⟩ := s a (by simp [a])
    refine ⟨_, .single _ (.const ..), l,m,n,_,EntryPrices.deck mf (sf trivial),fun i => ?_⟩
    exact (A.map_comp _ _).symm.trans (congrArg A.map (hf i))

  · intro q r z mq mr mz e b a ma l m n
    obtain ⟨D,mD,s⟩ := h.flex mq mr mz e b
    obtain ⟨v,hv⟩ := exists_ne (Place.infinite (K:=ℚ) ())
    have ma' := ma.raiseTo (v:=fun _ => v) mD (.const ..)
    refine Cheap.down ?_
      (FlexBandTest.bump w t.spindrift.here mq mr e ma ma' l m (.const ..) (fun _ => hv)
        (fun _ => raiseTo_bump ..))
      ((t.spindrift.here.frame mz).obj.inc ma ma' n _)
    obtain ⟨_,_,_,f,mf,_,hf⟩ := s _ ma' (fun i => raiseTo_deg ..)
    exact ⟨_, EntryPrices.water mf, fun i => by
      have h' := congrArg B.map (hf i)
      rw [B.map_comp] at h'
      exact h'⟩
  · intro q r mq mr e a b ma mb ha hb g
    exact shrink_of_entry t mr ma mb (h.shrink mq mr e ma mb ha hb g)

end BSD.P4.Ribbon.Ctrl
/-!
# Resetting active widths
-/
namespace BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

variable {C : Context} {v : Place ℚ}

namespace Valid
variable {X Y : Ribbon} (hx : X.Valid C) (hy : Y.Valid C)

variable (s : X.Steer Y) (h : Reset X Y v) (A : Primary)

lemma steer_dropBack : hx.steer hy s A ≫ hx.dropBack hy h A = 𝟙 _ :=
  hx.dropBack_symm hy h A

lemma dropBack_steer : hx.dropBack hy h A ≫ hx.steer hy s A = 𝟙 _ :=
  hy.dropBack_symm hx h.symm A

include s in
lemma legal_dropBack :
    Calm.Legal (hy.pilot A) (hx.pilot A) (hx.dropBack hy h A) :=
  (hx.legal_steer hy s A).return_leg (hx.steer_dropBack ..) (hx.dropBack_steer ..)

end Valid


namespace Ctrl
variable {I : Type} {u : I → ℝ} {X Y : I → Ribbon} (hx : Ctrl C u X) (hy : Ctrl C u Y)

lemma good_dropBack (h : ∀ i, Reset (X i) (Y i) v) (A : Primary) :
    Calm.Good u (fun i => (hx.valid i).dropBack (hy.valid i) (h i) A)
      (fun i => (Y i).dropCost (X i) v) :=
  hy.still_win hx (fun i => (h i).symm) A

include hy in
lemma polyReset (gx : Geo 0 X) (gy : Geo 0 Y) (v) :
    Poly u (fun i => (Y i).resetFee v (X i).width) :=
  ((gy.mono (.const ..)).resetFee (b:=fun i => (X i).width)
    hy.leaves_card.expLin_ell (.const ..)
    (gx.mono (.const (ell ∘ u) _)).widths).poly_ell

include hy in
lemma tightDrop (gx : Geo 0 X) (gy : Geo 0 Y) (v) :
    TightPole u (fun i => (Y i).dropCost (X i) v) :=
  .single v (hy.polyReset gx gy v)

end Ctrl
end BSD.P4.Ribbon
/-!
# All prices on primary stars
-/
namespace BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open Shore

variable {C : Context}

section
variable {X Y : Ribbon}
lemma Steer.ignite (X : Ribbon) : Steer (X.keep ∅) X :=
  let e := Restrict.keep X ∅
  ⟨e.star,e.base,e.root⟩

lemma Steer.stoke (X : Ribbon) (v) : Steer X (X.raise v) :=
  ⟨le_rfl,X.le_raise _,rfl⟩

namespace Valid
variable (hx : X.Valid C) (f : X.Fat) (A : Primary)

/-- Activation arrow from the star with only the root active. -/
abbrev ignite (hx : X.Valid C) (f : X.Fat) (A : Primary) :=
  (f.valid hx ∅).steer hx (.ignite X) A

lemma legal_ignite :
    Calm.Legal ((f.valid hx ∅).pilot A) (hx.pilot A) (hx.ignite f A) :=
  legal_steer ..

abbrev beacon (q : ℝ) : Epic ((hx.ignite f A).app q) :=
  Fat.epic (X:=X.prim A q) f (hx.tag _) ∅

lemma beacon_ceil (q : ℝ) :
    (hx.beacon f A q).ceil = ((hx.shore A).X q).ceil + X.bonus :=
  Fat.epic_ceil ..


variable (v : Place ℚ)

include hx

lemma feed : (X.raise v).Valid C := hx.raise v

lemma fuel : ((X.raise v).keep ∅).Valid C :=
  (hx.fat_raise v).valid (hx.feed v) ∅

/-- The enlargement and activation diagram. -/
@[instance_reducible]
def voyage : Calm.Voyage ((hx.fuel v).calm A) (hx.calm A) ((hx.feed v).calm A) v where
  flare := (hx.feed v).ignite (hx.fat_raise v) A
  hoist := hx.steer (hx.feed v) (.stoke X v) A
  lower := hx.dropBack (hx.feed v) (.raise X v) A
  fee := X.raiseFee v
  nonneg := resetFee_nonneg ..
  epic := (hx.feed v).beacon (hx.fat_raise v) A
  rise := fits_steer _ _ _ _
  down := fits_dropBack _ _ _ _
  id := steer_dropBack ..

lemma legal_voyage :
    Calm.Legal ((hx.fuel v).pilot A) (hx.pilot A) (hx.voyage A v).post :=
  ((hx.feed v).legal_ignite (hx.fat_raise v) A).comp
    (hx.legal_dropBack (hx.feed v) (.stoke X v) (.raise X v) A)

end Valid
end


variable {I : Type} {u : I → ℝ} {X : I → Ribbon}

lemma Gapped.afford (g : Gapped u X) {w} (h : Lin w u) : Gapped w X :=
  g.mono (h.comp _)

namespace Ctrl
variable (hx : Ctrl C u X) (A : Primary)
include hx

lemma ignite (f : ∀ i, (X i).Fat) :
    Calm.Good u (fun i => (hx.valid i).ignite (f i) A) 0 :=
  (hx.fat_keep f (fun _ => ∅)).good_steer hx (fun _ => .ignite _) A


lemma beacon (f : ∀ i, (X i).Fat) (g : Gapped u X) {q} (mq : Poly u q) :
    Epic.Tame C.tame Place.sizeR u (fun i => (hx.valid i).beacon (f i) A (q i)) := by
  obtain ⟨w,⟨m,l⟩,b⟩ := (((boost_poly u).and (boost_lin u)).and mq.boost).exists
  exact (((hx.mono l).prim A b).fat_epic f (g.afford l) (fun _ => ∅)).mono m

lemma beacon_poly (z : Geo 0 X) (f : ∀ i, (X i).Fat) (g : Gapped 0 X) (q : ℝ) :
    Poly u (fun i => ((hx.valid i).beacon (f i) A q).ceil) := by
  simp only [Valid.beacon_ceil]
  exact ((hx.shore_tight z A).ceil q).add
    ((z.mono (.const ..)).bonus hx.leaves_card.expLin_ell (g.afford (.const ..))).poly_ell

variable (v : Place ℚ)

lemma feed : Ctrl C u (fun i => (X i).raise v) :=
  hx.raise (.const ..)

lemma fuel : Ctrl C u (fun i => ((X i).raise v).keep ∅) :=
  (hx.feed v).fat_keep (fun i => (hx.valid i).fat_raise v) _

open XTide

lemma voyage_check :
    Cover.Check C.tame Place.sizeR u (fun i => ((hx.valid i).voyage A v).cover) :=
  let f i := (hx.valid i).fat_raise v
  Calm.Voyage.check
    ((hx.feed v).ignite A f)
    (hx.good_steer (hx.feed v) (fun _ => .stoke _ _) A)
    (hx.good_dropBack (hx.feed v) (fun _ => .raise _ _) A)
    (fun mt => ((hx.feed v).beacon A f (hx.gapped_raise _) mt).here)

lemma voyage_firm (z : Geo 0 X) :
    Cover.Firm u (fun i => ((hx.valid i).voyage A v).cover) :=
  Calm.Voyage.firm (hx.shore_tight z A)
    ((hx.feed v).beacon_poly A (z.raise (.const ..)) _
      (z.gapped_raise (fun i => (hx.valid i).pos) _))
    ((z.mono (.const ..)).raiseFee hx.leaves_card.expLin_ell (.const ..)).poly_ell


variable {fixed : Prop}

theorem cargo (fg : fixed → Geo 0 X) : Cargo u (fun i => (hx.valid i).pilot A) C.rate fixed := by
  apply Cargo.of_sponsor (hx.shore_tame A) (fun f => hx.shore_tight (fg f) A)
  exact fun v => ⟨{
    J := fun _ => Unit
    X := fun i _ => ((hx.valid i).fuel v).shore A
    p := fun i _ => ((hx.valid i).fuel v).pilot A
    cover := fun i => ((hx.valid i).voyage A v).cover
    place := fun _ => rfl
    respects := fun i => Calm.Voyage.respects _ ((hx.valid i).legal_voyage A v)
    check := hx.voyage_check A v
    firm := fun f => hx.voyage_firm A v (fg f)
    cargo := ((hx.fuel v).comp Sigma.fst).unary_cargo
      (fun _ => by ext; simp) (fun f => (((fg f).raise (.const ..)).keep (fun _ => ∅)).comp Sigma.fst) A
    }⟩


theorem seaworthy (fg : fixed → Geo 0 X) :
    Seaworthy u (fun i => (hx.valid i).pilot A) C.rate fixed :=
  Seaworthy.of_lin (fun s l => (hx.reindex s l).cargo A (fun f => (fg f).comp s))

theorem fair (z : Geo 0 X) : Fair u (fun i => (hx.valid i).pilot A) :=
  Seaworthy.fair (hx.seaworthy A (fixed:=True) (fun _ => z)) trivial

end Ctrl
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
