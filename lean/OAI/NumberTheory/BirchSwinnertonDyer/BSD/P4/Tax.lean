module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Eddy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Steady
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Estimate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weather
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Frozen.Shiver

/-! # Price of probes through coarse windows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rec Shore Rope Rect P3.Stars

variable {ι : Type} {u : ι → ℝ}

namespace Context
variable {C : Context} (Y : Primary) {x y : ι → C.Coast}

lemma drift_calm
    (f : ∀ i, Pond.Step C.stars.Valid C.oars (x i) (y i))
    (hx : Slice.Test.Control u 0 x) (hy : Slice.Test.Control u 0 y)
    (simple : ∀ i, (f i).Simple)
    (free : ∀ i, (f i).feeTag = none)
    (same : ∀ i, (x i).center = (y i).center)
    {S : Finset Nat.Primes} (m : ∀ i, ((C.pond Y).step (f i)).In S) :
    Drift u (fun i => (C.pond Y).step (f i)) := by
  refine steady m fun q w => ?_
  have hp : Paddle.Priced (ell ∘ u) (fun i => (f i).feeTag) := by
    simp_rw [free]
    exact .empty
  have h := pond_ew (.log u) Y f
    (hx.mono (.refl _) (.const ..)) (hy.mono (.refl _) (.const ..))
    simple hp (.const _ q) (.const _ q) (w:=fun _ => w)
    (.const ..) (fun i => .inl (Aster.canSwitch_same (same i) le_rfl))
  simp only [fun i => (f i).lo_same (same i),fun i => (f i).hi_same (same i)] at h
  exact h
end Context

namespace Basin

-- The relay chamber calculation is in `Rope.Impl.rect_zone`.
open Relay in
lemma zone_rect (n) (j : Center n) : RectSector (front n) (Venue.zone n j) := by
  have m : j.val ∈ front n := j.prop
  apply RectSector.inter
  · simp only [chamber, m, true_and, Set.ofPred_forall]
    refine .biInter fun i hi => ?_
    rcases le_or_gt j.val i with h|h
    · simpa only [earlier_iff_le h, sub_nonpos] using RectSector.le m hi 0
    · simpa only [earlier_iff_lt h, sub_neg] using RectSector.lt m hi 0
  · simp only [spanCut, Set.ofPred_forall]
    exact .biInter fun i hi => .biInter fun j hj => .le hi hj _

variable (B : Basin) (Y : Primary)
variable {n : ι → ℤ} (w : Poly u (intParam ∘ n)) (j : ∀ i, Center (n i))

abbrev Calmly (u : ι → ℝ) (x : ι → B.Rim) :=
  Slice.Test.Control u 0 (fun i => B.bay (x i))

include w

lemma calm_cell (k) : B.Calmly u (fun i => B.dock k (n i) (j i)) := by
  refine (Slice.Test.Control.of_leaf ?_ ?_).rename (fun _ => (B.toStars (short P₀)))
  · exact thin_card w
  · exact .const ..

lemma calm_pool : B.Calmly u (fun i => B.poolRim Y (n i) (j i)) :=
  .of_leaf (B.calm_cell w j (tier Y)).card (.const ..)

lemma drift_pierι (k) : Drift u (fun i => B.pierι Y k (j i)) :=
  steady (S:=∅) (fun i => B.pierι_in Y k (j i)) (fun _ _ =>
    ((TierRig.fixed (.log u) D₀ k w).ι B Y j).ew (.zero _) (.const ..) (.const ..))

lemma drift_pierπ (k) : Drift u (fun i => B.pierπ Y k (j i)) :=
  steady (S:=∅) (fun i => B.pierπ_in Y k (j i)) (fun _ _ =>
    ((TierRig.fixed (.log u) D₀ k w).π B Y j).ew (.zero _) (.const ..) (.const ..))

lemma lead_drift (b) : Drift u (fun i => B.lead Y (n i) (j i) b) := by
  refine (B.drift_pierι Y w j 1).comp (g:=fun i => B.scanLine Y b (n i)) ?_
  cases b
  · exact (B.chorus Y).old.reindex n w
  · exact (B.chorus Y).new.reindex n w

omit w
variable {a : ι → B.Rim}

lemma traveler_fair (h : B.Calmly u a) :
    Fair u (fun i => B.buoyPilot Y (B.bay (a i))) :=
  B.fair_buoy Y h

lemma geo (h : B.Calmly u a) :
    Ribbon.Geo 0 (fun i => B.canopy.ribbon (a i).val) :=
  h.rock_geo

end Basin

namespace Rec
open Depth
section
variable {R : P2.Realization} {X Y : ι → Fog R}

lemma transfer_easy (e : ∀ i, X i = Y i) (hy : EasyAt u Y) :
    ChargeAt u 0 (fun i => eqToHom (e i)) ∧
    ChargeAt u 0 (fun i => eqToHom (e i).symm) := by
  obtain rfl := funext e
  exact ⟨.id hy,.id hy⟩
end

variable {C : Context} {X Y : ι → QA C}

lemma hard_easy (h : (hard C).GoodObj u X) :
    EasyAt u (fun i => (cabinAQ _).obj (X i)) :=
  .core h

lemma hard_charge {f : ∀ i, X i ⟶ Y i}
    (hx : EasyAt u (fun i => (cabinAQ _).obj (X i)))
    (hy : EasyAt u (fun i => (cabinAQ _).obj (Y i)))
    (h : (hard C).GoodMap u f) :
    ChargeAt u 0 (fun i => (cabinAQ _).map (f i)) :=
  .core hx.reflect_core hy.reflect_core h

lemma mic_charge (D : Backdrop C) (Y : Primary) {s : ι → Scene}
    (hs : ∀ i, Here C (s i).face) (h : Fair u (fun i => D.pilot Y (hs i))) (I) :
    ChargeAt u 0 (fun i => (D.mic Y (hs i) I).hom) ∧
    ChargeAt u 0 (fun i => (D.mic Y (hs i) I).inv) := by
  simp only [Backdrop.mic,Backdrop.gauge,Functor.mapIso_hom,Functor.mapIso_inv,
    eqToIso,eqToHom_map]
  exact transfer_easy _ (easy_sheet h I)

end Rec

lemma Rec.center_sum {R : P2.Realization} {X Y : ℤ → Fog R}
    {f : ∀ n, Center n → (X n ⟶ Y n)}
    (hx : Easy X) (hy : Easy Y)
    (h : ChargeAt (fun p : Σ n, Center n => intParam p.1) 0 (fun p => f p.1 p.2)) :
    ChargedLo 0 (fun n => ∑ j, f n j) := by
  obtain ⟨l,g,k⟩ := h
  refine ⟨l,g,?_⟩
  simp only [Depth.MatSystem.mat_sum]
  refine .sum hx hy ?_ k
  simpa using (thin_card (n:=id) (.refl intParam)).moderate

open Wide

lemma Rec.pan_charge {R : P2.Realization} {A : ι → Shore R}
    {g : ∀ i, (A i).QPilot} (h : Fair u g) :
    ChargeAt u 0 (fun i => pan (g i)) :=
  let k := good_panel h
  ChargeAt.then0 (.core (k.K _) (k.K _) (k.pad sweep_beam))
    (charge_cup h sweep (TightPole.const _ 0))

namespace Basin
variable (B : Basin) (Y : Primary)
attribute [local instance_reducible] Lens.nominal P2.Box.base

variable {a : ι → B.Rim}

lemma meter_cost (h : B.Calmly u a) (I) :
    ChargeAt u 0 (fun i => (B.back.mic Y (B.rim_here (a i)) I).hom) ∧
    ChargeAt u 0 (fun i => (B.back.mic Y (B.rim_here (a i)) I).inv) :=
  mic_charge B.canopy Y (fun i => B.rim_here (a i)) (B.traveler_fair Y h) I

lemma easy_rack : Easy (B.rack Y).term :=
  ((B.refrain Y).easy_slot r₀.ell).term

variable {n : ι → ℤ} (w : Poly u (intParam ∘ n)) (j : ∀ i, Center (n i))
include w

lemma score_cost : ChargeAt u 0 (fun i => B.score Y (n i) (j i)) := by
  let L := B.refrain Y
  have g := B.traveler_fair Y (B.calm_cell w j 1)
  have p (b) :
      ChargeAt u 0 (fun i =>
       shot (B.lead Y (n i) (j i) b) (B.lanePilot Y _) beam r₀.ell 0 ≫
         L.raise r₀.ν r₀.ell _) := by
    have l := ((poly_rest b).comp n).mono w
    exact ((B.lead_drift Y w j b).shot g.fleet
      (((B.chorus Y).fair.reindex (fun i => b.idx (n i))).mono l)
      beam r₀.ell (TightPole.const _ 0)).then0 ((L.charge_raise _ _).reindex _ l)
  exact ((L.easy_slot r₀.ell).sum.reindex _ w).lift (p .echo) (p .new)

lemma high_cost : ChargeAt u 0 (fun i => B.highBeat Y (n i) (j i)) :=
  let h := B.calm_cell w j 1
  (B.meter_cost Y h beam).1.then0
    ((pan_charge (B.traveler_fair Y h)).then0 (B.score_cost Y w j))

end Basin

namespace Rect.Backdrop.Frozen
variable {C : Context} {D : ι → Backdrop C} {B : ι → Plate} {s : ι → Scene}
    (d : Backdrop.Frozen u D) (Y : Primary) (b : Plate.Frozen C u B)
    (g : Ribbon.Geo 0 (fun i => (D i).ribbon (s i)))
    {I : ι → Slab} (e : ∀ i, (B i).slab (s i).root = I i)
include d b g e

lemma skim_cast (t : ∀ i, Gen (s i) (B i))
    (f : ∀ i, Contact Y.height (.cell (B i)) (.step (s i) (I i))) :
    (hard C).GoodMap u (fun i => (D i).go Y (f i)) := by
  obtain rfl := funext e
  exact d.skim_any Y b g t

lemma show_cast (t : ∀ i, Thick Y.height (s i) (B i))
    (f : ∀ i, Contact Y.height (.step (s i) (I i)) (.cell (B i))) :
    (hard C).GoodMap u (fun i => (D i).go Y (f i)) := by
  obtain rfl := funext e
  exact d.showCell_any Y b g t

end Rect.Backdrop.Frozen

namespace Basin
variable (B : Basin) (Y : Primary)
variable {n : ι → ℤ} (w : Poly u (intParam ∘ n)) (j : ∀ i, Center (n i))
local notation "F" => (cabinAQ B.R)

include w

lemma easy_kite (I) : EasyAt u
    (fun i => (F).obj ((B.kite Y I).obj (front (n i)))) :=
  hard_easy (B.kite_cost Y (thin_card w) I)

lemma chop_cost {I} (h : Hot I) :
    ChargeAt u 0 (fun i => (F).map (B.chop Y (n i) (j i) h)) := by
  let d := Backdrop.Frozen.nominal u B.toContext
  let p := B.calm_cell w j 1
  let s := thin_card w
  let a := B.flag_frozen s j I (halo I)
  let b := B.flag_frozen s j I (skirt I)
  refine hard_charge (B.easy_kite Y w (halo I))
    (B.meter_cost Y p I).1.source ?_
  exact (d.act Y (B.sail_frozen s (halo I)) a _).comp
    ((d.inset Y b a _ _).comp (d.skim_cast Y b (B.geo p)
      (fun i => B.flagPlate_root _ (j i) _ _)
      (fun i => B.flag_gen _ (j i) h) _))

omit w

lemma easy_flame : Easy (B.flame Y) :=
  B.easy_kite Y (n:=id) (.refl _) lakeBed

lemma lamp_cost : ChargedLo 0 (B.lamp Y) := by
  let L := B.refrain Y
  have p : (L.stack.plant r₀.ell).Potent :=
    (L.whole_lie _).potent.comp ((L.easy_slot _).echo.potent _)
  obtain ⟨_,pc⟩ := ChargeAt.const intParam p
  have c := hard_charge
    (B.easy_kite Y (n:=fun _ : ℤ => 1) (.const ..) lakeBed)
    pc.source (B.eye_cost Y intParam)
  have pe : (B.fathom Y).eye.Potent := by
    rw [fathom,← Prism.map_eye]
    exact c.potent 1
  obtain ⟨_,h⟩ := ChargeAt.at_point (f:=B.lamp Y) (B.easy_flame Y) (B.easy_rack Y) 1
    (pe.comp p) (fun i hi => dite_eq_right hi)
  exact h.hurry_from_core 0

lemma flicker_cost : ChargedLo 0 (B.flicker Y) := by
  have s := thin_card (n:=id) (.refl _)
  have wk := B.easy_kite Y (n:=id) (.refl _) sounder
  have fw := B.easy_flame Y
  have fc : ChargedLo 0 (B.beamGram Y) :=
    center_sum wk (B.easy_rack Y)
      ((B.chop_cost Y (n:=Sigma.fst) (.refl _) Sigma.snd beam_hot).then0
        (B.high_cost Y (.refl _) Sigma.snd))
  exact ((hard_charge wk fw
    ((Backdrop.Frozen.nominal intParam _).act Y (B.sail_frozen s sounder)
      (B.sail_frozen s lakeBed) (fun _ => B.sail_narrow sounder_lake _))).then0
    ((B.lamp_cost Y).sub ((hard_charge fw wk (B.eddy_cost Y)).then0 fc))).add fc

include w

lemma float_cost :
    ChargeAt u 0 (fun i => (F).map (B.floatBoat Y (n i) (j i))) := by
  let d := Backdrop.Frozen.nominal u B.toContext
  let p := B.calm_pool Y w j
  exact hard_charge (B.meter_cost Y p sounder).1.source (B.easy_kite Y w sounder)
    (d.show_cast Y (B.sail_frozen (thin_card w) sounder) (B.geo p)
      (fun i => B.tiling_slab _ (j i) _) (fun i => B.pool_thick Y _ (j i)) _)

omit w

attribute [local instance_reducible] Lens.nominal P2.Box.base

abbrev haulShip (n j) :=
  (B.back.ribbon_valid (B.rim_here (B.poolRim Y n j))).unclipShip
    (B.back.ribbon_valid (B.rim_here (B.pontoon Y n j))) Y (B.pontoon_clip Y n j)

lemma jet_plank (n j t c) :
    glance (B.pierPilot Y (tier Y) n) sounder t c ≫ B.jet Y n j ≫ B.plank Y n j =
    shot (B.pierπ Y (tier Y) j ≫ B.haulShip Y n j)
      (B.buoyPilot Y (B.bay (B.poolRim Y n j))) sounder t c ≫
      (B.back.mic Y (B.rim_here (B.poolRim Y n j)) sounder).inv := by
  let f := B.pierπ Y (tier Y) j
  obtain ⟨x,h⟩ := f.reaches t
  obtain ⟨d,g⟩ := f.spends c
  have p := Shore.Hom.Pays.mk h g
  erw [jet,assoc,glance_seam_assoc _ p,← section_shot_assoc p]
  obtain ⟨_,k⟩ := (B.haulShip Y n j).reaches x
  obtain ⟨_,l⟩ := (B.haulShip Y n j).spends d
  have q := Shore.Hom.Pays.mk k l
  rw [shot_eq q,assoc (f := (fog _).map q.sectionMap),← assoc (glance ..)]
  exact congrArg (_ ≫ ·) (B.back.listen_unclip Y (B.rim_here _) (B.rim_here _) _
    (B.pontoon_clip Y n j) q)

include w

lemma haul_drift : Drift u (fun i => B.haulShip Y (n i) (j i)) := by
  obtain ⟨S,x,y⟩ := (eventually_guarded.and (eventually_entry Y)).exists
  have cp i := B.camp_clip Y (n i) (j i)
  refine Context.drift_calm Y
    (fun i => .inv _ ((cp i).incl (B.forget_short _)))
    (B.calm_cell w j (tier Y)) (B.calm_pool Y w j)
    (fun i => (zone_rect (n i) (j i)).rename _) (fun _ => rfl) (fun _ => rfl) (S:=S)
    (fun i => ?_)
  exact (B.beach_on (fun a : Empty => a.elim) x.rim (fun a => a.elim) y).inv (cp i)

omit w in
private lemma glance_probe {R : P2.Realization} {X Z : ι → Shore R} {W : ι → Fog R}
    {p : ∀ i, (X i).QPilot} {q : ∀ i, (Z i).QPilot} (x : Fair u p) (z : Fair u q)
    {f : ∀ i, X i ⟶ Z i} (d : Drift u f) (I) {g : ∀ i, (sheet (q i)).K I ⟶ W i}
    (c : ChargeAt u 0 g) {a : ∀ i, (sheet (p i)).K I ⟶ W i}
    (e : ∀ i, glance (p i) I I.hi 0 ≫ a i = shot (f i) (q i) I I.hi 0 ≫ g i) :
    ChargeAt u 0 a := by
  refine ((charge_cup x I (TightPole.const _ 0)).then0
    ((d.shot x.fleet z I I.hi (TightPole.const _ 0)).then0 c)).congr (fun i => ?_)
  rw [← e,cup_glance_assoc]

lemma jet_plank_cost :
    ChargeAt u 0 (fun i => B.jet Y (n i) (j i) ≫ B.plank Y (n i) (j i)) := by
  let x := (((B.chorus Y).pier (tier Y)).reindex n).mono w
  let h := B.calm_pool Y w j
  exact glance_probe x (B.traveler_fair Y h)
    ((B.drift_pierπ Y w j (tier Y)).comp (B.haul_drift Y w j)) sounder
    (B.meter_cost Y h sounder).2 (fun i => B.jet_plank Y (n i) (j i) _ _)

lemma jet_leg_cost :
    ChargeAt u 0 (fun i => B.jet Y (n i) (j i) ≫ B.leg Y (n i) (j i)) :=
  ((B.jet_plank_cost Y w j).then0 (B.float_cost Y w j)).congr (fun _ => assoc ..)

omit w

lemma passage_cost : ChargedLo 0 (B.passageBeat Y) :=
  center_sum (easy_sheet ((B.chorus Y).pier (tier Y)) sounder)
    (B.easy_rack Y) (((B.jet_leg_cost Y (.refl _) Sigma.snd).then0
    ((B.flicker_cost Y).reindex Sigma.fst (.refl _))).congr (fun _ => assoc ..))

end Basin
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
