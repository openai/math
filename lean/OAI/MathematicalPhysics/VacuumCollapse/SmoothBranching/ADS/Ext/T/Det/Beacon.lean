module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Lock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Hess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.BoilerHelpers
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout

/-!
# Probes in the compact geometry

ADS. Checking the required metric behavior
when we probe from the disks. At the end this leaves one input,
`Spark`: consistency of the actual source tweaks themselves.

# Clear region and disk support

The hidden source is confined to private disks. From a main-lane
equatorial crossing the vertical (latitude) line has clearance
from sources at the D scale, all the way to the axis, by layout. This
will be how we certify circularity and compute a variation of a
Weyl metric coefficient.

Here and below the disk region can be used for probes: we are sure
that its footprint includes certain D-scale neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open Glide Stage T.Round ZoomCalc Ell Bridge
open scoped Matrix

variable [Request] [Design] [Block] [Ridge] [Loop]
local notation "B" => Belt.base
local notation "main" => (B Lane.main)
variable {l : Lane} {X Y P : KV 4} {x z : KV 2}

namespace Horizon

lemma find (X : KV 4) (l) : (B l).find X = (B l).z (Mer.project X) := rfl

lemma find_horiz (e : AxK.srad X = AxK.srad Y) :
    (main).find X 0 = (main).find Y 0 := by
  simp only [find, Belt.z, Pi.smul_apply, Pi.sub_apply, Mer.project, Atlas.unmer, vec2_zero, e]

lemma x_price (l) (hz : Price 0 z) : Price DVal ((B l).x z) := by
  apply price_pi_iff.mpr
  intro j
  fin_cases j
  · change Price _ (DZ * _ + (DZ * _) * z 0)
    zprice [hz.apply 0]
  · change Price _ (0 + (DZ * _) * z 1)
    zprice [hz.apply 1]

lemma as_chart (l t y z) : ∃ P, bot2 P = (B l).x z ∧ Atlas.chart P = (B l).send t y z := by
  refine ⟨stack2 (Atlas.frame⁻¹ *ᵥ vec2 t y) _, bot2_stack2 .., ?_⟩
  rw [Atlas.chart, Atlas.polar, top2_stack2, bot2_stack2, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ Atlas.frame_det_unit, Matrix.one_mulVec]
  rfl

variable [Loop.Layout]

lemma len (l) : ExactPrice DVal (B l).len := by
  change ExactPrice _ (DZ * K.real _)
  zprice [Loop.Layout.L_pos l]

lemma zx (l z) : (B l).z ((B l).x z) = z := by
  rw [Belt.z, Belt.x, add_sub_cancel_left, inv_smul_smul₀ (len l).ne_zero]

lemma xz (l x) : (B l).x ((B l).z x) = x := by
  rw [Belt.x, Belt.z, smul_inv_smul₀ (len l).ne_zero, add_sub_cancel]

lemma z_disc {y} (hy : y ∈ disc DVal x) : (B l).z y ∈ disc 0 ((B l).z x) := by
  rw [mem_disc, Belt.z, Belt.z, ← smul_sub, sub_sub_sub_cancel_right]
  zprice [len l, hy]

variable [Atlas.Geometry]
open Atlas.Geometry

lemma send (l t y) (hz : Price 0 z) :
    (B l).send t y z ∈ Mer.tube ∧ (B l).find ((B l).send t y z) = z := by
  obtain ⟨P, p, e⟩ := as_chart l t y z
  have u : P ∈ Atlas.domain := by
    change Shadows (bot2 P) 0
    rw [p]
    exact ((x_price _ hz).high (by price [])).shadows
  rw [← e, find, project_chart u, p, zx]
  exact ⟨chart_maps u, rfl⟩

lemma send_find (h : X ∈ Mer.tube) (l) :
    ∃ t y, (B l).send t y ((B l).find X) = X := by
  obtain ⟨P, p, rfl⟩ := chart_surj h
  let v := Atlas.frame *ᵥ top2 P
  refine ⟨v 0, v 1, ?_⟩
  rw [find, project_chart p, Belt.send, Belt.polar, Belt.toPolar, xz,
    show vec2 (v 0) (v 1) = v from ext2 rfl rfl]
  rfl

lemma find_disc (h : X ∈ Mer.tube) (hy : Y ∈ disc DVal X) :
    (B l).find Y ∈ disc 0 ((B l).find X) := by
  obtain ⟨P, p, rfl⟩ := chart_surj h
  obtain ⟨Q, q, rfl⟩ := (chart_disc (by price []) p).surjOn hy
  rw [find, find, project_chart (domain_open p (disc_anti (by price []) q)), project_chart p]
  exact z_disc (high_pi_iff.mpr (Fin.forall_fin_two.mpr
    ⟨(mem_disc.mp q).apply 2, (mem_disc.mp q).apply 3⟩))

end Horizon

variable [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

abbrev pit := hull Hidden.D

def sky : Set (KV 4) :=
  {X | X ∈ kBelt ∧ disc DVal X ⊆ pitᶜ}

lemma sky_open [AxK.Theory] (hx : X ∈ sky) : disc DVal X ⊆ sky :=
  fun _ hy => ⟨kBelt_disc hx.1 (disc_anti (by price []) hy), (disc_subset hy).trans hx.2⟩

namespace Horizon

omit [KRespond] [Gold] [Tuned] [Hidden] in
lemma level (i X) :
    (BareDisk.naked i).ann.level X =
      (BareDisk.naked i).ann.pitch X - (BareDisk.naked i).ann.p₀ := by
  have e : (BareDisk.naked i).ann.a = 1 :=
    (BareDisk.good i).position.depth.trans (ite_eq_right (by change Lane.disk _ ≠ Lane.main; simp))
  rw [Ann.level, Ann.x, e, one_mul, (BareDisk.good i).pdag]

omit [KRespond] [Gold] [Tuned] [Hidden] in
lemma orient (i) : (BareDisk.naked i).ann.orient = 1 :=
    (BareDisk.good i).position.orient.trans (ite_eq_right (by change Lane.disk _ ≠ Lane.main; simp))

omit [Ridge] [Loop] [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] in
lemma length (j) : |z j| ≤ length2 z := by
  rw [length2, dotProduct, Fin.sum_univ_two, ← sq, ← sq]
  apply le_of_sq_le_sq _ (K.sqrt_nonneg _)
  rw [sq_abs, K.sq_sqrt (by positivity)]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma pit_outer (h : X ∈ pit) :
    ∃ i, (∀ j, |(B (Lane.disk i)).find X j| ≤ 10) ∧
      ∃ t y, (B (Lane.disk i)).send t y ((B (Lane.disk i)).find X) = X := by
  obtain ⟨i, a⟩ := Hidden.pit.outer h
  have m := BareDisk.good i
  obtain ⟨u, t, _⟩ := m.position.exterior (X := X) (by
    rw [orient, one_mul, ← level]
    exact (neg_nonpos.mpr (mul_nonneg (by norm_num) m.regular.wide.pos.le)).trans
      ((mon_pos _).le.trans a))
  exact ⟨i, fun _ => (length _).trans (u.le.trans (by norm_num)), t⟩

variable [Loop.Layout] [Atlas.Geometry]

lemma pit_tube (h : X ∈ pit) : X ∈ Mer.tube := by
  obtain ⟨i, u, t, y, e⟩ := pit_outer h
  rw [← e]
  refine (send _ _ _ (price_pi_iff.mpr (fun j => ?_))).1
  exact (show Price 0 (10 : K) by zprice []).of_abs_le ((u j).trans (le_abs_self _))

omit [Atlas.Geometry] in
lemma pit_near (h : X ∈ pit) : Price DVal (Mer.project X) := by
  obtain ⟨i, u, _⟩ := pit_outer h
  rw [← xz (Lane.disk i) (Mer.project X), ← find]
  exact x_price _ (price_pi_iff.mpr fun j =>
    (show Price 0 (10 : K) by zprice []).of_abs_le ((u j).trans (le_abs_self _)))

lemma pit_inner (hx : X ∈ Mer.tube) (i) (u : length2 ((B (Lane.disk i)).find X) ≤ 0.9) :
    X ∈ pit := by
  apply Hidden.pit.inner i
  obtain ⟨t, y, e⟩ := send_find hx (Lane.disk i)
  have d := (BareDisk.good i).position.center t y u
  rw [e, orient, one_mul, ← level] at d
  have m := (BareDisk.good i).regular.wide
  have he : High 0 (1.05 * edge) := by rw [edge]; zprice []
  apply le_trans _ d
  have lo : Low 0 (1.25 * (BareDisk.naked i).ann.wide) := by zprice [m.inv, m.pos]
  have hi := he.abs_lt lo
  rw [abs_of_pos (mul_pos (by norm_num) m.pos)] at hi
  exact (le_abs_self _).trans hi.le

lemma clear (hx : X ∈ kBelt) {w : V 2} (hw : w ∈ Loop.box Lane.main)
    (e : Shadows ((main).find X 0) (w 0))
    (f : |w 1| ≤ 1 / 4 ∨ Shadows ((main).find X 1) (w 1)) : X ∈ sky := by
  refine ⟨hx, fun Y hy h => ?_⟩
  have yx : X ∈ disc DVal Y := by rw [disc_eq hy]; exact mem_disc_self
  have xu := Atlas.Geometry.tube_open (pit_tube h) (disc_anti (by price []) yx)
  have d := mem_disc.mp (find_disc (l := Lane.main) xu hy)
  have g := e.on_disc (show _ ∈ disc 0 _ from d.apply 0)
  obtain ⟨i, u, _⟩ := pit_outer h
  have hd : 0 < Magnitude.base.D := mon_pos _
  by_cases hi : i = 1
  · subst i
    have cl {k} (s : Shadows ((main).find Y k) (w k)) : |w k| ≤ 1 / 4 := by
      refine le_of_not_gt fun t => ?_
      have v := (Shadows.real _).lt s.abs t
      rw [map_div₀, map_one, map_ofNat] at v
      exact (Belt.core_small hd (u k)).not_ge v.le
    refine hw.1.not_ge ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_)
    exact Fin.forall_fin_two.mpr ⟨cl g, f.elim id (fun s => cl (s.on_disc (d.apply 1)))⟩
  · obtain ⟨lo, hi'⟩ := hw.2.2 rfl
    rcases Belt.satellite_far hd hi (u 0) with l|r
    · exact ((Shadows.real _).lt g (Loop.padLeft_lt.trans lo)).not_ge l
    · exact (g.lt (.real _) (hi'.trans Loop.lt_padRight)).not_ge r

lemma area (h : X ∈ (main).area) : X ∈ sky := by
  rcases h with ⟨z, ⟨w, hw, s⟩, t, y, rfl⟩
  have ⟨m, f⟩ := send Lane.main t y s.limited.price
  exact clear (tube_belt m) hw (by rw [f]; exact s.apply _) (.inr (by rw [f]; exact s.apply _))

end Horizon

def pillar : Set (KV 2) :=
  {x | x ∈ Mer.thin ∧ ∃ w ∈ Loop.box Lane.main, Shadows ((main).z x 0) (w 0) ∧ |w 1| ≤ 1 / 4}

def Anchor (p : K) : Prop := (main).z (eqt p) ∈ (main).box

variable [Loop.Layout]

namespace Anchor

omit [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

variable {p : K}

lemma price (h : Anchor p) : Price DVal (eqt p) := by
  rw [← Horizon.xz Lane.main (eqt p)]
  obtain ⟨_, _, s⟩ := h
  exact Horizon.x_price _ s.limited.price

lemma post (h : Anchor p) : eqt p ∈ pillar := by
  obtain ⟨w, hw, s⟩ := h
  refine ⟨((price ⟨w, hw, s⟩).high (by price [])).shadows, w, hw, s.apply _, ?_⟩
  have d := s.apply 1
  change Shadows (_ * (0 - 0 : K)) _ at d
  rw [sub_self, mul_zero] at d
  by_cases e : w 1 = 0
  · rw [e, abs_zero]; norm_num
  · exact ((d.low e).ne_zero rfl).elim

end Anchor

omit [Loop.Layout] [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] in
lemma pillar_line (h : x ∈ pillar) {y} (hy : y ∈ Mer.thin) (e : y 0 = x 0) : y ∈ pillar := by
  obtain ⟨_, w, hw, s, a⟩ := h
  refine ⟨hy, w, hw, ?_, a⟩
  change Shadows (_ * (y 0 - _)) _
  rw [e]; exact s

variable [Atlas.Geometry]
open Horizon

omit [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] in
lemma pillar_open (h : x ∈ pillar) : disc DVal x ⊆ pillar := by
  obtain ⟨hx, w, hw, s, a⟩ := h
  exact fun _ hy => ⟨Atlas.Geometry.thin_open hx (disc_anti (by price []) hy),
    w, hw, s.on_disc ((mem_disc.mp (z_disc hy)).apply _), a⟩

lemma pillar_crown (h : bot2 P ∈ pillar) : crown (Atlas.chart P) ⊆ sky := by
  obtain ⟨hp, w, hw, s, a⟩ := h
  have c := tube_belt (Atlas.Geometry.chart_maps hp)
  rintro Y ⟨e, _⟩
  refine clear ?_ hw ?_ (.inl a)
  · simpa only [kBelt, Set.mem_ofPred_eq, e] using c
  · rw [find_horiz e, find, Atlas.Geometry.project_chart hp]
    exact s

lemma pillar_point (h : x ∈ pillar) : Mer.point x ∈ sky :=
  pillar_crown (P := Mer.atX x) (by rw [Mer.atX, bot2_stack2]; exact h) ⟨rfl, le_rfl⟩

def Buried {n} (a : Grid n) : Prop :=
  ∀ X ∈ Mer.tube, ∀ z, a.comb z (Mer.project X) ≠ 0 → X ∈ pit

namespace Knots

local notation "b" => (B (Lane.disk 1))

def span := Set.Ioo (0 : ℝ) 0.2

def mark (r : ℝ) := (b).x (eqt (K.real r)) 0
def knot (p : K) (r : ℝ) := (mark r - p) / DZ

variable {r : ℝ} {p : K}

lemma below (h : X ∈ Mer.tube) (hr : r ∈ span)
    (m : Mer.project X ∈ disc DVal (eqt (mark r))) : X ∈ pit := by
  apply pit_inner h 1
  let z := (b).find X
  have e : eqt (mark r) = (b).x (eqt (K.real r)) := ext2 rfl (by
    change 0 = 0 + _ * (0 : K); rw [mul_zero, zero_add])
  have d := z_disc (l := Lane.disk 1) m
  rw [e, zx, ← find] at d
  have a : Shadows (z 0) r := (Shadows.real _).on_disc ((mem_disc.mp d).apply 0)
  have c : Shadows (z 1) 0 := Shadows.zero.on_disc ((mem_disc.mp d).apply 1)
  have l : Shadows (length2 z) r := by
    have t := ((a.mul a).add (c.mul c)).sqrt
    rw [mul_zero, add_zero, Real.sqrt_mul_self hr.1.le] at t
    rwa [length2, dotProduct, Fin.sum_univ_two]
  rw [← real_decimal]
  exact (l.lt (.real _) (hr.2.trans (by norm_num))).le

lemma offset (h : Anchor p) (hr : r ∈ span) : ExactPrice 0 (knot p r) := by
  have m : Price DVal (mark r) := (x_price _ (eqt_price (by zprice []))).apply 0
  have t : Price DVal p := h.price.apply 0
  have d : Low DVal (mark r - p) := by
    intro u
    have y : Mer.atX (eqt p) ∈ Atlas.domain := by
      change bot2 _ ∈ Mer.thin
      rw [Mer.atX, bot2_stack2]
      exact h.post.1
    have s := pillar_point h.post
    apply s.2 mem_disc_self
    apply below (Atlas.Geometry.chart_maps y) hr
    rw [Atlas.Geometry.project_chart y, Mer.atX, bot2_stack2, mem_disc, ← eqt_sub]
    rw [← neg_sub]
    exact high_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨u.neg, .zero⟩)
  unfold knot
  zprice [m, t, d]

omit [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [Atlas.Geometry] in
lemma sep (p) {t} (h : r ≠ t) : Low 0 (knot p r - knot p t) := by
  rw [knot, knot, ← sub_div, sub_sub_sub_cancel_right]
  change Low _ (((_ + _ * K.real r) - (_ + (b).len * K.real t)) / _)
  rw [add_sub_add_left_eq_sub, ← mul_sub, ← map_sub]
  zprice [len (Lane.disk 1), sub_ne_zero.mpr h]

end Knots

open Knots

lemma Anchor.grid {p} (h : Anchor p) (n : ℕ) : ∃ a : Grid n, a.p = p ∧ Buried a := by
  have : Infinite span := (Set.Ioo_infinite (by norm_num)).to_subtype
  let r := Infinite.natEmbedding span
  let a : Grid n :=
    ⟨p, fun i => knot p (r i), h.price.apply 0, fun i => Knots.offset h (r i).prop,
      fun _ _ e => sep p fun v => e (Fin.ext (r.injective (Subtype.ext v)))⟩
  refine ⟨a, rfl, ?_⟩
  intro X hx z u
  obtain ⟨i, m⟩ := a.around u
  have e : a.pole i = Knots.mark (r i) := by
    change p + DZ * (_ / DZ) = _
    rw [mul_div_cancel₀ _ (mon_pos _).ne', add_sub_cancel]
  rw [e] at m
  exact below hx (r i).prop m

end

/-!
# Control of nearby sources

All through the equator probes we use disk sources close (in value)
to the hidden one, and still supported in the same disks. We
derive the background precision we need throughout. E.g., the
compact geometry remains a very high price correction of the bare metric;
this enables us to use fairly precise through-two-derivative bounds
without recourse to the worst analyticity scale.

Under conservation, the response is vacuum in clear regions and
continues to admit gliders. We also get the required precision on the
flat meridian profiles.
-/

section

open Glide Stage T.Round ZoomCalc Ell Bridge EE.Spot
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

variable {S : KFieldM} {X : KV 4} {x : KV 2}

/-- Sources close to the hidden one, not necessarily conserved. -/
structure Sap (S : KFieldM) : Prop where
  source : KSourceM blur S
  support : Function.support S ⊆ pit
  price : Price (s 573) (S - Hidden.Sd1)

lemma Fuel.sap (f : Fuel S) : Sap S := ⟨f.gem.light.sourceS, f.gem.disk_s, f.price⟩

namespace Sap

lemma size (h : Sap S) : Price (-(s 340 : ℝ)) S := fun X => by
  have e := (h.price X).mono (show -(s 340 : ℝ) ≤ s 573 by price [])
  simpa only [Pi.sub_apply, sub_add_cancel] using e.add (Hidden.gem1.size_s X)

variable [AxK.Theory]

lemma ky (h : Sap S) : KY hZ (0.45 * hVal - s 340) S := by
  have y := KY.of_price (mon_pos hVal) (by zprice []) (fun X _ => h.price X)
  simpa using (y.mono (by price [])).add Hidden.gem1.ky

lemma light (h : Sap S) : Light blur hZ Atlas.spin 0 S Hidden.H :=
  {Fuel.start.gem.light with sourceS := h.source, highS := ⟨_, by price [], h.ky⟩}

lemma fuel (h : Sap S) (c : divDen (body S) S = 0) : Fuel S :=
  ⟨{ Fuel.start.gem with
      light := h.light, conserved := c, disk_s := h.support, size_s := h.size, ky := h.ky }, h.price⟩

variable [LightTheory]

lemma sol (h : Sap S) : KSol blur Atlas.spin 0 S Hidden.H (body S) :=
  LightTheory.sol h.light

lemma delta {T} (h : Sap S) (k : Sap T) {p} (d : KY hZ p (S - T)) :
    KX hZ p (body S - body T) :=
  LightTheory.lip h.light k.light (by simp) d (by rw [sub_self]; exact .zero)

end Sap

omit [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [Ridge] [Loop] in
lemma bill [Forecast.Ready] : (s 561 : ℝ) ≤ diskBill := by
  unfold diskBill charge firstF Menu.ratio
  rw [firstMenu_v (by decide), firstMenu_v (by decide), Lane.startWt]
  price []

variable [AxK.Theory] [Forecast.Ready] [ArcTheory]

lemma tiny_gauge : KY1 hZ (s 560) Hidden.H :=
  ((KY.of_price (mon_pos hVal) (by zprice []) (fun X _ => Hidden.jump_h X)).toKY1
    Hidden.gem1.light.size (fun X _ => Hidden.gem1.light.sourceH.hol X)).mono
    (by price [bill])

namespace Sap
variable [LightTheory]

lemma fresh (h : Sap S) : KX hZ (s 560) (body S - Gold.g Tuned.θ) := by
  have l := Hidden.gem0.light
  have e : 3 * hVal ≤ blur := by price []
  have g : Light blur hZ Atlas.spin 0 Hidden.Sd0 0 :=
    { l with width := l.width.mono e
             sourceS := { l.sourceS with hol := fun X => (l.sourceS.hol X).mono (disc_anti e) }
             sourceH := .zero }
  have y : KY hZ (s 560) (S - Hidden.Sd0) := by
    refine KY.of_price (mon_pos _) (by zprice []) (fun X _ => ?_)
    exact ((h.price X).mono (by price [])).sub_trans
      ((Hidden.jump_s X).mono (by price [bill]))
  exact (LightTheory.lip h.light g (by simp) y (by rw [sub_zero]; exact tiny_gauge)).congr
    (fun _ hx => congrArg (_ - ·) (Hidden.zero hx))

lemma residual (h : Sap S) : KX hZ (0.45 * hVal - s 340) (body S - Mer.refG) :=
  (LightTheory.lip h.light h.light.toLightCore.zero (by simp) (by rw [sub_zero]; exact h.ky)
    (by rw [sub_zero]; exact tiny_gauge.mono (by price []))).congr
    (fun _ hx => congrArg (_ - ·) (LightTheory.zero h.light.toLightCore hx))

variable [Radii.Spec] [RawFamily] [Silver] [Concord] [KerrK.Theory]

lemma one (h : Sap S) (hx : X ∈ kBelt) :
    Mer.One (2 * hVal) (0.999 * hVal) (body S - Mer.refG) X := by
  let d := Gold.g Tuned.θ - Mer.refG
  have v : ∀ Y ∈ kBelt, Price (2 * hVal) (d Y) := by
    unfold d; rw [Concord.gold]
    exact Silver.close Tuned.tuned
  have u : Hol (Gold.g Tuned.θ) (disc (hVal + s 310) X) := by
    rw [Concord.gold]
    exact Silver.hol Tuned.tuned _ hx
  have m : Hol d (disc (hVal + s 310) X) :=
    u.sub ((hol_ref hx).mono (disc_anti (by price [])))
  have a : HolAt (body S - Gold.g Tuned.θ) X :=
    ⟨_, (h.sol.hol _ hx).sub (u.mono (disc_anti (by price [])))⟩
  rw [← sub_add_sub_cancel _ (Gold.g Tuned.θ)]
  refine ⟨((h.fresh.bound _ hx).mono (by price [])).add (v X hx), fun i => ?_⟩
  erw [Cal.D_zoom, a.difZ_add ⟨_, m⟩]
  have p : Price 0 (Pi.single i 1 : KV 4) := by
    intro j; rw [Pi.single_apply]; split <;> zprice []
  exact ((h.fresh.der i).bound _ hx |>.mono (by price [])).add
    ((m.price_difZ_disc (fun _ hy => v _ (kBelt_disc hx (disc_anti (by price []) hy)))
      mem_disc_self p).mono (by price []))

end Sap

open Atlas.Geometry

omit [AxK.Theory] [Forecast.Ready] [ArcTheory] [Forecast] [KRespond] [Gold] [Tuned]
  [DiskBase] [BareDisk] [Hidden] [Ridge] [Loop] in
lemma atX_good (hx : x ∈ Mer.thin) : Mer.atX x ∈ Atlas.domain :=
  show bot2 _ ∈ Mer.thin from by rwa [Mer.atX, bot2_stack2]

variable [Atlas.Geometry]

omit [AxK.Theory] [Forecast.Ready] [ArcTheory] [Forecast] [KRespond] [Gold] [Tuned]
  [DiskBase] [BareDisk] [Hidden] [Ridge] [Loop] in
lemma meet (hx : x ∈ Mer.thin) : Mer.point x ∈ Mer.tube ∧ Mer.project (Mer.point x) = x :=
  ⟨chart_maps (atX_good hx), (project_chart (atX_good hx)).trans (bot2_stack2 ..)⟩

namespace Sap

variable [Radii.Spec] [RawFamily] [Silver] [Concord] [KerrK.Theory] [LightTheory]
  [Mer.PatchTheory]

lemma precise (h : Sap S) (hx : x ∈ Mer.thin) {q} (d : Mer.Depth x q) :
    Mer.Two (2 * hVal) (0.999 * hVal) (Mer.fee (0.2 * hVal) q)
      (Mer.pullG (body S - Mer.refG)) x := by
  have t : Mer.ToricM (body S - Mer.refG) := by
    intro X hx
    have u := h.sol.toric _ (tube_belt hx)
    have v : AxK.ToricAt Mer.refG X := KerrK.toric_bl ⟨spin_half.trans_lt (by norm_num),
      (KerrK.rplus_le _).trans_lt (lt_of_lt_of_le (by norm_num) (radius_big (tube_belt hx)))⟩
    exact ⟨fun z => congrArg₂ (· - ·) (u.time z) (v.time z),
      fun z => by rw [Pi.sub_apply, u.axial, v.axial, Pi.sub_apply, mul_sub, sub_mul]⟩
  have r := Mer.PatchTheory.project_depth (meet hx).1 (q := q) (by rwa [(meet hx).2])
  have fee : Mer.fee (0.2 * hVal) q ≤ 0.999 * hVal := by
    unfold Mer.fee; price [Radius.nonneg r (mon_pos _).le (tube_belt (meet hx).1) (by zprice [])]
  rw [← (meet hx).2]
  apply (Mer.PatchTheory.codecG.two t
    (fun _ hy => (show HolAt _ _ from ⟨_, h.sol.hol _ (tube_belt hy)⟩).sub
      ⟨_, hol_ref (tube_belt hy)⟩) (meet hx).1 (by price []) fee).mpr
  exact ⟨h.one (tube_belt (meet hx).1), fun i j =>
    ((h.residual.der j).der i _ (tube_belt (meet hx).1) _ r).mono
      (by unfold Mer.fee; price [])⟩

lemma close (h : Sap S) : Mer.Close (body S - Mer.refG) Hidden.H where
  metric _ hx _ d :=
    let s := h.precise hx d
    ⟨⟨s.bound.mono (by price []), fun i => (s.der i).mono (by price [])⟩, s.der₂⟩
  gauge x hx q d := by
    have r := Mer.PatchTheory.project_depth (meet hx).1 (q := q) (by rwa [(meet hx).2])
    have fee : Mer.fee (0.2 * hVal) q ≤ 0.8 * hVal := by
      unfold Mer.fee; price [Radius.nonneg r (mon_pos _).le (tube_belt (meet hx).1) (by zprice [])]
    have m := tube_belt (meet hx).1
    rw [← (meet hx).2]
    have s := h.light.sourceH
    exact (Mer.PatchTheory.codecH.one
      (fun _ _ => ⟨s.time _, fun z => s.axial z _⟩)
      (fun _ _ => ⟨_, s.hol _⟩) (meet hx).1 fee).mpr
      ⟨(tiny_gauge.bound _ m).mono (by price []),
        fun i => (tiny_gauge.der i _ m _ r).mono (by unfold Mer.fee; price [])⟩

end Sap

end

/-! ## The profile -/

section

open Glide Stage T.Round ZoomCalc Ell Bridge
open Round.Frame Det.Flat ZoomCalc.Flat Atlas.Geometry
open scoped Matrix

variable [Request] [Design] [Block]

def sample := Mer.pullG

def mark (G : KMat 4 4) : Meter := (G, vec2 (slope • G) 0)

lemma sample_sub (g f) : sample (g - f) = sample g - sample f := by
  funext x
  exact (drag _).map_sub _ _

lemma profile_hol {g U} (h : Hol (sample g) U) :
    Hol (Page.profile g) U := h.linear (drag transfer)

variable {x : KV 2} {q : ℝ}

section
variable [ArcTheory] {g : KFieldM}

lemma data_push (hx : HolAt (sample g) x)
    (h : Price q (dataAt (sample g) x - mark iso)) :
    Price q (dataAt (Page.profile g) x - mark tickMetric) := by
  refine ⟨?_, price_pi_iff.mpr fun i => ?_⟩
  · have a := drag_price transfer_price (show Price q (sample g x - iso) from h.1)
    rw [map_sub] at a
    exact a
  · change Price q (difZ (fun y => drag transfer (sample g y)) x _ - _)
    have a : (mark tickMetric).2 i = drag transfer ((mark iso).2 i) := by
      fin_cases i
      · exact ((drag transfer).map_smul _ iso).symm
      · exact (map_zero (drag transfer)).symm
    rw [a, hx.difZ_linear (drag transfer), ← map_sub]
    exact drag_price transfer_price (h.2 i)

lemma data_sub {f : KFieldM} (hx : HolAt (sample g) x) (hy : HolAt (sample f) x)
    {a b} (d : Mer.One a b (sample (g - f)) x) (s : q ≤ a) (t : q ≤ b) :
    Price q (dataAt (sample g) x - dataAt (sample f) x) := by
  rw [sample_sub] at d
  refine ⟨d.bound.mono s, price_pi_iff.mpr fun i => ?_⟩
  change Price q (difZ (sample g) x _ - difZ (sample f) x _)
  rw [← hx.difZ_sub hy]
  exact (d.der i).mono t

lemma data_delta {f : KFieldM} (hx : HolAt (sample g) x) (hy : HolAt (sample f) x)
    {a b} (d : Mer.One a b (sample (g - f)) x) (s : q ≤ a) (t : q ≤ b) :
    Price q (dataAt (Page.profile g) x - dataAt (Page.profile f) x) := by
  have h := data_sub hx hy d s t
  refine ⟨?_, price_pi_iff.mpr fun i => ?_⟩
  · change Price q (drag transfer _ - drag transfer _)
    rw [← map_sub]
    exact drag_price transfer_price h.1
  · change Price q (difZ (fun y => drag transfer (sample g y)) x _ -
      difZ (fun y => drag transfer (sample f y)) x _)
    rw [hx.difZ_linear (drag transfer), hy.difZ_linear (drag transfer), ← map_sub]
    exact drag_price transfer_price (h.2 i)

end

lemma atX_disc {y} (hy : y ∈ disc q x) : Mer.atX y ∈ disc q (Mer.atX x) := by
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i
  · change High q (0 - 0 : K); simp
  · change High q (0 - 0 : K); simp
  · exact (mem_disc.mp hy).apply 0
  · exact (mem_disc.mp hy).apply 1

variable [Atlas.Geometry]

lemma sample_hol {g : KFieldM} (hq : 0 ≤ q) (hx : x ∈ Mer.thin)
    (hg : Hol g (disc q (Mer.point x))) : Hol (sample g) (disc q x) := by
  have a : Hol Mer.atX (disc q x) := hol_stack2 (.const 0) .id
  have t : Set.MapsTo Mer.atX (disc q x) (disc 0 (Mer.atX x)) :=
    fun _ hy => disc_anti hq (atX_disc hy)
  have d := atX_good hx
  have j := (chartJac_hol d).comp a t
  exact (j.transposeZ.mul (hg.comp ((chart_hol d).comp a t)
    (fun _ hy => (chart_disc hq d).mapsTo (atX_disc hy)))).mul j

namespace KerrData
variable [KerrK.Theory]
local notation "f" => sample Mer.refG

lemma hol (h : x ∈ Mer.thin) : Hol f (disc 0 x) :=
  sample_hol le_rfl h (hol_ref (tube_belt (meet h).1))

lemma price (h : x ∈ Mer.thin) : Price 0 (f x) :=
  drag_price (chartJac_limited (atX_good h)).price (price_ref (tube_belt (meet h).1))

variable [ArcTheory]

lemma bound (h : x ∈ Mer.thin) : Price 0 (dataAt f x) := by
  refine ⟨price h, price_pi_iff.mpr fun i =>
    ((hol h).price_difZ_disc (fun _ hy => price (thin_open h hy)) mem_disc_self
      (show Price 0 (Pi.single i 1 : KV 2) from ?_)).mono (by simp)⟩
  intro j; rw [Pi.single_apply]; split <;> zprice []

def linear (x : KV 2) := (1 + slope * x 0) • iso

omit [Atlas.Geometry] [KerrK.Theory] [ArcTheory] in
lemma linear_hol {U} : Hol linear U :=
  ((Hol.const _).add ((Hol.const _).mul (Hol.id.apply _))).smul (.const _)

omit [Atlas.Geometry] [KerrK.Theory] [ArcTheory] in
lemma linear_slot (i) : difZ linear 0 (Pi.single i 1) = (mark iso).2 i := by
  exact (((HasDifZ.const (1 : K)).add ((HasDifZ.const Frame.slope).mul
    ((HasDifZ.id (x := (0 : KV 2)) (v := Pi.single i 1)).apply 0))).smul' (.const iso)).difZ.trans
      (by fin_cases i <;> simp [mark])

omit [KerrK.Theory] [ArcTheory] in
lemma tiny (p : Price DVal x) : Price (2 * hVal) (f x - linear x) := by
  have h := (p.high (by price [])).shadows
  change Price _ (Mer.pullG (KerrK.bl Atlas.spin) x - _)
  rw [Mer.pullG, Mer.point, Mer.jac, Atlas.Geometry.metric_chart (atX_good h)]
  exact ref_iso p

lemma zero : Price (0.999 * hVal) (dataAt f 0 - mark iso) := by
  have h : (0 : KV 2) ∈ Mer.thin := Shadows.zero
  have m := (hol h).mono (disc_anti (show 0 ≤ DVal by price []))
  refine ⟨?_, price_pi_iff.mpr fun i => ?_⟩
  · have a := tiny (show Price DVal (0 : KV 2) from .zero)
    rw [show linear 0 = iso by simp [linear]] at a
    exact a.mono (by price [])
  · change Price _ (difZ f 0 _ - (mark iso).2 i)
    rw [← linear_slot, ← (m.at_disc mem_disc_self).difZ_sub ⟨0, linear_hol⟩]
    have p : Price 0 (Pi.single i 1 : KV 2) := by
      intro j; rw [Pi.single_apply]; split <;> zprice []
    exact ((m.sub linear_hol).price_difZ_disc (fun y hy => tiny (by zprice [hy]))
      mem_disc_self p).mono (by price [])

lemma local_data (hp : 0 < q) (hq : q ≤ 0.999 * hVal) (hx : Price q x) :
    Price q (dataAt f x - mark iso) := by
  have h : (0 : KV 2) ∈ Mer.thin := Shadows.zero
  have d : Price q (x - 0) := by simpa
  exact (((hol_data (hol h) (.disc ..)).price_sub_disc (fun _ hy => bound (thin_open h hy))
    (d.high hp) mem_disc_self d).mono (by simp)).sub_trans (zero.mono hq)

end KerrData

variable [Forecast] [Ridge] [Loop]
  [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] [AxK.Theory] [LightTheory]
  {S : KFieldM}

namespace Sap

lemma germ (h : Sap S) (hx : x ∈ Mer.thin) : HolAt (sample (body S)) x :=
  ⟨_, sample_hol (by price []) hx (h.sol.hol _ (tube_belt (meet hx).1))⟩

variable [Mer.PatchTheory]

omit [Atlas.Geometry] in
lemma patch [Cal.ZoomTheory] (h : Sap S) : Mer.Patch blur (sample (body S)) :=
  Mer.PatchTheory.patchG (by price []) {
    toric := fun _ hx => h.sol.toric _ (tube_belt hx)
    lifts := h.sol.lifts.mono (fun _ => tube_belt)
    hol := fun _ hx => h.sol.hol _ (tube_belt hx)
    symm := fun _ hx => (h.sol.metric _ (tube_belt hx)).isSymm
    rev := fun _ hx => h.sol.rev _ (tube_belt hx) }

omit [Atlas.Geometry] in
lemma lifts [Cal.ZoomTheory] (h : Sap S) : LiftsOn (field S) Mer.thin :=
  h.patch.lifts.linear (drag transfer)

variable [ArcTheory] [Forecast.Ready] [Radii.Spec] [RawFamily]
  [Silver] [Concord] [KerrK.Theory]

lemma sample_near (h : Sap S) (hp : 0 < q) (hq : q ≤ 0.999 * hVal) (hx : Price q x) :
    Price q (dataAt (sample (body S)) x - mark iso) := by
  have k := (hx.high hp).shadows
  obtain ⟨_, _, d⟩ := Mer.PatchTheory.depth k
  exact (data_sub (h.germ k) ⟨_, KerrData.hol k⟩ (h.precise k d).toOne (by price [hq]) hq)
    |>.sub_trans (KerrData.local_data hp hq hx)

lemma near (h : Sap S) (hp : 0 < q) (hq : q ≤ 0.999 * hVal) (hx : Price q x) :
    Price q (dataAt (field S) x - origin) := by
  refine (data_push (h.germ (hx.high hp).shadows) (h.sample_near hp hq hx)).sub_trans ?_
  have d : Price q (tickMetric - η) := Frame.close.mono (by price [hq])
  refine ⟨d, price_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
  · change Price q (_ • tickMetric - _ • η)
    rw [← smul_sub]; zprice [d]
  · exact Price.zero.sub Price.zero

end Sap

/-! ## Vacuum and glider on the clear region -/

namespace Fuel

open EE.Spot

variable {X : KV 4}

omit [Atlas.Geometry] [AxK.Theory] [LightTheory] in
lemma outside (h : Fuel S) (hx : X ∈ sky) : S X = 0 ∧ Hidden.H X = 0 :=
  ⟨by_contra fun f => hx.2 mem_disc_self (h.gem.disk_s f),
   by_contra fun f => hx.2 mem_disc_self (h.gem.disk_h f)⟩

omit [Atlas.Geometry] [AxK.Theory] in
lemma gauge (h : Fuel S) :
    Set.EqOn (DeT.w (body S) Mer.refG) Hidden.H kBelt := by
  intro X hx
  exact eq_of_price (fun _ => (LightTheory.gauge h.gem.light
    (by change KY _ _ (divDen (ice S Hidden.H) _); rw [h.gem.conserved]; exact .zero)).bound _ hx)

variable [SlideTheory] [Cal.ZoomTheory]

omit [Atlas.Geometry] in
lemma shines (h : Fuel S) : Shines (body S) DVal sky where
  open_disc := sky_open
  metric hx := h.sap.sol.metric _ hx.1
  lifts := h.sap.sol.lifts.mono (fun _ hx => hx.1)
  toric hx := h.sap.sol.toric _ hx.1
  hol hx := SlideTheory.hol h.gem.light (by price []) hx.1 (.inl (by zprice []))
    ((Hol.const 0).congr (fun _ hy => (h.outside (sky_open hx hy)).1.symm))
    ((Hol.const 0).congr (fun _ hy => (h.outside (sky_open hx hy)).2.symm))
  vacuum hx := by
    have g := (density_iff (h.sap.sol.metric _ hx.1) _).mp
      ((density_recovered h.sap.sol.solves h.gauge hx.1).trans (h.outside hx).1)
    rwa [zero_smul] at g

lemma hol_clean (h : Fuel S) (hx : x ∈ Mer.thin) (xs : Mer.point x ∈ sky) :
    Hol (field S) (disc DVal x) :=
  profile_hol (sample_hol (by price []) hx (h.shines.hol xs))

local notation "B" => Belt.base Lane.main

variable [Loop.Layout]

lemma ship (h : Fuel S) : Ship .main (body S) where
  symmetries :=
    ⟨fun hx => (h.shines.metric (Horizon.area hx)).isSymm,
     fun hx => h.shines.toric (Horizon.area hx),
     fun hx => h.sap.sol.rev _ (Horizon.area hx).1⟩
  vacuum hx := h.shines.vacuum (Horizon.area hx)
  cart :=
    ⟨h.shines.lifts.mono (fun _ => Horizon.area),
     fun _ hx => (h.shines.hol (Horizon.area hx)).mono (disc_anti (by price []))⟩

variable [Mer.PatchTheory] [ArcTheory]

lemma weld (h : Fuel S) : Weld .main (body S) (s 280) := by
  have t : Set.MapsTo (B).x (B).box Mer.thin := by
    rintro _ ⟨_, _, m⟩
    exact ((Horizon.x_price _ m.limited.price).high (by price [])).shadows
  have f : Hol (B).x Set.univ := (Hol.const _).add ((Hol.const _).smul Hol.id)
  rw [Weld, funext (Frame.met_eq _ _)]
  refine ⟨h.sap.lifts.comp (f.lifts_univ.mono (Set.subset_univ _)) t, fun z hz => ?_⟩
  apply (h.hol_clean (t hz) (Horizon.area ⟨z, hz, _, _, point_eq _ z⟩)).comp
    (f.mono (Set.subset_univ _))
  intro y hy
  rw [mem_disc, Belt.x, Belt.x, add_sub_add_left_eq_sub, ← smul_sub]
  zprice [hy, Horizon.len Lane.main]

lemma adjusted [Forecast.Ready] (h : Fuel S) : Room.OK S :=
  ⟨h.ship, h.weld, fun hx => (h.sap.fresh.bound _ (Horizon.area hx).1).mono (by price [])⟩

end Fuel
end

/-!
# Circularity and vertical transport

On a vertical column cleared by layout, use the orbit geometry.
Here we pass the metric and the twist to the coordinates of
`Flat`; thus we can do the transport and meet the hypotheses
at the two metric samples fed to each equatorial job.

At the end we collect sufficient conditions for the `Flute`
hypotheses on a probe family.
-/

section

open Glide Stage T.Round ZoomCalc Ell
open Det.Flat ZoomCalc.Flat Ell.Orbit Cal EE.Spot Matrix
open Round.Frame

variable [Request] [Design] [Block]

namespace Beacon

def map (y : KV 4) := Atlas.chart (transfer *ᵥ y)

lemma bottom (y : KV 4) : bot2 (transfer *ᵥ y) = bot2 y := by
  rw [transfer, diag2_mulVec, bot2_stack2, one_mulVec]

lemma shell_det : shell.det ≠ 0 := by
  rw [shell, det_diagonal, Fin.prod_univ_two, vec2_zero, vec2_one]
  exact mul_ne_zero ((map_ne_zero K.real).mpr (by positivity)) (by norm_num)

lemma transfer_det : transfer.det ≠ 0 := by
  rw [transfer, ← panel_diag, panel_det, det_one, mul_one, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero Atlas.frame_det_unit.ne_zero) shell_det

lemma angular (q : KV 4) (i : Fin 2) :
    AxK.polarJac q *ᵥ generators i q = killing i (AxK.polar q) := by
  ext j
  rw [generators, mulVec_single]
  rw [MulOpposite.op_one, one_smul]
  fin_cases i
  · fin_cases j <;> rfl
  · fin_cases j
    · rfl
    · change -(q 2) * _ * _ = -(_ * (_ * _)); rw [neg_mul, neg_mul, mul_assoc]
    · exact mul_assoc _ _ _
    · rfl

lemma panel_turn (y : KV 4) (A : KMat 2 2) (i : Fin 2) :
    diag2 shell A *ᵥ generators i y = (shell i i) • generators i y := by
  rw [generators, mulVec_single, MulOpposite.op_one, one_smul]
  ext j; rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split
  · subst j; rw [mul_one]; fin_cases i <;> rfl
  · rw [mul_zero]
    fin_cases i <;> fin_cases j <;> first|rfl|exact absurd rfl ‹_›

variable [Atlas.Geometry] {y : KV 4}
open Atlas.Geometry

omit [Atlas.Geometry] in
lemma on (h : bot2 y ∈ Mer.thin) : transfer *ᵥ y ∈ Atlas.domain :=
  show bot2 _ ∈ Mer.thin from by rwa [bottom]

variable [ArcTheory]

lemma jacobian (h : bot2 y ∈ Mer.thin) :
    Jac map y = Atlas.chartJac (transfer *ᵥ y) * transfer := by
  apply Flat.jac_eq
  intro v
  rw [← mulVec_mulVec, ← (chart_hasDifZ (on h) (transfer *ᵥ v)).difZ]
  exact (HasDifZ.id.linear transfer.toLin').comp ⟨_, chart_hol (on h)⟩

lemma pushes (h : bot2 y ∈ Mer.thin) (i) :
    Jac map y *ᵥ generators i y = ∑ j, shell i j • killing j (map y) := by
  rw [jacobian h, Atlas.chartJac, Atlas.polarJac, mul_assoc]
  conv_lhs =>
    lhs
    rhs
    rw [transfer, diag2_mul, ← mul_assoc, mul_nonsing_inv _ Atlas.frame_det_unit, one_mul]
  rw [← mulVec_mulVec, panel_turn, mulVec_smul]
  rw [Finset.sum_eq_single i]
  · exact congrArg (shell i i • ·) (angular _ i)
  · intro j _ h
    rw [shell, diagonal_apply_ne _ (Ne.symm h), zero_smul]
  · simp

omit [Atlas.Geometry] in
lemma eventually_base {r : ℝ} : ∀ᶠ z in hood y, bot2 z ∈ disc r (bot2 y) := by
  rw [hood_zoom]
  exact hol_bot.contAtZ.tendsto.eventually (disc_mem_nhdsZ _)

lemma chart (h : bot2 y ∈ Mer.thin) : IsChartAt map y :=
  ⟨niceV_zoom.mpr ((show HolAt Atlas.chart _ from ⟨_, chart_hol (on h)⟩).comp
    ⟨0, (Hol.const _).mulVecZ .id⟩), by
    rw [jacobian h, det_mul]
    exact mul_ne_zero (chartJac_det_exact (on h)).ne_zero transfer_det⟩

variable [Mer.PatchTheory] {g : KFieldM}

lemma formula (h : bot2 y ∈ Mer.thin) (m : Mer.ToricM g) :
    station (Page.profile g) y = EE.Spot.pull map g y := by
  have d := on h
  have e := Mer.PatchTheory.codecG.back m (chart_maps d)
  rw [Mer.injectG, Set.indicator_of_mem (chart_maps d), jacAt_chart d, project_chart d, bottom] at e
  have k := isUnit_iff_ne_zero.mpr (chartJac_det_exact d).ne_zero
  rw [EE.Spot.pull, jac_self, jacobian h, EE.pull, map, ← e]
  change _ = drag _ (drag _ _)
  rw [drag_drag, ← mul_assoc, nonsing_inv_mul _ k, one_mul]
  rfl

variable [ZoomTheory] [AxisTwistTheory] [OrbitTheory] [EE.Theory]

lemma transferFacts (h : bot2 y ∈ Mer.thin) (m : Mer.ToricM g)
    (j : IsMetricAt g (map y)) (v : ricci g (map y) = 0) (z : Orbit.Z g (map y) = 0) :
    IsMetricAt (station (Page.profile g)) y ∧
      ricci (station (Page.profile g)) y = 0 ∧
      twist (station (Page.profile g)) generators y = 0 := by
  have d := chart h
  have q : EE.Spot.pull map g =ᶠ[hood y] station (Page.profile g) :=
    eventually_base.mono (fun _ hz => (formula (thin_open h hz) m).symm)
  have p := j.pull d
  have r := p.congr q
  refine ⟨r, ?_, ?_⟩
  · rw [ricci, ← hood_self q, ← dm_congr p.nice q, ← ddm_congr p.nice q, ← ricci,
      d.ricci_pull j, EE.Spot.pull, v, EE.pull, mul_zero, zero_mul]
  · have c : Correspond (station (Page.profile g)) generators g killing map y := by
      refine ⟨1, shell, one_ne_zero, shell_det, ?_⟩
      filter_upwards [q, eventually_base (r := 0)] with z e t
      rw [← e, EE.Spot.pull, jac_self, one_smul]
      exact ⟨rfl, pushes (thin_open h t)⟩
    exact ((OrbitTheory.laws K).covariant d.nice d.det_ne r j
      (fun _ => niceV_zoom.mpr ⟨0, .const _⟩) (fun _ => AxisTwistTheory.nice _ _) c).mpr z

end Beacon

lemma static_station (E : Profile) (y : KV 4) (i : Fin 2) :
    dm (station E) y (fib i) = 0 := by
  ext j k
  rw [dm_apply]
  refine ((HasDifZ.const (x := y) (v := 0) (station E y j k)).congr_line ?_).difZ
  refine Filter.Eventually.of_forall fun t => ?_
  have f : bot2 (y + t • Pi.single (fib i) 1) = bot2 y := by
    refine ext2 ?_ ?_
    · change y 2 + t * _ = y 2; fin_cases i <;> simp [fib]
    · change y 3 + t * _ = y 3; fin_cases i <;> simp [fib]
  unfold station; rw [f]

lemma turn_drag (G : Ten K) :
    drag transfer (Mer.switch G) = Mer.switch (drag transfer G) := by
  have s (A : Ten K) : Mer.switch A = drag Mer.flipMat A := by
    rw [drag_apply, Mer.switch, Mer.flipMat, diagonal_transpose]
  have d : Mer.flipMat = diag2 (diagonal (vec2 (-1) (-1))) reflect := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have a : diagonal (vec2 (-1 : K) (-1)) = -(1 : KMat 2 2) := by
    rw [← diagonal_one, diagonal_neg]; exact congrArg _ (ext2 rfl rfl)
  rw [s, s, drag_drag, drag_drag, d, a, transfer, diag2_mul, diag2_mul, neg_mul, mul_neg]
  simp only [one_mul, mul_one]

lemma data_lifts [ArcTheory] [TransferTheory] [FilterTheory]
    {r : ℝ} {U : Set (KV 2)} {E : Profile} (l : LiftsOn E U)
    (h : ∀ x ∈ U, disc r x ⊆ U ∧ Hol E (disc r x)) :
    LiftsOn (dataAt E) U := by
  unfold dataAt
  refine l.pair (.pi fun i => ?_)
  have d : LiftsOn (fun x : KV 2 => (x, (Pi.single i 1 : KV 2))) U := .pair .id (.const _)
  have g := (l.difZ_local h).comp d (fun _ hx => ⟨hx, Set.mem_univ _⟩)
  exact g

end

section

open Glide Stage T.Round ZoomCalc Ell Bridge EE.Spot
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

open Cal Ell.Orbit
open Det.Flat ZoomCalc.Flat

namespace Fuel

variable [Loop.Layout] [Atlas.Geometry] [LightTheory] [SlideTheory]
  [AxK.Theory] [ZoomTheory] [Mer.PatchTheory] [AxisTwistTheory]
  [EE.Theory] [OrbitTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] {S : KFieldM} {y : KV 4}

lemma beacon (f : Fuel S) (h : bot2 y ∈ pillar) (n : Flat.Near (field S) (bot2 y)) :
    let g := station (field S)
    Placed g y ∧ ricci g y = 0 ∧ Circular g y := by
  have c : crown (Beacon.map y) ⊆ sky := pillar_crown (by rwa [Beacon.bottom])
  have s := f.shines
  have u := c (show Beacon.map y ∈ _ from ⟨rfl, le_rfl⟩)
  have r := Beacon.transferFacts h.1 (g := body S) (fun _ hx => f.sap.sol.toric _ (tube_belt hx))
    (s.metric u) (s.vacuum u) (s.circular c)
  have a : Placed (station (field S)) y :=
    ⟨⟨r.1, Filter.Eventually.of_forall (static_station _)⟩,
      gram_neg n.fst, base_pos n.fst, base_one_pos n.fst⟩
  exact ⟨a, r.2.1, a.facts.twist_iff.mp r.2.2⟩

lemma pillar_pure (f : Fuel S) {x} (h : x ∈ pillar) (n : Flat.Near (field S) x) :
    Flat.Pure (field S) x where
  toNear := n
  metr y e := (f.beacon (e.symm ▸ h) (e.symm ▸ n)).1
  vacuum y e := (f.beacon (e.symm ▸ h) (e.symm ▸ n)).2.1
  circular y e := by
    subst x
    have t := n.eventually
    rw [← hood_zoom] at t
    filter_upwards [t, Beacon.eventually_base (r := DVal)] with z a b
    exact (f.beacon (pillar_open h b) a).2.2

variable [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord] [KerrK.Theory]

lemma clean (f : Fuel S) {x} (h : x ∈ pillar) (px : Price (0.1 * hVal) x) :
    Flat.Pure (field S) x :=
  f.pillar_pure h
    ⟨(f.sap.near (by price []) (by price []) px).high (by price []),
     ⟨_, f.hol_clean h.1 (pillar_point h)⟩⟩

lemma booth (f : Fuel S) {p} (a : Anchor p) : Booth (field S) (eqt p) DVal roundness where
  pos := by price []
  hol := f.hol_clean a.post.1 (pillar_point a.post)
  pure _ hx := f.clean (pillar_open a.post hx) (by zprice [hx, a.price])
  near _ hx := f.sap.near (by price []) (by price []) (by zprice [hx, a.price])
  level := rfl
  reflection {y} hy := by
    change drag Round.Frame.transfer (sample _ (turn y)) = _
    rw [turn_eq, f.sap.patch.rev y (pillar_open a.post hy).1, turn_drag]
    rfl

end Fuel

/-! ## Transport up the pillar -/

variable {S S' : KFieldM} {p : K} {σ : ℝ}

/-- Vertical reach. -/
abbrev heightVal : ℝ := 0.1 * hVal
abbrev altitude := mon heightVal
abbrev trip := Set.Icc 0 altitude

namespace Trip
variable {t : K}

omit [Forecast] [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden] in
lemma goes [Loop.Layout] (a : Anchor p) (ht : t ∈ trip) :
    vec2 p t ∈ pillar ∧ Price heightVal (vec2 p t) := by
  have c : Price heightVal (vec2 p t) :=
    price_pi_iff.mpr (Fin.forall_fin_two.mpr
      ⟨(a.price.apply 0).mono (by price []), (Price.mon _).of_le ht.1 ht.2⟩)
  exact ⟨pillar_line a.post ((c.high (by price [])).shadows) rfl, c⟩

end Trip

variable [Loop.Layout] [Atlas.Geometry] [LightTheory] [SlideTheory]
  [AxK.Theory] [ZoomTheory] [Mer.PatchTheory]

variable [ArcTheory]

variable [TransferTheory] [FilterTheory]

lemma Fuel.meter (f : Fuel S) (a : Anchor p) :
    LiftsOn (fun t => dataAt (field S) (vec2 p t)) trip := by
  have l := f.sap.lifts.mono (show pillar ⊆ Mer.thin from fun _ hx => hx.1)
  have k := data_lifts l (fun _ hx =>
    ⟨pillar_open hx, f.hol_clean hx.1 (pillar_point hx)⟩)
  have m : LiftsOn (vec2 p) trip :=
    LiftsOn.pi (Fin.forall_fin_two.mpr ⟨LiftsOn.const p, LiftsOn.id⟩)
  exact k.comp m (fun _ ht => (Trip.goes a ht).1)

variable [AxisTwistTheory] [EE.Theory] [OrbitTheory] [IntegrationTheory] [ElemTheory]
  [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord] [KerrK.Theory]

lemma Fuel.quiet (f : Fuel S) (g : Fuel S') (a : Anchor p)
    (hi : 3 * hVal < σ) {m}
    (k : Soft.Response σ m (sample (body S' - body S))) :
    Price (σ + 0.01 * hVal) (Flat.scale (field S') (eqt p) - Flat.scale (field S) (eqt p)) := by
  have path {T} (b : Fuel T) := fun t (ht : t ∈ trip) =>
    b.clean (Trip.goes a ht).1 (Trip.goes a ht).2
  rw [show σ + 0.01 * hVal = σ - 0.09 * hVal + heightVal by unfold heightVal; ring]
  refine vertical (mon_pos _) (.mon _) (path f) (path g) (f.meter a) (g.meter a) ?_ ?_
  · intro t ht
    obtain ⟨⟨x, _⟩, price⟩ := Trip.goes a ht
    obtain ⟨q, _, d⟩ := Mer.PatchTheory.depth x
    have lo : heightVal ≤ q := d.2.2.elim (fun l => by zprice [price, l]) (fun e => by price [e])
    have nq := d.2.1
    have pc : Price (q - 0.001 * hVal) (vec2 p t) := d.1.mono (by price [])
    exact ⟨_, by price [lo], by price [hi, nq], f.sap.near (by price [lo]) (by price [nq]) pc,
      data_delta (g.sap.germ x) (f.sap.germ x) (k.bound _ x q d) (by price [lo]) (by price [])⟩
  · obtain ⟨⟨x, _⟩, price⟩ := Trip.goes a (show altitude ∈ trip from ⟨(mon_pos _).le, le_rfl⟩)
    have d : Mer.Depth (vec2 p altitude) heightVal :=
      ⟨price, by price [], .inl (fun h => (show Low _ altitude by zprice []) (h.apply 1))⟩
    exact data_delta (g.sap.germ x) (f.sap.germ x)
      (k.outer _ x heightVal d (by price [])) (by price []) (by price [])

end

/-! ## Price of a correction; sufficient probe conditions -/

open Glide Stage T.Round ZoomCalc Ell Bridge EE.Spot
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

variable {B : KFieldM} {p σ : ℝ}

/-- A dashboard for trial components. -/
structure Ash (p : ℝ) (B : KFieldM) : Prop where
  source : KSourceM blur B
  support : Function.support B ⊆ pit
  price : Price p B

abbrev orePrice (σ : ℝ) := σ - 2.001 * hVal
abbrev slagPrice (σ : ℝ) := σ - 1.6 * hVal

/-- Density used for the probe. -/
def shard {n} (a : Grid n) (σ : ℝ) (z : Keys n) : KFieldM :=
  Mer.injectS (mon σ • a.comb z)

open Det.Flat ZoomCalc.Flat

/-- Ability to excite the probes; a last interface here to reach `Trim`. -/
structure Spark : Prop where
  excite {n S} {σ : ℝ} : Fuel S → s 574 ≤ σ → ∀ a : Grid n, Buried a →
    ∃ g : Keys n → KFieldM,
      g 0 = S ∧
      (∀ X, Hol (fun z => g z X) (keys n)) ∧
      ∀ z ∈ keys n, Fuel (g z) ∧ Price (orePrice σ) (g z - S) ∧
        Ash (slagPrice σ) (g z - S - shard a σ z)

namespace Ash

/-- Shadow on the meridian. -/
def dust (B : KFieldM) := Mer.thin.indicator (Mer.pullS B)

variable [Loop.Layout] [Atlas.Geometry]

lemma dust_support (h : Ash p B) {x} (u : dust B x ≠ 0) : Price DVal x := by
  by_cases m : x ∈ Mer.thin
  · have c : Mer.point x ∈ pit := h.support (fun g => u (by simp [dust, m, Mer.pullS, g]))
    exact (meet m).2 ▸ Horizon.pit_near c
  · simp [dust, m] at u

variable [Mer.PatchTheory]

omit [Loop.Layout] in
lemma dust_price (h : Ash p B) : Price p (dust B) := by
  intro x
  by_cases m : x ∈ Mer.thin
  · rw [dust, Set.indicator_of_mem m]
    have c := (Mer.PatchTheory.codecS.bound (fun _ _ => h.source.toric _) (meet m).1).mpr
      (h.price _)
    rwa [(meet m).2] at c
  · simp [dust, m]

lemma dust_lifts (h : Ash p B) : Lifts (dust B) := by
  have t : LiftsOn (dust B) Mer.thin :=
    (Mer.PatchTheory.patchS (by price []) h.source).lifts.congr
      (fun _ hx => (Set.indicator_of_mem hx _).symm)
  refine LiftsOn.glue₂ (.high .id 0) (.not_price .id DVal) (fun _ _ => by zprice [])
    (t.mono (fun _ hx => High.shadows hx.2)) ?_
  exact (LiftsOn.const 0).congr (fun _ hx =>
    (not_ne_iff.mp (mt h.dust_support hx.2)).symm)

variable [IntegrationTheory] [Soft.LogTheory]

lemma gain (h : Ash p B) : Soft.Pot.Gain (dust B) (p + 2 * DVal) (p + DVal) :=
  (Soft.pot_laws (integrableZ_volumeZ.mpr ⟨h.dust_lifts, _, fun _ => h.dust_support⟩)).ball
    h.dust_price (c := 0) (fun _ u => by rw [sub_zero]; exact h.dust_support u)

end Ash

open Soft

variable {n : ℕ} {a : Grid n} {z : Keys n} {S S' : KFieldM}
variable [Loop.Layout] [Atlas.Geometry] [Mer.PatchTheory] [IntegrationTheory]
  [LogTheory] [GenericAPI.BoundTheory]

lemma dipole (f : Fuel S) (g : Fuel S') (hz : Price 0 z)
    (e : Ash (slagPrice σ) (S' - S - shard a σ z)) :
    Dipole σ (S' - S) (mon σ • a.comb z + Ash.dust (S' - S - shard a σ z)) where
  support := by
    intro X hx
    have t : X ∈ pit := by
      by_contra u
      exact hx (by rw [Pi.sub_apply, show S' X = 0 from by_contra (fun h => u (g.sap.support h)),
        show S X = 0 from by_contra (fun h => u (f.sap.support h)), sub_self])
    exact (Mer.PatchTheory.project_cone (Horizon.pit_tube t)).mp
      ((Horizon.pit_near t).high (by price []))
  chart := by
    intro x hx
    rw [Pi.add_apply, Ash.dust, Set.indicator_of_mem hx,
      ← Mer.PatchTheory.codecS.round (mon σ • a.comb z) hx]
    simp only [shard, Mer.pullS, Pi.sub_apply, mul_sub, sub_mul, smul_sub]
    exact (add_sub_cancel ..).symm
  ball {x} u := by
    by_cases k : a.comb z x = 0
    · rw [Pi.add_apply, Pi.smul_apply, k, smul_zero, zero_add] at u
      exact (e.dust_support u).mono (by price [])
    · exact (a.inside k).mono (by price [])
  price := fun x =>
    (((Price.mon σ).smul (a.cheap hz x)).mono (by price [])).add
      ((e.dust_price x).mono (by price []))
  cancellation := by
    simp only [Pi.add_apply, Pi.smul_apply, integralZ_add, integralZ_smul, a.mass, smul_zero, zero_add]
    exact e.gain.mass.mono (by price [])

variable [ArcTheory] {t : K}

lemma follows
    (e : Ash (slagPrice σ) B) (hz : Price 0 z)
    (k : Response σ (mon σ • a.comb z + Ash.dust B) (sample (body S' - body S)))
    (ht : t ∈ delta) :
    Price (σ + tone) (field S' (a.focus t) - field S (a.focus t)
      - mon σ • play (a.wave z t)) := by
  let x := a.focus t
  have hx := ((a.price_focus (show High _ _ from ht).price).high (by price [])).shadows
  have m := k.model _ hx
  change Price _ (_ + dualMap (pot (fun y => mon σ • a.comb z y + Ash.dust B y) x)) at m
  rw [pot_add, pot_smul, map_add, map_smul, ← add_assoc, dualMap_apply, dualMap_apply] at m
  have v : Price (σ + tone)
      (sample (body S' - body S) x + mon σ • dual (pot (a.comb z) x)) := by
    simpa only [add_sub_cancel_right] using (m.mono (show (σ + tone) ≤ _ by price [])).sub
      ((dual_price (e.gain.value x)).mono (by price []))
  have r := v.add ((Price.mon σ).smul (a.potential hz (show High _ _ from ht)))
  rw [sample_sub, Pi.sub_apply, smul_sub, smul_neg, ← add_sub_assoc, add_neg_cancel_right] at r
  have u := drag_price Frame.transfer_price r
  rw [map_sub, map_sub, map_smul] at u
  exact u

variable [LightTheory] [SlideTheory] [AxK.Theory] [Cal.ZoomTheory]
  [AxisTwistTheory] [EE.Theory] [OrbitTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [Forecast.Ready] [Radii.Spec] [RawFamily] [Silver] [Concord] [KerrK.Theory]
  [World]

lemma flute {g : Keys n → KFieldM} (h : Anchor a.p) (hi : s 574 ≤ σ)
    (f : ∀ z ∈ keys n, Fuel (g z))
    (arc : ∀ X, Hol (fun z => g z X) (keys n))
    (e : ∀ z ∈ keys n, Ash (slagPrice σ) (g z - g 0 - shard a σ z)) :
    Flute a (fun z => field (g z)) σ := by
  have jp {z} (hz : z ∈ keys n) : Price 0 z := by simpa using (mem_disc.mp hz).price
  have o := f _ mem_disc_self
  have k {z} (hz : z ∈ keys n) :=
    World.dipole o.gem.light (f z hz).gem.light (by price [hi])
      (dipole o (f z hz) (jp hz) (e z hz)) o.sap.close
  refine ⟨by price [hi], fun hz => (f _ hz).booth h, ?_,
    fun hz => follows (e _ hz) (jp hz) (k hz),
    fun hz => o.quiet (f _ hz) h (by price [hi]) (k hz)⟩
  refine hol_prod (fun _ hz => ((f _ hz).booth h).hol) ?_
  intro x hx c y z
  have u := LightTheory.arc (fun t ht => (f _ (z ht)).gem.light) (.const _)
    (fun X => arc X y z) (fun _ => .const _)
    _ (tube_belt (meet (pillar_open h.post hx).1).1)
  exact (u.linear (drag (Mer.jac x))).linear (drag Frame.transfer)

variable [GenericTheory] [Belt.Geometry]

theorem Spark.locker (k : Spark) : Locker where
  adjusted := Fuel.adjusted
  nudge {S p} f hp j σ hi _ := by
    let r := spot S p j 0
    have d : spot S p j = eqt r := ext2 rfl (Room.equator f.adjusted hp j)
    have h : Anchor r := by
      rw [Anchor, ← d, spot, Page.post, Horizon.zx]
      exact (Room.kit f.adjusted).position.box _
        (central (Room.kit f.adjusted).regular (Room.pitch S hp))
    obtain ⟨a, e, u⟩ := h.grid (s 210)
    rw [← e] at h d
    obtain ⟨g, b, m, w⟩ := k.excite f hi a u
    refine ⟨a, g, b, fun z hz => (w z hz).1, ?_, d,
      flute h hi (fun z hz => (w z hz).1) m (fun z hz => by rw [b]; exact (w z hz).2.2)⟩
    intro z hz X hx
    obtain ⟨v, t, _⟩ := w z hz
    exact (v.sap.delta f.sap (KY.of_price (mon_pos _) (by zprice [])
      (fun X _ => (t X).mono (by price [hi])))).bound _ (Horizon.area hx).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
