module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardPortrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade

/-!
# Through ruling strips

Checking TT transport in the hard/mask windows. As in bchirp the
averaged primitive uses transport on a ruling. Here the algorithm
just uses the ruling, not a clock-translated lift. Instead we
estimate errors and rely on contraction to account for the small
terms. With phase stripped, transverse variation makes a negligible
contribution to boosted transport even when this variation includes
changes in the mask. In this section estimates use ordinary strip
widths; for geometry (the connection) our wide porch estimates
already give the gains.

We also check that these arguments apply after localization in the
unboosted spacetime. For readings along the ruling we need the domain
to include the effective hinge samples.

Finally we check the conditions on the background.
Through the window a near-nominal spacetime metric matches
the window model. For nominal/model estimates we can use Hol
on wide bays. On top of this we transfer a two-jet tolerance
(weather) by the chain rule.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

section

open ZoomCalc DSL Axis PoseChart
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

/-! ## Rail moves -/

theorem read_or_eq {ct : K} {e z a} (hf : p.stave.Through ct e z a)
    {t} (ht : (p.wing e).Pass a.1 a.2 t) :
    t = a.2 ∨ p.Read ct ((p.wing e).hit z a) ((p.wing e).hit z (a.1,t)) :=
  ht.imp_right fun hm => ⟨e, z, a, t, rfl, rfl, hf, hm⟩

namespace Aim.Job

variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

variable {ct : K} {y : K4}

theorem curve_hit (t) :
    (W).chart (slide y t) = (p.wing a.e).hit (a.move p y).z ((a.move p y).l,t) := by
  rw [window_chart, move_slide]; rfl

theorem curve_taper (t) :
    (W).taper (slide y t) = KC.ofK ((p.wing a.e).fringe ((a.move p y).l,t)) := by
  change KC.ofK ((p.wing _).fringe (a.move p (slide y t)).a) = _
  rw [move_slide]
  rfl

variable (H : a.Job k r p)
include H

theorem through (ht : IntK (ct - p.clkT a.e a.q)) (hy : y ∈ (W).S) :
    p.stave.Through ct a.e (a.move p y).z (a.move p y).a :=
  ⟨H.move_face (mem_yard hy), show IntK (ct - p.clkT a.e (a.move p y)) by rwa [clkT_move]⟩

theorem lined (hy : y ∈ (W).S) :
    (p.wing a.e).Lined (a.move p y).l ((C).rail a.pin y) :=
  ⟨rfl, (H.porch.endpt hy _ false).2, (H.porch.endpt hy _ true).2⟩

variable {U : Set K4}
local notation "D" => Window.S W ∩ Window.chart W ⁻¹' U

theorem closed [Stave.ShadeTheory] [RingTheory] (ht : IntK (ct - p.clkT a.e a.q))
    (hu : ∀ x z, p.Read ct x z → x ∈ U → z ∈ U) :
    (W).Closed D := by
  intro _ y hy _ hr
  obtain rfl := rail_eq hr
  intro t hs
  have hg := H.rail hy.1
  have hf := H.through ht hy.1
  have hc := Stave.ShadeTheory.channel (H.api.rich.pen a.e) hf.gated.shine_pos
  refine ⟨hg.maps (hg.samples_subset hs), ?_⟩
  rcases read_or_eq hf (RingTheory.samples_pass hc (H.lined hy.1) _ hs) with he | he
  · change (W).chart (slide y t) ∈ U
    rw [show t = y 3 from he, slide_self]
    exact hy.2
  · change (W).chart (slide y t) ∈ U
    rw [curve_hit]
    exact hu _ _ he hy.2

/-! ## Cleanness -/

/- Untrimmed taper along the curve in the clean case. -/

variable [ArcTheory]

open SlotAperture in
theorem clean_fringe (hy : y ∈ (W).S) (hc : p.Clean ((W).chart y)) :
    NearZ (y 3) {t | (p.wing a.e).fringe ((a.move p y).l,t) = 1} := by
  have h₀ : ShadeLE (2/5) ((p.wing a.e).canvas ((a.move p y).l,y 3)) :=
    ShadeLE.of_le (hc _ _ _ rfl (H.move_face (mem_yard hy)))
  have hh : HolAt (p.wing a.e).canvas ((a.move p y).l,y 3) :=
    ⟨_, (H.api.rich.pen a.e).smooth.canvas.hol _⟩
  obtain ⟨b, hb⟩ := (hh.comp ((HolAt.const _).pair HolAt.id)).contAtZ 0
  refine ⟨b, fun _ ht => Wing.fringe_eq_one ?_⟩
  exact ((h₀.of_high_right (hb ht)).gt (Stave.Bright.milli (by norm_num))).le

theorem clean_curve (hy : y ∈ (W).S) (hc : p.Clean ((W).chart y)) :
    NearZ (y 3) {t | (W).taper (slide y t) = 1} :=
  (H.clean_fringe hy hc).mono (fun t ht => (curve_taper t).trans (by
    exact (congrArg KC.ofK ht).trans KC.ofK_one))

theorem clean_taper (hy : y ∈ (W).S) (hc : p.Clean ((W).chart y)) : (W).taper y = 1 := by
  rw [← slide_self y]
  exact (H.clean_curve hy hc).mem

theorem clean (hy : y ∈ (W).S) (hc : p.Clean ((W).chart y)) : (W).Clear y 0 where
  taper := H.clean_taper hy hc
  rest := by rw [(W).lin_rest.map_zero]; rfl
  socket _ he := (no_plug he).elim
  along _ _ hr := by
    obtain rfl := rail_eq hr
    rw [(W).lin_label.map_zero]
    exact ⟨H.clean_curve hy hc, HasDifZ.const 0⟩

/-! ## Width and localization -/

theorem high_chart {z} (hy : y ∈ (C).yard k) (hz : z ∈ disc (k.w 10) y) :
    (W).chart z ∈ disc (k.w 0) ((W).chart y) := by
  refine ((Porch.hol_disc H.chart_lacquer hy).high_sub_of_difZ (p := -k.w 5)
    ?_ hz mem_disc_self hz).mono (by penfee [])
  intro v hv u hu
  have ht := H.porch.disc_sub_yard hy hv
  change Price _ (difZ (C).hit v u)
  rw [H.porch.valid.dif_hit (H.porch.yard_sub ht)]
  exact ((H.porch.light_price H.porch.valid.jac ht).mulVec hu).mono (by simp)

omit [ArcTheory] in
theorem high_axis (hy : y ∈ (C).yard k) :
    (W).chart y ∈ disc (k.w 0) ((W).chart (axis (y 3))) :=
  (H.porch.valid.hit_near (H.porch.yard_sub hy)).high (by penfee [H.porch.deep])

variable (hu : ∀ x ∈ U, disc (k.w 0) x ⊆ U)
include hu

theorem wide_local : (W).Wide D :=
  fun _ hy _ hz => ⟨H.wide _ hy.1 hz,
    hu _ hy.2 (H.high_chart (mem_yard hy.1) (disc_anti (k.mono (by decide)) hz))⟩

theorem strip_local (hy : y ∈ D) :
    strip k (y 3) ⊆ D := by
  intro z hz
  have ht := H.strip_sub hy.1.2 hz
  refine ⟨ht, hu _ hy.2 ?_⟩
  refine High.sub_trans (H.high_axis (mem_yard ht)) (High.sub_trans
    (H.high_chart (y := axis (y 3)) ⟨?_, hy.1.2⟩ ?_)
    (High.sub_symm (H.high_axis (mem_yard hy.1))))
  · rw [trans_axis]; exact High.zero
  · refine high_pi_iff.mpr fun i => ?_
    simp only [Pi.sub_apply, axis, Pi.single_apply]
    split
    · exact High.mono hz.2 (k.mono (by decide))
    · rw [sub_self]; exact High.zero

omit hu

/-! ## Connection through the porch -/

open SW.Rosen

omit H in
theorem dv_eq {n : ℕ} {f : K4 → Fin n → KC} (hf : HolAt f y) (i) :
    EE.Spot.dv f y i = difZ f y (Pi.single i 1) := by
  funext j
  exact hf.difZ_apply j _

omit H in
theorem dm_eq {f : K4 → KM} (hf : HolAt f y) (i) :
    EE.Spot.dm f y i = difZ f y (Pi.single i 1) := by
  ext j l : 1
  exact (((hf.hasDifZ _).rowM j).apply l).difZ

private theorem dh_eq (hy : y ∈ (C).yard k) (i j) :
    EE.Spot.dm (fun z => (W).h z j) y i = difZ (W).h y (Pi.single i 1) j := by
  have hf := H.h.holAt hy
  rw [dm_eq (hf.apply j), hf.difZ_apply]

theorem conn [SW.Theory] (hv : a.f.secular) (hy : y ∈ (C).yard k) :
    Price (k.w 330000) ((W).conn y) := by
  rw [Window.conn]
  simp only [funext (dv_eq (H.hall.wave_p.holAt hy)), funext (dm_eq (H.m.holAt hy)), H.dh_eq hy]
  refine (price_conn
    (dg := fun i => difZ (W).m y (Pi.single i 1))
    (dp := fun i => difZ (W).p y (Pi.single i 1))
    (dh := fun i => difZ (W).h y (Pi.single i 1))
    (dd := fun i => difZ (W).amp y (Pi.single i 1))
    ?_ (k.pos _).le (H.u.price hy) (H.hall.wave_p.price hy) (H.h.price hy)
    (H.amp.price hy) (H.amp_inv.price hy) ((H.b hv).price hy)
    (fun _ => H.porch.clear_trans H.m hy) (fun _ => H.porch.clear_trans H.hall.wave_p hy)
    (fun _ => H.porch.clear_trans H.h hy) (fun _ => H.porch.clear_trans H.amp hy)).mono (by penfee [])
  simp only [show Pi.single 3 1 = axis 1 from rfl, dif_slide_here,
    roll_m, roll_u, roll_p hv, roll_h, roll_amp, roll_slide, slide_end]
  exact (H.profile_at hy).conn_zero ..

section
omit [ArcTheory]

/-! ## Label along a strip -/

variable {f : K4 → KM}

omit H in
def StripM (w : Window) (k : Key) (f : K4 → KM) : Prop :=
  ∀ i j, StripSoft k w (fun x => f x i j)

omit H in
private theorem hol_strip {A R : Type} [Arcs A] [Reps A R] {g : K4 → A}
    (hg : (C).Lacquer k g) (hy : y ∈ (W).S) : Hol g (strip k (y 3)) :=
  (hg.hol hy.2).mono (strip_sub_bay ..)

theorem hol_Y (hs : StripM W k f) (hy : y ∈ (W).S) :
    Hol ((W).Y f) (strip k (y 3)) := by
  have he : Hol (fun z => ((W).e z)⁻¹ • f ((W).chart z)) (strip k (y 3)) :=
    fun _ ha hma => arc_matrix_iff.mpr fun i j => hs i j y hy ha hma
  have hh : (W).Y f = fun z => (W).scale •
      (((W).jac z)ᵀ * (((W).e z)⁻¹ • f ((W).chart z)) * (W).jac z) := by
    funext z
    rw [Window.Y, Window.metric, mul_smul_comm, smul_mul_assoc, smul_comm]
  rw [hh]
  zmove [he, hol_strip H.jac.toLacquer hy]
  all_goals intros; assumption

theorem hol_label (hs : StripM W k f) (hy : y ∈ (W).S) :
    Hol ((W).label f) (strip k (y 3)) := by
  unfold Window.label SW.readTT EE.pair EE.raise
  zmove [hol_strip H.u.toLacquer hy, hol_strip H.amp_inv.toLacquer hy,
    hol_strip H.h.toLacquer hy, H.hol_Y hs hy]
  all_goals intros; assumption

omit H in
theorem lifts_Y (hw : (W).Good) (hf : Lifts f) : LiftsOn ((W).Y f) (W).S := by
  unfold Window.Y Window.metric
  zmove [hw.lifts_inv_e, hw.jac.lifts, hw.chart.lifts, hf]
  zside

theorem lifts_label (hw : (W).Good) (hf : Lifts f) : LiftsOn ((W).label f) (W).S := by
  unfold Window.label SW.readTT EE.pair EE.raise
  zmove [(wet H.amp_inv).lifts, (wet H.h).lifts, (wet H.u).lifts, lifts_Y hw hf]

variable {b : ℝ}

theorem price_label (hy : y ∈ (W).S) (hw : Price b ((W).Y f y)) :
    Price (b - k.w 60) ((W).label f y) := by
  have hz := mem_yard hy
  have hh : Price 0 (EE.half : KC) := by
    simpa [EE.half] using exact_two.ofK.inv.price
  have hu := H.u.price hz
  have he : Price (b - 3 * k.w 50)
      (SW.readTT ((W).u y) ((W).h y) ((W).Y f y)) := by
    refine price_pi_iff.mpr fun j => ?_
    rw [SW.readTT, EE.raise, EE.pair]
    have hp := (hu.matMul ((H.h.price hz).apply j)).matMul hu
    refine (hh.mul (Price.sum (fun i _ => Price.sum fun l _ =>
      (hp.entry i l).mul (hw.entry i l)))).mono (by penfee [])
  exact ((H.amp_inv.price hz).smul he).mono (by penfee [])

theorem holAt_label (hs : StripM W k f) (hy : y ∈ (W).S) :
    HolAt ((W).label f) y :=
  (H.hol_label hs hy).atZ ⟨_, rate_strip hy⟩

end

/-! ## Comparison with ruling transport -/

variable {f : K4 → KM} {b : ℝ}
include hu

variable (hs : StripM (a.window k p) k f)
variable (hb : (a.window k p).Weight ((a.window k p).S ∩ (a.window k p).chart ⁻¹' U) b f)
include hs hb

theorem trans_label (hy : y ∈ D) {i : Fin 4} (hi : i ≠ 3) :
    Price (b + k.w 112000) (difZ ((W).label f) y (Pi.single i 1)) := by
  refine (trans_price («D» := strip k (y 3)) hy.1.1
    (fun _ hz he => ⟨hz, by rw [he]; exact mem_disc_self⟩)
    (H.hol_label hs hy.1) (fun _ hz => ?_) (p := b - k.w 60) hi).mono (by penfee [])
  have hd := H.strip_local hu hy hz
  exact H.price_label hd.1 (hb.main _ hd)

theorem tracks_price [SW.Theory] (hv : a.f.secular) (hy : y ∈ D) :
    Price (b + 10000 * (W).fee) (difZ ((W).label f) y (axis 1) - (W).drive f y) := by
  rw [Window.drive, funext (dv_eq (H.holAt_label hs hy.1)), Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 3), smul_smul, H.ray hv, one_smul,
    add_assoc]
  dsimp only
  rw [show Pi.single 3 1 = axis 1 from rfl, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hz := mem_yard hy.1
  apply Price.neg
  apply Price.add
  · refine Price.sum fun i hi => ?_
    have h1 := ((H.u.price hz).mulVec (H.hall.wave_p.price hz)).apply i
    have h2 := H.trans_label hu hs hb hy (Finset.mem_erase.mp hi).1
    exact (((H.b hv).price hz).smul (h1.smul h2)).mono (by rw [fee]; penfee [])
  · exact ((H.conn hv hz).mulVec (H.price_label hy.1 (hb.main _ hy))).mono
      (by rw [fee]; penfee [])

theorem tracks [SW.Theory] [TransferTheory] [FilterTheory]
    (hw : (W).Good) (hc : (W).Closed D) (hf : Lifts f) : (W).Tracks D b f where
  socket _ _ _ e := (no_plug e).elim
  along hv y hy _ e := by
    obtain rfl := rail_eq e
    have hr := H.rail hy.1
    refine ⟨fun t => difZ ((W).label f) (slide y t) (axis 1), ?_, ?_, ?_⟩
    · exact (lifts_dir (H.lifts_label hw hf) (fun _ hz =>
        ⟨hw.wide _ hz, (H.hol_label hs hz).mono (rate_strip hz)⟩) _).comp hr.curve hr.maps
    · exact fun t ht => (dif_slide y t).comp (H.holAt_label hs (hr.maps ht))
    · exact fun _ ht => H.tracks_price hu hs hb (sec hv) (hc hv y hy _ e ht)

end Aim.Job
end

open ZoomCalc PoseChart Filter Axis
open scoped Matrix

variable [Zoom]

/-! ## Two-jet bills -/

namespace Bills

def d {A : Type} [AddCommGroup A] [Module K A] [Prices A] (f : K4 → A)
    (i : Fin 4) (x : K4) : A :=
  difZ f x (Pi.single i 1)

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]

structure One (p : ℝ) (x : K4) (f : K4 → A) : Prop where
  hol : HolAt f x
  pay : Price p (f x)
  slope (i) : Price p (d f i x)

structure Two (p : ℝ) (x : K4) (f : K4 → A) : Prop where
  hol : HolAt f x
  pay : Price p (f x)
  slope (i) : One p x (d f i)

variable [Cart A] [ArcTheory]
variable {x : K4} {f g : K4 → A} {p q : ℝ}

omit [Cart A] [ArcTheory] in section

theorem One.mono (hf : One p x f) (h : q ≤ p) : One q x f where
  hol := hf.hol
  pay := hf.pay.mono h
  slope i := (hf.slope i).mono h

theorem Two.mono (hf : Two p x f) (h : q ≤ p) : Two q x f where
  hol := hf.hol
  pay := hf.pay.mono h
  slope i := (hf.slope i).mono h

theorem Two.one (hf : Two p x f) : One p x f :=
  ⟨hf.hol, hf.pay, fun i => (hf.slope i).pay⟩

end

omit [ArcTheory] in
theorem One.congr (hf : One p x f) (e : f =ᶠ[nhdsZ x] g) : One p x g where
  hol := hf.hol.congr e
  pay := ((show NearZ x {y | f y = g y} from e).mem : f x = g x) ▸ hf.pay
  slope i := by rw [d, ← difZ_congr e]; exact hf.slope i

theorem One.add (hf : One p x f) (hg : One p x g) :
    One p x (fun y => f y + g y) where
  hol := hf.hol.add hg.hol
  pay := hf.pay.add hg.pay
  slope i := by rw [d, hf.hol.difZ_add hg.hol]; exact (hf.slope i).add (hg.slope i)

theorem Two.add (hf : Two p x f) (hg : Two p x g) :
    Two p x (fun y => f y + g y) where
  hol := hf.hol.add hg.hol
  pay := hf.pay.add hg.pay
  slope i := ((hf.slope i).add (hg.slope i)).congr (by
    filter_upwards [hf.hol.eventually, hg.hol.eventually] with y h k
    exact (h.difZ_add k _).symm)

theorem One.sum {ι : Type} [Fintype ι] {f : K4 → ι → A}
    (hf : ∀ i, One p x (fun y => f y i)) :
    One p x (fun y => ∑ i, f y i) where
  hol := HolAt.sum fun i _ => (hf i).hol
  pay := Price.sum fun i _ => (hf i).pay
  slope j := by
    rw [d, HolAt.difZ_sum (fun i _ => (hf i).hol)]
    exact Price.sum fun i _ => (hf i).slope j

/-- Build a bill for a difference. -/
theorem Two.delta (hf : HolAt f x) (hg : HolAt g x) (h0 : Price p (f x - g x))
    (h1 : ∀ i, Price p (d f i x - d g i x))
    (h2 : ∀ i j, Price p (d (d f i) j x - d (d g i) j x)) :
    Two p x (f - g) where
  hol := hf.sub hg
  pay := h0
  slope i := by
    have h : HolAt (d f i) x := hf.holAt_difZ_const _
    have k : HolAt (d g i) x := hg.holAt_difZ_const _
    have ho : One p x (fun y => d f i y - d g i y) :=
      ⟨h.sub k, h1 i, fun j => by rw [d, h.difZ_sub k]; exact h2 i j⟩
    refine ho.congr ?_
    filter_upwards [hf.eventually, hg.eventually] with y hf hg
    exact (hf.difZ_sub hg _).symm

/-- Two-jet bill from a disc. -/
theorem Two.of_disc {b : ℝ} (hb : 0 ≤ b) (hf : Hol f (disc b x))
    (hp : ∀ y ∈ disc b x, Price p (f y)) :
    Two (p - b - b) x f where
  hol := ⟨_, hf⟩
  pay := (hp _ mem_disc_self).mono (by linarith)
  slope i := by
    have unit (j) : Price 0 (Pi.single j 1 : K4) := price_pi_iff.mpr fun l => by
      rw [Pi.single_apply]; split
      · exact Price.one
      · exact Price.zero
    have hd : Hol (d f i) (disc b x) := hf.hol_difZ_const (.disc ..) _
    have he : ∀ y ∈ disc b x, Price (p - b) (d f i y) := fun y hy => by
      simpa [d] using hf.price_difZ_disc hp hy (unit i)
    exact ⟨⟨_, hd⟩, (he _ mem_disc_self).mono (by linarith), fun j => by
      simpa [d] using hd.price_difZ_disc he mem_disc_self (unit j)⟩

theorem One.smul {c : K4 → K} (hc : One q x c) (hf : One p x f) :
    One (q+p) x (fun y => c y • f y) where
  hol := hc.hol.smul hf.hol
  pay := hc.pay.smul hf.pay
  slope i := by
    rw [d, hc.hol.difZ_smul hf.hol]
    exact ((hc.slope i).smul hf.pay).add (hc.pay.smul (hf.slope i))

/-! ### Change of variable -/

theorem expand (hf : HolAt f x) (v : K4) :
    difZ f x v = ∑ i, v i • d f i x := by
  simp only [d, ← hf.difZ_dir_smul, ← hf.difZ_dir_sum]
  congr
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

variable {c : K4 → K4} {b : ℝ}

theorem chain (hc : HolAt c x) (hf : HolAt f (c x)) (i) :
    d (fun y => f (c y)) i x = ∑ j, d c i x j • d f j (c x) :=
  (hf.difZ_comp hc _).trans (expand hf _)

structure Step (b : ℝ) (x : K4) (c : K4 → K4) : Prop where
  nonneg : 0 ≤ b
  hol : HolAt c x
  bill (i j) : One (-b) x (fun y => d c i y j)

theorem One.comp (hf : One p (c x) f) (hc : Step b x c) :
    One (p-b) x (fun y => f (c y)) where
  hol := hf.hol.comp hc.hol
  pay := hf.pay.mono (sub_le_self _ hc.nonneg)
  slope i := by
    rw [chain hc.hol hf.hol]
    exact Price.sum fun j _ =>
      ((hc.bill i j).pay.smul (hf.slope j)).mono (by linarith)

theorem Two.comp (hf : Two p (c x) f) (hc : Step b x c) :
    Two (p-b-b) x (fun y => f (c y)) where
  hol := hf.hol.comp hc.hol
  pay := hf.pay.mono (by linarith only [hc.nonneg])
  slope i := by
    have hs : One (-b+(p-b)) x (fun y => ∑ j, d c i y j • d f j (c y)) :=
      One.sum fun j => (hc.bill i j).smul ((hf.slope j).comp hc)
    refine (hs.mono (show p-b-b ≤ _ by linarith)).congr ?_
    filter_upwards [hc.hol.eventually, hc.hol.contAtZ.tendsto.eventually hf.hol.eventually]
      with y hc hf
    exact (chain hc hf i).symm

end

/-! ### Matrix arithmetic -/

variable [ArcTheory] {x : K4} {f g : K4 → KM} {p q : ℝ}

theorem prod_d (hf : HolAt f x) (hg : HolAt g x) (i) :
    d (fun y => f y * g y) i x = d f i x * g x + f x * d g i x :=
  hf.difZ_mul hg _

theorem One.mm (hf : One p x f) (hg : One q x g) :
    One (p+q) x (fun y => f y * g y) where
  hol := hf.hol.mul hg.hol
  pay := hf.pay.matMul hg.pay
  slope i := by
    rw [prod_d hf.hol hg.hol]
    exact ((hf.slope i).matMul hg.pay).add (hf.pay.matMul (hg.slope i))

theorem Two.mm (hf : Two p x f) (hg : Two q x g) :
    Two (p+q) x (fun y => f y * g y) where
  hol := hf.hol.mul hg.hol
  pay := hf.pay.matMul hg.pay
  slope i := (((hf.slope i).mm hg.one).add (hf.one.mm (hg.slope i))).congr (by
    filter_upwards [hf.hol.eventually, hg.hol.eventually] with y hf hg
    exact (prod_d hf hg _).symm)

theorem scale_d (hf : HolAt f x) (c : KC) (i) :
    d (fun y => c • f y) i x = c • d f i x := by
  simp [d, (HolAt.const c).difZ_smul' hf]

theorem One.scale (hf : One p x f) {c : KC} (hc : Price q c) :
    One (q+p) x (fun y => c • f y) where
  hol := (HolAt.const _).smul' hf.hol
  pay := hc.smul hf.pay
  slope i := by rw [scale_d hf.hol]; exact hc.smul (hf.slope i)

theorem Two.scale (hf : Two p x f) {c : KC} (hc : Price q c) :
    Two (q+p) x (fun y => c • f y) where
  hol := (HolAt.const _).smul' hf.hol
  pay := hc.smul hf.pay
  slope i := ((hf.slope i).scale hc).congr (by
    filter_upwards [hf.hol.eventually] with y hf
    exact (scale_d hf c i).symm)

open EE.Spot

theorem One.dm (hf : One p x f) : Price p (EE.Spot.dm f x) :=
  price_pi_iff.mpr fun i => by
    rw [Aim.Job.dm_eq hf.hol]
    exact hf.slope i

theorem Two.ddm (hf : Two p x f) : Price p (EE.Spot.ddm f x) :=
  price_pi_iff.mpr fun i => price_pi_iff.mpr fun j => by
    have hd : One p x (fun y => dm f y j) :=
      (hf.slope j).congr (hf.hol.eventually.mono fun _ hy => (Aim.Job.dm_eq hy j).symm)
    exact hd.dm.apply i

theorem dm_sub (hf : HolAt f x) (hg : HolAt g x) :
    dm (f - g) x = dm f x - dm g x := by
  funext i
  rw [Pi.sub_apply, Aim.Job.dm_eq hf, Aim.Job.dm_eq hg,
    Aim.Job.dm_eq (show HolAt (f - g) x from hf.sub hg)]
  exact hf.difZ_sub hg _

end Bills

/-! ## Nominal space and weather -/

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}

open ZoomCalc.KC

theorem hol_nominal (h : p.Built k r) (x) : HolAt p.nominal x := by
  obtain ⟨_, _, _, _, _, v, h, rfl⟩ := h
  have hh := h.good.stave.nominal.hol (v,x)
  exact ⟨r.b, (hh.comp ((Hol.const v).pair Hol.id)
    (fun _ hy => high_prod_iff.mpr ⟨by simp, hy⟩)).cmat⟩

variable [ArcTheory]

theorem det_error {M N : KM} (hN : Price (-k.w 0) N) (hd : Price (k.w 700000) (M - N)) :
    Price (k.w 699000) (M.det - N.det) := by
  have hp : ∀ X ∈ disc 0 N, Price (4 * -k.w 0) X.det := by
    intro X hX
    have hm : Price (-k.w 0) X := by
      rw [← sub_add_cancel X N]
      exact ((High.price hX).mono (by penfee [])).add hN
    simpa using hm.detZ
  exact (Hol.id.detZ.price_sub_disc hp (hd.high (k.pos _)) mem_disc_self hd).mono (by penfee [])

omit [ArcTheory] in
theorem sqrt_error {z w : KC} (hz : 0 < z.re) (hw : 0 < w.re)
    (hl : Low (k.w 5) w.sqrt.re)
    (hd : Price (k.w 699000) (z - w)) :
    Price (k.w 698000) (z.sqrt - w.sqrt) := by
  have hs : Low (k.w 5) (z.sqrt + w.sqrt).re := by
    refine hl.of_abs_le ?_
    rw [add_re, _root_.abs_of_pos (sqrt_re_pos hw)]
    exact (le_add_of_nonneg_left (sqrt_re_pos hz).le).trans (le_abs_self _)
  have low : Low (k.w 5) (z.sqrt + w.sqrt) := fun hh => hs hh.re
  rw [← mul_div_cancel_right₀ (z.sqrt - w.sqrt) low.ne_zero,
    mul_comm, ← sq_sub_sq, sq_sqrt hz, sq_sqrt hw]
  exact (hd.div low).mono (by penfee [])

variable {g : MF}

theorem vol_error (hp : p.Built k r) {x} (hx : x ∈ p.area)
    (hn : (g x).det.re < 0) (h : p.Weather k g) :
    Price (k.w 698000) (Raw.vol g x - ofK (Stave.volume (p.nom x))) := by
  have ht := hp.legal.nominal
  have hd := det_error (N := cmat (p.nom x))
    (((ht.price x).mono (neg_le_neg hp.aligned.entry)).cmat) (h.value x hx)
  rw [← c_det] at hd
  have pos := neg_pos.mpr (ht.det_neg x)
  rw [Raw.vol, Stave.volume, ← sqrt_ofK pos]
  apply sqrt_error (by simpa) (by simpa using pos)
  · rw [sqrt_ofK pos, ofK_re]
    exact ((ht.det_low x).neg.sqrt pos.le).mono (by penfee [hp.aligned.entry])
  · simpa only [ofK_neg, neg_sub_neg] using hd.sub_symm

/-! ## Transfer through a pose -/

namespace Aim.Job

open Bills

variable {a : Aim s}

local notation "C" => a.chart p
local notation "W" => a.window k p
local notation "Γ" => PoseChart.screen C p.nom
local notation "G" => fun y => (Γ y)⁻¹
local notation "M" => a.f.model p a.e a.q
local notation "M'" => a.f.adjusted p a.e a.q

variable (H : a.Job k r p)
include H

variable {y : K4}

theorem from_yard {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (hy : y ∈ (C).yard k) {f : K4 → A} {p₁ p₂ : ℝ} (hh : Hol f (disc (k.w 10) y))
    (hp : ∀ z ∈ (C).yard k, Price p₁ (f z))
    (hle : p₂ ≤ p₁ - k.w 10 - k.w 10) : Two p₂ y f :=
  (Two.of_disc (k.pos _).le hh (fun z hz => hp z (H.porch.disc_sub_yard hy hz))).mono hle

theorem jac_two (hy : y ∈ (C).yard k) : Two (-k.w 20) y (W).jac :=
  H.from_yard hy (Porch.hol_disc H.jac.toLacquer hy) (fun _ => H.price_jac) (by penfee [])

theorem jacT_two (hy : y ∈ (C).yard k) : Two (-k.w 20) y (fun z => ((W).jac z)ᵀ) :=
  H.from_yard hy (Porch.hol_disc H.jac.toLacquer hy).transposeZ
    (fun _ hz => (H.price_jac hz).transposeZ) (by penfee [])

omit [ArcTheory] in
theorem jac_real (hy : y ∈ (C).yard k) (i j) :
    Bills.d (W).chart i y j = (C).jac y j i := by
  change difZ (C).hit _ _ _ = _
  rw [H.porch.valid.dif_hit (H.porch.yard_sub hy), Matrix.mulVec_single_one]
  rfl

theorem chart_step (hy : y ∈ (C).yard k) : Step (k.w 20) y (W).chart where
  nonneg := (k.pos _).le
  hol := H.chart_lacquer.holAt hy
  bill i j := by
    have hj := Porch.hol_disc (H.porch.clear H.porch.valid.jac).toLacquer hy
    have hh : Hol (fun z => (C).jac z j i) (disc (k.w 10) y) := by zmove [hj]; zside
    exact (H.from_yard hy hh (fun _ hz => (H.porch.light_price H.porch.valid.jac hz).entry j i)
      (by penfee [])).one.congr ⟨_, fun _ hz => (H.jac_real (H.porch.disc_sub_yard hy hz) i j).symm⟩

omit [ArcTheory] in
theorem nominal_eq (hy : y ∈ (C).yard k) :
    (W).metric p.nominal y = cmat ((C).pulled p.nom y) := by
  rw [Window.metric, H.hall.jac_exact hy, PoseChart.pulled, cmat_smul, cmat_mul,
    cmat_mul, cmat_transpose]
  rfl

theorem model_two (hy : y ∈ (C).yard k) : Two (-k.w 100) y (W).m :=
  H.from_yard hy (Porch.hol_disc H.m.toLacquer hy) (fun _ => H.m.price) (by penfee [])

theorem nominal_two (hy : y ∈ (C).yard k) :
    Two (k.w 350000) y ((W).metric p.nominal - (W).m) := by
  have hh : Hol ((W).metric p.nominal) (disc (k.w 10) y) :=
    (Porch.hol_disc (H.porch.clear H.porch.valid.pulled).cmat.toLacquer hy).congr
      (fun _ hz => (H.nominal_eq (H.porch.disc_sub_yard hy hz)).symm)
  refine H.from_yard hy (hh.sub (Porch.hol_disc H.m.toLacquer hy))
    (p₁ := k.w 375000) ?_ (by penfee [])
  intro z hz
  rw [Pi.sub_apply, H.nominal_eq hz, window_m, ← cmat_sub]
  exact (H.porch.near hz).cmat

theorem difference_two (hy : y ∈ (C).yard k) (hg : ∀ x, HolAt g x) (h : p.Weather k g) :
    Two (k.w 350000) y ((W).metric g - (W).m) := by
  have hx : (W).chart y ∈ p.area := H.porch.area hy
  have base : Two (k.w 700000) ((W).chart y) (g - p.nominal) :=
    Two.delta (hg _) (hol_nominal H.built _) (h.value _ hx) (h.first _ hx)
      (fun i j => h.second _ hx j i)
  rw [← sub_add_sub_cancel ((W).metric g) ((W).metric p.nominal), ← (W).lin_metric.map_sub]
  refine Two.add ?_ (H.nominal_two hy)
  exact (((H.jacT_two hy).mm (base.comp (H.chart_step hy)) |>.mm (H.jac_two hy)).scale
      H.exact_scale.price).mono (by penfee [a.f.high (k := k)])

theorem metric_two (hy : y ∈ (C).yard k) (hg : ∀ x, HolAt g x) (h : p.Weather k g) :
    Two (-k.w 100) y ((W).metric g) := by
  rw [← sub_add_cancel ((W).metric g) (W).m]
  exact ((H.difference_two hy hg h).mono (by penfee [])).add (H.model_two hy)

omit [ArcTheory] in
theorem vol_eq (hy : y ∈ (C).yard k) :
    (W).vol y = (W).scale ^ 2 * ((W).jac y).det *
      ofK (Stave.volume (p.nom ((W).chart y))) := by
  rw [H.hall.jac_exact hy, ← c_det]
  change ofK ((C).density _ _) = ofK (((C).β ^ 2)⁻¹) ^ 2 * _ * _
  rw [density, ofK_mul, ofK_mul, ← ofK_pow, inv_pow, ← pow_mul]
  rfl

theorem volume_difference (hy : y ∈ (C).yard k)
    (hn : ∀ x, (g x).det.re < 0) (h : p.Weather k g) :
    Price (k.w 350000) ((W).volume g y - (W).vol y) := by
  have hx : (W).chart y ∈ p.area := H.porch.area hy
  rw [Window.volume, H.vol_eq hy, ← mul_sub]
  exact (((H.exact_scale.price.pow 2).mul (H.price_jac hy).detZ).mul
    (vol_error H.built hx (hn _) h)).mono (by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      penfee [a.f.high (k := k)])

theorem fits (hg : ∀ x, HolAt g x) (hn : ∀ x, (g x).det.re < 0) (h : p.Weather k g)
    {Λ : KC} (hΛ : Price (-k.w 0) Λ) : (W).Fits Λ g where
  value := fun _ hy => (H.difference_two (mem_yard hy) hg h).pay.mono
    (H.target.trans (k.mono (by decide)))
  volume := fun _ hy => (H.volume_difference (mem_yard hy) hn h).mono
    (H.target.trans (k.mono (by decide)))
  first := fun _ hy => (H.metric_two (mem_yard hy) hg h).one.dm.mono (by
    rw [rate, fee]; penfee [])
  second := fun _ hy => (H.metric_two (mem_yard hy) hg h).ddm.mono (by
    rw [rate, fee]; penfee [])
  lambda := (hΛ.div H.exact_scale.low).mono (by rw [rate, fee]; penfee [H.porch.deep])
  dg _ := fun _ hy => by
    rw [Pi.sub_apply, ← dm_sub (H.metric_two (mem_yard hy) hg h).hol
      (H.model_two (mem_yard hy)).hol]
    exact (H.difference_two (mem_yard hy) hg h).one.dm.mono (by
      rw [Window.slack, fee]; penfee [])

end Aim.Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor
