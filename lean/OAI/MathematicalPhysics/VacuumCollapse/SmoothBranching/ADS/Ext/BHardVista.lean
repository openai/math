module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardPorch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind

/-!
# Geometry and rails

We construct the porch around an aimed launch. The pose-chart
estimates already work through a large reach in transverse
coordinates. Here we extend this to motion on the apertures:
on illuminated launches one has ruling intervals and rails for
primitive responses, and the transverse motion can be treated as
a variation of all the ruling/profile data.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open Pen ZoomCalc DSL
open scoped Matrix

variable [Zoom]

variable {s : Staff}

namespace PoseChart
open Stave

/-! ## Canvas at center and at nearby launches -/

variable {k : Key} {r : Gear} {p : Snap s K} {e : Bool} {c : PoseChart}
variable {h : ℝ}
open SlotAperture

/-- The setting for the porch construction. -/
structure Builder (k : Key) (r : Gear) (p : Snap s K) (e : Bool) (h : ℝ)
    (c : PoseChart) : Prop where
  built : p.Built k r
  api : p.SpotAPI k r
  wing : c.f = p.wing e
  base : p.stave.Open e c.z c.l
  boost : ExactPrice h c.β
  deep : k.w 390000 ≤ h
  valid : c.Valid p.nom r h

namespace Builder

variable (H : Builder k r p e h c)
include H

theorem room : r.b ≤ k.w 10 :=
  H.built.aligned.entry.trans (k.mono (by decide))

theorem reach_sub : reach k ⊆ panel h :=
  fun _ hζ => High.mono hζ (by penfee [H.deep])

theorem axis_face {u} (hu : u ∈ c.times) (t) :
    p.face e (c.z, (c.l, u), t) := by
  refine ⟨H.base, ?_⟩
  change ShadeLE _ ((p.wing e).canvas (c.l,u))
  rwa [← H.wing]

theorem lit {t} (ht : t ∈ c.times) : c.Lit t := by
  unfold Lit
  rw [H.wing]
  exact (H.api.face (H.axis_face ht 0)).lit

theorem rich : c.f.Rich r p.nom := by
  rw [H.wing]
  exact H.api.rich.pen e

theorem wide {t} (ht : t ∈ c.times) : disc (k.w 10) t ⊆ c.times := by
  intro u hu
  have hw := (H.api.face_wide (q := (c.z, (c.l,t), 0)) (q' := (c.z, (c.l,u), 0))
    (by simp only [disc_prod]; exact ⟨by simp, ⟨by simp, disc_anti H.room hu⟩, by simp⟩)
    e).mp (H.axis_face ht 0)
  show ShadeLE _ _
  rw [H.wing]
  exact hw.canvas

theorem canvas [ArcTheory] {ζ} (hζ : ζ ∈ reach k) (t) :
    Price (k.w 375000) (c.f.canvas (c.L ζ, t) - c.f.canvas (c.l, t)) := by
  have hh := H.rich.smooth.canvas.hol (c.l, t)
  have hd : Price (h/2) ((c.L ζ, t) - (c.l, t)) :=
    Price.pair (H.valid.L_near (H.reach_sub hζ)) (by rw [sub_self]; exact .zero)
  exact (hh.price_sub_disc (fun _ _ => price_of_mem (H.rich.aperture.canvas _))
    (hd.high (by penfee [H.room, H.deep])) mem_disc_self hd).mono (by penfee [H.room, H.deep])

theorem times_iff [ArcTheory] {ζ} (hζ : ζ ∈ reach k) (t) :
    t ∈ c.times ↔ ShadeLE 0.2 (c.f.canvas (c.L ζ, t)) := by
  have hd := (H.canvas hζ t).high (k.pos _)
  show ShadeLE _ _ ↔ _
  exact ⟨fun ht => ht.of_high_right hd, fun ht => ht.of_high_right (by simpa using hd.neg)⟩

theorem yard_sub : c.yard k ⊆ c.cell h :=
  fun _ hy => ⟨H.reach_sub hy.1, H.lit hy.2⟩

theorem faces {y} (hy : y ∈ c.yard k) (t) : p.face e (c.spot y t) := by
  refine (H.api.face_wide ?_ e).mp (H.axis_face hy.2 t)
  rw [spot, disc_prod, disc_prod, a, disc_prod]
  have hn : r.b < h / 2 := by penfee [H.room, H.deep]
  exact ⟨(H.valid.offset_near (H.reach_sub hy.1)).high hn,
    ⟨(H.valid.L_near (H.reach_sub hy.1)).high hn, by simp⟩, by simp⟩

theorem posed {y} (hy : y ∈ c.yard k) :
    c.f.Posed r p.nom (c.Z y) (c.a y) := by
  rw [H.wing]
  exact (H.api.face (H.faces hy 0)).posed

theorem area {y} (hy : y ∈ c.yard k) :
    c.hit y ∈ p.area := by
  rw [hit, H.wing]
  refine .inl ⟨e, ?_⟩
  have hh := (H.api.face (H.faces hy 0)).pad
  exact (ShadeLE.of_high_right (.refl _) hh).bright (.milli (by norm_num))

/-! ## Rails -/

theorem endpt {y} (hy : y ∈ c.domain k) (pin b) :
    c.f.PinOk (c.L (trans y)) b (c.endpt pin y b) := by
  rw [PoseChart.endpt, Wing.placePin]
  split
  · assumption
  · have hl := (H.faces (c.domain_sub hy) 0).toOpen.shine_pos
    have hl' : 0 < c.f.shine (c.L (trans y)) := by rw [H.wing]; exact hl
    obtain ⟨s,t,hs,ht,h0,h1⟩ := H.rich.aperture.switch hl'
    apply Classical.epsilon_spec
    cases b
    · exact ⟨s,hs,h0⟩
    · exact ⟨t,ht,h1⟩

theorem end_mem [ArcTheory] {y} (hy : y ∈ c.domain k) (pin b) :
    c.endpt pin y b ∈ c.times := by
  rw [H.times_iff (span_sub hy.1), (H.endpt hy pin b).1]
  exact .of_le (by norm_num)

theorem Icc {a b} (ha : a ∈ c.times) (hb : b ∈ c.times) :
    Set.Icc a b ⊆ c.times := by
  intro _ ht
  have := H.rich.aperture.between c.l ht.1 ht.2
  rcases min_le_iff.mp this with h | h
  · exact ShadeLE.trans_le ha h
  · exact ShadeLE.trans_le hb h

theorem convex {a b} (ha : a ∈ c.times) (hb : b ∈ c.times) :
    Set.uIcc a b ⊆ c.times := by
  rw [Set.uIcc_eq_union]
  exact Set.union_subset (H.Icc ha hb) (H.Icc hb ha)

theorem length {a b} (ha : a ∈ c.times) (hb : b ∈ c.times) :
    Price (-k.w 10) (a-b) :=
  ((H.rich.aperture.extent (H.lit ha)).sub (H.rich.aperture.extent (H.lit hb))).mono
    (neg_le_neg H.room)

theorem latch_hol (l : Launch K) (t : K) :
    Hol (c.f.latch l) (disc r.b t) :=
  (H.rich.smooth.hinge.hol (l,t)).comp ((Hol.const _).pair .id)
    (by rw [disc_prod]; exact fun _ hy => ⟨by simp, hy⟩)

end Builder

/-! A few rectangular-coordinate helpers. -/

public theorem hol_trans (D : Set K4) : Hol trans D :=
  hol_pi_iff.mpr fun i => Hol.id.apply i.castSucc

public theorem lifts_trans (D : Set K4) : LiftsOn trans D :=
  .pi fun i => LiftsOn.id.apply i.castSucc

public theorem lifts_slide (y : K4) (D : Set K) :
    LiftsOn (slide y) D :=
  (LiftsOn.const _).add (.pi fun i => by
    simp only [axis, Pi.single_apply]
    split
    · exact LiftsOn.id.sub (.const _)
    · exact .const _)

public theorem dif_slide (y : K4) (t : K) :
    HasDifZ (slide y) t 1 (axis 1) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  simp only [slide, Pi.add_apply, axis, Pi.single_apply]
  split
  · simpa only [sub_zero, zero_add] using
      (HasDifZ.const (y i)).add ((HasDifZ.id (x := t) (v := 1)).sub (.const (y 3)))
  · exact .const _

public theorem Valid.a_hol {g D} (hV : c.Valid g r h)
    (hD : Set.MapsTo trans D (panel h)) :
    Hol c.a D :=
  (hV.L_hol.comp (hol_trans D) hD).pair (Hol.id.apply 3)

public theorem Valid.a_lifts {g D} (hV : c.Valid g r h)
    (hD : Set.MapsTo trans D (panel h)) :
    LiftsOn c.a D :=
  (hV.L_lifts.comp (lifts_trans D) hD).pair (LiftsOn.id.apply 3)

namespace Builder

variable (H : Builder k r p e h c)
include H

theorem latch_lifts (l : Launch K) :
    Lifts (c.f.latch l) :=
  ((LiftsOn.const _).pair .id).post H.rich.smooth.hinge.lifts

theorem latch_dif_lifts [TransferTheory] [FilterTheory] (l : Launch K) (D : Set K) :
    LiftsOn (fun t => difZ (c.f.latch l) t 1) D :=
  ((H.latch_lifts l).difZ_local (fun t _ => ⟨Set.subset_univ _, H.latch_hol l t⟩)).comp
    (f := fun t => (t,1)) (LiftsOn.id.pair (.const _)) (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)

theorem rail_good [ArcTheory] [TransferTheory] [FilterTheory]
    {y} (hy : y ∈ c.domain k) (pin) :
    (c.rail pin y).Good (k.w 10) (c.domain k) y where
  here := slide_self y
  left := H.convex (H.end_mem hy pin false) hy.2
  right := H.convex (H.end_mem hy pin true) hy.2
  near := ⟨_, H.wide hy.2⟩
  maps := by
    intro t ht
    change trans (slide y _) ∈ _ ∧ slide y t 3 ∈ _
    rw [trans_slide, slide_end]
    exact ⟨hy.1, ht⟩
  curve := lifts_slide ..
  switch := (H.latch_lifts _).mono (Set.subset_univ _)
  slope := H.latch_dif_lifts ..
  hasDifZ t _ := HolAt.hasDifZ ⟨_, H.latch_hol _ t⟩ 1
  price_left := H.length hy.2 (H.end_mem hy pin false)
  price_right := H.length hy.2 (H.end_mem hy pin true)
  price_switch := fun _ _ =>
    (price_of_mem (H.rich.aperture.hinge _)).mono (by penfee [])

theorem switch : c.Clear k c.switch where
  lifts :=
    (H.valid.a_lifts (fun _ hy => H.reach_sub hy.1)).post H.rich.smooth.hinge.lifts
  hol {t} _ := (H.rich.smooth.hinge.hol (c.l,t)).comp
    (H.valid.a_hol (fun _ hy => H.reach_sub hy.1))
    (by
      intro y hy
      rw [disc_prod]
      exact ⟨(H.valid.L_near (H.reach_sub hy.1)).high (by penfee [H.room, H.deep]),
        disc_anti H.room hy.2⟩)
  price _ := (price_of_mem (H.rich.aperture.hinge _)).mono (by penfee [])

end Builder

/-! ## Exact Rosen identities -/

public theorem add_axis_slide (y : K4) (t : K) :
    y + t • axis 1 = slide y (y 3 + t) := by
  rw [slide, add_sub_cancel_left]
  congr 1
  funext i
  simp [axis, Pi.single_apply]

public theorem dif_slide_here {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (f : K4 → A) (y : K4) :
    difZ f y (axis 1) = difZ (fun s => f (slide y s)) (y 3) 1 := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [add_axis_slide, smul_eq_mul, mul_one]

public theorem dif_slide_strip {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (c : PoseChart) (F : K → Coord K → A) (y : K4) :
    difZ (fun z => F (c.Z z) (c.a z)) y (axis 1) =
      difZ (F (c.Z y)) (c.a y) (0,1) := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  rw [add_axis_slide, Z, a, trans_slide, slide_end]
  simp [Z,a]

variable {g : K4 → Wing.M4}

theorem metric_symm (hg : Nominal r g) (y : K4) : (c.metric g y).IsSymm := by
  simp only [Matrix.IsSymm, metric, Wing.metric, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hg.symm, mul_assoc]

theorem pulled_symm (hg : Nominal r g) (y : K4) : (c.pulled g y).IsSymm := by
  simp only [Matrix.IsSymm, pulled, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hg.symm, mul_assoc]

theorem of_rows {m : Wing.M4} (hm : m.IsSymm)
    (he : ∀ i, m 3 i = if i = 0 then -1 else 0) :
    (Matrix.of fun i j =>
      if (i = 0 ∧ j ≠ 3) ∨ (i ≠ 3 ∧ j = 0) then 0 else m i j) =
    SW.Rosen.metric (m.submatrix Wing.ys Wing.ys) := by
  have h (i) : m i 3 = if i = 0 then -1 else 0 := (hm.apply ..).trans (he i)
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact h _ | exact he _

theorem density_sq (hg : Nominal r g) (y : K4) :
    c.density g y ^ 2 = -(c.pulled g y).det := by
  rw [density, pulled, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose]
  rw [volume, mul_pow, K.sq_sqrt (neg_nonneg.mpr (hg.det_neg _).le)]
  rw [← inv_pow, ← inv_pow]
  ring

theorem Valid.vista (hc : c.Valid g r h) (hg : Nominal r g) {y}
    (hv : c.f.Posed r g (c.Z y) (c.a y)) :
    c.Vista g y where
  model := of_rows (metric_symm hg y) hv.rosen
  symm := pulled_symm hg y
  density := by
    have hn : 0 ≤ volume (g (c.hit y)) := K.sqrt_nonneg _
    rw [hc.density_eq, abs_mul, abs_of_nonneg hn]
    exact hv.abs_det_frame_mul_volume hg
  density_sq := density_sq hg y
  dif_w := (c.dif_slide_strip c.f.w y).trans hv.dif_w
  dif_pol := by
    rw [show difZ (c.screen g) y (axis 1) =
        difZ (c.f.screen g 0 (c.Z y)) (c.a y) (0,1) from
      c.dif_slide_strip (c.f.screen g 0) y]
    refine (c.dif_slide_strip c.f.pol y).trans (hv.dif_pol.trans ?_)
    simp [SW.Rosen.evolve, neg_div, EE.half]
    rfl

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem Builder.porch (H : Builder k r p e h c) : c.Porch k r p e h where
  built := H.built
  wing := H.wing
  boost := H.boost
  deep := H.deep
  valid := H.valid
  reach_sub := H.reach_sub
  lit := H.lit
  wide := H.wide
  canvas := H.canvas
  times_iff := H.times_iff
  faces := H.faces
  area := H.area
  posed := H.posed
  vista hy := H.valid.vista H.built.legal.nominal (H.posed hy)
  switch := H.switch
  taper _ := Wing.price_fringe ..
  endpt := H.endpt
  rail := H.rail_good

public theorem build_porch [Theory] [SpotTheory]
    (hp : p.Built k r) (hw : c.f = p.wing e)
    (hb : ∃ t, p.face e (c.z, (c.l, t), 0))
    (hβ : ExactPrice h c.β) (hd : k.w 390000 ≤ h) :
    c.Porch k r p e h := by
  obtain ⟨t, ht⟩ := hb
  refine Builder.porch ⟨hp, hp.spotAPI, hw, ht.toOpen, hβ, hd, ?_⟩
  have hl : c.Lit t := by
    rw [Lit, hw]
    exact (hp.spotAPI.face ht).lit
  have hz := (hp.spotAPI.face ht).band
  have hb : c.z ∈ r.band (-9/10) (9/10) := by
    unfold Gear.band at hz ⊢
    split_ifs at hz ⊢
    · obtain ⟨n,hn,h₁,h₂⟩ := hz
      exact ⟨n, hn, le_trans (by linarith only [h₁, h₂]) h₁, h₂.trans (by linarith only [h₁, h₂])⟩
    · exact hz
  have hs : 10 ^ 6 * r.pitch ≤ h := by
    rw [hp.aligned.pitch]; penfee [hd]
  obtain ⟨_, _, _, _, _, v, ha, rfl⟩ := hp
  exact Theory.valid ha.good.stave v e hw hb ⟨_, hl⟩ hβ hs

end PoseChart

/-! ## Additional porch estimates -/

public section

variable {k : Key} {r : Stave.Gear} {p : Snap s K} {e : Bool} {h : ℝ}

theorem lifts_dir {X R Y S : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
    [Cart X] [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
    [Reps X R] [Reps Y S] [RepsCart X R] [RepsCart Y S]
    [TransferTheory] [FilterTheory] {f : X → Y} {D : Set X} {d}
    (hf : LiftsOn f D)
    (hh : ∀ x ∈ D, disc d x ⊆ D ∧ Hol f (disc d x))
    (v : X) :
    LiftsOn (fun x => difZ f x v) D :=
  (hf.difZ_local hh).comp (f := fun x => (x,v)) (.pair .id (.const _))
    fun _ hx => ⟨hx, Set.mem_univ _⟩

namespace PoseChart
namespace Porch

variable {c : PoseChart} (H : c.Porch k r p e h)
include H

theorem lacquer_a : c.Lacquer k c.a where
  lifts := H.valid.a_lifts fun _ hy => H.reach_sub hy.1
  hol _ := H.valid.a_hol fun _ hy => H.reach_sub hy.1

theorem disc_sub_yard {y} (hy : y ∈ c.yard k) :
    disc (k.w 10) y ⊆ c.yard k :=
  (disc_sub_bay (bay_here hy)).trans (H.bay_sub hy.2)

variable {A R : Type} [Reps A R] [Arcs A] {f : K4 → A}

omit H in
theorem hol_disc (hf : c.Lacquer k f) {y} (hy : y ∈ c.yard k) :
    Hol f (disc (k.w 10) y) :=
  (hf.hol hy.2).mono (disc_sub_bay (bay_here hy))

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A] [ArcTheory]

theorem lacquer_dir [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [TransferTheory] [FilterTheory]
    (hf : c.Lacquer k f) (v : K4) :
    c.Lacquer k (fun y => difZ f y v) where
  hol ht := (hf.hol ht).hol_difZ_const (wide_bay ..) _
  lifts := lifts_dir hf.lifts (fun _ hy => ⟨H.disc_sub_yard hy, hol_disc hf hy⟩) _

omit [Module K A] [Cart A] [ArcTheory] in
theorem light_price (hf : c.Light r h f) {y} (hy : y ∈ c.yard k) :
    Price (-k.w 5) (f y) :=
  (hf.price (H.yard_sub hy)).mono (neg_le_neg H.fee_le)

/-- Variation on a bay, or on thinner rows. -/
theorem light_variation (hf : c.Light r h f)
    {t w} (ht : t ∈ c.times) (hw : k.w 10 ≤ w) (hw' : w ≤ k.w 375000)
    {y} (hy : y ∈ row k w t) :
    Price (w - k.w 6) (f y - f (axis t)) := by
  have hl := H.lit ht
  have haxis : Set.MapsTo axis (disc (fee r) t) (strip r h t) := by
    intro a ha
    constructor
    · rw [trans_axis]
      exact High.zero
    · rw [axis_end]
      exact ha
  have hh : Hol (fun t => f (axis t)) (disc (fee r) t) :=
    (hf.hol hl).comp (by
      refine hol_pi_iff.mpr fun i => ?_
      simp only [axis, Pi.single_apply]
      split
      · exact .id
      · exact .const _) haxis
  have h₁ := hh.price_sub_disc (fun _ ha => hf.price (H.valid.strip_sub hl (haxis ha)))
    (disc_anti (show fee r ≤ w by penfee [H.fee_le, hw]) hy.2) mem_disc_self
    (High.price hy.2)
  have h₂ := hf.drift (H.yard_sub (H.bay_sub ht ⟨hy.1, disc_anti hw hy.2⟩))
  rw [← sub_add_sub_cancel _ (f (axis (y 3)))]
  exact (h₂.mono (by penfee [H.deep, hw'])).add (h₁.mono (by penfee [H.fee_le]))

theorem light_bay (hf : c.Light r h f)
    {t} (ht : t ∈ c.times) {y} (hy : y ∈ bay k t) :
    Price (k.w 9) (f y - f (axis t)) :=
  (H.light_variation hf ht le_rfl (k.mono (by decide)) hy).mono (by penfee [])

/-- Disc derivative estimate with specified value price. -/
theorem fee_dir (hf : c.Lacquer k f) {v} (hv : Price 0 v) {q}
    (hp : ∀ z ∈ c.yard k, Price q (f z)) {y} (hy : y ∈ c.yard k) :
    Price (q - k.w 10) (difZ f y v) := by
  simpa only [add_zero] using
    (hol_disc hf hy).price_difZ_disc (fun z hz => hp z (H.disc_sub_yard hy hz)) mem_disc_self hv

end Porch
end PoseChart

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
