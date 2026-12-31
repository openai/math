module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Rack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Span
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Legacy views; context and price calibrations

* Archive: Legacy scene from ruling geometry
* Act: Organization of the calibration proof; entropy and pitch
* Wear: Views for a concert
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Archive: Legacy scene from ruling geometry

Passing a view of the ruling geometry to squarefree analysis, with
additional widths for inserting those calculations in the all-clock
arena.
-/

section

open ZoomCalc Geo DSL SW.Rosen

variable [Zoom]

section helpers

variable {X R : Type} [Reps X R] {n : Type}
variable {D : Set X} {f : X → Matrix n n K}

theorem lifts_cmat (h : LiftsOn f D) :
    LiftsOn (fun x => KC.cmat (f x)) D :=
  .matrix fun _ _ => (h.entry _ _).ofK

end helpers

namespace View

namespace Seen
variable {v : View} {g z c A}
variable (p : v.Seen g z c A)
include p

theorem model_price : Price 0 (v.model (v.warp z)) :=
  Pen.Armor.price_metric le_rfl p.facet.screen.lower

theorem metric_price : Price 0 (v.metric g z) := by
  rw [← sub_add_cancel (v.metric g z) (v.model (v.warp z))]
  exact (p.error.mono (by linarith only [p.gap, p.pos])).add p.model_price

theorem metric_inv_price : Price 0 (v.metric g z)⁻¹ := by
  simpa using p.metric_price.matrix_invZ p.metric_det.low

theorem inv_row (i) : (v.metric g z)⁻¹ 0 i = if i = 3 then -1 else 0 := by
  have t : (v.metric g z * (v.metric g z)⁻¹) 3 i = (1 : Geo.Mat K) 3 i := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.metric_det.low.ne_zero)]
  simp only [Matrix.mul_apply, p.metric.row, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, neg_one_mul, Matrix.one_apply] at t
  rw [← neg_neg ((v.metric g z)⁻¹ 0 i), t]
  by_cases h : i = 3
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, neg_zero]

theorem inv_drift (i) :
    (v.metric g z)⁻¹ i 3 =
      v.beta ^ 2 * ((v.stretch i)⁻¹ * (v.field g (v.warp z))⁻¹ i 3) := by
  let T := Matrix.diagonal v.stretch⁻¹
  have h (j) : v.stretch j ≠ 0 := by
    fin_cases j
    · exact pow_ne_zero _ p.beta_ne
    · exact p.beta_ne
    · exact p.beta_ne
    · exact one_ne_zero
  have hT : T * Matrix.diagonal v.stretch = 1 := by
    simp only [T, Matrix.diagonal_mul_diagonal, Pi.inv_apply, inv_mul_cancel₀ (h _),
      Matrix.diagonal_one]
  have e : (v.metric g z)⁻¹ =
      v.beta ^ 2 • (T * (v.field g (v.warp z))⁻¹ * T) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [metric_eq, smul_mul_assoc, mul_smul_comm, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ p.beta_ne), one_smul]
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ T, hT, mul_one, mul_assoc T,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.facet.field_det.low.ne_zero),
      mul_one, hT]
  rw [e, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply,
    show v.stretch⁻¹ 3 = 1 by change (1 : K)⁻¹ = _; simp,
    mul_one, smul_eq_mul]

theorem inv_cross (i : Fin 4) (hi : i ≠ 0) :
    Price (A - 15 * c) ((v.metric g z)⁻¹ i 3) := by
  have h : Price (-A) (v.stretch i)⁻¹ := by
    fin_cases i
    · exact (hi rfl).elim
    · exact p.dilation.low.inv
    · exact p.dilation.low.inv
    · change Price _ (1 : K)⁻¹
      rw [inv_one]
      exact Price.one.mono (neg_nonpos.mpr p.pos.le)
  rw [p.inv_drift]
  exact ((p.dilation.price.pow 2).mul (h.mul (p.facet.field_inv.entry _ _))).mono
    (by push_cast; linarith)

theorem inv_last :
    Price (2 * A - 15 * c) ((v.metric g z)⁻¹ 3 3) := by
  rw [p.inv_drift, show v.stretch 3 = 1 by rfl, inv_one, one_mul]
  exact ((p.dilation.price.pow 2).mul (p.facet.field_inv.entry _ _)).mono
    (by push_cast; linarith)

end Seen

/-- Criteria for the legacy gallery. -/
structure Archive (v : View) (t : Solo.Tariff) (g : K4 → Geo.Mat K) (L : KC)
    (cut : K4 → K) (n : K) (w c A : ℝ) : Prop extends v.SetUp g w c A where
  tariff : t.Good
  fees : 10 * c ≤ t.g
  width : w + 10 * c ≤ t.g
  large : 3 * t.N ≤ A
  lambda : Price (-t.g) L
  freq : ExactPrice (-t.N) n
  value (x) : Price 0 (cut x)
  unit : Price (-c) v.unit
  unit_low : Low c v.unit
  tent : v.tent ⊆ v.lit
  stable : ∀ a ∈ v.tent, disc t.g a ⊆ v.tent
  hinge (a) : Price 0 (v.wing.hinge a)
  edge : Price 0 v.edge
  time : ∀ a ∈ v.tent, Price 0 a.2
  left : ∀ a ∈ v.tent, v.wing.hinge (a.1, -v.edge) = 0
  right : ∀ a ∈ v.tent, v.wing.hinge (a.1, v.edge) = 1
  span : ∀ a ∈ v.tent, ∀ y ∈ Set.uIcc (-v.edge) a.2 ∪ Set.uIcc v.edge a.2, (a.1, y) ∈ v.tent

namespace Archive

variable {v : View} {t : Solo.Tariff} {g : K4 → Geo.Mat K} {L : KC}
  {cut : K4 → K} {n : K} {w c A : ℝ}
local notation "r" => v.toScene t g L cut n

variable (p : v.Archive t g L cut n w c A)
include p

private theorem gap' : t.g ≤ t.h ∧ 100 * t.h ≤ t.N := by
  constructor <;> linarith only [p.tariff.g_pos, p.tariff.gp, p.tariff.pw, p.tariff.wh, p.tariff.hN]

theorem inside : (r).D ⊆ v.dome := fun _ hz => p.tent hz

theorem seen {z} (hz : z ∈ (r).D) : v.Seen g z c A :=
  p.see (p.inside hz)

theorem boxes (z) : Solo.patch t.R t.g z ⊆ box (bands A t.g) z := by
  intro y hy i
  refine (mem_disc.mp (hy i)).mono ?_
  fin_cases i <;>
    simp [bands, Solo.rate, Solo.Tariff.R] <;>
    linarith only [p.tariff.g_pos, p.gap'.1, p.gap'.2, p.large]

theorem maps (z) : Set.MapsTo v.warp (box (bands A t.g) z) (disc t.g (v.warp z)) := by
  intro y hy
  apply v.warp_disc_of_components _ (hy 3)
  intro i
  have u := mem_disc.mp (hy i.castSucc)
  have g1 := p.gap'.1
  have g2 := p.gap'.2
  have g3 := p.large
  fin_cases i
  · refine ((p.dilation.price.pow 2).mul_high u).mono ?_
    change t.g ≤ _ * A + (-1.3) * A
    push_cast
    linarith only [p.tariff.g_pos, g1, g2, g3]
  all_goals
    exact (p.dilation.price.mul_high u).mono (by
      change t.g ≤ A + (-0.6) * A; linarith only [p.tariff.g_pos, g1, g2, g3])

theorem stays (z) (hz : z ∈ (r).D) : box (bands A t.g) z ⊆ (r).D :=
  fun _ hy => p.stable _ hz (p.maps _ hy)

theorem patch (z) (hz : z ∈ (r).D) : v.Patch g w c A z (box (bands A t.g) z) :=
  ⟨p.toSetUp, p.inside hz, fun _ hy => (mem_disc.mp (p.maps _ hy)).mono p.width⟩

theorem chord {z y} (hz : z ∈ (r).D) (hy : y ∈ (r).chord z) : Solo.put z y ∈ (r).D := by
  change v.warp (Solo.put z y) ∈ v.tent
  rw [Solo.put, warp_update]
  exact p.span (v.warp z) hz _ hy

theorem span_hinge : Span (r).D A t.g (r).hinge :=
  fun z hz => (p.patch z hz).switch_width

private theorem cheap : -t.g ≤ 0 := neg_nonpos.mpr p.tariff.g_pos.le

theorem slab : (r).toSlab.Good t where
  stable _ hz := (p.boxes _).trans (p.stays _ hz)
  hinge := ⟨fun _ hz => (p.span_hinge _ hz).mono (p.boxes _),
    p.switch.lifts.mono (Set.subset_univ _), fun _ _ => (p.hinge _).mono p.cheap⟩
  maps _ hz _ hy := p.chord hz hy
  left _ _ _ _ := rfl
  right _ _ _ _ := rfl
  left_price z hz := ((p.time (v.warp z) hz).sub p.edge.neg).mono p.cheap
  right_price z hz := ((p.time (v.warp z) hz).sub p.edge).mono p.cheap

private theorem μ_price (z) (hz : z ∈ (r).D) : ExactPrice 0 ((r).μ z) :=
  (p.seen hz).facet.screen.volume_exact.ofK

private theorem amp_price (z) (hz : z ∈ (r).D) : ExactPrice 0 ((r).amp z) := by
  have s := (p.seen hz).facet.screen
  change ExactPrice 0 ((clipInv _ _ : K) : KC)
  rw [s.clip]
  simpa only [neg_zero] using s.quarter.inv.ofK

private theorem gold {X R : Type} [Arcs X] [Prices X] [Reps X R] {f : K4 → X}
    (width : Span (r).D A t.g f) (lifts : LiftsOn f v.dome)
    (price : ∀ z ∈ (r).D, Price 0 (f z)) :
    Span (r).D A t.g f ∧ (r).Gold f :=
  ⟨width, fun _ hz => (width _ hz).mono (p.boxes _),
    lifts.mono p.inside, fun _ hz => (price _ hz).mono p.cheap⟩

theorem pol : Span (r).D A t.g (r).pol ∧ (r).Gold (r).pol :=
  p.gold (fun z hz => (p.patch z hz).clear.frame.cmat)
    (lifts_cmat (SetUp.lifts (p.rack.frame.lifts.mono (Set.subset_univ _))))
    (fun _ hz => (p.seen hz).facet.screen.frame.cmat)

theorem upper : Span (r).D A t.g (r).G ∧ (r).Gold (r).G :=
  p.gold (fun z hz => (p.patch z hz).clear.upper.cmat)
    (lifts_cmat (SetUp.lifts (p.rack.upper.lifts.mono (Set.subset_univ _))))
    (fun _ hz => (p.seen hz).facet.screen.upper.cmat)

variable [ArcTheory]

private theorem gold_inv {f : K4 → KC}
    (h : Span (r).D A t.g f ∧ (r).Gold f)
    (price : ∀ z ∈ (r).D, ExactPrice 0 (f z)) :
    Span (r).D A t.g f⁻¹ ∧ (r).Gold f⁻¹ := by
  have w : Span (r).D A t.g f⁻¹ := fun _ hz =>
    (h.1 _ hz).inv (fun _ hy => price _ (p.stays _ hz hy))
  exact ⟨w, fun _ hz => (w _ hz).mono (p.boxes _),
    h.2.lifts.inv (fun _ hz => (price _ hz).low.ne_zero),
    fun _ hz => (price _ hz).low.inv.mono (neg_le_neg p.tariff.g_pos.le)⟩

theorem lower : Span (r).D A t.g (r).Γ ∧ (r).Gold (r).Γ :=
  p.gold (fun z hz => (p.patch z hz).clear.lower.cmat)
    (lifts_cmat (SetUp.lifts p.rack.lower_lifts))
    (fun _ hz => (p.seen hz).facet.screen.lower.cmat)

theorem amp [ElemTheory] : Span (r).D A t.g (r).amp ∧ (r).Gold (r).amp :=
  p.gold (fun z hz => (p.patch z hz).clear.clipped.linear (Algebra.linearMap K KC))
    (SetUp.lifts p.rack.clipped_lifts).ofK (fun _ hz => (p.amp_price _ hz).price)

theorem μ [ElemTheory] : Span (r).D A t.g (r).μ ∧ (r).Gold (r).μ :=
  p.gold (fun z hz => (p.patch z hz).clear.volume.linear (Algebra.linearMap K KC))
    (SetUp.lifts p.rack.volume_lifts).ofK (fun _ hz => (p.μ_price _ hz).price)

section
variable [TransferTheory] [FilterTheory]

theorem bg : Span (r).D A t.g (r).bg ∧ (r).Gold (r).bg :=
  p.gold (fun z hz => (p.patch z hz).metric.cmat) (lifts_cmat p.metric_lifts)
    (fun _ hz => (p.seen hz).metric_price.cmat)

theorem bg_inv :
    Span (r).D A t.g (fun z => ((r).bg z)⁻¹) ∧ (r).Gold (fun z => ((r).bg z)⁻¹) := by
  have e : (fun z => ((r).bg z)⁻¹) = (fun z => KC.cmat ((v.metric g z)⁻¹)) :=
    funext fun z => (KC.cmat_inv _).symm
  rw [e]
  exact p.gold (fun z hz => (p.patch z hz).metric_inv.cmat)
    (lifts_cmat p.metric_inv_lifts) (fun _ hz => (p.seen hz).metric_inv_price.cmat)

end

omit p [ArcTheory] in
private theorem ruling_dm (v : View) (f : Coord K → Mat2 KC) (z) {M}
    (h : HasDifZ (fun y => f ((v.warp z).1, y)) (z 3) 1 M) :
    EE.Spot.dm (fun x => f (v.warp x)) z 3 = M :=
  Matrix.ext fun i j => (v.ruling (fun a => f a i j) z).trans
    ((h.apply i).apply j).difZ

omit [ArcTheory] in
theorem ν (z) (hz : z ∈ (r).D) : (r).ν z = (r).μ z := by
  change (((clipInv _ _ : K) : KC) ^ 2)⁻¹ = _
  rw [(p.seen hz).facet.screen.clip, KC.ofK_inv, inv_pow, inv_inv, ← KC.ofK_pow]
  rfl

variable [ElemTheory]

theorem ready (z) (hz : z ∈ (r).D) : (r).Ready z := by
  have q := p.profile_at (p.inside hz)
  have dΓ : EE.Spot.dm (r).Γ z 3 = difZ (v.profile (v.warp z).1).Γ (z 3) 1 :=
    ruling_dm v (fun a => KC.cmat (v.lower a)) z q.Γ
  have s := p.seen hz
  exact {
    bg_symm := s.metric.symm.map _
    det := (KC.c_det _).symm.trans_ne s.metric_det.low.ofK.ne_zero
    vol := by
      change ((v.volume (v.warp z) : K) : KC) ^ 2 = _
      rw [← KC.ofK_pow, s.metric_volume, KC.ofK_neg, KC.c_det]
      rfl
    bg := by
      change Price (2 * t.N) (KC.cmat _ - SW.Rosen.metric (KC.cmat _))
      rw [← c_metric, ← KC.cmat_sub]
      exact s.error.cmat.mono (by linarith only [p.fees, p.gap'.1, p.gap'.2, p.large, p.tariff.g_pos])
    μ := by rw [p.ν z hz, sub_self]; exact .zero
    amp_ne := q.here.amp_ne
    symm := q.here.symm
    inv := q.here.inv
    pol := q.here.ortho
    dpol := by
      rw [dΓ]
      exact ruling_dm v (fun a => KC.cmat (v.frame a)) z q.pol
    damp := by
      rw [dΓ]
      exact (v.ruling (Y := KC) (fun a => (clipInv v.tiny (v.quarter a) : K)) z).trans q.slope_amp
    taper := (p.value _).ofK.mono p.cheap }

variable [TransferTheory] [FilterTheory]

theorem good : (r).Good where
  tariff := p.tariff
  slab := p.slab
  n := p.freq.ofK
  Λ := ((p.dilation.price.mul p.unit).pow 2 |>.ofK |>.mul p.lambda).mono (by
    change 2 * t.N ≤ _
    push_cast
    linarith only [p.gap'.1, p.gap'.2, p.fees, p.large, p.tariff.g_pos])
  bg := p.bg.2
  bg_inv := p.bg_inv.2
  μ := p.μ.2
  μ_inv := (p.gold_inv p.μ p.μ_price).2
  Γ := p.lower.2
  G := p.upper.2
  pol := p.pol.2
  amp := p.amp.2
  amp_inv := (p.gold_inv p.amp p.amp_price).2
  ready := p.ready

omit [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] in
private theorem fees_admissible : 15 * c ≤ t.w := by
  linarith only [p.fees, p.tariff.gp, p.tariff.pw, p.tariff.g_pos]

omit p in
omit [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] in
private theorem inv_entry (z i j) :
    ((r).bg z)⁻¹ i j = ((v.metric g z)⁻¹ i j : KC) := by
  change (KC.cmat _)⁻¹ i j = _
  rw [← KC.cmat_inv, KC.cmat_apply]

theorem gallery : Gallery v r g A where
  good := p.good
  stable := p.stays
  hinge := p.span_hinge
  bg := p.bg.1
  bg_inv := p.bg_inv.1
  μ := p.μ.1
  Γ := p.lower.1
  upper := p.upper.1
  pol := p.pol.1
  amp := p.amp.1
  amp_inv := (p.gold_inv p.amp p.amp_price).1
  hit z hz := (p.patch z hz).hit_width
  jac z hz := (p.patch z hz).jac_width
  signed z hz := (p.patch z hz).signed
  hit_lifts := p.hit.lifts
  jac_lifts := p.jac.lifts.mono (Set.subset_univ _)
  signed_lifts := p.signed_lifts.mono p.inside
  vol _ hz := (p.seen hz).vol
  vol_abs z hz := by rw [(p.seen hz).signed_abs]; exact ⟨rfl, p.ν z hz⟩
  beta := p.dilation
  unit := p.unit.mono (by change -t.g ≤ _; linarith only [p.fees, p.fee])
  unit_low := p.unit_low.mono (by change _ ≤ t.g; linarith only [p.fees, p.fee])
  derivative z _ := p.derivative z
  J _ hz := (p.seen hz).facet.J.mono (by change -t.g ≤ _; linarith only [p.fees, p.fee])
  J_inv _ hz := (p.seen hz).facet.J_inv.mono (by change -t.g ≤ _; linarith only [p.fees, p.fee])
  jac_det _ hz := (p.seen hz).det.mono (by
    change _ ≤ _ + t.g
    linarith only [p.fees, p.fee])
  left z hz := by
    change v.wing.hinge (v.warp (Solo.put z (-v.edge))) = _
    rw [Solo.put, warp_update]
    exact p.left _ hz
  right z hz := by
    change v.wing.hinge (v.warp (Solo.put z v.edge)) = _
    rw [Solo.put, warp_update]
    exact p.right _ hz
  inv_row z hz i := by
    rw [inv_entry, (p.seen hz).inv_row]
    split <;> simp
  inv_cross z hz i hi := by
    rw [inv_entry]
    exact ((p.seen hz).inv_cross i hi).ofK.mono (sub_le_sub_left p.fees_admissible _)
  inv_last z hz := by
    rw [inv_entry]
    exact (p.seen hz).inv_last.ofK.mono (sub_le_sub_left p.fees_admissible _)

end Archive
end View
end

/-!
## Act: Organization of the calibration proof; entropy and pitch

We use `Act` to keep track of scratch context for verifying the guarantees.
This file covers range bounds, score cases, and window constants.
-/

section
namespace Skin

open Head Geo DSL Ultra ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}
variable [Pen.Press] [Camera]

/-! ## Exponents -/

section
variable (s : Skin m)

/-- Nominal hard frequency price. -/
abbrev hard := s.f * Spice.hard m
abbrev dilation := s.f * Spice.dilation m
abbrev pitch := s.f * pitchFee m
abbrev tol := Roll.tol m s.f

/-- Basic geometric disc cost. -/
abbrev rangeWidth := s.f * (db m * 2.1)

/-- The width used in the extra-clock driven case. -/
abbrev shortWidth := s.f * (db m * 2.15)
abbrev rateLo := s.f * (db m * c 6)
abbrev rateHi := s.f * (db m * c 10)

end

abbrev podium (s : Skin m) (h : Hue m) := s.f * (2.01 * h.band.scale)
abbrev fineFee (s : Skin m) := s.fee / 100

/-- Raw ingredients. -/
structure Cast (s : Skin m) (p : Concert m) : Prop extends s.Setting p.A p.d where
  ready : p.Ready
  f : s.f = p.f
  well : s.b.Well s.f p.A
  copy : ∃ w, s.b.Copy w
  spindle (h) : s.b.spindle h = (p.picture h.band).spindle h.seat

/-- Working context, after geometric preparation. -/
structure Act (s : Skin m) (p : Concert m) : Prop extends s.Cast p where
  rack (h) : (s.perch h).Rack p.A.gCart (s.podium h) s.fineFee
  scroll (h) : (s.perch h).Scroll (s.podium h) s.fineFee
  propels (h) : s.enjoys h → s.Propels h s.rangeWidth
  time (h) (a) : s.b.Lit h a → Price 0 a.2
  edge_price (h) : Price 0 (s.edge h)
  unit_price : Price (-s.fineFee) s.kit.unit
  unit_low : Low s.fineFee s.kit.unit

/-- Working at a mode. -/
structure Playing [E.Size] (s : Skin m) (p : Concert m) (i : Mode m K) : Prop
    extends s.Act p, s.Legal i where
  int : CartInt i

/-- Working in the window of a mode. -/
structure Local [E.Size] (s : Skin m) (p : Concert m) (i : Mode m K) (z : K4) : Prop
    extends s.Playing p i where
  here : z ∈ (s.window i).S

variable {p : Concert m} {s : Skin m}

theorem cast_session [Flute] [Heads] (r : p.Ready) (b : s.b = p.roll) (f : s.f = p.f)
    (h : s.Setting p.A p.d) : s.Cast p where
  toSetting := h
  ready := r
  f := f
  well := by rw [b, f]; exact r.receipt.well
  copy := by rw [b]; exact ⟨_, r.receipt.copy⟩
  spindle := by rw [b]; exact r.receipt.spindle

namespace Cast

variable (g : s.Cast p)
include g

theorem pos : 0 < s.f := g.well.register.pos

theorem fee_pos : 0 < s.fee := by eprice [g.pos]

theorem cost_pos : 0 < s.cost := by eprice [g.pos]

end Cast

namespace Act

variable (g : s.Act p)
include g

theorem width_le (r η) : s.width r η ≤ s.baseWidth := by
  unfold width
  split
  · eprice [g.pos]
  · rfl

variable [E.Size] {i : Mode m K}

theorem playing (h : s.plan.Has i) : s.Playing p i :=
  ⟨g, h.2, h.1⟩

theorem entropy [ClockTheory] : Clock.Weight s.plan.range s.cost := by
  apply ((Roll.weight_dial g.well.register).mono (show _ ≤ s.cost by eprice [g.pos])).of_subset
  intro i hi
  change s.Legal i at hi
  refine ⟨hi.range, hi.band.1.mono (by eprice [g.pos]), fun j => ?_⟩
  rw [hi.other]
  exact .zero

theorem price (hi : s.Legal i) : Price (-s.cost) i := by
  apply price_pi_iff.mpr
  intro j
  obtain ⟨q, rfl⟩ := (dial m).surjective j
  match q with
  | .inl q =>
    have o := hi.range.pays g.well.register q
    unfold score Score.readDial at o
    rw [Score.write_read] at o
    rcases o with h | ⟨v, _, h⟩
    · exact h.mono (neg_nonpos.mpr g.cost_pos.le)
    · have w := Finset.single_le_sum (fun t _ => Roll.wage_nn g.pos t) (Finset.mem_univ v)
      exact h.mono (neg_le_neg ((w.trans (Roll.wage_total g.pos)).trans (by eprice [g.pos])))
  | .inr none => exact hi.band.1.mono (by eprice [g.pos])
  | .inr (some q) => rw [hi.other]; exact .zero

theorem bounded : Clock.Bounded s.plan.range :=
  ⟨_, fun _ h _ => g.price h⟩

end Act

section
omit [Pen.Press] [Camera]

variable {r : Score m K} {η : K} {h : Hue m}

theorem leading_of_sec (q : r.sec) : r.leading := by
  rw [Score.leading, (Score.sec_iff.mp q).1]; rfl

theorem single_of_sec (q : r.sec) : r.pegs = {r.anchor} :=
  Score.single_iff.mp (Score.sec_iff.mp q).1

theorem play_iff : (r h).play ↔ h ∈ r.pegs ∨ h ∈ r.masks := by
  simp only [Row.play, Bool.or_eq_true, decide_eq_true_eq, Score.mem_pegs, Score.mem_masks]

theorem play_active {d} (a : h ∈ r.active d) : (r h).play := by
  rw [play_iff]
  cases d
  · exact .inr a
  · exact .inl a

theorem play_anchor (q : r.play) : (r r.anchor).play := by
  rw [play_iff]
  by_cases e : r.pattern = .soft
  · exact .inr (Score.anchor_mask e q)
  · exact .inl (Score.anchor_peg (Score.not_soft_iff.mp e))

theorem pure_iff : Kit.pure r η ↔ r.sec ∧ r.driver = none ∧ η = 0 := by
  simp [Kit.pure, and_assoc]

theorem solo (q : r.sec) (d : r.driver = none) (a : (r h).play) : h = r.anchor := by
  rw [play_iff, single_of_sec q, Finset.mem_singleton] at a
  exact a.elim id (Score.driver_none_iff.mp d h)

theorem pure_solo (q : Kit.pure r η) (a : (r h).play) : h = r.anchor :=
  solo (pure_sec q) (pure_iff.mp q).2.1 a

end

namespace Act

variable (g : s.Act p)
include g

theorem pitch_pos : 0 < s.pitch := by eprice [g.pos]
theorem tol_pos : 0 < s.tol := by eprice [g.pos]

theorem alpha_exact : ExactPrice s.dilation s.b.alpha := by
  rw [g.well.register.alpha]; exact .mon _

theorem pitch_exact : ExactPrice s.pitch s.b.pitch := by
  rw [g.well.register.pitch]; exact .mon _

theorem root_price : ExactPrice ((s.dilation - s.pitch) / 2) s.b.root := by
  have e : ExactPrice (s.dilation - s.pitch) (s.b.root ^ 2) :=
    g.well.register.root.symm ▸ (g.alpha_exact.div g.pitch_exact)
  have h := e.sqrt (sq_nonneg _)
  rw [K.sqrt_sq g.well.register.root_pos.le] at h
  exact h

theorem beta_limits (r) : Price s.pitch (s.b.beta r) ∧ Low s.dilation (s.b.beta r) := by
  have d : s.pitch ≤ s.dilation := by eprice [g.pos]
  unfold Roll.beta
  split
  · exact ⟨g.alpha_exact.price.mono d, g.alpha_exact.low⟩
  · have e := g.pitch_exact.mul g.root_price
    exact ⟨e.price.mono (by linarith only [d]), e.low.mono (by linarith only [d])⟩
  · exact ⟨g.pitch_exact.price, g.pitch_exact.low.mono d⟩

theorem short_le (r η) : s.shortWidth ≤ s.width r η := by
  unfold width
  split
  · rfl
  · eprice [g.pos]

end Act

omit [Pen.Press] [Camera] in
theorem beta_eq (s : Skin m) {r} (q : (r : Score m K).sec) :
    s.b.beta r = s.b.alpha := by
  rw [Roll.beta, (Score.sec_iff.mp q).1]

variable [E.Size] {i : Mode m K}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i

namespace Playing

variable (g : s.Playing p i)
include g

theorem point {z} (h : z ∈ (w).S) : s.Local p i z := ⟨g, h⟩

theorem whistle_int : IntK η := cartInt_pi.mp g.int _ ()

theorem anchor : (r (r).anchor).play := play_anchor g.play

theorem tone : ∀ d, s.b.PlaysTone s.f r d := g.well.bite.tone _ g.range

theorem holds : s.b.Holds s.f r := g.well.bite.freq _ g.range g.play

theorem ratio_exact : ExactPrice 0 (s.b.ratio r) := by
  simpa only [add_sub_cancel] using
    ExactPrice.one.add (g.holds.ratio.high (by eprice [g.pos]))

omit g [Pen.Press] [Camera] in
theorem rate_cases : (w).rate = if (r).leading then s.rateHi else s.rateLo := rfl

omit g [Pen.Press] [Camera] in
theorem rate_high (q : (r).sec) : (w).rate = s.rateHi :=
  rate_cases.trans (ite_eq_left (leading_of_sec q))

theorem rate_lo : s.rateLo ≤ (w).rate := by
  rw [rate_cases]
  split
  · eprice [g.pos]
  · rfl

theorem rate_hi : (w).rate ≤ s.rateHi := by
  rw [rate_cases]
  split
  · rfl
  · eprice [g.pos]

theorem rate_pos : 0 < (w).rate := lt_of_lt_of_le (by eprice [g.pos]) g.rate_lo

/-- Enough frequency for inversion. -/
theorem fast : Low (-(2 * (w).rate + (w).slack)) (s.b.base r) := by
  change Low (-(2 * (w).rate + 10^9 * s.fee)) _
  rw [rate_cases]
  cases h : (r).leading
  · exact (g.holds.soft h).1.mono (by rw [ite_eq_right Bool.false_ne_true]; eprice [g.pos])
  · exact (g.holds.hard h).1.mono (by rw [ite_eq_left rfl]; eprice [g.pos])

theorem speed_exact : ExactPrice (-(w).speed) (s.b.base r) := by
  change ExactPrice (-s.speed r) _
  rw [Skin.speed, neg_neg]
  exact Classical.epsilon_spec (between g.holds.plus g.fast)

theorem speed_le : (w).speed ≤ s.cost :=
  neg_le_neg_iff.mp (g.speed_exact.price_iff.mp g.holds.plus)

theorem le_speed :
    (if (w).secular then 2 * (w).rate else (w).rate) + (w).slack ≤ (w).speed := by
  have t := neg_le_neg_iff.mp (g.speed_exact.low_iff.mp g.fast)
  split
  · exact t
  · linarith only [t, g.rate_pos]

theorem sec_speed (q : (r).sec) : (w).speed = s.hard :=
  neg_injective (g.speed_exact.uniq (g.holds.sec q))

theorem n_exact : ExactPrice (-(w).speed) (w).n := by
  have h := g.speed_exact.mul g.ratio_exact
  rw [add_zero] at h
  exact h.ofK

omit g [Pen.Press] [Camera] in
theorem slack_eq : (w).slack = 10 ^ 9 * s.fee := rfl

theorem target_eq :
    (w).target = (if (r).sec then s.hard else 0) + (w).slack := by
  change (if (r).sec then (w).speed + (w).slack else (w).slack) = _
  split
  · rename_i q; rw [g.sec_speed q]
  · rw [zero_add]

theorem target_tol :
    (w).target ≤ (if (r).sec then s.hard else 0) + s.tol := by
  rw [g.target_eq, slack_eq]
  gcongr
  eprice [g.pos]

theorem target_le : (w).target ≤ s.cost := by
  rw [g.target_eq, slack_eq]
  split <;> eprice [g.pos]

theorem beta_target : Price ((w).target + 100 * s.fee) (s.b.beta r) := by
  rw [g.target_eq, slack_eq]
  split
  · rename_i q; rw [beta_eq s q]
    exact g.alpha_exact.price.mono (by eprice [g.pos])
  · exact (g.beta_limits r).1.mono (by eprice [g.pos])

theorem fineTT (z) : Price ((w).rate + 10 ^ 8 * s.fee) ((w).fineTT z - 1) := by
  change Price _ ((algebraMap K KC) (s.b.ratio r) - 1)
  rw [← map_one (algebraMap K KC), ← map_sub]
  exact g.holds.ratio.ofK.mono
    ((add_le_add_left g.rate_hi _).trans (by eprice [g.pos]))

theorem fine (z) : Price (10 ^ 8 * s.fee) ((w).fine z - 1) := by
  change Price _ ((algebraMap K KC) (s.b.ratio r ^ 2) - 1)
  rw [← map_one (algebraMap K KC), ← map_sub]
  rw [show ∀ x : K, x ^ 2 - 1 = (x - 1) * (x + 1) by intro; ring]
  exact (g.holds.ratio.mul (g.ratio_exact.price.add Price.one)).ofK.mono (by eprice [g.pos])

end Playing
end Skin
end

/-!
## Wear: Views for a concert

Calibration widths for the perch geometry; legacy views.
-/

namespace Skin

open ZoomCalc Geo Head DSL

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

/-- Price of the dilation in this score's view. -/
def age (s : Skin m) (r : Score m K) :=
  Classical.epsilon (fun t => ExactPrice t (s.b.beta r))

/-- Badge width. -/
abbrev desk (s : Skin m) (h : Hue m) := s.f * (2.02 * h.band.scale)

variable [Pen.Press] [Camera]
variable {s : Skin m} {p : Concert m}

namespace Cast

variable (g : s.Cast p)
include g

theorem hard_exact (h) : ExactPrice (-s.hard) (s.b.hard h) := by
  rw [Roll.hard, g.well.register.tier, g.well.register.n]
  simpa only [mul_zero, add_zero] using!
    (ExactPrice.mon (-s.hard)).mul (g.well.register.tau.pow (level h))

theorem fine_pos : 0 < s.fineFee := div_pos g.fee_pos (by norm_num)

theorem podium_range (h : Hue m) :
    10 * s.fineFee ≤ s.podium h ∧
    s.podium h + 10 * s.fineFee ≤ s.desk h ∧
    s.desk h ≤ s.rangeWidth := by
  have a := mul_le_mul_of_nonneg_left h.band.start_le_scale g.pos.le
  have b := mul_le_mul_of_nonneg_left h.band.scale_bounds.2.le g.pos.le
  have d : 1000 * s.fineFee ≤ s.f * Spice.start m := by eprice [g.pos]
  unfold podium desk rangeWidth
  constructor
  · linarith only [a, d, g.fine_pos]
  constructor <;> linarith only [a, b, d, g.fine_pos]

theorem podium_plus (h) : s.podium h + 10 * s.fineFee ≤ s.rangeWidth :=
  (g.podium_range h).2.1.trans (g.podium_range h).2.2

theorem podium_le (h) : s.podium h ≤ s.rangeWidth :=
  (le_add_of_nonneg_right (mul_nonneg (by norm_num) g.fine_pos.le)).trans (g.podium_plus h)

end Cast

namespace Act

variable (g : s.Act p)
include g

theorem age_exact (r) : ExactPrice (s.age r) (s.b.beta r) :=
  Classical.epsilon_spec (between (g.beta_limits r).1 (g.beta_limits r).2)

theorem age_lo (r) : s.pitch ≤ s.age r :=
  (g.age_exact r).price_iff.mp (g.beta_limits r).1

theorem age_hi (r) : s.age r ≤ s.dilation :=
  (g.age_exact r).low_iff.mp (g.beta_limits r).2

theorem safety : High (5 * s.dilation) s.kit.tiny :=
  g.tiny.high (by eprice [g.pos])

theorem setup (r) :
    (s.view r).SetUp p.A.gCart (s.podium r.anchor) s.fineFee (s.age r) where
  fee := g.fine_pos
  gap := le_trans (by eprice [g.pos]) (g.age_lo r)
  dilation := g.age_exact r
  tiny := g.safety.mono (by linarith only [g.age_hi r])
  rack := g.rack _

theorem legacy (h l) :
    (s.old h l).SetUp p.A.gCart (s.podium h) s.fineFee s.dilation where
  fee := g.fine_pos
  gap := by eprice [g.pos]
  dilation := g.alpha_exact
  tiny := g.safety
  rack := g.rack _

theorem tariff_good : (tariff m s.f).Good := by
  constructor <;> dsimp only [tariff] <;> eprice [g.pos]

theorem tariff_width : s.rangeWidth ≤ (tariff m s.f).g := by
  dsimp only [tariff]
  eprice [g.pos]

theorem archive {h} (e : s.enjoys h) {L} (hL : Price (-s.fee) L) (l) :
    (s.old h l).Archive (tariff m s.f) p.A.gCart L s.kit.cut (s.b.hard h)
      (s.podium h) s.fineFee s.dilation where
  toSetUp := g.legacy h l
  tariff := g.tariff_good
  fees := le_trans (by eprice [g.pos]) g.tariff_width
  width := (g.podium_plus h).trans g.tariff_width
  large := by dsimp only [tariff]; eprice [g.pos]
  lambda := hL.mono (neg_le_neg (le_trans (by eprice [g.pos]) g.tariff_width))
  freq := g.hard_exact h
  value := g.cut
  unit := g.unit_price
  unit_low := g.unit_low
  tent _ ha := (g.scroll h).attaches ha.1
  stable _ ha _ hy := (g.propels h e).tent ha ((mem_disc.mp hy).mono g.tariff_width)
  hinge := (g.scroll h).hinge_price
  edge := g.edge_price h
  time _ ha := g.time h _ ((g.scroll h).attaches ha.1)
  left _ ha := ((g.propels h e).beam ha.1.shine_pos).left
  right _ ha := ((g.propels h e).beam ha.1.shine_pos).right
  span _ ha _ hy := (g.propels h e).span ha hy

theorem exhibition [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] :
    s.Exhibition p.A :=
  fun _ e _ hL l => (g.archive e hL l).gallery

end Act
end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
