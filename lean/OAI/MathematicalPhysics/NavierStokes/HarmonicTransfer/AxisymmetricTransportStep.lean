module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EquationsOnInteriorWindows
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tiers
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Probe
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MillSolve

/-!
# Construction of the quiet sheet

Harvest the solution from `MillSolve`, on both desired slabs,
exposing the estimates for downstream users.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.AxisymmetricTransport.Forge

open Analysis.AsymptoticField Packet Memory
open scoped FastPack

variable [Scale]

/-!
## Estimates of the quiet sheet on the emission slab

On this slab we can use plain rate estimates even for the quiet
masses; no focus memory needed separately. Here we recover all
quiet bounds used for the emission (both standalone cell
and nominal continuum settings).
-/

section

variable [Challenge]

abbrev FlatPrice {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] [Fabric X]
    {a : Tile X} (f : Packet a) (m : ℝ) : Prop :=
  Price f (fun _ => m)

namespace FlatPrice

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] [Fabric X]
  {a : Tile X} {f : Packet a} {m : ℝ}

theorem bound (h : FlatPrice f m) : ‖f‖ ≤ m := h.norm fun _ _ => le_rfl

theorem rate {v : X} {r : ℝ} (h : FlatPrice f m) (hr : 0 < r)
    (hv : ∀ (c : Clock) (t : 𝓡), ‖t‖ ≤ r⁻¹ → t • v ∈ Fabric.dirs c) :
    Rate v (fun _ => r) f :=
  fun i => ⟨m, fun _ hx => TrigonometricField.rateAt_of_jet hx hr (h.jet hx i) (hv _)⟩

theorem base (h : FlatPrice f m) : Base f where
  real := h.single.real
  only := h.single.sole
  t := h.rate (by tfast) fun c t ht => Fabric.et c t (ht.trans (by cost_le))
  z := h.rate (by tfast) fun c t ht => Fabric.ez c t (ht.trans (by cost_le))

theorem centered (h : FlatPrice (f - (2⁻¹ : 𝓒) • 1) m) : FlatPrice f (max m 1) := by
  simpa only [sub_add_cancel] using h.add Price.one.half

end

variable {f : Qpkt} {m : ℝ}

theorem baseQ (h : FlatPrice f m) : BaseQ f where
  toBase := h.base
  q := h.rate (by tfast) fun c t ht => by
    change _ ∈ c.dirQ
    simpa [Clock.dirQ, c.dirY_zero] using ht

theorem velvet (h : FlatPrice f m) : Velvet f :=
  h.rate (by tfast) fun c t ht => by
    change _ ∈ c.dirQ
    simpa [Clock.dirQ, Clock.dirY, c.dir_zero, Real.exp_nonneg] using ht

end FlatPrice

private theorem beside {x : TZ} (hx : x ∈ slab.dom) : Beside x.2 x :=
  ⟨(recent hx.1).nearEnd, by rw [sub_self, norm_zero]; cost_le⟩

variable {w : Span} [CellCap w.slab]
  [Layout] [KPop] [DPop] [PadPop] [Vacuum] [AxisymmetricTransport]

structure Hand (a : Basis w) (d : Sheet w.tile) : Prop extends Result a d where
  cut : Cut (v := Span.last) d emission

namespace Hand

variable {d : Sheet w.tile} {a : Basis w} (hd : Hand a d)
include hd

theorem law [ExteriorPotential.Global] [ExteriorPotential.SliceAPI] :
    emission.Law := hd.cut.law hd.toForged

theorem design : emission.Spec := hd.cut.spec hd.spec

private theorem edge {f : Packet w.slab} {g : Skt} {p} {m} (s : Sync Set.univ f g)
    (hf : Price f p) (hp : ∀ c, p c ≤ m) : FlatPrice g m :=
  (s.price hd.cut.base hf).mono hp

private theorem body {f : w.slab.Qpkt} {g : Qpkt} {p} {m} (s : Sync Set.univ f g)
    (hf : Price f p) (hp : ∀ c, p c ≤ m) : FlatPrice g m :=
  (s.price hd.cut.lane hf).mono hp

theorem bed_iY : FlatPrice (iY - (2⁻¹ : 𝓒) • 1) ‖P‖⁻¹ :=
  hd.edge (hd.cut.iY.sub (.smul .one _)) hd.height fun _ => by cost_le

theorem bed_oY : FlatPrice (oY - (2⁻¹ : 𝓒) • 1) (Real.exp (-0.4)) :=
  hd.edge (hd.cut.oY.sub (.smul .one _)) hd.depth fun _ => by cost_le

theorem bed_iF : FlatPrice iF ‖P‖⁻¹ :=
  hd.edge hd.cut.iF hd.flux fun _ => by cost_le

theorem bed_oF : FlatPrice oF (Real.exp (-0.4)) :=
  hd.edge hd.cut.oF hd.outer fun _ => by cost_le

theorem bed_ip : FlatPrice ip ‖P‖⁻¹ :=
  hd.edge hd.cut.ip hd.ip fun _ => by cost_le

theorem bed_op : FlatPrice op ‖P‖⁻¹ :=
  hd.edge hd.cut.op hd.op fun _ => by cost_le

theorem bed_jump : FlatPrice jump ‖P‖ :=
  hd.edge hd.cut.jump hd.jump fun _ => by cost_le

variable (b : Block) (i : Strip)

theorem bed_v0 : FlatPrice (v0 b i) ‖P‖ :=
  hd.body (hd.cut.v0 b i) (hd.v0 b i) fun _ => le_rfl

theorem bed_vel : FlatPrice (u b i - v0 b i) ‖P‖⁻¹ :=
  hd.body ((hd.cut.u b i).sub (hd.cut.v0 b i)) (hd.vel b i) fun _ => by cost_le

theorem bed_u : FlatPrice (u b i) ‖P‖ :=
  hd.body (hd.cut.u b i) (hd.u b i) fun _ => le_rfl

theorem bed_del : FlatPrice (del b i) ‖P‖⁻¹ :=
  hd.body (hd.cut.del b i) (hd.offset b i) fun _ => by cost_le

theorem bed_Y : FlatPrice (Y b i - (2⁻¹ : 𝓒) • 1) (Real.exp (-0.4)) :=
  hd.body ((hd.cut.Y b i).sub (.smul .one _)) (hd.level b i) fun _ => by cost_le

theorem bed_p : FlatPrice (p b i) ‖P‖⁻¹ :=
  hd.body (hd.cut.p b i) (hd.pressure b i) fun _ => by cost_le

theorem bed_shift : FlatPrice (shift b i) (‖Qcut‖ * ‖P‖) := by
  refine ((hd.cut.shift b i).price hd.cut.lane (hd.shift b i)).mono_at fun x hx => ?_
  have hl : Recent (whenAt x) := recent hx.1.1.1
  cost_le [hl]

theorem bed_dz_shift : FlatPrice (dz (shift b i)) (‖P‖⁻¹ ^ 2) :=
  hd.body (hd.cut.shift b i).dz (hd.dz_shift b i) fun _ => le_rfl

theorem static : dt (v0 b i) = 0 :=
  ((hd.cut.v0 b i).dt isOpen_univ).transfer hd.cut.lane .zero (hd.dt_v0 b i)

theorem dt_u : ‖dt (u b i)‖ ≤ ‖P‖⁻¹ := by
  have h := (hd.bed_vel b i).dt
  rw [map_sub, hd.static, sub_zero] at h
  exact h.norm fun _ _ => by cost_le

theorem dz_u : ‖dz (u b i)‖ ≤ ‖P‖⁻¹ ^ 2 := by
  have hv : Price (dz (v0 b i)) Clock.vz :=
    (hd.cut.v0 b i).dz.price hd.cut.lane (hd.dz_v0 b i)
  have h := (hd.bed_vel b i).dz.add hv
  rw [map_sub, sub_add_cancel] at h
  exact h.norm fun _ _ => by cost_le

theorem shift_size {x} (hx : x ∈ qSlab.dom) :
    ‖shift b i 0 x‖ ≤ ‖P‖ * ‖emissionTimescale‖ := by
  have ht : ‖origin - Frame.t x‖ ≤ ‖emissionTimescale‖ := um_sub origin_le (Time.norm_le hx.1.1.1)
  change ‖emission.shift b i 0 x‖ ≤ _
  rw [hd.design.shift_apply b i hx]
  refine um_add ?_ ?_
  · rw [mul_comm ‖P‖]
    exact norm_mul_le_of_le (by rwa [norm_algebraMap']) ((hd.bed_v0 b i).apply hx 0)
  · exact ((hd.bed_del b i).apply hx 0).trans (by tfast)

theorem norm_shift : ‖shift b i‖ ≤ ‖P‖ * ‖emissionTimescale‖ := by
  rw [(hd.bed_shift b i).single.sole.norm]
  exact TrigonometricField.norm_le fun _ hx => hd.shift_size b i hx

theorem center {x} (hx : x ∈ qSlab.dom)
    (hz : ‖Frame.z x‖ ≤ Real.exp (Ex.P + 0.1 * Ex.Qcut)) :
    ‖emission.masked b i 0 x - 1‖ ≤ Real.exp (-0.8 * Ex.Qcut) := by
  let z := Frame.z x + cre (emission.shift b i 0 x)
  have hz' : ‖z‖ ≤ Real.exp (Ex.P + 0.1 * Ex.Qcut) :=
    um_add hz ((norm_cre_le _).trans ((hd.shift_size b i hx).trans (by tfast)))
  have hw : ‖window b i x.2 z - 1‖ ≤ Real.exp (-0.8 * Ex.Qcut) := by
    have ht := fastProfile_lip (z / (P * x.2)) 0
    rw [fastProfile_zero, sub_zero, norm_div, pq_norm (norm_of_mem_qBand hx.2)] at ht
    unfold window
    split
    · rw [sail_eq_one (hz'.trans_lt (by tfast)), sub_self]; tfast
    split
    · exact ht.trans (by cost_le [hz'])
    · rw [sub_self]; tfast
  rw [hd.design.masked_apply b i hx]
  have hj := (hd.bed_dz_shift b i).apply hx 0
  simpa only [map_one] using mask_near (norm_window ..) (hj.trans (by tfast)) hw

theorem velvet : BedVelvet where
  y_Y b i := (hd.bed_Y b i).centered.velvet
  y_p b i := (hd.bed_p b i).velvet
  y_u b i := (hd.bed_u b i).velvet
  y_shift b i := (hd.bed_shift b i).velvet

private theorem body_jet {f : w.slab.Qpkt} {g : Qpkt}
    (s : Sync Set.univ f g) (hf : Single f)
    (h : ∀ x ∈ w.slab.qSlab.dom, Recent (whenAt x) → JetBound (whenAt x).dirQ (f 0) x 1) :
    FlatPrice g 1 := by
  refine Price.of_jet (s.single hd.cut.lane hf) fun x hx =>
    (h x (hd.cut.lane hx) (recent hx.1.1.1)).congr
      ((s.symm 0).eventuallyEq isOpen_univ hx (hd.cut.lane hx) trivial)

variable [Scope w] [LayoutBounds]

theorem bed_masked : FlatPrice (masked b i) 1 :=
  hd.body_jet (hd.cut.masked b i) (hd.good.single_masked b i) fun _ => hd.mask_jet b i

variable [FilmPopBounds]

theorem bed_m : FlatPrice (m b i) 1 :=
  hd.body_jet (hd.cut.m b i) (hd.good.single_m b i) fun _ => hd.m_jet b i

variable [BankPopBounds] [PadPopBounds]

theorem profile : BedProfile where
  v0_apply := hd.design.v0_apply
  shift_apply := hd.design.shift_apply
  masked_apply := hd.design.masked_apply
  m_apply := hd.design.m_apply
  masked_banked {b i} hb x hx := by
    change ‖emission.masked b i 0 x - _‖ ≤ _
    erw [(hd.cut.masked b i).on hd.cut.lane hx 0]
    exact (hd.loaded b i).h_banked (hd.cut.lane hx) (beside hx.1.1) hb
  masked_center := hd.center
  Y_approx b i x hx := by
    change ‖emission.Y b i 0 x - _‖ ≤ _
    erw [(hd.cut.Y b i).on hd.cut.lane hx 0]
    exact le_trans (hd.peel_Y b i (hd.cut.lane hx) (beside hx.1.1)) (by tfast)

theorem norm_dt_oY : ‖dt oY‖ ≤ Real.exp (-1.8 * Ex.P) := by
  rw [hd.bed_oY.centered.single.dt.sole.norm]
  refine TrigonometricField.norm_le fun x hx => ?_
  change ‖dt emission.oY 0 x‖ ≤ _
  erw [(hd.cut.oY.dt isOpen_univ).on hd.cut.base hx 0]
  exact hd.dt_oY (hd.cut.base hx) (beside hx).1

theorem norm_dt_Y : ‖dt (emission.Y b i)‖ ≤ Real.exp (-1.8 * Ex.P) := by
  refine Packet.norm_le fun j x hx => ?_
  erw [((hd.cut.Y b i).dt isOpen_univ).on hd.cut.lane hx j]
  exact (hd.slope_Y b i (hd.cut.lane hx) (beside hx.1.1).1).1.norm j

theorem norm_dz_Y : ‖dz (emission.Y b i)‖ ≤ Real.exp (-2.8 * Ex.P) := by
  refine Packet.norm_le fun j x hx => ?_
  erw [(hd.cut.Y b i).dz.on hd.cut.lane hx j]
  exact (hd.slope_Y b i (hd.cut.lane hx) (beside hx.1.1).1).2.norm j

theorem est [ExteriorPotential.Global] [ExteriorPotential.SliceAPI] : BedEst where
  base_iY := hd.bed_iY.centered.base
  base_oY := hd.bed_oY.centered.base
  base_iF := hd.bed_iF.base
  base_oF := hd.bed_oF.base
  base_ip := hd.bed_ip.base
  base_op := hd.bed_op.base
  base_jump := hd.bed_jump.base
  base_Y b i := (hd.bed_Y b i).centered.baseQ
  base_p b i := (hd.bed_p b i).baseQ
  base_u b i := (hd.bed_u b i).baseQ
  base_m b i := (hd.bed_m b i).baseQ
  base_del b i := (hd.bed_del b i).baseQ
  base_shift b i := (hd.bed_shift b i).baseQ
  base_v0 b i := (hd.bed_v0 b i).baseQ
  base_masked b i := (hd.bed_masked b i).baseQ

  norm_iY_sub := hd.bed_iY.bound
  norm_oY_sub := hd.bed_oY.bound
  norm_iF := hd.bed_iF.bound
  norm_oF := hd.bed_oF.bound
  norm_ip := hd.bed_ip.bound
  norm_op := hd.bed_op.bound
  norm_v0 b i := (hd.bed_v0 b i).bound
  norm_u_sub b i := (hd.bed_vel b i).bound
  norm_del b i := (hd.bed_del b i).bound
  norm_shift := hd.norm_shift
  norm_dz_shift b i := (hd.bed_dz_shift b i).bound
  norm_masked b i := (hd.bed_masked b i).bound
  norm_m b i := (hd.bed_m b i).bound
  norm_Y_sub b i := (hd.bed_Y b i).bound
  norm_p b i := (hd.bed_p b i).bound

  norm_dt_u := hd.dt_u
  norm_dz_u := hd.dz_u
  norm_dt_oY := hd.norm_dt_oY
  norm_dt_Y b i := hd.norm_dt_Y b i
  norm_dz_Y b i := hd.norm_dz_Y b i
  dt_v0 := hd.static

  shift_eq := hd.law.shift_eq
  masked_eq b i := by rw [mul_comm]; exact hd.law.masked_eq b i

end Hand

end

/-!
## Nominal bed on the incoming slab

Restrict the nominal solve; recover estimates, including:
* Plain rates on edge quantities, height, velocity error;
* Focus-memory rate on mass; the nominal memory allowance dominates
  here even in the regions where the actual focus memory will be hot;
* Fast pad mass: this nominal padding is an accurate source for the
  chosen stiffness pencil in the actual incoming solve.
-/

open FocusingFixedPoint (nominal memBox)

/-! ## Weaver to focus rates -/

namespace Comparison

theorem dir (x : TZ) : FocusingFixedPoint.chart.dir x ⊆ chart.dir x :=
  fun _ h => ⟨le_trans (show _ ≤ (FocusingFixedPoint.chart.τ x.1)⁻¹ from h.1)
    (by cost_le : _ ≤ (chart.τ x.1)⁻¹),
    le_trans (show _ ≤ (FocusingFixedPoint.chart.ζ x)⁻¹ from h.2)
    (by cost_le : _ ≤ (chart.ζ x)⁻¹)⟩

theorem dirQ (x) : FocusingFixedPoint.chart.dirQ x ⊆ chart.dirQ x :=
  fun _ h => ⟨⟨dir _ h.1.1, le_trans h.1.2 (by tfast : FocusingFixedPoint.chart.y ≤ chart.y)⟩, h.2⟩

variable {a : Atlas} {x : TZYQ}

open Filter Topology

private theorem probe {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {D} {g : E → TZYQ} {u}
    (p : FocusingFixedPoint.chart.Probe a x D g u) :
    chart.Probe a x D g u where
  hit := p.hit
  map := p.map.mono (dirQ x)
  cool hs _ := by
    by_cases h : FocusingFixedPoint.chart.Hot a x
    · have hb := ((p.hot h).mono (by tfast : ‖Om‖⁻¹ ≤ ‖emissionTimescale‖)).cjet
        (by rw [Function.comp_apply, p.hit, Chart.branch_self]; exact h.norm_b)
      have ht := hb.mul (p.jet_q h.dom)
      have hR : ‖emissionTimescale‖ * 1 ≤ chart.width a x / chart.B :=
        (div_le_div_of_nonneg_right
          ((chart.base_le_length a).trans (chart.length_le_width a x))
          chart.B_pos.le).trans' (by tfast)
      refine (ht.mono hR).toOffset.congr ?_
      have hne : x.2 ≠ 0 := qBand.ne h.dom
      filter_upwards [p.tendsto.snd_nhds.eventually (isOpen_ne.mem_nhds hne)] with e he
      simp [Chart.branch, Chart.bar, FocusingFixedPoint.chart, he]
    · exact (p.cool hs h).mono (div_le_div_of_nonneg_right
        (max_le (chart.le_width a x) (le_max_right ..)) chart.B_pos.le)
  hot h := by have := h.mode; contradiction

theorem memory {v : Tile TZYQ} {f : Packet v} {m} (sf : Single f)
    (h : Pays (chart.key a x) f m) : Pays (FocusingFixedPoint.chart.key a x) f m := by
  have h0 : (chart.key a x).Sees (f 0) m := by simpa [LWeight.zero] using h.sees 0
  rw [sf.sole.single]
  exact Pays.single_zero (k := FocusingFixedPoint.chart.key a x) h.mem
    (.of_probe h0.reg fun hD hp => h0.probe hD (probe hp))

variable [Challenge] (hw : Challenge.goal = .wide)

include hw

theorem edge {f : Packet FocusingFixedPoint.win.slab} {p}
    (hf : Price f p) {x} (hx : x ∈ FocusingFixedPoint.win.slab.dom) :
    Pays (FocusingFixedPoint.chart.box x) f (p (tick x.1)) :=
  (hf.pays hx).mono_box (Fabric.zero _)
    (show FocusingFixedPoint.chart.dir x ⊆ (tick x.1).dir from (Extended.dir hw x).symm ▸ dir x)

theorem tweak (x : TZYQ) : FocusingFixedPoint.chart.dirQ x ⊆ (tick x.1.1.1).tweakQ := by
  intro _ h
  exact ⟨⟨(Extended.dir hw x.1.1).symm ▸ dir _ h.1.1, h.1.2⟩, h.2⟩

theorem lane {f : FocusingFixedPoint.win.slab.Qpkt} {p}
    (hf : Price f p) (hx : x ∈ FocusingFixedPoint.win.slab.qSlab.dom) :
    Pays (FocusingFixedPoint.chart.boxQ x) f (p (tick x.1.1.1)) :=
  (hf.pays hx).mono_box (Fabric.zero _) ((tweak hw x).trans (Clock.tweakQ_sub _))

end Comparison

variable [Challenge]

/-! ## Mass and padded stripe -/

namespace Loaded

variable [KPop] [DPop] [PadPop] [Layout] [LayoutBounds]
  {w : Span} [CellCap w.slab] {b : Block} {i : Strip}
  {δ j h m : w.slab.Qpkt} (s : Loaded b i δ j h m)
  (hw : Challenge.goal = .wide) {x : TZYQ}

section Support

include hw

omit [Layout] [LayoutBounds] in
private theorem peaked [BankPopBounds] (hb : banked b i)
    (ha : amp b i x ≠ 0) : FocusingFixedPoint.Peaked x.2 := by
  obtain rfl : i = .rc := (banked_iff.mp hb).2
  rw [amp_wide b _ hw] at ha
  rcases (BankPopBounds.is_bankPop b).short ha with h | h
  · exact .inl (h.trans (by tfast))
  · exact .inr (h.1.trans (by tfast))

include s
variable [FilmPopBounds]

private theorem mem_pre (hx : x ∈ w.slab.qSlab.dom) :
    Pays (memBox b i x) m (wash b i δ x) :=
  Comparison.memory s.single_m (s.mem hw hx)

variable [PadPopBounds]

theorem mass [BankPopBounds] (hx : x ∈ w.slab.qSlab.dom) :
    Pays (memBox b i x) m (FocusingFixedPoint.baseWeight b i x.1.1 x.2) := by
  refine (s.mem_pre hw hx).mono ?_
  unfold FocusingFixedPoint.baseWeight
  by_cases hz : wash b i δ x = 0
  · rw [hz]; split_ifs <;> tfast
  have ha := (wash_ne hz).1
  have hl := s.lands hw hx hz
  rw [ξ, Atlas.A, Itin.cyl_v, Itin.design_eq b i (stripe hw ha), Itin.slope] at hl
  rcases hl with ⟨hb, he⟩ | ⟨hp, he⟩
  · rw [ite_eq_right (not_padded hb), one_mul] at he
    rw [ite_eq_left ⟨hb, peaked hw hb ha, he.trans (by tfast)⟩]
    exact (wash_le ..).trans ((amp_cap hx.1.2).trans (by tfast))
  · rw [ite_eq_left hp] at he
    rw [ite_eq_right (fun h => not_banked hp h.1), ite_eq_left ⟨hp, he⟩]
    exact (wash_le ..).trans (amp_fast (not_banked hp) hx.1.2)

theorem quiet [Differential] (hp : padded b i) (hx : x ∈ w.slab.qSlab.dom) :
    Pays (memBox b i x) (dz m) (Real.exp (-2.4 * Ex.P)) := by
  have hm := (s.mem hw hx).mono ((wash_le ..).trans (amp_fast (not_banked hp) hx.1.2))
  refine Comparison.memory s.single_m.dz ((Differential.dz_cool hm (not_hot b i x)).mono ?_)
  have hl := (chart.le_length (Itin.cyl b i)).trans (chart.length_le_width _ x)
  rw [Itin.cyl_μ, Itin.slope, ite_eq_left hp] at hl
  cost_le [hl, (chart.length_pos (Itin.cyl b i)).le]

end Support

section PadShape

omit [Challenge] [KPop] [DPop] [PadPop] [Layout] [LayoutBounds] in
private theorem stiff_match {t} (ht : t ∈ FocusingFixedPoint.win.tile.dom) :
    ‖fastProfile (-t) - FocusingFixedPoint.stiff t / S‖ ≤ ‖S‖⁻¹ ^ 2 := by
  rcases le_total (-t) s1 with h|h
  · rw [fastProfile_eq _ h, FocusingFixedPoint.stiff, mul_div_cancel_left₀ _ (cpowN_pos _).ne',
      sub_eq_add_neg Qcut, sub_self, norm_zero]
    · exact sq_nonneg _
    · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cpowN_pos _).le)
        (by norm_num)).trans (neg_nonneg.mpr (FocusingFixedPoint.time_neg ht).le)
  · have hh := norm_mono (cpowN_pos _).le h
    rw [norm_neg] at hh
    have hd := fastProfile_decay (-t)
    rw [norm_neg] at hd
    have sq : Real.sqrt (‖Qcut‖ / max ‖Qcut‖ ‖t‖) ≤ ‖S‖⁻¹ ^ 2 :=
      (Real.sqrt_le_iff ..).mpr ⟨sq_nonneg _, by cost_le [hh]⟩
    refine um_sub (hd.trans sq) ?_
    rwa [norm_div, FocusingFixedPoint.norm_stiff ht, mul_div_cancel_left₀ _ (by tfast : 0 < ‖S‖).ne']

variable (hp : padded b i) (hx : x ∈ w.slab.qSlab.dom)
  (ht : x.1.1.1 ∈ FocusingFixedPoint.win.tile.dom) (hf : FocusingFixedPoint.Focus x.1.1)

include s hw hp hx ht hf

private theorem paint_match :
    ‖paint b i δ x - FocusingFixedPoint.stiff x.1.1.1 / S‖ ≤ ‖S‖⁻¹ ^ 2 := by
  obtain ⟨hb, rfl⟩ := padded_iff.mp hp
  have hd : b ≠ .outer := by rcases hb with rfl|rfl <;> decide
  refine um_trans ?_ (stiff_match ht)
  rw [paint, window, ite_eq_right (not_banked hp), ite_eq_left (And.intro hp hw),
    ξ, Atlas.A, Itin.cyl_v, LayoutBounds.pad hd]
  apply (fastProfile_lip ..).trans
  have hq := norm_of_mem_qBand hx.2
  rw [div_sub' (pq_ne hq), mul_comm (P * x.2), neg_mul, sub_neg_eq_add, add_assoc,
    sub_add_add_cancel, norm_div, pq_norm hq]
  have hs := IsUltrametricDist.norm_add_le_max x.1.1.2 (cre (δ 0 x))
  cost_le [hs, hf.2, s.δ_small hx]

private theorem h_match :
    ‖h 0 x - (FocusingFixedPoint.stiff x.1.1.1 / S : 𝓡)‖ ≤ ‖S‖⁻¹ ^ 2 := by
  rw [s.h_eq hx]
  exact mask_near (norm_paint ..) ((s.j_price.apply hx 0).trans (by tfast))
    (s.paint_match hw hp hx ht hf)

variable [PadPopBounds]

theorem shape :
    ‖m 0 x - ((if b = .cap then FocusingFixedPoint.stiff x.1.1.1 * qPad x.2 else 0) / P ^ 2 : 𝓡)‖ ≤
      max (Real.exp (-5)) (Real.exp (-0.010) * ‖FocusingFixedPoint.stiff x.1.1.1‖) / ‖P‖ ^ 2 := by
  obtain ⟨hb, rfl⟩ := padded_iff.mp hp
  let M := padPop b x.1.2 x.2
  rw [s.m_eq hx, amp_wide _ _ hw]
  refine um_via (((M * (FocusingFixedPoint.stiff x.1.1.1 / S)) : 𝓡) : 𝓒) ?_ ?_
  · change ‖(M : 𝓒) * _ - _‖ ≤ _
    rw [map_mul, ← mul_sub, norm_mul, norm_algebraMap']
    have ha : ‖M‖ ≤ ‖S / P ^ 2‖ := PadPopBounds.padPop_le b hx.1.2 _
    cost_le [ha, s.h_match hw hp hx ht hf]
  rw [← map_sub, norm_algebraMap']
  unfold M padPop
  rcases hb with rfl | rfl
  · rw [ite_eq_right (by decide), zero_div, sub_zero, padEnergy]
    simp only [shadeCoeff, norm_mul, norm_div]
    cost_le [(PadPopBounds.norm_shade hx.1.2).le, PadPopBounds.qPad_le x.2]
  · rw [ite_eq_left rfl, padEnergy]
    have hz : S ≠ 0 := (cpowN_pos _).ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_right_comm S,
      mul_div_cancel₀ _ hz, sub_self, norm_zero]
    cost_le

omit ht hf in
theorem shade [FilmPopBounds] (hb : b = .spin) :
    Pays (memBox b i x) m (1 / FocusingFixedPoint.depth x.1.2 / ‖P‖ ^ 2) := by
  obtain ⟨_, rfl⟩ := padded_iff.mp hp
  subst b
  refine (s.mem_pre hw hx).mono ((wash_le ..).trans ?_)
  rw [amp_wide _ _ hw, filmPop, padPop, padEnergy]
  simp only [shadeCoeff, norm_mul, norm_div]
  cost_le [(PadPopBounds.norm_shade hx.1.2).le, PadPopBounds.qPad_le x.2]

end PadShape
end Loaded

/-! ## Estimates for the incoming solver -/

private theorem tail (hw : Challenge.goal = .wide) {t : 𝓡} (ht : ‖t‖ = ‖Dawn‖) :
    ‖Dawn‖ ≤ ‖(tick t).scale‖ := by
  rw [Extended.raw hw]
  exact ht ▸ chart.norm_le_S t

variable [Layout] [KPop] [DPop] [PadPop] [Vacuum] [FocusingFixedPoint.Nominal]

structure Incoming (a : Basis Nom.win) (d : Sheet Nom.win.tile) : Prop extends Result a d where
  cut : Cut d nominal
  wide : Challenge.goal = .wide

namespace Incoming

open FocusingFixedPoint.Baseline (Edge Fluid)

variable {a : Basis Nom.win} {d : Sheet Nom.win.tile} (h : Incoming a d)

include h

theorem top {x} (hx : x ∈ FocusingFixedPoint.win.slab.dom) :
    Pays (FocusingFixedPoint.chart.box x) (2 * nominal.oY - 1) (tick x.1).depth :=
  Comparison.edge h.wide
    (((Sync.ofNat 2).mul h.cut.oY).sub .one |>.price h.cut.base h.depth.double) hx

theorem edge {x} (hx : x ∈ FocusingFixedPoint.win.slab.dom) : Edge nominal x := by
  have hi := Comparison.edge h.wide (h.cut.iF.price h.cut.base h.flux) hx
  have ho := Comparison.edge h.wide (h.cut.oF.price h.cut.base h.outer) hx
  exact
    { iY := (Comparison.edge h.wide
        (((Sync.ofNat 2).mul h.cut.iY).sub .one |>.price h.cut.base h.height.double) hx).mono
          (by cost_le)
      oY := (h.top hx).mono (by cost_le)
      iF := hi.mono (by cost_le [(Extended.raw h.wide x.1).ge])
      oF := ho.mono (by cost_le)
      iF_seam := fun ht => hi.mono (by cost_le [tail h.wide ht])
      oF_seam := fun ht => ho.mono (by cost_le [tail h.wide ht]) }

variable {x : TZYQ}

theorem delay (b i) (hx : x ∈ FocusingFixedPoint.win.slab.qSlab.dom) :
    Pays (FocusingFixedPoint.chart.boxQ x) (nominal.del b i) (tick x.1.1.1).offset :=
  Comparison.lane h.wide ((h.cut.del b i).price h.cut.lane (h.offset b i)) hx

theorem speed (b i) (hx : x ∈ FocusingFixedPoint.win.slab.qSlab.dom) :
    Pays (FocusingFixedPoint.chart.boxQ x) (nominal.u b i - nominal.v0 b i) (tick x.1.1.1).vel :=
  Comparison.lane h.wide (((h.cut.u b i).sub (h.cut.v0 b i)).price h.cut.lane (h.vel b i)) hx

theorem extra : FocusingFixedPoint.NomExtra where
  del b i _ hx := (h.delay b i hx).mono (by cost_le)
  del_seam b i _ hx ht := (h.delay b i hx).mono (by cost_le [tail h.wide ht])
  u_seam b i _ hx ht := (h.speed b i hx).mono (by cost_le [tail h.wide ht])
  oY_seam hx ht := (h.top hx).mono (by cost_le [tail h.wide ht])

variable [Scope Nom.win] [LayoutBounds] [BankPopBounds] [PadPopBounds] [FilmPopBounds]

theorem fluid (b i) (hx : x ∈ FocusingFixedPoint.win.slab.qSlab.dom) : Fluid nominal b i x := by
  have hy := ((h.cut.Y b i).sub (.smul .one _)).price h.cut.lane (h.level b i)
  have hd := hy.dz
  rw [map_sub, map_smul, pd_one, smul_zero, sub_zero] at hd
  have hs := Comparison.lane h.wide hd hx
  have he := Extended.raw h.wide x.1.1.1
  exact
    { Y := (Comparison.lane h.wide hy.double hx).mono (by cost_le)
      u := (h.speed b i hx).mono (by cost_le [he.ge, FocusingFixedPoint.norm_time_ge hx.1.1.1])
      slope := by
        by_cases hl : NearEnd (tick x.1.1.1)
        · have h₁ := (h.slope_Y b i (h.cut.lane hx) hl).2
          have h₂ := h₁.mono_box (Clock.tweakQ_zero _) (Comparison.tweak h.wide x)
          exact ((h.cut.Y b i).dz.pays hx h₂).mono (by tfast)
        · exact hs.mono (by cost_le [(lt_of_not_ge hl).le])
      clear_slope := fun hn => hs.mono (by cost_le [he.ge, (lt_of_not_ge hn).le])
      clear_curvature := fun hn => (Comparison.lane h.wide hd.dz hx).mono
        (by cost_le [he.ge, (lt_of_not_ge hn).le]) }

theorem facts : FocusingFixedPoint.NomFacts where
  baseline := {
    edge := h.edge
    fluid := fun b i => h.fluid b i
    mass := fun b i _ hx => (h.cut.m b i).pays hx ((h.loaded b i).mass h.wide (h.cut.lane hx))
    heavy := by
      intro b i x hp hx
      have ht := h.cut.lane hx
      have st := h.loaded b i
      have := h.theory h.wide
      exact {
        shade := fun hb => (h.cut.m b i).pays hx (st.shade h.wide hp ht hb)
        quiet := fun _ => (h.cut.m b i).dz.pays hx (st.quiet h.wide hp ht)
        shape := fun hf => by
          rw [(h.cut.m b i).on h.cut.lane hx]
          exact st.shape h.wide hp ht hx.1.1.1 hf
      }
  }

end Incoming
end HarmonicTransfer.AxisymmetricTransport.Forge

/-! ## Construction steps -/

public section

namespace HarmonicTransfer.AxisymmetricTransport

open Analysis.AsymptoticField Forge Filter

theorem short_step : WStep
    (NarrowOnly LayoutBounds BankPopBounds PadPopBounds FilmPopBounds
      ExteriorPotential.Global ExteriorPotential.LowQual
        ExteriorPotential.LowSize ExteriorPotential.SliceAPI)
    (AxisymmetricTransport BedLaw BedProfile BedVelvet : BedEst) := by
  filter_upwards
  intros
  have hn := NarrowOnly.eq
  have theory : Challenge.goal = .wide → Memory.Theory := by rw [hn]; intro; contradiction
  have := short_scope hn
  obtain ⟨a⟩ := Reference.basis Span.last
  obtain ⟨boats⟩ := Short.fleet hn a
  obtain ⟨dye⟩ := dye theory a
  obtain ⟨d, hd⟩ := forge boats dye
  let : AxisymmetricTransport := d.toBed
  have h : Hand a d := ⟨⟨hd, theory⟩, Cut.self Set.subset_union_left⟩
  exact ⟨‹AxisymmetricTransport›, ⟨h.law, hd.start⟩, h.profile, h.velvet, h.est⟩

-- With `preCap`, the directions tested in qSlab don't depend
-- on the span. Keep spans abstract for a cheap comparison.
private theorem pre_sub [Scale] (v w : Span) :
    letI := preCap v.slab
    letI := preCap w.slab
    v.slab.qSlab.cap ⊆ w.slab.qSlab.cap := Set.Subset.rfl

theorem extended_step [Memory.Theory] : WStep
    (WideOnly LayoutBounds BankPopBounds PadPopBounds FilmPopBounds
      ExteriorPotential.Global ExteriorPotential.LowQual
        ExteriorPotential.LowSize ExteriorPotential.SliceAPI)
    (AxisymmetricTransport FocusingFixedPoint.Nominal FocusingFixedPoint.NominalLaw
      FocusingFixedPoint.NomFacts FocusingFixedPoint.NomExtra FocusingFixedPoint.NominalSync
      BedLaw BedProfile BedVelvet : BedEst) := by
  filter_upwards
  intros
  have hw := WideOnly.eq
  have := extended_scope hw
  obtain ⟨a⟩ := Reference.basis Nom.win
  obtain ⟨boats⟩ := Extended.fleet hw a
  obtain ⟨dye⟩ := dye (fun _ => inferInstance) a
  obtain ⟨d, hd⟩ := forge boats dye
  have result : Result a d := ⟨hd, fun _ => inferInstance⟩

  have sub : live ⊆ Nom.win.tile.dom := fun _ ht => (Extended.covers ht).1
  obtain ⟨last, hlast⟩ := exists_cut (v := Span.last) hd.toPrices sub
    Set.subset_union_left (Or.inr fun _ => recent)
  let : AxisymmetricTransport := last.toBed
  have he : Hand a d := ⟨result, hlast⟩
  have hlaw : BedLaw := ⟨he.law, by rw [hw]; intro; contradiction⟩

  obtain ⟨pre, hpre⟩ := exists_cut (v := FocusingFixedPoint.win) hd.toPrices sub
    Set.subset_union_right (Or.inl (pre_sub FocusingFixedPoint.win Nom.win))
  let : FocusingFixedPoint.Nominal := ⟨pre⟩
  have hi : Incoming a d := ⟨result, hpre, hw⟩
  exact ⟨‹AxisymmetricTransport›, ‹FocusingFixedPoint.Nominal›,
    ⟨hpre.law hd, hpre.spec hd.spec⟩, hi.facts, hi.extra,
    ⟨hpre.common hlast⟩, hlaw, he.profile, he.velvet, he.est⟩

end HarmonicTransfer.AxisymmetricTransport

end

end

end OAI.MathematicalPhysics.NavierStokes
