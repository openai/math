module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.CompileConsole
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HorizontalLocalOperators
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Leakage
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Horizontal climate and intermediate stability

Shared rate bookkeeping. The comparisons during both station
slicing and pulse compilation are in horizontal levels `body`,
maintaining a band. Additionally in **short**
intervals we gain from integration, and we use **soft** fields
varying on graph pace to model slow changes.

This file sets up these lanes and derives the operator prices in
the cleared geometry. The smooth geometry can always be regarded as
a special case, just removing the slice masks.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-! ## Budget and lanes -/

namespace Compile

omit [Scale] in
/-- A finite bootstrap. If a budget not meeting the target can be
improved geometrically (up to the target), the target is attained. -/
lemma tighten {P : ℝ → Prop} {L r : ℝ} (pos : 0 < L)
    (nn : 0 ≤ r) (lt : r < 1) (init : ∃ D, P D)
    (step : ∀ D, L < D → P D → P (r * D ⊔ L)) :
    ∃ D, D ≤ L ∧ P D := by
  by_contra! h
  have big {D} (p : P D) : L < D := not_le.mp fun e => h D e p
  obtain ⟨D, p⟩ := init
  have all n : P (r ^ n * D) := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have w := step _ (big ih) ih
      rwa [sup_eq_left.mpr ((lt_sup_iff.mp (big w)).resolve_right (lt_irrefl L)).le] at w
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one nn lt).mul_const D
  rw [zero_mul] at lim
  obtain ⟨n, e⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  exact (big (all n)).not_ge e.le

variable [Params]

/-- Through both phases we maintain a horizontal band.
A lane adjusts the test interval and temporal rate, keeping the
spatial drum at every rung. -/
structure Lane where
  time : Set 𝓡
  pace : 𝓡 → Set 𝓡
  interval : time.OrdConnected
  sub : time ⊆ span
  speed : ∀ t, pace t ⊆ graphPace t

/-- Candidate lane. -/
abbrev full : Lane := ⟨span, fun _ => ∅, ordConnected_Icc, Subset.rfl, fun _ => empty_subset _⟩

/-- Lane for programs and pulse-background models. -/
abbrev soft : Lane := ⟨span, graphPace, ordConnected_Icc, Subset.rfl, fun _ => Subset.rfl⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

abbrev Lane.rate (d : Lane) (k : ℕ) := Drum.temp d.time d.pace thin width k
abbrev Lane.box (d : Lane) (v : Venue) (k : ℕ) := (d.rate k).box v.b
abbrev place (v : Venue) (k : ℕ) := (body k).spatial v.b.Ω

/-- Lane estimate. -/
abbrev Lane.Level (d : Lane) (v : Venue) (k : ℕ) (f : FieldOn E) := Tab (d.box v k) f

/-- Global/spatial level. -/
abbrev Level (v : Venue) (k : ℕ) (f : FieldOn E) := full.Level v k f
abbrev LevelX (v : Venue) (k : ℕ) (f : AsymptoticVector3 → E) := Tab (place v k) f

variable {v : Venue} {d : Lane} {k j : ℕ}

namespace Lane

lemma ok (d : Lane) (h : v.OK) : (d.rate k).OK v.b :=
  ⟨d.interval, d.sub.trans h.span, fun _ ht => span_small (d.sub ht),
    fun t _ _ hw => pace_cost_small (d.speed t hw)⟩

lemma bid (d : Lane) : (d.rate (k + 1)).Bid k (cost 549) :=
  .thick (Nat.lt_succ_self k) (Real.exp_pos _) Subset.rfl

lemma fromSoft : (soft.rate k).Gives (d.rate k) :=
  ⟨d.sub, d.speed, fun _ => Subset.rfl, .inl ⟨Subset.rfl, le_rfl⟩⟩

variable {f : FieldOn E} {A : ℝ}

lemma Level.lane (hf : soft.Level v k f A) (d : Lane) : d.Level v k f A :=
  hf.restrict fromSoft.box

lemma Level.drop (hf : d.Level v k f A) (h : j ≤ k) : d.Level v j f A := hf.level h

lemma Level.at_time (hf : d.Level v k f A) (h : v.OK) {t} (ht : t ∈ d.time) :
    LevelX v k (slice f t) A :=
  hf.slice (h.span (d.sub ht)) ht

/-- For purely spatial lanes we can recover from slices. -/
def Horizontal (d : Lane) : Prop := ∀ t, d.pace t = ∅

lemma full_horizontal : full.Horizontal := fun _ => rfl

lemma Horizontal.gives (hd : d.Horizontal) :
    (body k).Gives (d.rate k) :=
  ⟨d.sub, fun t => (hd t).subset, fun _ => Subset.rfl, .inl ⟨Subset.rfl, le_rfl⟩⟩

lemma Horizontal.level (hd : d.Horizontal) (h : full.Level v k f A) : d.Level v k f A :=
  h.restrict hd.gives.box

lemma Horizontal.of_slice (hd : d.Horizontal) (hv : v.OK)
    (hf : RegularOn f v.b.dom) (ha : 0 ≤ A)
    (u : ∀ t ∈ d.time, LevelX v k (slice f t) A) : d.Level v k f A :=
  Tab.of_slice hv.board hf ha (fun t _ => hd t) (fun _ ht _ => u _ ht)

end Lane

lemma LevelX.drop {f : AsymptoticVector3 → E} {A} (h : LevelX v k f A) (p : j ≤ k) :
    LevelX v j f A :=
  h.level p

lemma LevelX.static_lane {f : AsymptoticVector3 → E} {A} (h : LevelX v k f A) (d : Lane) :
    d.Level v k (fun p => f p.2) A :=
  Tab.static (d := d.rate k) h

/-! ### Moving program rates onto a lane -/

open Pulse
namespace Costs
variable [HarmonicTransfer.FarApart]

lemma horizon : bandwidth⁻¹ ≤ (cost 674)⁻¹ := by tfast

variable [ModelVectorSpace E E₀] {f : FieldOn E} {A : ℝ}

lemma profile (h : Tab ((baseRate v).box v.b) f A) (k) :
    soft.Level v k f (cost 674 ^ k * A) := by
  refine h.thicken (one_le_cost 674) (Subset.refl v.b.dom) (preimage_mono span_wide)
    (fun _ => Drum.steps_subset Subset.rfl ((hor_subset horizon).trans hor_pose)) ?_
  intro w hw x
  obtain ⟨c, hc, m⟩ := hor_scale hw.2.1 (width_small hw.2) (Real.exp_pos (Params.B _ 674))
  exact ⟨c, hc, Or.inl ⟨by change c • w.1 = 0; rw [show w.1 = 0 from hw.1, smul_zero], hor_pose m⟩⟩

lemma print (h : Tab ((printRate v).box v.b) f A) (hv : v.OK) (k) :
    Level v k f (cost 674 ^ k * A) :=
  h.to_body hv.board span_wide k (one_le_cost _) horizon (fun _ => hor_pose)

lemma design {g : AsymptoticVector3 → E} (h : Tab (Channel.spec.spatial v.b.Ω) g A) (k) :
    LevelX v k g (cost 674 ^ k * A) :=
  h.spatial_body k (one_le_cost _) horizon (fun _ => hor_ball)

lemma cloudy : (cloudy v).Gives (soft.rate k) :=
  ⟨span_wide, fun _ => graphPace_subset,
    fun x => thin_width.trans (Drum.Gives.cloudy_comparison.thin x),
    .inr (.inr Drum.Gives.cloudy_comparison.thin)⟩

end Costs

/-- Coarse upgrade from the horizontal bandwidth. Useful also to know
the existence of *some* budget at higher levels. -/
lemma Level.up [ModelVectorSpace E E₀] {f : FieldOn E} {A} (h : Level v k f A) (hv : v.OK) (j) :
    Level v j f (bandwidth ^ j * A) :=
  h.to_body hv.board Subset.rfl j one_le_bandwidth le_rfl fun _ => Subset.rfl

/-! ### Small helpers for cost chains -/

section
omit [Scale] [Params]
variable {A p q r s : ℝ}

lemma fee1 (h : 0 ≤ A) (e : p ≤ s) : p * A ≤ s * A :=
  mul_le_mul_of_nonneg_right e h

lemma fee2 (h : 0 ≤ A) (e : p * q ≤ s) : p * (q * A) ≤ s * A := by
  rw [← mul_assoc]; exact fee1 h e

lemma fee3 (h : 0 ≤ A) (e : p * q * r ≤ s) :
    p * (q * (r * A)) ≤ s * A := by
  rw [← mul_assoc]; exact fee2 h e

end
end Compile

/-! ## Day prices -/
open Compile
variable [Params] {v : Venue} {r : Cut} {k : ℕ} {d : Lane}

lemma Layer.level [HarmonicTransfer.FarApart] {m} (h : Layer v m) : LevelX v k m (cost 545) :=
  h.bill.restrict Costs.cloudy.spatial

lemma Venue.OK.pack (h : v.OK) {E : Type} [Zero E] {f : FieldOn E}
    (hf : v.b.Holds v.W f) : v.b.Packed f :=
  ⟨v.W, h.outer, h.workspace, hf⟩

namespace ClearDay
variable (h : ClearDay v r)
include h

variable {m f : FieldOn AsymptoticVector3} {W : FieldOn AsymptoticMatrix3} {A B : ℝ}

lemma duct : Duct v.b r.v.g.divT := h.vie.duct_divT h.board

lemma moving [Projection] : Kernel.Moving r.v.g v.b (r.v.g.tr v.b.Ω) :=
  h.vie.tr_vie h.board

lemma holds_force (hW : v.b.Holds v.W W) : v.b.Holds v.W (r.v.g.force f W) :=
  (h.support.eddy f).sub (h.duct.holds h.venue.outer.isClosed hW)

lemma natural_passive_at {a} (ha : a ∈ span) : Natural v.b a (r.v.g.L.passive a) :=
  Performs.passive.natural h.board (h.venue.span ha) h.vie.regL

lemma natural_passive :
    Natural v.b start (r.v.g.L.passive start) := h.natural_passive_at start_span

lemma natural_bay :
    Natural v.b start (r.v.g.L.bay start) :=
  Performs.bay.natural h.board (h.venue.span start_span) h.vie.regL

variable [HarmonicTransfer.FarApart]

lemma lamps : soft.Level v k r.v.g.L (cost 545) := h.rate.L.restrict Costs.cloudy.box
lemma density : soft.Level v k r.v.g.density (cost 545) := h.rate.density.restrict Costs.cloudy.box
lemma inverse : soft.Level v k r.v.g.density⁻¹ (cost 545) := h.rate.inverse.restrict Costs.cloudy.box
lemma vortex : soft.Level v k r.v.g.B (cost 545) :=
  ((h.rate.A.transpose.sub h.rate.A).restrict Costs.cloudy.box).mono (max_le le_rfl le_rfl)

lemma tr [Projection] (s : v.b.Holds v.W m) (hm : d.Level v k m A) :
    d.Level v k (r.v.g.tr v.b.Ω m) A := by
  have hw : width ⊆ hor (cost 545) := hor_subset (by tfast)
  refine h.moving.tab (fun _ ht _ hx _ hy =>
    (h.move _ (span_wide (d.sub ht)) _ hx _ hy).mono_set
      (union_subset_union
        (prod_mono Subset.rfl (union_subset (thin_width.trans hw) hw))
        (prod_mono ((d.speed _).trans graphPace_subset) Subset.rfl))) (h.venue.pack s) hm

lemma eddy (hf : d.Level v k f A) :
    d.Level v k (r.v.g.eddy f) (cost 545 * A) :=
  (h.vortex.lane d).mulVec hf

lemma div (hW : d.Level v (k + 1) W A) :
    d.Level v k (r.v.g.divT W) (cost 550 * A) :=
  (hW.divT h.board.isOpen d.bid (h.lamps.lane d) (h.density.lane d)
    (h.inverse.lane d)).mono (fee1 hW.nonneg (by tfast))

lemma force (hf : d.Level v k f A)
    (hW : d.Level v (k + 1) W B) :
    d.Level v k (r.v.g.force f W) (cost 545 * A ⊔ cost 550 * B) :=
  (h.eddy hf).sub (h.div hW)

lemma watch (hW : d.Level v k W A) (hf : d.Level v (k + 1) f B) :
    d.Level v k (r.v.g.watch W f) (cost 550 * A * B) :=
  (hf.watch h.board.isOpen d.bid hW ((h.lamps (k := k)).lane d)).mono
    (fee1 hf.nonneg (fee1 hW.nonneg (by tfast)))

lemma passive (hf : Level v k f A) :
    Level v k (r.v.g.L.passive start f) (cost 546 * A) :=
  (Performs.passive.tab h.board (full.ok h.venue) start_span (one_le_cost _)
    (h.lamps.lane full) hf).mono (fee1 hf.nonneg (by tfast))

lemma bay (hf : Level v k f A) :
    Level v k (r.v.g.L.bay start f) (cost 546 * A) :=
  (Performs.bay.tab h.board (full.ok h.venue) start_span (one_le_cost _)
    (h.lamps.lane full) hf).mono (fee1 hf.nonneg (by tfast))

variable {f' : FieldOn AsymptoticVector3}

lemma force_diff (b : d.Level v k (f - f') A) :
    d.Level v k (r.v.g.force f W - r.v.g.force f' W) (cost 545 * A) :=
  (h.eddy b).congr h.board.isOpen (fun _ _ => by
    rw [Pi.sub_apply, Vie.force, Vie.force, sub_sub_sub_cancel_right,
      Vie.eddy, Pi.sub_apply, Matrix.mulVec_sub])

lemma tr_diff [Projection] (sf : v.b.Holds v.W f) (sf' : v.b.Holds v.W f')
    (rf : RegularOn f v.b.dom) (b : d.Level v k (f - f') A) :
    d.Level v k (r.v.g.tr v.b.Ω f - r.v.g.tr v.b.Ω f') A := by
  have rf' : RegularOn f' v.b.dom := by
    rw [← sub_sub_cancel f f']
    exact rf.sub b.reg
  exact (h.tr (sf.sub sf') b).congr h.board.isOpen
    (h.moving.sub ⟨rf, h.venue.pack sf⟩ ⟨rf', h.venue.pack sf'⟩).symm

lemma listen {Y}
    (hW : Level v k W A) (hY : Level v (k + 1) Y B) :
    LevelX v k (r.v.g.listen start finish W Y) (cost 550 * A * B) :=
  (h.watch hW hY).interval h.board (full.ok h.venue) start_span finish_span

end ClearDay

/-! ## Retarded gain and soft models

* Short horizontal lanes: gain the interval size for passive and
  displacement propagation, when started or reset within that interval.
* Build a soft **model** of one of these responses (global lane)
  if its input already has such a model. The error on a short lane
  gains its size.

Used for the taper error, pulse contraction and background rejection
(short gains in the first two; background rejection uses both).
-/

section
variable {a : 𝓡} {δ A B : ℝ}

namespace Compile
structure Short (d : Lane) (a : 𝓡) (δ : ℝ) : Prop where
  horizontal : d.Horizontal
  here : a ∈ d.time
  size : ∀ t ∈ d.time, ‖t - a‖ ≤ δ

lemma Short.nonneg (s : Short d a δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (s.size _ s.here)

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {f z : FieldOn E}

lemma Short.integrate (s : Short d a δ) (h : v.OK) (hf : d.Level v k f A) :
    d.Level v k (integrate a f) (δ * A) :=
  s.horizontal.of_slice h
    (reg_integrate h.board hf.reg (h.span (d.sub s.here)))
    (mul_nonneg s.nonneg hf.nonneg) (fun t ht =>
      (hf.short_interval h.board (d.ok h) s.here ht).mono
        (mul_le_mul_of_nonneg_right (s.size t ht) hf.nonneg))

/-- Restart with the error at a new anchor. If z is soft, so is
the patched integral of f minus restarted integral of f-z. -/
private lemma soft_patch (h : v.OK) (ha : a ∈ span) (hf : Level v k f A)
    (hz : soft.Level v k z B) :
    soft.Level v k (integrate start f - integrate a (f - z)) (A ⊔ B) := by
  have p := hf.interval h.board (full.ok h) start_span ha
  have q := hz.integrate h.board (soft.ok h) ha
  have n := natural_integrate (E := E) h.board (h.span ha)
  refine ((LevelX.static_lane p soft).add q).congr h.board.isOpen ?_
  rintro ⟨t, x⟩ ht
  have col := (reg_column hf.reg ht.2).ni
  have e : interval start a f x + integrate a f (t, x) = integrate start f (t, x) :=
    intervalIntegral_add_adjacent
      (col.mono (h.board.interval.uIcc_subset (h.span start_span) (h.span ha)))
      (col.mono (h.board.interval.uIcc_subset (h.span ha) ht.1))
  rw [Pi.sub_apply, n.sub hf.reg hz.reg ht, Pi.sub_apply, ← e, ← sub_add, add_sub_cancel_right]

end

end Compile

private def retarded (M N : FieldOn AsymptoticMatrix3)
    (a : 𝓡) (f : FieldOn AsymptoticVector3) (p : Event) :=
  M p *ᵥ integrate a (fun q => N q *ᵥ f q) p

variable {f z : FieldOn AsymptoticVector3} {M N : FieldOn AsymptoticMatrix3} {m n : ℝ}

private lemma retarded_short (h : v.OK) (s : Short d a δ)
    (hM : soft.Level v k M m) (hN : soft.Level v k N n)
    (p : m * n ≤ cost 546)
    (hf : d.Level v k f A) :
    d.Level v k (retarded M N a f) (cost 546 * δ * A) := by
  refine ((hM.lane d).mulVec (s.integrate h ((hN.lane d).mulVec hf))).mono ?_
  rw [mul_left_comm δ]
  exact fee3 hf.nonneg (fee1 s.nonneg p)

private lemma retarded_patch (h : v.OK) (ha : a ∈ span)
    (hM : soft.Level v k M m) (hN : soft.Level v k N n)
    (hf : Level v k f A) (hz : soft.Level v k z B) :
    ∃ C, soft.Level v k (retarded M N start f - retarded M N a (f - z)) C := by
  refine ⟨_, (hM.mulVec (soft_patch h ha ((hN.lane full).mulVec hf)
    (hN.mulVec hz))).congr h.board.isOpen ?_⟩
  intro p _
  simp only [retarded, Pi.sub_apply, Matrix.mulVec_sub]
  rfl

namespace ClearDay
variable [HarmonicTransfer.FarApart]

variable (h : ClearDay v r)
include h

lemma passive_patch (ha : a ∈ span)
    (hf : Level v k f A) (hz : soft.Level v k z B) :
    ∃ C, soft.Level v k (r.v.g.L.passive start f - r.v.g.L.passive a (f - z)) C :=
  retarded_patch h.venue ha h.lamps.fst.fst.adjugate.transpose h.lamps.fst.fst.transpose hf hz

lemma bay_patch (ha : a ∈ span)
    (hf : Level v k f A) (hz : soft.Level v k z B) :
    ∃ C, soft.Level v k (r.v.g.L.bay start f - r.v.g.L.bay a (f - z)) C :=
  retarded_patch h.venue ha h.lamps.fst.fst
    h.lamps.fst.fst.adjugate.transpose.transpose hf hz

lemma passive_short (s : Short d a δ) (hf : d.Level v k f A) :
    d.Level v k (r.v.g.L.passive a f) (cost 546 * δ * A) :=
  retarded_short h.venue s h.lamps.fst.fst.adjugate.transpose h.lamps.fst.fst.transpose
    (by tfast) hf

lemma bay_short (s : Short d a δ) (hf : d.Level v k f A) :
    d.Level v k (r.v.g.L.bay a f) (cost 546 * δ * A) :=
  retarded_short h.venue s h.lamps.fst.fst h.lamps.fst.fst.adjugate.transpose.transpose
    (by tfast) hf

lemma passive_reset (s : Short d a δ) (hf : d.Level v k f A)
    (z : EqOn (slice (r.v.g.L.passive start f) a) 0 v.b.Ω) :
    d.Level v k (r.v.g.L.passive start f) (cost 546 * δ * A) := by
  refine (h.passive_short s hf).congr h.board.isOpen ?_
  intro p hp
  have ha := h.venue.span (d.sub s.here)
  refine h.vie.eq_passive h.board ha hp (h.natural_passive.reg hf.reg) ?_ (z hp.2)
  exact fun t ht => (h.vie.passive h.board (h.venue.span start_span) hf.reg (p := (t, p.2))
    ⟨h.board.interval.uIcc_subset ha hp.1 ht, hp.2⟩).eqn

end ClearDay
end

/-! ## Intermediate stability -/

section

variable {ι κ σ : Type} [Index ι] [Index κ] [Index σ]

namespace Channel

variable (C : Channel ι κ σ)

/-- The candidate's self-estimated levels. -/
structure Budget (v : Venue) (m : FieldOn AsymptoticVector3)
    (ret z : ι → AsymptoticVector3 → 𝓡) (M : ℝ) : Prop where
  state : Level v 4 m M
  returns (i) : LevelX v (C.upper i) (ret i) M
  sends (i) : LevelX v (C.lower i) (z i) M

/-- Compare with `Channel.Candidate`. Here `z` denotes wire sends (before
masking). Slice fault is for the masked gate and momentum error is in
primitive form. We already know the candidate is in a horizontal band,
and maintain it under estimation. -/
structure Background (v : Venue) (r : Cut) (c : Contest σ) (u : Team)
    (m : FieldOn AsymptoticVector3) (ret z : ι → AsymptoticVector3 → 𝓡) (e : ℝ) : Prop where
  slack : 0 < e
  band : ∃ M, C.Budget v m ret z M
  support : v.b.Holds v.W m
  ret_store : Store v.b.Ω ret
  z_store : Store v.b.Ω z
  send (i) : EqOn (z i) (C.send v r.v c u m ret i) v.b.Ω

  residue : Level v 4
    (r.v.g.residue v.b.Ω start u.Q m (C.sliced r ret)) e
  fault (i) : LevelX v (C.upper i)
    (ret i - C.gate v r.v i (C.mask r z i)) e

/-- Stability in the cleared geometry for the channel with
**masked** sends, and with deliveries also masked and tapered
(`sliced`). -/
def Sliced (v : Venue) (r : Cut) (c : Contest σ) (u : Team) : Prop :=
  ∀ m ret z e, C.Background v r c u m ret z e →
    C.Budget v m ret z (cost 680 * (c.size ⊔ e)) ∧
    c.Win v u m (cost 680 * e)

end Channel

lemma Channel.OK.mask_level {M : ℝ} [HarmonicTransfer.FarApart]
    {C : Channel ι κ σ} (ok : C.OK v) (h : ClearDay v r)
    {z} (b : Bill (place v k) z M) :
    Bill (place v k) (C.mask r z) (cost 545 * M) :=
  ⟨ok.store_mask h b.store, fun i => (h.mask (C.src i)).level.mul (b.tab i)⟩

end

/-! ### Clear team costs -/

variable {σ : Type}

/-- The facts used during the pulse proof about the incoming
data and test probe in the cleared geometry. -/
structure Contest.Clear (c : Contest σ) (v : Venue) (u : Team) : Prop where
  probe : LevelX v 0 u.probe (cost 548)
  incident {k : ℕ} : Level v k u.Q (peak 1 * c.size)
  tag {k : ℕ} {t} : t ∈ span → Active t → LevelX v k (slice u.Q t) (cost 548 * c.size)

namespace Contest.Match

variable [HarmonicTransfer.FarApart] {c : Contest σ} {s u : Team}

lemma width_ball : width ⊆ ball (cost 548) :=
  (hor_subset (by tfast)).trans hor_ball

private lemma width_body : (Drum.space span width ∅ 0).Gives (body k) :=
  .to_body Subset.rfl (fun _ => Subset.rfl)

private lemma ball_body :
    (Drum.space span (ball (cost 548)) ∅ 0).Gives (body k) :=
  .to_body Subset.rfl (fun _ => width_ball)

variable (h : c.Match v s u)
include h

lemma incident_level : Level v k s.Q (peak 1 * c.size) :=
  h.incident.restrict ball_body.box

lemma incident_diff : Level v k (u.Q - s.Q) (fine * c.size) :=
  h.incident_close.restrict width_body.box

lemma clear [Index σ] (ok : c.OK) : c.Clear v u where
  probe := by
    rw [← sub_add_cancel u.probe s.probe]
    exact ((h.probe_close.restrict width_body.spatial).add
      (h.probe.restrict ball_body.spatial)).mono (max_le (by tfast) le_rfl)
  incident := by
    rw [← sub_add_cancel u.Q s.Q]
    exact (h.incident_diff.add h.incident_level).mono
      (max_le (fee1 ok.nonneg (by tfast)) le_rfl)
  tag ht a := (h.clear_tag _ ht a).restrict width_body.spatial

end Contest.Match

/-! ### Scores -/
variable {s u : Team} {c : Contest σ}
variable {f g : FieldOn AsymptoticVector3} {A B : ℝ}

lemma Venue.OK.norm_score (h : v.OK) (t : c.instant ∈ PressureLaw.span)
    (hp : LevelX v 0 s.probe A)
    (b : Level v k f B) (sf : v.b.Packed f) :
    ‖c.score v s f‖ ≤ cost 540 ^ 3 * (A * B) :=
  h.norm_test hp (Payload.source ⟨b.reg, sf⟩ (h.span t)) b.nonneg
    (fun _ hx => (b.at_time h t).norm hx trivial)

omit [Params] in
lemma Contest.Win.of_gap (h : c.Win v s f A)
    (gap : ‖c.score v u g - c.score v s f‖ ≤ c.tol ⊔ B)
    (fee : A ≤ c.tol ⊔ B) :
    c.Win v u g B := by
  rw [Contest.Win, ← sub_add_sub_cancel (c.score v u g) (c.score v s f)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le gap (le_trans h (max_le le_sup_left fee)))

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
