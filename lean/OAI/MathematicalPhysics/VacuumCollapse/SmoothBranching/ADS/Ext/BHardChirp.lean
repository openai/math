module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardMass

/-!
# Absolute times across a hard window

Tracking phases in the pose chart. We use fixed clock retouches
(tile clock, and, when desired, mask clock) to the spot at a porch
point. Slot conditions are preserved in a sufficiently narrow
range of absolute mask times; in the corresponding range through
the porch, phase reads on live slots are exact continuations. The
continuations themselves and their frequencies are also useful
with the slot condition relaxed, for continuing transaction
responses through dark slots.

Here we finish the construction of the porch theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

open ZoomCalc DSL Pen
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K} {e : Bool}

/-! ## Mask on a porch -/

namespace PoseChart

namespace Porch

variable {c : PoseChart} {h : ℝ}

variable (H : c.Porch k r p e h)
include H

theorem mask_hol (ratio : K) : Hol (c.mask ratio) (reach k) :=
  (H.valid.mask_hol ratio).mono H.reach_sub

theorem mask_lifts (api : p.SpotAPI k r) :
    LiftsOn (c.mask p.mill.ratio) (reach k) := by
  have he : c.mask p.mill.ratio =
      fun ζ => -(p.clkM e (c.offset ζ, (c.L ζ, 0), 0)) := by
    funext ζ
    change _ = -(0 - (p.wing e).mask _ _ _)
    rw [zero_sub, neg_neg, ← H.wing]
    rfl
  rw [he]
  zmove [api.lifts.clkM e, H.valid.L_lifts.mono H.reach_sub,
    H.valid.offset_lifts.mono H.reach_sub]

  zside

theorem jump_near {ζ} (hζ : ζ ∈ reach k) :
    Price (k.w 375000) (c.jump p ζ - p.mill.ratio * c.β ^ 2 * ζ 0) :=
  (H.valid.mask_shift _ (H.reach_sub hζ)).mono (by penfee [H.deep])

theorem a_disc {u y} (hy : y ∈ row k (k.w 104000) u) :
    c.a y ∈ disc (k.w 101000) (c.l, u) :=
  high_prod_iff.mpr ⟨(H.L_near hy.1).high (by penfee []), High.mono hy.2 (k.mono (by decide))⟩

theorem hol_a_row {u} (hu : u ∈ c.times) :
    Hol c.a (row k (k.w 104000) u) :=
  (H.lacquer_a.hol hu).mono (fun _ hy => ⟨hy.1, High.mono hy.2 (k.mono (by decide))⟩)

end Porch
end PoseChart

/-! ## Hard retouches -/

namespace Pen.Armor

open PoseChart

variable {q : Spot}

local notation "C" => p.hPose e q.z q.l

/-- Setup for hard porch estimates. -/
structure Look (k : Key) (r : Stave.Gear) (p : Snap s K) (e : Bool) (q : Spot) : Prop where
  porch : (p.hPose e q.z q.l).Porch k r p e (k.w 400000)
  face : p.face e q
  api : p.SpotAPI k r
  funded : Funded k p e q

namespace Look

variable (H : Look k r p e q)
include H

theorem jump_price {ζ} (hζ : ζ ∈ span k) :
    Price (k.w 118000) ((C).jump p ζ) := by
  have hh := H.porch.jump_near (span_sub hζ)
  have hb := (exact_ratio H.funded.fine).mul (H.porch.boost.pow 2)
  rw [← sub_add_cancel ((C).jump p ζ) (p.mill.ratio * (C).β ^ 2 * ζ 0)]
  exact (hh.mono (by penfee [])).add
    ((hb.price.mul (High.apply hζ 0).price).mono (by penfee []))

theorem l_close {y} (hy : y ∈ (C).yard k) (t) :
    ((C).spot y t).l ∈ disc (k.w 100000) q.l :=
  (H.porch.L_near hy.1).high (by penfee [])

theorem freeze {i y t} (hl : p.live e i q)
    (hy : y ∈ (C).yard k) (ht : t ∈ disc (k.w 100000) q.t) :
    p.SpotFreeze e i q ((C).spot y t) :=
  H.api.freeze (H.api.face H.face).lit hl.2 (H.l_close hy t) ht

theorem live_iff (i) {y t} (hy : y ∈ (C).yard k) (ht : t ∈ disc (k.w 100000) q.t) :
    p.live e i ((C).spot y t) ↔ p.live e i q := by
  constructor <;> intro hl
  · exact ⟨H.face, (H.api.freeze (H.api.face hl.1).lit hl.2 (q' := q)
      (High.sub_symm (H.l_close hy t)) (High.sub_symm ht)).ok⟩
  · exact ⟨H.porch.faces hy t, (H.freeze hl hy ht).ok⟩

theorem live_slide {i} (hl : p.live e i q) {u} (hu : u ∈ (C).times) :
    p.live e i (q.slide u) := by
  have hy : axis u ∈ (C).yard k := ⟨by rw [trans_axis]; exact High.zero, hu⟩
  have hb := (H.live_iff i hy mem_disc_self).mpr hl
  rw [spot_axis] at hb
  exact hb

theorem peel {i ct h f} (hl : p.live e i q) (ht : IntK (ct - p.clkT e q))
    (hf : p.HPeel k e i h ct f) (u) (hu : u ∈ (C).times) :
    Hol (fun x : K4 × K =>
      let q' := (C).spot x.1 x.2
      f (p.clkM e q') (p.hit e q') / p.rep e i h q')
      (row k (k.w 104000) u ×ˢ disc (k.w 101000) q.t) := by
  have hh := hf (q.slide u) (H.live_slide hl hu) ht
  refine hh.comp (f := fun x : K4 × K => ((C).a x.1, x.2)) ?_ ?_
  · zmove [H.porch.hol_a_row hu]
    zside
  · exact fun _ hx => high_prod_iff.mpr ⟨H.porch.a_disc hx.1, hx.2⟩

/-! ## The phase along a frozen slot -/

variable (i : s.Lane)

private def constant (v : Voice) : K :=
  let w := p.wing e
  let b := p.badge e i q
  let m := p.counted e i q v
  m.a * (w.u q.z q.l - w.u b.z0 b.l0) / p.mill.α ^ 2 +
    dotProduct m.T (fun j => q.l j.succ - b.l0 j.succ) / p.mill.α

omit H in
private theorem phase_alg {a β : K} (hβ : β ≠ 0)
    {u u' : K} {l l' : Launch K} {y : K4}
    (hu : u' = u + β ^ 2 * y 0)
    (hl : ∀ j : Fin 2, l' j.succ = l j.succ + β * trans y j.succ)
    (v : SW.Rosen.Vec2 K) (b : Launch K) (z c : K) :
    a * (u' - z) / β ^ 2 +
      dotProduct v (fun j => l' j.succ - b j.succ) / β + c =
    a * (u - z) / β ^ 2 +
      dotProduct v (fun j => l j.succ - b j.succ) / β +
    (a * y 0 + dotProduct v (fun j => trans y j.succ) + c) := by
  have he : (fun j : Fin 2 => l' j.succ - b j.succ) =
      (fun j => l j.succ - b j.succ) + β • (fun j => trans y j.succ) := by
    funext j
    rw [hl, add_sub_right_comm]
    rfl
  rw [he, dotProduct_add, dotProduct_smul, smul_eq_mul, hu]
  rw [add_sub_right_comm, mul_add, add_div,
    mul_left_comm a (β ^ 2), mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ),
    add_div, mul_div_cancel_left₀ _ hβ]
  abel

local notation "fixed" => constant (p := p) (e := e) (q := q) i

private theorem phase_formula {y t} (hy : trans y ∈ reach k)
    (hw : p.weights e i ((C).spot y t) = p.weights e i q)
    (hz : (p.badge e i ((C).spot y t)).z0 = (p.badge e i q).z0)
    (hl : (p.badge e i ((C).spot y t)).l0 = (p.badge e i q).l0)
    (v : Voice) :
    p.phase e i v ((C).spot y t) =
    p.mill.n * (fixed v + (p.counted e i q v).fx C y) := by
  rw [(H.api.charges ..).expand, hw, hz, hl]
  congr 1
  have root := H.porch.valid.root (H.porch.reach_sub hy)
  exact phase_alg (y := y) H.porch.boost.ne_zero root.1 root.2 _ _ _ _

private theorem phase_axis (u) (v) :
    p.phase e i v (q.slide u) =
    p.mill.n * (fixed v + (p.counted e i q v).fx C (axis u)) := by
  have hh : (C).spot (axis u) q.t = q.slide u := spot_axis ..
  rw [← hh]
  apply H.phase_formula i
  · rw [trans_axis]; exact High.zero
  · rw [hh]; rfl
  · rw [hh]; rfl
  · rw [hh]; rfl

private theorem part_eq (y) (v) :
    p.part e i q v y =
    KC.phase (p.mill.n * (fixed v + (p.counted e i q v).fx C y)) := by
  have hh := H.phase_axis i q.r v
  rw [show q.slide q.r = q by rfl] at hh
  simp only [Snap.part, Snap.copy, hh, ← KC.phase_add, ← mul_add, add_assoc, add_sub_cancel]

theorem part_axis (v u) : p.part e i q v (axis u) = p.copy e i v (q.slide u) := by
  rw [H.part_eq, Snap.copy, H.phase_axis]

variable {i}

theorem part_exact {y t} (hl : p.live e i q) (hy : y ∈ (C).yard k)
    (ht : t ∈ disc (k.w 100000) q.t) (v) :
    p.part e i q v y = p.copy e i v ((C).spot y t) := by
  have hf := H.freeze hl hy ht
  have hz := hf.z0
  rw [clkT_spot, sub_self, mul_zero, sub_eq_zero] at hz
  rw [H.part_eq, Snap.copy, H.phase_formula i hy.1 hf.weights hz hf.l0]

theorem payment (hi : s.solo i = false) (y) :
    p.part e i q 1 y = KC.phase (contract ((C).w y) (p.mix e i q)) := by
  have hb := (H.api.payment (H.api.face H.face).lit i).balance hi
  have hm : p.counted e i q 1 = ⟨0, 0, p.mill.n⁻¹ • p.mix e i q⟩ := by
    rw [Snap.counted, Moment.count_one, Moment.balanced hb]
  rw [H.part_eq]
  simp only [constant, hm, Moment.fx, zero_mul, zero_div, zero_dotProduct, zero_add,
    contract_smul_right, mul_inv_cancel_left₀ H.funded.fine.dials.n.ne_zero]

/-! ## With absolute time variable as a spectator -/

open scoped Pen.Armor.Coin Pen.Coin Millimetre

local notation "boxD" => Set.prod (Set.univ (α := K)) (yard C k)
local notation "now" => fun x : K × K4 => (Prod.mk q.z (Prod.mk q.a (Prod.fst x)) : Spot)

variable (i) (v : Voice)

theorem counted :
    Millimetre.Scale (fun x => p.counted e i (now x) v) boxD := by
  unfold Snap.counted
  refine Millimetre.Scale.count (LiftsOn.const _) ?_ v
  zmove [H.api.lifts.weights e i]
  zside

theorem part_lifts :
    LiftsOn (fun x : K × K4 => p.part e i (now x) v x.2) boxD := by
  have hf := H.counted i v
  have ha : LiftsOn (fun x => (p.counted e i (now x) v).fx C x.2) boxD :=
    Moment.lifts_fx hf (by zmove) (by zmove [H.porch.c_w.lifts]; zside)
  have hb : LiftsOn (fun x => (p.counted e i (now x) v).fx C (axis q.r)) boxD :=
    Moment.lifts_fx hf (LiftsOn.const _) (LiftsOn.const _)
  change LiftsOn (fun x => p.copy e i v (now x) *
    KC.phase (p.mill.n * ((p.counted e i (now x) v).fx C x.2 -
      (p.counted e i (now x) v).fx C (axis q.r)))) _
  zmove [ha, hb, H.api.lifts.copy e i v]
  zside

theorem kx_lifts [TransferTheory] [FilterTheory] [ArcTheory] :
    LiftsOn (fun x => (p.counted e i (now x) v).kx C x.2) boxD :=
  Moment.lifts_kx (H.counted i v) (fun t => by
    zmove [(H.porch.lacquer_dw t).lifts]
    zside)

/-! ## Chirp differentiation -/

variable [ArcTheory] [ElemTheory]

omit H [ArcTheory] in
private theorem phase_holAt (x) : HolAt KC.phase x := ⟨0, hol_phase x⟩

variable {y : K4}

theorem part_hol (hy : y ∈ (C).yard k) : HolAt (p.part e i q v) y := by
  rw [funext (fun z => H.part_eq i z v)]
  exact (phase_holAt _).comp ((HolAt.const _).mul
    ((HolAt.const _).add ((H.porch.lacquer_fx _).holAt hy)))

theorem part_dif (hy : y ∈ (C).yard k) (j) :
    difZ (p.part e i q v) y (Pi.single j 1) =
    KC.I * KC.ofK p.mill.n * KC.ofK ((p.counted e i q v).kx C y j) * p.part e i q v y := by
  have hf := (H.porch.lacquer_fx (p.counted e i q v)).holAt hy
  have hg := (HolAt.const (fixed v)).add hf
  have hh := (HolAt.const p.mill.n).mul hg
  rw [funext (fun z => H.part_eq i z v), (phase_holAt _).difZ_comp hh, (hasDifZ_phase _ _).difZ,
    (HolAt.const _).difZ_mul hg, (HolAt.const _).difZ_add hf,
    difZ_const, difZ_const, zero_mul, zero_add, zero_add,
    Moment.dif_fx (H.porch.c_w.holAt hy), KC.ofK_mul]
  ac_rfl

variable {i}

theorem payment_hol (hi : s.solo i = false) (u) (hu : u ∈ (C).times) :
    Hol (p.part e i q 1) (row k (k.w 1500) u) := by
  rw [funext (H.payment hi)]
  have hw : Hol (C).w (row k (k.w 1500) u) :=
    (H.porch.c_w.hol hu).mono (fun _ hy => ⟨hy.1, High.mono hy.2 (k.mono (by decide))⟩)
  have hm := (H.api.payment (H.api.face H.face).lit i).mix
  refine (hol_phase (contract ((C).w (axis u)) (p.mix e i q))).comp ?_ ?_
  · zmove [hw]
    zside
  · intro y hy
    change High 0 (_ - _)
    have hd := H.porch.light_variation H.porch.valid.w hu (w := k.w 1500)
      (k.mono (by decide)) (k.mono (by decide)) hy
    have he := (price_contract hd hm).high (show 0 < _ by penfee [])
    simpa only [contract, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] using he

/-! ## Completion -/

theorem chamber [TransferTheory] [FilterTheory] : Chamber k r p e q where
  porch := H.porch
  jump_hol := (H.porch.mask_hol _).sub (Hol.const _)
  jump_lifts := (H.porch.mask_lifts H.api).sub (LiftsOn.const _)
  jump_price := H.jump_price
  live_iff := H.live_iff
  freeze := H.freeze
  peel := H.peel
  weights := H.funded.weights
  detune := H.funded.detune
  cheap := H.funded.counted
  frequency := H.porch.frequency
  kx_lifts i v := H.kx_lifts i v
  part_exact := H.part_exact
  part_axis := H.part_axis
  part_lifts := H.part_lifts
  part_hol i v := H.part_hol i v
  part_dif i v := H.part_dif i v
  payment := H.payment
  payment_hol := H.payment_hol

end Look

variable [SpotTheory] [PoseChart.Theory] [TransferTheory] [FilterTheory] [ArcTheory]

theorem look (hp : p.Built k r) (hq : p.face e q) : Look k r p e q where
  porch := build_porch hp rfl ⟨q.r, hq⟩ hp.fine.dials.α.toExactPrice (k.mono (by decide))
  face := hq
  api := hp.spotAPI
  funded := hp.funded hq

omit [Zoom] in
theorem providePorch [ElemTheory] : PorchTheory where
  porch := build_porch
  chamber hp hq := (look hp hq).chamber
  gallery hp hq ha := by
    obtain ⟨r, hb⟩ := hp.built
    exact (Aim.room hb hq ha).gallery

end Pen.Armor

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Armor.providePorch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
