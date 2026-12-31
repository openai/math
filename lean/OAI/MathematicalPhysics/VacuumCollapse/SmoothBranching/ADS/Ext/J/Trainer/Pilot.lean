module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer.Retrain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Training the junction anchor

The pilot side of stationary training. ADS, “Stationary data and
the neutral equations”, and the stationary training used in glider
feedback.

We use a rig (slightly adjusted Gaussian pilot coordinates) and
`Alliance` for the neutral configuration in it. The width exponent
charged in Cartesian space includes a large allowance for conversions;
this makes it possible to charge for losses only on updates to a quiet
metric, not on inserting more waves. The change to rig coordinates
under a quiet update appears also in the comparison of jumps; the
resulting additional terms have a gain.

The resulting configuration specifically retains the rig information
(`Evidence`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Ultra Set Filter T.Glide
open Anchor (Rack ceiling)
open scoped Matrix

variable [Zoom] [Request] [Design] [Forecast] {b : Rack} {w : ℝ}

private theorem shrink_patch {Λ g v r r'}
    (a : Anchor.Patch r (b.Z w) Λ g) (l : w ≤ v) (d : r ≤ r') :
    Anchor.Patch r' (b.Z v) Λ g :=
  let h : b.Z v ⊆ b.Z w := fun _ hx => High.mono hx l
  ⟨(a.rate.mono d).restrict h, fun _ hx => a.symm _ (h hx), fun _ hx => a.toric _ (h hx),
    fun _ hx => a.rev _ (h hx), fun _ hx => a.vac _ (h hx)⟩

/-! ## The naked seed -/

namespace Naked

variable (hb : b.Valid)
include hb

theorem depot : b.Depot Mask.identity b.ε := ⟨hb, le_rfl, Mask.identity_guard⟩

theorem patch : Anchor.Patch b.ε (b.Z b.ε) b.lam b.spine.gCart :=
  let h := hb.collar le_rfl
  ⟨hb.spine.cart_reg.restrict h.tube, fun _ hx => hb.spine.cart_symm (h.tube hx),
   fun _ hx => hb.spine.toric (h.tube hx),
   fun _ hx => hb.spine.rev (h.tube hx),
   fun _ hx => hb.vac _ (h.quiet hx)⟩

theorem len : Price 0 b.spine.len := by
  exact Price.one.of_le hb.spine.len.pos.le (hb.spine.len_small.le.trans (by norm_num))

omit hb in
private abbrev germ (b : Rack) := b.spine.gMoving b.spot.pJ

private theorem mild {y} (hy : y ∈ sleeve b.ε) : Robust (germ b y) := by
  have m := hb.flown.mild (hb.glideway.in_gdom hy)
  have p : Price 0 (germ b y) := fun i j => (m.two i j).val.price
  have q : Price 0 (germ b y)⁻¹ := fun i j => (m.inverse i j).price
  have dq := q.detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_zero] at dq
  have neg : (germ b y).det < 0 := m.det
  have dt := dq.inv (inv_ne_zero neg.ne)
  rw [inv_inv, neg_zero] at dt
  have s : 1/4 < (germ b y)⁻¹ 3 3 := m.spatial
  refine ⟨p, ⟨by simpa using p.detZ, dt⟩, neg, ⟨q 3 3, ?_⟩, by linarith only [s]⟩
  have h : Low 0 (1/4 : K) := by zprice []
  exact h.of_abs_le (by rw [abs_of_pos (by norm_num)]; exact s.le.trans (le_abs_self _))

variable [ArcTheory]

private theorem cargo_eq :
    EqOn (b.importMetric Mask.identity b.spine.gCart) (germ b) (sleeve b.ε) :=
  fun _ hy => (hb.glideway.metric_cart hy).symm

private theorem rig [AxK.Theory] : Rig b.ε (germ b) :=
  let u := patch hb
  ((depot hb).into_rig ⟨u.symm, u.toric, u.rev⟩).congr (cargo_eq hb)

variable [Cal.ZoomTheory]

omit [ArcTheory] in
private theorem jet {g : Metric} (a : ∀ x, HolAt g x) (r : ℝ)
    (e : EqOn g (germ b) (sleeve w)) : PlaneJet b.stage.toPlane r g := by
  have axis s := hb.flown.axis (y := section4 0 s) hb.glideway.near rfl
  have mem s : section4 0 s ∈ sleeve w := High.zero
  have germEq s : g =ᶠ[Cal.hood (section4 0 s)] germ b :=
    (sleeve_eventually (mem s)).mono fun _ hx => e hx
  have z {x : K} (hx : x = 0) : Price r x := hx.symm ▸ Price.zero
  have diff {x y : K} (h : x = y) : Price r (x-y) := z (sub_eq_zero.mpr h)
  have an x := Cal.niceM_zoom.mpr (a x)
  constructor
  · intro s; rw [e (mem s)]; exact diff (axis s).yy
  · intro s; rw [e (mem s)]; exact diff (axis s).us
  · intro s; rw [e (mem s)]; exact z (axis s).ys
  · intro s; rw [EE.Spot.dm_congr (an _) (germEq s)]; exact diff (axis s).dn_ys
  · intro s; rw [e (mem s)]; exact z (axis s).ss
  · intro s; rw [EE.Spot.dm_congr (an _) (germEq s)]; exact z (axis s).dn_ss
  · intro s; rw [EE.Spot.ddm_congr (an _) (germEq s)]; exact diff (axis s).d2_ss

theorem train [AxK.Theory] [ElemTheory] [EE.Theory] :
    ∃ G, b.stage.Trains G (3*b.ε) ∧ G.lam = b.spine.len^2 * b.lam ∧
      EqOn (b.importMetric Mask.identity b.spine.gCart) G.g (sleeve (3*b.ε)) := by
  have p := hb.pos
  let G : Rest := ⟨b.spine.len^2 * b.lam, germ b ∘ clip (2*b.ε)⟩
  have a := (hb.flown.metric.slice _ (fun _ => hb.glideway.in_gdom)).toAdapted
  have l : b.ε < 2*b.ε := by linarith
  have ag : Global (3*b.ε) G.g :=
    (globalize p.le l a (rig hb)).mono (by linarith)
  have e : EqOn G.g (germ b) (sleeve (3*b.ε)) :=
    fun _ hy => congrArg (germ b) (clip_id (v := 2*b.ε) (sleeve_sub (by linarith) hy))
  have l' : b.ε ≤ 3*b.ε := by linarith
  have u := ((cargo_eq hb).mono (sleeve_sub l')).trans e.symm
  have rob y : Robust (G.g y) := mild hb (clip_mem l y)
  refine ⟨G, trains_intro (G := G) hb.stage hb.axial hb.fast (hb.frame l') ?_ ag ?_ rob ?_
    (jet hb (fun _ => ag.adapted.atZ trivial) _ e) ?_, rfl, u⟩
  · change _ ≤ b.p.fy b.p.b'
    eprice [b.p.weight_pos, hb.width]
  · change Price 0 (b.spine.len^2 * b.lam); zprice [len hb, hb.lam]
  · exact fun y => hb.flown.row (hb.glideway.in_gdom (clip_mem l y))
  · intro y hy
    have k := depot hb
    have r := patch hb
    have hy' := sleeve_sub l' hy
    have hx := k.via_into hy'
    have det : (b.importMetric Mask.identity b.spine.gCart y).det ≠ 0 := by
      rw [u hy]; exact (rob _).det.ne_zero
    refine (residual_congr (ag.adapted.atZ trivial)
      ((sleeve_eventually hy).mono fun _ hz => u.symm hz)).trans ?_
    exact (cargo_vac k.len (r.rate.atZ hx) ((k.zone_eventually hx).mono r.symm)
      (k.via_rate.atZ hy') det (Λ := b.lam)).mpr (sub_eq_zero.mpr (r.vac _ hx))

end Naked

/-! ## Preparing and reading out -/

namespace Pilot
open Anchor (Cut Step Close toll)

variable {k : Cut} {m : Mask} {G : Rest} {j : Metric} {t : Step}

structure Prepared (b : Rack) (k : Cut) (m : Mask) (G : Rest) : Prop where
  wide : toll * b.ε ≤ k.w
  narrow : k.w ≤ ceiling b.p
  depot : b.Depot m (fee k)
  trains : b.stage.Trains G (fee k)
  patch : Anchor.Patch (2*k.w) (b.Z k.w) k.lam k.cold
  lc : Price (b.p.fy (1.6*b.p.cost)) (k.lam - b.lam)
  close : Close (b.Z k.w) (b.p.fy (1.6*b.p.cost)) k.cold b.spine.gCart
  lam : G.lam = b.spine.len^2 * k.lam
  cold : EqOn (b.importMetric m k.cold) G.g (sleeve k.w)

namespace Prepared
variable (h : Prepared b k m G)
include h

theorem fee_pos : 0 < fee k := h.depot.valid.pos.trans_le h.depot.wide

theorem pos : 0 < k.w := by have p := h.fee_pos; unfold fee at p; linarith

theorem fee_le : fee k ≤ k.w := by unfold fee; linarith [h.pos]

theorem margin : 100 * fee k ≤ k.w := by unfold fee; linarith [h.pos]

theorem eligible : Eligible b.stage G (fee k) :=
  ⟨h.trains, h.fee_pos, h.fee_le.trans h.narrow⟩

theorem lanes : b.Depot m k.w := h.depot.mono h.fee_le

end Prepared

variable [Neutral]

structure Certified (b : Rack) (t : Step) (k : Cut) (m : Mask) (G : Rest) (j : Metric) : Prop where
  regular : Anchor.Regular b k
  evidence : Evidence b t k m G j

theorem Certified.good (c : Certified b t k m G j) : oracle.Good b t k :=
  ⟨c.regular, _, _, _, c.evidence⟩

theorem certified (h : oracle.Good b t k) : ∃ m G j, Certified b t k m G j := by
  obtain ⟨r,_,_,_,e⟩ := h
  exact ⟨_,_,_,r,e⟩

theorem Certified.prepared (c : Certified b t k m G j) (hb : b.Valid) :
    Prepared b k m G :=
  let r := c.regular
  let e := c.evidence
  ⟨r.wide, r.narrow, ⟨hb,e.wide,e.guard⟩, e.eligible.trains,
   r.cold, r.lam, r.close, e.lam, e.cold⟩

theorem Certified.jump (c : Certified b t k m G j) :
    EqOn (b.importMetric m k.jump) j (sleeve k.w) := by
  intro y hy
  have e : b.importMetric m k.jump = b.importMetric m k.hot - b.importMetric m k.cold :=
    cargo_sub
  rw [e, Pi.sub_apply, c.evidence.hot hy, c.evidence.cold hy, Pi.add_apply, add_sub_cancel_left]

omit [Neutral] in
theorem Prepared.compare [ArcTheory] (h : Prepared b k m G) {g g' : Metric} {q : ℝ}
    (p : Close (sleeve k.w) (q + b.stage.fy 1) (b.importMetric m g) (b.importMetric m g')) :
    Close (b.Z k.w) q g g' :=
  fun x hx => (h.lanes.close_out p x hx).mono
    (show q ≤ q + b.p.fy 1 - _ by eprice [h.narrow, b.p.weight_pos])

variable [Alliance] [ArcTheory] [Cal.ZoomTheory] [AxK.Theory] [EE.Theory]
  [D.Geo.Locate] [TransferTheory] [FilterTheory]

theorem Prepared.output (h : Prepared b k m G) (l : Neutral.legal b.stage G (fee k) t j) :
    ∃ hot, Certified b t { k with hot } m G j := by
  have p := h.fee_pos
  have d := h.depot.mono (show fee k ≤ 100 * fee k by linarith)
  have r := Alliance.report h.eligible l
  have rg : Rig _ j := ⟨r.symm,r.still,r.rev⟩
  have ir : 0 < b.stage.fy (1.8 * b.stage.cost + 1) := by eprice [b.stage.weight_pos]
  obtain ⟨g,eq,rate,_⟩ := d.deliver rg r.adapted r.price ir.le
  let hot := k.cold + g
  have matchEq : EqOn (b.importMetric m hot) (G.g + j) (sleeve k.w) := by
    rw [show b.importMetric m hot = b.importMetric m k.cold + b.importMetric m g from cargo_add]
    exact fun _ hy => congrArg₂ (· + ·) (h.cold hy) (eq (sleeve_sub h.margin hy))
  have rateHot : Rate (2*k.w) (b.Z k.w) hot :=
    h.patch.rate.add ((rate.mono (by unfold fee; linarith [h.pos])).restrict
      (fun _ hx => High.mono hx h.margin))
  have hp : Anchor.Patch (2*k.w) (b.Z k.w) k.lam hot := by
    refine h.lanes.patch rateHot matchEq (((trains_global h.trains).rig _).add (rg.mono h.margin))
      ?_ ?_
    · intro y hy
      exact ((trains_robust h.trains y).stable (by
        rw [Pi.add_apply, add_sub_cancel_left]
        exact (r.price _ (sleeve_sub h.margin hy)).high ir)).det.ne_zero
    · intro y hy
      rw [← h.lam]
      exact sub_eq_zero.mpr (r.vacuum _ (sleeve_sub h.margin hy))
  have hc : Close (b.Z k.w) (b.p.fy (1.8*b.p.cost)) hot k.cold := by
    apply h.compare
    intro y hy
    rw [matchEq hy, h.cold hy, Pi.add_apply, add_sub_cancel_left]
    exact (r.price _ (sleeve_sub h.margin hy)).mono (by unfold Params.fy; rw [mul_add])
  exact ⟨hot, ⟨h.wide,h.narrow,h.patch,hp,hc,h.lc,h.close⟩,
    h.depot.wide,h.eligible,h.depot.guard,l,h.lam,h.cold,matchEq⟩

theorem advance {t'} (hb : b.Valid) (g : oracle.Good b t k) (n : t.Next t') :
    ∃ hot, oracle.Good b t' { k with hot } ∧ Close (b.Z k.w) (t'.insert b.p) hot k.hot := by
  obtain ⟨_,_,_,c⟩ := certified g
  have h := c.prepared hb
  obtain ⟨_,l,p⟩ := Alliance.advance h.eligible c.evidence.legal n
  obtain ⟨hot,u⟩ := h.output l
  refine ⟨hot,u.good,h.compare ?_⟩
  intro y hy
  have e := u.evidence.hot hy
  change b.importMetric _ hot y = _ at e
  rw [e, c.evidence.hot hy, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  exact p _ (sleeve_sub h.margin hy)

variable [ElemTheory]

theorem seed (hb : b.Valid) :
    ∃ hot, oracle.Good b .solo ⟨toll*b.ε,b.lam,b.spine.gCart,hot⟩ ∧
      Close (b.Z (toll*b.ε)) (Step.solo.insert b.p) hot b.spine.gCart := by
  let k : Cut := ⟨toll*b.ε,b.lam,b.spine.gCart,0⟩
  have w : k.w = toll*b.ε := rfl
  have p := hb.pos
  have l : 3*b.ε ≤ fee k := by unfold fee; rw [w]; unfold toll; linarith
  obtain ⟨G,t,lam,e⟩ := Naked.train hb
  have h : Prepared b k Mask.identity G := by
    have i : 3*b.ε ≤ k.w := by rw [w]; unfold toll; linarith
    have patch := Naked.patch hb
    refine ⟨le_rfl, ?_, (Naked.depot hb).mono (by linarith), trains_mono t l,
      shrink_patch patch (by linarith) (by linarith), ?_, ?_, lam, e.mono (sleeve_sub i)⟩
    · rw [w]; unfold toll; eprice [hb.width, b.p.weight_pos]
    · change Price _ (b.lam - b.lam)
      rw [sub_self]; exact Price.zero
    · intro y _
      change Price _ (b.spine.gCart y - _)
      rw [sub_self]; exact Price.zero
  obtain ⟨j,leg,size⟩ := Alliance.seed h.eligible
  obtain ⟨hot,c⟩ := h.output leg
  refine ⟨hot,c.good,h.compare ?_⟩
  intro y hy
  have eq := c.evidence.hot hy
  change b.importMetric _ hot y = _ at eq
  change Price _ (_ - b.importMetric _ k.cold y)
  rw [eq, h.cold hy, Pi.add_apply, add_sub_cancel_left]
  exact size _ (sleeve_sub h.margin hy)

end Pilot

/-! ## Update -/

namespace Pilot
open Anchor (Cut Step toll Close)
variable {k : Cut} {m : Mask} {G : Rest} {j : Metric} {t : Step}
variable {δ : ℝ} {Λ : K} {g : Metric}

omit [Zoom] in
private theorem floor_low (p : Params) (t : Step) :
    p.fy (1.6*p.cost) ≤ t.floor p - p.fy 1 := by
  cases t <;> simp only [Step.floor] <;> eprice [p.weight_pos]

private theorem composed [ArcTheory] {v} {n : Mask}
    (d : b.Depot m v) (hn : n.Guard b.p v) (g : Metric) :
    EqOn (b.importMetric (m.compose n) g)
      (T.Glide.pull (b.importMetric m g) n.enter) (sleeve v) :=
  fun _ hy => cargo_comp (d.via_rate.atZ (hn.enter.into le_rfl hy)) (hn.enter.adapted.atZ hy)

private abbrev nextCut (w : ℝ) (Λ : K) (g : Metric) : Cut := ⟨toll*w,Λ,g,0⟩

variable [ArcTheory] [ElemTheory] [Cal.ZoomTheory] [AxK.Theory] [EE.Theory]
  [TransferTheory] [FilterTheory] [RG.Theory]

private theorem Prepared.update (h : Prepared b k m G)
    (z : Anchor.Change b t k δ w Λ g) :
    ∃ n H, Wings b.p (fee (nextCut w Λ g)) (δ - b.p.fy 1) n ∧
      Prepared b (nextCut w Λ g) (m.compose n) H ∧ G.Close H (δ - b.p.fy 1) := by
  let k' := nextCut w Λ g
  let v := fee k'
  have hw := h.pos.trans_le z.next
  have kw : k'.w = toll*w := rfl
  have l : w ≤ v := by unfold v fee; rw [kw]; unfold toll; linarith
  have room : k'.w ≤ ceiling b.p := z.room
  have vk : v ≤ k'.w := by unfold v fee; rw [kw]; unfold toll; linarith
  have bd : v ≤ b.p.fy b.p.b' := by eprice [vk, room, b.p.weight_pos]
  have q := b.p.weight_pos
  have lo := floor_low b.p t
  have d0 : b.p.fy (1.6*b.p.cost) ≤ δ := by eprice [lo, q, z.lo]
  have d1 : b.stage.fy (1.5*b.stage.cost) ≤ δ - b.p.fy 1 :=
    show b.p.fy (1.5*b.p.cost) ≤ _ by eprice [lo, q, z.lo]
  have p4 := shrink_patch z.patch le_rfl (show 2*w ≤ 4*w by linarith)
  have d := h.lanes.mono z.next
  have sw : w ≤ 4*w := by linarith
  have d4 := d.mono sw
  have rt := d.via_rate.restrict (sleeve_sub sw)
  have pc : Close (sleeve (4*w)) (δ - b.p.fy 1) (b.importMetric m g) G.g := by
    intro y hy
    have hy' := sleeve_sub sw hy
    rw [← h.cold (sleeve_sub z.next hy')]
    exact (d.sub_price_in hy' (z.close _ (d.via_into hy'))).mono
      (by eprice [l, bd, q])
  have pl : Price (δ - b.p.fy 1) (b.spine.len^2 * Λ - G.lam) := by
    rw [h.lam, ← mul_sub]
    ezprice [z.lam_diff, Naked.len d.valid, q]
  obtain ⟨n,H,r⟩ := retrain h.trains
    ((h.fee_le.trans z.next).trans sw) (by positivity)
    (by unfold v fee; rw [kw]; unfold toll; linarith)
    bd p4 (fun _ => d.zone_eventually) d.len rt d4.equivariant
    (fun _ hy => d.via_into (sleeve_sub sw hy)) d1 pc pl
  have guard := r.wings.guard
  have dv := d.mono l
  refine ⟨n,H,r.wings,?_,r.close⟩
  refine ⟨h.wide.trans (z.next.trans (l.trans vk)), room,
    ⟨dv.valid,dv.wide,dv.guard.compose guard (by eprice [bd, q])⟩, r.trains,
    shrink_patch z.patch (l.trans vk) (by change _ ≤ 2*k'.w; linarith), ?_, ?_, r.lam,
    ((composed dv guard g).trans r.enter).mono (sleeve_sub vk)⟩
  · rw [← sub_add_sub_cancel _ k.lam]
    exact (z.lam_diff.mono d0).add h.lc
  · intro x hx
    have hx' : x ∈ b.Z w := High.mono hx (l.trans vk)
    rw [← sub_add_sub_cancel _ (k.cold x)]
    exact ((z.close _ hx').mono d0).add (h.close _ (High.mono hx' z.next))

variable [D.Geo.Locate] [Neutral] [Alliance]

theorem move (hb : b.Valid) (a : oracle.Good b t k)
    (z : Anchor.Change b t k δ w Λ g) :
    ∃ hot, oracle.Good b t ⟨toll*w,Λ,g,hot⟩ ∧
      Close (b.Z (toll*w)) (δ + b.p.fy b.p.cost) (hot - g) k.jump := by
  obtain ⟨m,G,j,c⟩ := certified a
  have h := c.prepared hb
  obtain ⟨n,H,F,h',cl⟩ := h.update z
  let k' := nextCut w Λ g
  have l : 10000 * k.w ≤ fee k' := by
    change _ ≤ toll*w / _
    unfold toll; linarith [z.next, h.pos]
  have q := b.p.weight_pos
  obtain ⟨j',leg,p⟩ := Alliance.move h.eligible c.evidence.legal h'.eligible
    (by change _ ≤ fee k'; linarith [h.fee_le])
    (sub_le_sub_right z.lo _)
    (le_trans (sub_le_self δ (by eprice [q])) z.hi)
    cl
  obtain ⟨hot,c'⟩ := h'.output leg
  refine ⟨hot,c'.good,h'.compare ?_⟩
  have F' := F.mono h'.fee_le
  have l₀ : k.w ≤ k'.w := by linarith [h.pos, show fee k' ≤ k'.w from h'.fee_le]
  have d := h.lanes.mono l₀
  have r := Alliance.report h.eligible c.evidence.legal
  intro y hy
  have e' : b.importMetric (m.compose n) (hot - g) y = j' y := c'.jump hy
  have e : b.importMetric (m.compose n) k.jump y = T.Glide.pull j n.enter y := by
    rw [composed d F'.guard k.jump hy, T.Glide.pull,
      c.jump (sleeve_sub l₀ (F'.guard.enter.into le_rfl hy))]
    rfl
  rw [e', e, ← sub_add_sub_cancel _ (j y)]
  have pv : Price (δ - b.p.fy 1 + b.p.fy (1.1*b.p.cost)) (j' y - j y) :=
    p _ (sleeve_sub h'.margin hy)
  have l₁ := h.margin.trans l₀
  have pp : Price (δ - b.p.fy 1 + b.p.fy (1.8*b.p.cost + 1))
      (T.Glide.pull j n.enter y - j y) :=
    F'.enter.pull_close (by eprice [q, floor_low b.p t, z.lo])
      ((r.adapted.mono l₁).restrict (sleeve_sub l₁))
      (fun _ hz => r.price _ (sleeve_sub l₁ hz)) hy
  rw [← neg_sub (T.Glide.pull j n.enter y)]
  change Price (δ + b.p.fy b.p.cost + b.p.fy 1) _
  exact (pv.mono (by eprice [q])).add (pp.neg.mono (by eprice [q]))

attribute [local instance] oracle
omit [Zoom] in
theorem laws : @Anchor.Laws _ _ _ oracle where
  regular _ hk := hk.1
  seed := seed
  advance := advance
  move := move

end Pilot

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Trainer.Pilot.laws

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer
