module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.PermitAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Beam decomposition: packet rules and sharp costs

We conclude the verification of the microlocal rules for the Green
operator (Ch7–8, Ci6, Ck). In particular we assemble:

* `DemuxAPI`: packet rules for the amplified, residual and light pieces
* `GreenAPI`: operator bounds, path regularity and elliptic inversion
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.ShowStd Ultra.UPar

open Param Ultra Packet.Frame Ultra.Frame Ch Code
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

lemma match_mono {x y : ℝ} (e : x ≤ y) : matchRate (1/3) x ≤ matchRate (1/3) y :=
  min_le_min (min_le_min le_rfl (sub_le_sub e le_rfl))
    (mul_le_mul_of_nonneg_left e (by norm_num))

lemma fees_room : Ev (priceFee + 1000 ≤ packetFee) := by upar
lemma plain_fee : Ev (10 ≤ priceFee) := by upar

section
open scoped Ultra.Grow
variable [Scale] {b c y z : Hy Beam}
variable {u u' a d e t : Hy ℝ} {f g : Hy CFld} {n : Hy Fld} {x k : Hy (V 4)}

lemma flip_pay {X : Hy CFld}
    (p : hh ^ d ≲[sub] ‖pair X (g-f)‖) : hh ^ d ≲[sub] ‖pair X (f-g)‖ := by
  refine p.trans (.of_ev_eq (.of_forall ?_))
  intro
  rw [map_sub,map_sub,norm_sub_rev]

lemma flip_linear {X : Hy CFld} {K : Hy (CFld →ₗ[ℂ] CFld)}
    (p : hh ^ d ≲[sub] ‖pair X (K g-K f)‖) : hh ^ d ≲[sub] ‖pair X (K (f-g))‖ := by
  exact (flip_pay p).trans (.of_ev_eq (.of_forall (by intro; rw [K.map_sub])))

variable [Clock]

lemma Tip.pos (h : Tip b u) (hi : Ev (0 < u)) :
    Ev (b.k ≠ 0) := h.freq.nonzero_of_pos h.center.ok hi

lemma Tip.fr_add (h : Tip b u) :
    b.freq + 1 ≐[sub] hh ^ (-u) := h.freq.2

variable [Drum]

/-! ## Moving high tips -/

omit [Clock] [Drum] in
lemma self_gap : b.gap b ≲[sub] hh ^ a := by
  simp only [Beam.gap_self]
  ugrow []

structure LinkHigh (b c : Hy Beam) (u : Hy ℝ) : Prop where
  src : Tip b u
  high : Ev (0.445 ≤ u)
  move : BeamClose b c

namespace LinkHigh

lemma pos (h : LinkHigh b c u) : Ev (0 < u) :=
  h.high.mono fun j => lt_of_lt_of_le (by norm_num) j

lemma hot (h : LinkHigh b c u) : Ev (0.40 < u) :=
  h.high.mono fun j => lt_of_lt_of_le (by norm_num) j

lemma nz (h : LinkHigh b c u) : Ev (b.k ≠ 0) := h.src.pos h.pos

variable [BoxChartAPI] [TestAPI]

lemma gap (h : LinkHigh b c u) (le : Ev (a ≤ matchRate (1/3) u)) :
    b.gap c ≲[sub] hh ^ a := by
  have both : Ev (a ≤ 1/3 ∧ a ≤ u-1/3) :=
    le.mono fun v => le_min_iff.mp (le_min_iff.mp v).1
  have ok := h.src.center.ok
  have pos := h.move.mic.symm.2.trans (ok.rpow_le both.left)
  have same : b.freq ≐[sub] hh ^ (-u) := h.src.freq.same_norm ok h.pos
  have kn := h.move.shear h.src.center h.src.freq
  have kb : ‖b.k-c.k‖ ≲[sub] hh ^ (a + (-u)) := by
    refine Budget.Bound.trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) ?_
    refine kn.trans (ok.rpow_le (both.mono fun v => ?_))
    rw [le_neg]
    exact max_le (by linarith only [v.2]) (by linarith only [v.1])
  have j : Ev (0 ≤ b.gap c ∧ b.gap c ≤ 2 * b.diff c b.freq) :=
    h.nz.mono fun n => ⟨Beam.gap_nonneg ..,Beam.gap_le_diff _ _ n⟩
  unfold Beam.diff at j
  ugrow [j,pos,kb,same,ok.pos]

lemma license_gap (h : LinkHigh b c u) (hi : Ev (0.99 ≤ u)) (le : Ev (a ≤ 0.32)) :
    b.gap c ≲[sub] hh ^ a :=
  h.gap ((hi.and le).mono fun j =>
    j.2.trans (le_trans (by norm_num [matchRate]) (match_mono j.1)))

variable [ClockOK]

lemma tgt (h : LinkHigh b c u) : Tip c u :=
  ⟨h.move.inCh h.src.center,
   h.move.freq h.src.center h.src.freq
    (h.high.mono fun v => lt_of_lt_of_le (by norm_num) v),h.src.le⟩

variable [NarrowAPI]

lemma symm (h : LinkHigh b c u) : LinkHigh c b u :=
  ⟨h.tgt,h.high,h.move.symm h.src.center h.src.band⟩

lemma cone (h : LinkHigh b c u) (g : NearCone b) :
    NearCone c := g.move h.src.center h.src.band h.move

end LinkHigh

/-! ## Mix witnesses -/

variable [Green]

/-- Common data after packetization on both ends. -/
structure Receipt (n : Hy Fld) (f : Hy CFld)
    (b c y z : Hy Beam) (u u' a d : Hy ℝ) : Prop where
  span : SpanPay n b z u u' (d+100-a)
  input : LinkHigh b y u
  output : LinkHigh z c u'
  std : Std YY a
  pickup : Pickup f b u a

section
variable [ClockOK] [FocusTheory] [NarrowAPI]

omit [Green] in
lemma pickup_narrow (wf : WaveWindow b.time f) (t : Tip b u) (sa : Std YY a)
    (hi : Ev (1/3 < u)) (hit : Narrow f b a) :
    Pickup f b u (a+4) := by
  obtain ⟨k,gap,h⟩ := NarrowK.found hit t.center sa t.freq t.le (.const 0)
    (by upar) (wf.mod t.center)
  exact ⟨fun _ => ⟨k,h,t.freq.box_perturb t.center.ok hi gap,
    fun fr => fr.box_perturb t.center.ok hi (sp_gap gap)⟩,
    fun _ => NarrowK.mono hit t.center.ok (.of_forall (by intro; linarith))⟩

variable [DrumOK] [CbLow] [BoxChartAPI] [Latency] [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3] [NeumannAPI] [ThinAPI] [FlightAPI]

lemma issue {p : Hy (Beam → Prop)}
    (vn : ValidN n) (wf : WaveWindow c.time f) (sd : Std YY d)
    (out : LinkHigh z c u') (wg : WaveWindow c.time g)
    (hit : Narrow (raw n g) z (d+20))
    (peel : ∀ (b : Hy Beam) (a : Hy ℝ), InCh b.x → MicTyped (1/3) 1 f b.x →
      Std YY a → Narrow g b a →
      Narrow f b (a+20) ∧ ∃ y : Hy Beam, BeamClose b y ∧ Ev (p y)) :
    ∃ (b y : Hy Beam) (u a : Hy ℝ), Receipt n f b c y z u u' a d ∧ Ev (p y) := by
  have nt := (NearTime.of_mic out.src.center.ok out.move.mic.time).symm
  obtain ⟨b,u,_,sa,s,k⟩ := raw_high vn (wg.near nt) out.src.center
    (sd.map (· + 20)) out.src.freq out.hot hit
  have hi : Ev (0.40 < u) := (out.hot.and s.order).mono fun j => j.1.trans_le j.2
  have wb := wf.near (nt.trans s.near)
  obtain ⟨h,y,m,yes⟩ := peel b _ s.src.center (wb.micTyped s.src.center) sa (k.narrow hi)
  have high := (out.high.and s.order).mono fun j => j.1.trans j.2
  refine ⟨b,y,u,_,⟨?_,⟨s.src,high,m⟩,out,sa.map (fun a => a+20+4),
    pickup_narrow wb s.src (sa.map (· + 20))
      (hi.mono fun j => lt_trans (by norm_num) j) h⟩,yes⟩
  exact s.mono (by show_std [sd,sa]) (.of_forall (by intro; linarith))

variable {p : Hy (Beam → Beam → Prop)}

lemma issue_mix (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x) (sd : Std YY d)
    (flip : Flips p) (band : Ev (∀ y z, p y z → lightBand z))
    (hit : Narrow (mix p n f) c d) :
    ∃ (b y z : Hy Beam) (u u' a : Hy ℝ), Receipt n f b c y z u u' a d ∧ Ev (p y z) := by
  have wm := (mix_law flip).waveWindow vn wf
  obtain ⟨_,test,pay⟩ := (narrow_iff_pair hx sd (wm.mod hx)).mp hit
  have field (z : Hy Beam) := raw_law.waveWindow vn (tint_wave (p := (p · z)) wf)
  have site (z : Hy Beam) (m : Mic (1/3) c.x z.x) :=
    (field z).near (.of_mic hx.ok m.time)
  obtain ⟨z,Y,e,g⟩ := hear (m := narrow) hx test sd
    (fun z m => (site z m).micTyped (hx.mic m)) pay
  change hh ^ (d+20) ≲[sub] ‖pair Y (raw n (tint (p · z) f))‖ at g
  have hi : Ev (hc z.time ^ (-0.445 : ℝ) ≤ z.freq) := by
    have pos : Ev (0 < ‖pair Y (raw n (tint (p · z) f))‖) := by ugrow [g,hx.ok.pos]
    change Ev (lightBand z)
    filter_upwards [band,pos] with _ band pos
    by_contra h
    have eq : shade (p · z) f = 0 := by
      funext y
      simp [shade,mt (band y z) h]
    rw [tint_apply,eq,map_zero,map_zero,map_zero,norm_zero] at pos
    exact lt_irrefl _ pos
  have hz := e.center
  obtain ⟨u',fr,le⟩ := band_freq hz.ok e.band
  have out : LinkHigh z c u' :=
    ⟨⟨hz,fr,le⟩,threshold_le hz fr (.const _) hi,e.close.symm hx (narrow_band wm hx sd hit)⟩
  have h := (narrow_iff_pair hz (sd.map (· +20)) ((site z e.close.mic).mod hz)).mpr ⟨_,e.test,g⟩
  obtain ⟨_,_,_,_,r,yes⟩ :=
    issue (p := (p · z)) vn wf sd out (tint_wave wf) h (fun _ _ => tint_narrow)
  exact ⟨_,_,_,_,_,_,r,yes⟩

variable [Ribbons] [Built] [Badges] [TestAPI]

lemma issue_remnant (vn : ValidN n) (wf : WaveWindow c.time f) (t : Tip c u') (sd : Std YY d)
    (hi : Ev (0.445 ≤ u')) (hit : Narrow (remnant n f) c d) :
    ∃ (b y z : Hy Beam) (u a : Hy ℝ),
      Receipt n f b c y z u u' a d ∧ Ev (¬either y z) := by
  have hx := t.center
  have w := raw_law.waveWindow vn wf
  have wt (z : Hy Beam) := tint_wave (p := (either · z)) wf
  obtain ⟨_,test,pay⟩ := (narrow_iff_pair hx sd ((remnant_law.waveWindow vn wf).mod hx)).mp hit
  obtain ⟨z,Y,e,g⟩ := mismatch (m := narrow) (F := fun z => raw n (tint (either · z) f))
    hx test sd (w.micTyped hx)
    (fun z m => (((raw_law.waveWindow vn (wt z)).sub w).near
      (.of_mic hx.ok m.time)).micTyped (hx.mic m)) (flip_pay pay)
  have out := (LinkHigh.mk t hi e.close).symm
  have hz := e.center
  have site := (raw_law.waveWindow vn (wf.sub (wt z))).near (.of_mic hx.ok e.close.mic.time)
  have h := (narrow_iff_pair hz (sd.map (· +20)) (site.mod hz)).mpr
    ⟨Y,e.test,flip_linear g⟩
  obtain ⟨_,_,_,_,r,no⟩ := issue (p := fun y => ¬either y z) vn wf sd out
    (wf.sub (wt z)) h (fun _ _ => tint_narrow_compl)
  exact ⟨_,_,_,_,_,r,no⟩

end

/-! ## Natural and licensed prices -/

def Natural (u u' d : Hy ℝ) := Ev (-((u-u')*S + priceFee) ≤ d)

lemma SpanPay.range (h : SpanPay n b z u u' d) : Ev (u' ≤ u ∧ u ≤ 1) :=
  ev_and.mpr ⟨h.order,h.src.le⟩

lemma SpanPay.hot (h : SpanPay n b z u u' d) : Ev (Param.b/4 ≤ u) :=
  (h.high.and h.order).mono fun j => j.1.trans j.2

lemma SpanPay.nz (h : SpanPay n b z u u' d) : Ev (b.k ≠ 0) := by
  have pos : Ev (0 < Param.b/4) := by upar
  exact h.src.pos ((pos.and h.hot).mono fun j => j.1.trans_le j.2)

lemma SpanPay.flight (h : SpanPay n b z u u' d) (drop : Ev (u' < u)) :
    Lit b z u u' ∧ Flight b z u u' :=
  h.geometry.resolve_left fun t => ev_not.mp (drop.mono fun j => ne_of_gt j) t.freq

variable [Ribbons] [Built] [Badges]

lemma SpanPay.horizon [Geo.PermitAPI] (h : SpanPay n b z u u' d) (drop : Ev (u' < u)) :
    Horizon b := by
  obtain ⟨_,_,_,alive,path,dip,gap⟩ := (h.flight drop).2.drop drop
  exact Geo.PermitAPI.transfer (Geo.PermitAPI.drop alive path dip) gap h.nz

def Licensed (b z : Hy Beam) (u u' d : Hy ℝ) : Prop :=
  ∃ v v' : Hy ℝ, Catch 0.31 v b ∧ Fire 0.31 v' z ∧
    Ev (-((u-u')*S + (v-v') + priceFee) ≤ d)

section
omit [Drum] [Green] [Ribbons] [Built] [Badges]

variable [ClockOK]

lemma Tip.band_of (t : Tip z u') (hi : Ev (0.445 < u')) :
    Ev (lightBand z) :=
  threshold t.center t.freq (.const _) hi
    (hi.mono fun j => lt_trans (by norm_num) j)

lemma stable_cost (s : Tip y u) (t : Tip z u') (v : Ev (stableBand y z)) :
    Ev ((u-u')*S ≤ 1) := by
  have ok := s.center.ok
  have std : Std YY (-(1/(S:ℝ))) := by show_std []
  have bd : hh ^ (-u) ≲[sub] hh ^ (-u' + (-(1/(S:ℝ)))) := by
    unfold stableBand at v
    have pos : Ev (0 ≤ y.freq + 1) :=
      .of_forall (by intro; unfold Beam.freq; positivity)
    ugrow [s.fr_add,t.fr_add,hc_beam t.center std,v,pos,ok.pos]
  have le := (ok.rpow_le_rpow (s.freq.std.map (-·)) ((t.freq.std.map (-·)).map₂ std (·+·))).mp bd
  have pos : Ev (0 < (S:ℝ)) := by upar
  exact (le.and pos).mono fun j => (le_div_iff₀ j.2).mp (by linarith only [j.1])

lemma unstable_drop (s : Tip y u) (t : Tip z u') (v : Ev (¬stableBand y z)) :
    Ev (u' < u) := by
  have ok := s.center.ok
  have std : Std YY (-(1/(S:ℝ))) := by show_std []
  have bd : hh ^ (-u' + (-(1/(S:ℝ)))) ≲[sub] hh ^ (-u) := by
    unfold stableBand at v
    have pos : Ev (0 ≤ z.freq + 1) :=
      .of_forall (by intro; unfold Beam.freq; positivity)
    ugrow [s.fr_add,t.fr_add,hc_beam t.center std,v,pos,ok.pos,hc_pos z.time]
  have le := (ok.rpow_le_rpow ((t.freq.std.map (-·)).map₂ std (·+·)) (s.freq.std.map (-·))).mp bd
  have pos : Ev (0 < (S:ℝ)) := by upar
  exact (le.and pos).mono fun j => by linarith only [j.1,one_div_pos.mpr j.2]

end

section
variable [PriceAPI] [BuiltOK] [ClockOK] [Volume] [Act1] [Act2] [DrumOK] [CbLow]

lemma SpanPay.anomaly (p : SpanPay n b z u u' d) (expensive : ¬Natural u u' d) :
    Licensed b z u u' d ∧ Ev (0.99 ≤ u') ∧
    ∀ y : Hy Beam, Tip y u → b.gap y ≲[sub] hh ^ (0.32 : ℝ) → Ev (amp y z) := by
  have late : ¬Ev (z.time ≤ b.time + 1) := by
    intro le
    apply expensive
    exact (((p.short le).and plain_fee).and p.order).mono fun j =>
      by linarith only [j.1.1,j.1.2,mul_nonneg (sub_nonneg.mpr j.2) (Nat.cast_nonneg (α := ℝ) S)]
  have ray := p.geometry.resolve_left fun v => late (mic_time v.mic).right
  have sep : Ev (1 ≤ z.time - b.time) :=
    (ev_not.mpr late).mono fun j => by linarith only [j]
  obtain ⟨_,_,_,_,pair,pay⟩ := p.ample
  have ok := p.src.center.ok
  obtain ⟨v,v',hi,bd,cat,fire,label⟩ := pair.price_sep ray.1.spatial sep p.order
    (fun h => expensive ((ok.rpow_le_rpow p.std
      (by show_std [p.src.freq.std,p.tgt.freq.std])).mp (pay.trans h)))
  refine ⟨⟨v,v',cat,fire,(ok.rpow_le_rpow p.std ?_).mp (pay.trans bd)⟩,hi,?_⟩
  · show_std [p.src.freq.std,p.tgt.freq.std,cat.price.1,fire.price.1]
  · exact fun y t g => (p.tgt.band_of
      (hi.mono fun j => lt_of_lt_of_le (by norm_num) j)).and
      (label _ _ t.freq p.tgt.freq g self_gap)

lemma SpanPay.low (p : SpanPay n b z u u' d) (low : Ev (u' ≤ 0.47)) :
    Natural u u' d := by
  by_contra e
  exact ev_not.mp (low.mono fun v => not_le.mpr (lt_of_le_of_lt v (by norm_num)))
    (p.anomaly e).2.1

variable [BoxChartAPI] [TestAPI]

lemma Receipt.natural (r : Receipt n f b c y z u u' a d) (no : Ev (¬amp y z)) :
    Natural u u' (d+100-a) := by
  by_contra e
  obtain ⟨_,hi,label⟩ := r.span.anomaly e
  exact ev_not.mp no (label y r.input.tgt
    (r.input.license_gap ((hi.and r.span.order).mono fun j => j.1.trans j.2)
      (.of_forall le_rfl)))

end

namespace Receipt

variable (r : Receipt n f b c y z u u' a d)
include r

omit [Ribbons] [Built] [Badges] in
lemma near : NearTime c.time b.time :=
  (NearTime.of_mic r.span.tgt.center.ok r.output.move.mic.time.symm).trans r.span.near

omit [Ribbons] [Built] [Badges] in
lemma narrow : Narrow f b a := r.pickup.narrow r.input.hot

/-! ### Amplification -/

variable [ClockOK] [Geo.PermitAPI] [BoxChartAPI] [TestAPI] [NarrowAPI]

omit r [Scale] [Clock] [ClockOK] [Drum] [Green]
  [Ribbons] [Built] [Badges] [Geo.PermitAPI] [BoxChartAPI] [TestAPI] [NarrowAPI] in
lemma stamp_high : Ev (0.99 ≤ 1 - 20/Λ) := by upar

lemma pin (yes : Ev (amp y z)) :
    Ev (1 - 20/Λ ≤ u') ∧ Lit b z u u' ∧
      (Natural u u' (d+100-a) → Licensed b z u u' (d+100-a)) := by
  have nt := ((NearTime.of_mic r.span.src.center.ok r.input.move.mic.time).symm).trans
    r.span.near.symm
  obtain ⟨high,late,v,cat,fire⟩ :=
    Geo.PermitAPI.imprinted r.input.tgt.center.alive nt yes.right
  have le := (r.span.src.center.ok.rpow_le_rpow (by show_std [])
    (r.span.tgt.freq.std.map (-·))).mp (high.trans r.span.tgt.fr_bd)
  have h : Ev (1 - 20/Λ ≤ u') := le.mono fun j => by linarith only [j]
  have ray := r.span.geometry.resolve_left (fun t =>
    ev_not.mp (((mic_time t.mic).right.and (mic_time r.input.move.mic).left).mono
      (fun j => not_lt.mpr (show z.time-y.time ≤ 2 by
        change z.x 0 - y.x 0 ≤ 2
        linarith only [j.1,j.2]))) (late 2 (.const _)))
  refine ⟨h,ray.1,fun nat => ⟨v,v,?_,fire,?_⟩⟩
  · have hi := ((stamp_high.and h).and r.span.order).mono fun j => j.1.1.trans (j.1.2.trans j.2)
    exact cat.transfer (r.input.symm.license_gap hi (.of_forall (by intro; norm_num))) r.input.nz
  · simpa only [sub_self,add_zero]

lemma licensed [PriceAPI] [BuiltOK] [Volume] [Act1] [Act2] [DrumOK] [CbLow]
    (yes : Ev (amp y z)) :
    ∃ v v' : Hy ℝ, LicensedStep f b c u u' v v' a d := by
  obtain ⟨high,lit,pin⟩ := r.pin yes
  have hi := (stamp_high.and high).mono fun j => j.1.trans j.2
  obtain ⟨v,v',cat,fire,pay⟩ : Licensed b z u u' (d+100-a) :=
    (em _).elim pin (fun e => (r.span.anomaly e).1)
  exact ⟨v,v',r.span.src.center,r.near,high,r.span.range,r.span.src.freq,
    r.output.tgt.freq,lit.cone r.input.hot,r.output.cone (lit.cone' r.output.hot),
    cat,fire.transfer (r.output.license_gap hi (.of_forall (by intro; norm_num)))
      r.output.symm.nz,r.span.horizon,r.std,
    (pay.and fees_room).mono (fun j => by linarith only [j.1,j.2]),r.narrow⟩

end Receipt

/-! ### Light step -/

section
omit [Ribbons] [Built] [Badges]

omit [Green] in
lemma diagonal (t : Tip c u) (hi : Ev (0.445 ≤ u)) (g : Narrow f c (d+packetFee)) :
    LightStep f c c u u d :=
  ⟨t.center,.refl _,hi,ev_and.mpr ⟨.of_forall le_rfl,t.le⟩,.of_forall (by intro; simp),
    t.freq,t.freq,g,.inl rfl⟩

variable [ClockOK] [BoxChartAPI] [TestAPI] [NarrowAPI]

lemma Receipt.agile (r : Receipt n f b c y z u u' a d) (wf : WaveWindow c.time f)
    (small : Ev ((u-u')*S ≤ 1)) (pay : Ev (a ≤ e+packetFee)) :
    ∃ (b : Hy Beam) (u : Hy ℝ), LightStep f b c u u' e := by
  have ok := r.span.src.center.ok
  have hb := r.span.src.center
  rcases r.span.geometry with t | ⟨lit,l⟩
  · have m := (t.close r.output.hot).trans r.output.move hb r.span.src.band
    exact ⟨_,_,diagonal r.output.tgt r.output.high (NarrowK.mono
      (NarrowK.move r.narrow hb r.std r.span.src.band ((wf.near r.near).mod hb) m)
      ok pay)⟩
  · have ray := (l.ray r.output.hot).transfer self_gap
      (r.output.gap (.of_forall le_rfl)) r.input.nz r.output.symm.nz
    refine ⟨_,_,hb,r.near,r.output.high,r.span.range,small,r.span.src.freq,
      r.output.tgt.freq,NarrowK.mono r.narrow ok pay,
      .inr ⟨lit.cone r.input.hot,r.output.cone (lit.cone' r.output.hot),
        ray.of_le ok ?_,fun hi => ray.of_le ok ?_⟩⟩
    · exact r.output.high.mono fun j =>
        le_trans (by norm_num [matchRate]) (match_mono j)
    · exact hi.mono fun j => le_trans (by norm_num [matchRate]) (match_mono j)

end

section
variable [BoxChartAPI] [TestAPI] [ClockOK] [NarrowAPI]
variable [PriceAPI] [BuiltOK] [Volume] [Act1] [Act2] [DrumOK] [CbLow]

lemma Receipt.fast (r : Receipt n f b c y z u u' a d) (wf : WaveWindow c.time f)
    (yes : Ev (light y z)) (room : Ev (d-20 ≤ e)) :
    ∃ (b : Hy Beam) (u : Hy ℝ), LightStep f b c u u' e := by
  have nat := r.natural (yes.mono fun v k => v.2.1 k.2)
  have small := stable_cost r.input.tgt r.output.src (yes.mono fun v => v.2.2)
  apply r.agile wf small
  unfold Natural at nat
  filter_upwards [nat,small,fees_room,room] with _ h s j k
  linarith only [h,s,j,k]

end

/-! ### Residual steps -/

lemma SpanPay.residue [Geo.PermitAPI] {extra : Prop} {fee : Hy ℝ}
    (p : SpanPay n b z u u' (fee-a)) (sa : Std YY a) (pk : Pickup f b u a)
    (nt : NearTime t b.time)
    (nat : Natural u u' (fee-a)) (room : Ev (fee ≤ d + 1000))
    (drop : extra → Ev (0.46 < u) → Ev (u' < u)) :
    ResidualStep extra f t u u' a d := by
  have spatial (lt : Ev (u' < u)) := (p.flight lt).2.spatial
  unfold Natural at nat
  obtain ⟨k,g,q,m⟩ := pk.heard p.hot
  refine ⟨p.high,p.range,sa,?_,⟨b.x,k,p.src.center,nt,q,g,fun lt => m (spatial lt)⟩,
    fun hi => ⟨b,p.src.center,nt,p.src.freq,pk.narrow hi,spatial,?_,?_⟩⟩
  · filter_upwards [nat,room,fees_room] with _ h k l
    linarith only [h,k,l]
  · intro ex h
    have lt := drop ex h
    exact ⟨lt,(p.flight lt).1.cone hi,p.horizon lt⟩
  · intro big
    exact (p.flight (big.mono fun v => by linarith only [v.1,v.2])).2.seen big

section
variable [BoxChartAPI] [TestAPI] [ClockOK]

lemma Receipt.drop (r : Receipt n f b c y z u u' a d) (no : Ev (¬either y z))
    (hi : Ev (0.46 < u)) : Ev (u' < u) := by
  by_cases h : Ev (0.445 < u')
  · apply unstable_drop r.input.tgt r.output.src
    exact (no.and (r.output.src.band_of h)).mono fun j v =>
      j.1 (.inr ⟨j.2,fun m => j.1 (.inl ⟨j.2,m⟩),v⟩)
  · exact ((ev_not.mpr h).and hi).mono fun j => by linarith only [j.1,j.2]

variable [PriceAPI] [BuiltOK] [Volume] [Act1] [Act2] [DrumOK] [CbLow] [Geo.PermitAPI]

lemma Receipt.residue (r : Receipt n f b c y z u u' a d) (no : Ev (¬either y z))
    (nt : NearTime t c.time) (room : Ev (d ≤ e+10)) :
    ResidualStep True f t u u' a e :=
  r.span.residue r.std r.pickup (nt.trans r.near)
    (r.natural (no.mono fun h k => h (.inl k)))
    (room.mono fun j => by linarith only [j]) (fun _ => r.drop no)

end

/-! ## Packet rules -/

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory] [BoxChartAPI] [NarrowAPI] [ThinAPI]
variable [Latency] [Volume] [Gait] [Graphite] [Act1] [Act2] [Act3]
variable [NeumannAPI] [FlightAPI]

variable [TestAPI]

lemma absent_low (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (fr : Freq k u') (low : Ev (u' < 0.445)) :
    ¬Found 0 (mix either n f) x k d := by
  intro hit
  obtain ⟨c,m,e,g⟩ := zoom_found ((mix_law either_flips).waveWindow vn wf) hx sd hit fr
  obtain ⟨_,_,_,_,_,_,r,_⟩ := issue_mix vn (wf.near (.of_mic hx.ok m.time))
    (hx.mic m) (sd.map (· + 6)) either_flips
    (.of_forall fun _ _ y => y.elim And.left And.left) g
  have le := (r.output.tgt.freq.bound_iff hx.ok (by show_std [fr.std])
    (.of_forall ((show (0:ℝ) ≤ 1/3 from by norm_num).trans (le_max_left ..)))).mp
      (shear_bound hx.ok fr e)
  exact ev_not.mp ((le.and r.output.high).mono fun v =>
    not_lt.mpr ((le_max_iff.mp (v.2.trans v.1)).resolve_left (by norm_num))) low

variable [PriceAPI] [BuiltOK] [Geo.PermitAPI]

lemma boosted (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x)
    (sd : Std YY d) (hit : Narrow (mix amp n f) c d) :
    ∃ (b : Hy Beam) (u u' v v' a : Hy ℝ), LicensedStep f b c u u' v v' a d :=
  let ⟨_,_,_,_,_,_,r,h⟩ := issue_mix vn wf hx sd amp_flips (.of_forall fun _ _ v => v.1) hit
  let ⟨_,_,s⟩ := r.licensed h
  ⟨_,_,_,_,_,_,s⟩

omit [Geo.PermitAPI] in
lemma bright (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x)
    (sd : Std YY d) (hit : Narrow (mix light n f) c d) (room : Ev (d-20 ≤ e)) :
    ∃ (b : Hy Beam) (u u' : Hy ℝ), LightStep f b c u u' e :=
  let ⟨_,_,_,_,_,_,r,h⟩ := issue_mix vn wf hx sd light_flips (.of_forall fun _ _ v => v.1) hit
  let ⟨_,_,s⟩ := r.fast wf h room
  ⟨_,_,_,s⟩

omit [TestAPI] in
lemma raw_residue {extra : Prop}
    (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (fr : Freq k u') (low : Ev (u' ≤ 0.47))
    (hit : Found 0 (raw n f) x k d)
    (h : extra → Ev (u' < 0.445)) :
    ∃ u a : Hy ℝ, ResidualStep extra f (x 0) u u' a d :=
  let ⟨_,nt,_,_,_,sa,p,k⟩ := raw_found vn wf hx sd fr hit
  ⟨_,_,p.residue sa k (nt.trans p.near) (p.low low)
    (.of_forall (by intro; linarith))
    (fun ex hi => ((h ex).and hi).mono fun j => by linarith only [j.1,j.2])⟩

lemma remnant_residue (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (fr : Freq k u') (hit : Found 0 (remnant n f) x k d) :
    ∃ u a : Hy ℝ, ResidualStep True f (x 0) u u' a d := by
  by_cases hi : Ev (0.445 ≤ u')
  · have w := remnant_law.waveWindow vn wf
    obtain ⟨c,m,e,g⟩ := zoom_found w hx sd hit fr
    have nt := NearTime.of_mic hx.ok m.time
    obtain ⟨_,_,_,_,_,r,no⟩ := issue_remnant vn (wf.near nt)
      ⟨hx.mic m,fr.box_perturb hx.ok
        (hi.mono fun j => lt_of_lt_of_le (by norm_num) j) e,
        found_le w hx sd hit fr⟩ (sd.map (· + 6)) hi g
    exact ⟨_,_,r.residue no nt (.of_forall (by intro; linarith))⟩
  · have lo := (ev_not.mpr hi).mono not_le.mp
    exact raw_residue vn wf hx sd fr (lo.mono fun j => j.le.trans (by norm_num))
      ((FoundK.of_sub (f := raw n f) (g := mix either n f) hit).resolve_right
        (absent_low vn wf hx sd fr lo)) (fun _ => lo)

lemma dim (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x)
    (sd : Std YY d) (hit : Narrow (mix light n f - ell n f) c d) :
    Dull c := by
  by_contra k
  have l := Loud.of_not_dull k
  obtain ⟨u',t⟩ := narrow_tip (((mix_law light_flips).waveWindow vn wf).sub
    (ell_law.waveWindow vn wf)) hx sd hit
  have skip : ¬Narrow (raw n f - ell n f) c d :=
    fun g => k (ell_skip vn wf hx sd g)
  have h : Narrow (mix amp n f + remnant n f) c d := by
    simpa only [raw_split, LinearMap.add_apply, add_sub_cancel_right] using narrow_rotate hit skip
  apply l.off t
  rcases NarrowK.of_add h with g | g
  · obtain ⟨_,_,_,_,_,_,s⟩ := boosted vn wf hx sd g
    exact s.cone'
  · have hi := l.rate t
    obtain ⟨_,_,_,_,_,r,no⟩ := issue_remnant vn wf t sd
      (hi.mono fun j => le_trans (by norm_num) j) g
    have lt := r.drop no ((hi.and r.span.order).mono fun j =>
      lt_of_lt_of_le (by norm_num) (j.1.trans j.2))
    exact r.output.cone ((r.span.flight lt).1.cone' r.output.hot)

omit [Scale] in
lemma makeDemuxAPI : @DemuxAPI _ _ makeGreenOps _ _ _ := by
  let := makeGreenOps
  constructor
  · intro _ _ _ _ _ _ _ vn wf hx sd fr lo hit
    exact raw_residue vn wf hx sd fr lo hit False.elim
  · intro _ _ _ _ _ _ _ vn wf hx sd fr hit
    exact remnant_residue vn wf hx sd fr hit
  · intro _ _ _ _ _ vn wf hx sd hit
    exact boosted vn wf hx sd hit
  · intro _ _ _ _ _ vn wf hx sd hit
    exact bright vn wf hx sd hit (.of_forall (by intro; linarith))
  · intro _ n f c d vn wf hx sd hit
    have k : Narrow (mix light n f - ell n f) c d := hit
    have h : beamSym c ≲[sub] hh ^ (-1.84 : ℝ) := dim vn wf hx sd k
    refine ⟨h.trans (hx.ok.rpow_le (.of_forall (by intro; norm_num))),?_⟩
    rcases NarrowK.of_sub k with g | g
    · exact bright vn wf hx sd g (.of_forall (by intro; linarith))
    · obtain ⟨k,_,t,hi⟩ := ell_narrow vn wf hx sd g
      have le : Ev (54 ≤ packetFee) := by upar
      exact ⟨_,_,_,diagonal t (hi.mono fun j => le_trans (by norm_num) j)
        (NarrowK.mono k hx.ok (le.mono fun v => by linarith only [v]))⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeDemuxAPI

end

/-! ## Sharp window costs -/

lemma std_cap : Std YY (3*(S:ℝ)) := by show_std []

lemma fee_room : Ev (packetFee + 20 < S) := by upar

variable [Clock] [Drum] [ClockOK] [BoxChartAPI]

section
variable [Scale] {b c : Hy Beam} {x k : Hy (V 4)} {f : Hy CFld}
variable {d a u u' v v' : Hy ℝ}

lemma narrow_floor (hx : InCh b.x) (sd : Std YY d) (wf : WindowCh b.time d f)
    (sa : Std YY a) (hit : Narrow f b a) :
    Ev (d ≤ a) :=
  (NarrowK.price hit hx sa sd (((wf.waveWindow sd).mod hx).1)
    (fun _ k => (wf.mic hx k).1.val)).mono (fun j => by linarith only [j])

omit [Drum] [BoxChartAPI] in
lemma found_floor (hx : InCh x) (sd : Std YY d) (wf : WindowCh (x 0) d f)
    (sa : Std YY a) (hit : Found 0 f x k a) : Ev (d ≤ a) := by
  simpa using hit.price hx.ok (.const _) sa sd (((wf.waveWindow sd).mod hx).1)
    (fun _ k => (wf.mic hx k).1.val)

omit [Scale] [Clock] [Drum] [ClockOK] [BoxChartAPI] in
lemma change_cost (lo : Ev (0 ≤ u')) (hi : Ev (u ≤ 1)) :
    Ev ((u-u')*S ≤ S) :=
  (lo.and hi).mono fun j =>
    mul_le_of_le_one_left (by positivity) (by linarith only [j.1,j.2])

variable [Badges]

omit [BoxChartAPI] in
lemma miss_residual (sd : Std YY d) (wf : WindowCh (x 0) d f) :
    ¬ResidualStep True f (x 0) u u' a (d-3*S+4+4) := by
  intro r
  obtain ⟨_,_,hx,nt,_,hit,_⟩ := r.found
  have lo := found_floor hx sd (wf.near nt) r.std hit
  have pos : Ev (0 ≤ Param.b/4) := by upar
  have cost := change_cost ((pos.and r.high).mono fun v => v.1.trans v.2) r.range.right
  apply ev_not.mp _ lo
  filter_upwards [cost,fee_room,r.pay] with _ c s p
  exact not_le.mpr (by linarith only [c,s,p,Nat.cast_nonneg (α := ℝ) S])

variable [Ribbons] [Built] [BuiltOK]

lemma miss_license (hx : InCh c.x) (sd : Std YY d) (wf : WindowCh c.time d f) :
    ¬LicensedStep f b c u u' v v' a (d-3*S+4) := by
  intro s
  have lo := narrow_floor s.chamber sd (wf.near s.near) s.std s.narrow
  have cost := change_cost (s.freq'.nonneg hx.ok) s.range.right
  have room : Ev (aG - Param.a ≤ S) := by upar
  apply ev_not.mp _ lo
  filter_upwards [cost,fee_room,s.pay,room,s.catch_lic.price.2.right,s.fire_lic.price.2.left]
    with _ c f p r l u
  exact not_le.mpr (by linarith only [c,f,p,r,l,u])

end

variable [FocusTheory]

lemma narrow_upgrade {G : Hy (Fld → CFld →ₗ[ℂ] CFld)} {a fee : Hy ℝ}
    (law : GreenLaw G a) (std : Std YY fee)
    (miss : ∀ [Scale] (n : Hy Fld) (f : Hy CFld) (c : Hy Beam) (d : Hy ℝ),
      ValidN n → InCh c.x → Std YY d → WindowCh c.time d f →
      ¬Narrow (G n f) c (d-fee+4)) :
    GreenLaw G fee := by
  refine ⟨std,law.smooth,law.conj,?_,law.path⟩
  intro _ _ _ _ _ vn sd wf x hx nt
  have w := wf.near nt
  exact ⟨narrow_sharpen (law.waveWindow vn (w.waveWindow sd)) hx
    (sd.map₂ std (· - ·)) (fun c m => miss _ _ c _ vn (hx.mic m) sd
      (w.near (.of_mic hx.ok m.time))), law.smooth_at x⟩

variable [DrumOK] [CbLow] [NarrowAPI] [TestAPI] [ThinAPI]
variable [Green] [Latency] [Volume] [Gait] [Graphite] [Act1] [Act2] [Act3]
variable [NeumannAPI] [FlightAPI]
variable [Ribbons] [Built] [Badges] [BuiltOK] [PriceAPI]

lemma light_rule : GreenLaw (mix light) packetFee := by
  refine narrow_upgrade (mix_law light_flips) packetFee_std ?_
  intro _ _ _ _ d vn hx sd wf hit
  obtain ⟨_,_,_,s⟩ := bright vn (wf.waveWindow sd) hx (by show_std [sd]) hit
    (e := d-packetFee-1) (.of_forall (by intro; linarith))
  exact ev_not.mp (.of_forall (by intro; linarith))
    (narrow_floor s.chamber sd (wf.near s.near) (by show_std [sd]) s.narrow)

variable [Geo.PermitAPI]

lemma amp_rule : GreenLaw (mix amp) (3*S) := by
  refine narrow_upgrade (mix_law amp_flips) std_cap ?_
  intro _ _ _ _ _ vn hx sd wf hit
  obtain ⟨_,_,_,_,_,_,s⟩ := boosted vn (wf.waveWindow sd) hx (by show_std [sd]) hit
  exact miss_license hx sd wf s

lemma remnant_rule : GreenLaw remnant (3*S) := by
  refine narrow_upgrade remnant_law std_cap ?_
  intro _ _ _ c _ vn hx sd wf hit
  have s := sd.map₂ std_cap (fun d a => d-a+4)
  have w := wf.waveWindow sd
  have wm := remnant_law.waveWindow vn w
  obtain ⟨_,t⟩ := narrow_tip wm hx s hit
  obtain ⟨k,_,g⟩ := NarrowK.found hit hx s t.freq t.le (.const 0) (by upar) (wm.mod hx)
  have sk := s.map (· + 4)
  have bd := g.freq hx.ok (.const _) (.of_forall le_rfl) sk (.const _) (wm.micTyped hx)
  obtain ⟨_,fr,_⟩ := band_freq (b := ⟨c.x,k⟩) hx.ok (by
    simpa only [max_eq_right zero_le_one, Real.rpow_neg_one] using! bd)
  obtain ⟨_,_,r⟩ := remnant_residue vn w hx sk fr g
  exact miss_residual sd wf r

lemma raw_rule : GreenLaw raw (3*S) := by
  refine ⟨std_cap,raw_law.smooth,raw_law.conj,?_,raw_law.path⟩
  intro _ _ _ n _ vn sd wf
  simp only [raw_split, LinearMap.add_apply]
  exact ((amp_rule.window vn sd wf).add (remnant_rule.window vn sd wf)).add
    ((light_rule.window vn sd wf).mono
      (fee_room.mono fun j => by linarith only [j, Nat.cast_nonneg (α := ℝ) S]))

lemma makeGreenAPI : @GreenAPI _ _ makeGreenOps :=
  complete_green raw_rule amp_rule remnant_rule light_rule

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeGreenAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
