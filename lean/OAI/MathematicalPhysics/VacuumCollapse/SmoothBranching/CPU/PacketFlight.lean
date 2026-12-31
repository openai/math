module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketPriceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Neumann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Playback
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Flight of wave packets

A substantial packet pairing across the retarded wave
inverse implies no increase in frequency exponent; away
from the diagonal, frequency is spatially visible, and
high-frequency packets are characteristic and connected
by ray travel.

Ch3–7. By handheld elliptic estimates (`Neumann`), off
the diagonal we may use kernel-chain analysis (`Playback`).
When all source support is earlier than all target support,
we use a sparse grid of chain times (`Paths.Trace`). At very
short range, we use instead the analysis of the retarded
one-step kernel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll Ultra.Grow Ultra.ShowStd Ultra.UPar

open Param Ultra Packet Ch Bichar

variable [Scale] {l r σ σ' u u' : Hy ℝ} {b b' : Hy Beam} {Y X : Hy CFld}

/-! ## Support timestamps -/

lemma WTest.focused [Clock] [Drum] [ThinAPI] [BoxChartAPI]
    (h : WTest l r b u X) :
    ∃ σ : Hy ℝ, Focused σ u b X ∧ (Ev (0.40 < u) → Ev (σ = 1/3)) := by
  rcases h.packet with ⟨lo, g⟩ | ⟨hi, g⟩
  · have j : Ev (thinWidth < Param.b/10) := by upar
    refine ⟨thinWidth, ⟨by show_std [], by upar, j.mono Or.inl, h.freq, g.boxTest⟩, ?_⟩
    exact fun high => (ev_not.mp (high.mono not_le.mpr) lo).elim
  · exact ⟨_, ⟨.const _, .of_forall (by norm_num),
      hi.mono (fun h => Or.inr (lt_of_lt_of_le (by norm_num) h)),
      h.freq, g.boxTest h.center⟩, fun _ => .of_forall rfl⟩

lemma Freq.sp_neg (h : Freq (sp b.k) u) : Freq (sp b.neg.k) u := by
  exact h.neg

namespace Ch

lemma Focused.conj [TestAPI] (h : Focused σ u b X) (ok : Scale.Ok) :
    Focused σ u b.neg (star X) :=
  letI : Fact Scale.Ok := ⟨ok⟩
  ⟨h.std, h.pos, h.lt, h.freq.neg, h.test.conj⟩

lemma FocusedHigh.conj [TestAPI] (h : FocusedHigh σ u b X) (ok : Scale.Ok) :
    FocusedHigh σ u b.neg (star X) :=
  ⟨h.toFocused.conj ok, h.high, h.spatial.sp_neg⟩

omit [Scale] in
lemma sliceAt_conj (X : CFld) (t : ℝ) :
    sliceAt (star X) t = star (sliceAt X t) := rfl

lemma Focused.slice [TestAPI] (h : Focused σ u b X) {t : Hy ℝ}
    (ht : Ev (sliceAt X t ≠ 0)) : Mic σ b.time t := by
  have v : Ev (∃ x, X (tx t x) ≠ 0) := ht.mono fun ht =>
    not_forall.mp fun g => ht (funext g)
  obtain ⟨_, g⟩ := ev_exists.mp v
  exact (h.test.supp g).time

omit [Scale] in
lemma Grid.Welcomes.conj {G : Hy Grid} {C : Hy Studio} (h : Welcomes G C X Y) :
    Welcomes G C (star X) (star Y) := by
  simpa only [Welcomes, sliceAt_conj, ne_eq, star_eq_zero]

omit [Scale] in
lemma Studio.Retards.conj {C : Studio} {X Y : CFld} (h : Retards C X Y) :
    Retards C (star X) (star Y) := by
  simpa only [Retards, sliceAt_conj, ne_eq, star_eq_zero]

section
variable [TestAPI] [Gait] [Tempo]
  (src : Focused σ u b Y) (tgt : Focused σ' u' b' X)
  (lo : Ev (l+1 ≤ b.time)) (hi : Ev (b'.time ≤ r-1))
include src tgt lo hi

omit [Gait] [Tempo] in
private lemma pads {s t : Hy ℝ}
    (hs : Ev (sliceAt Y s ≠ 0)) (ht : Ev (sliceAt X t ≠ 0)) :
    Ev (l ≤ s ∧ t ≤ r) ∧ s - b.time ≺[Budget.level YY] 1 ∧ t - b'.time ≺[Budget.level YY] 1 := by
  have ds : s - b.time ≺[Budget.level YY] 1 := by ugrow [(src.slice hs).tiny]
  have dt : t - b'.time ≺[Budget.level YY] 1 := by ugrow [(tgt.slice ht).tiny]
  have cs : Ev (|s - b.time| ≤ 1) := by ugrow [ds]
  have ct : Ev (|t - b'.time| ≤ 1) := by ugrow [dt]
  refine ⟨?_, ds, dt⟩
  filter_upwards [lo, hi, cs, ct] with _ lo hi cs ct
  constructor <;> linarith only [lo, hi, abs_le.mp cs, abs_le.mp ct]

lemma bridge_welcomes
    (h : ∀ s t : Hy ℝ, Ev (sliceAt Y s ≠ 0) → Ev (sliceAt X t ≠ 0) → Ev (s ≤ t)) :
    Grid.Welcomes (Grid.bridge step b.time b'.time) (stage l r) X Y := by
  intro s t hs ht
  obtain ⟨pad, ds, dt⟩ := pads src tgt lo hi hs ht
  exact Grid.bridge_stage (filter_all _ => ⟨(¡pad).1, ¡(h s t hs ht), (¡pad).2⟩) ds dt

lemma bridge_gap (sep : Ev (1 ≤ b'.time - b.time)) :
    Grid.Welcomes (Grid.bridge step b.time b'.time) (stage l r) X Y := by
  apply bridge_welcomes src tgt lo hi
  intro s t hs ht
  obtain ⟨_, ds, dt⟩ := pads src tgt lo hi hs ht
  have c : Ev (|(s - b.time) - (t - b'.time)| ≤ 1) := by ugrow [ds,dt]
  filter_upwards [sep, c] with _ h g
  linarith only [h, (abs_le.mp g).2]

lemma retards {s t : Hy ℝ}
    (hs : Ev (sliceAt Y s ≠ 0)) (ht : Ev (sliceAt X t ≠ 0)) (le : Ev (t ≤ s)) :
    Ev ((stage l r).Retards X Y) := by
  refine ev_forall.mpr fun s' => ev_forall.mpr fun t' =>
    ev_imp.mpr fun h => ev_imp.mpr fun hs' => ev_imp.mpr fun ht' => ?_
  obtain ⟨pad, -, -⟩ := pads src tgt lo hi hs' ht'
  have cs := ((src.slice hs').symm.trans (src.slice hs)).tiny
  have ct := ((tgt.slice ht).symm.trans (tgt.slice ht')).tiny
  have c : Ev ((t'-t) + (s-s') ≤ step) := by ugrow [cs, ct, step_pos, one_step]
  filter_upwards [le, pad, h, c] with _ le pad h c
  exact ⟨pad.1, h, pad.2, show _ ≤ step by linarith only [le,c]⟩

end

omit [Scale] in
lemma Sym.order_of_retarded (F : Sym) (m : Band) (imp : Bool) {X Y : CFld}
    (h : F.retarded m imp X Y ≠ 0) :
    ∃ s t, sliceAt Y s ≠ 0 ∧ sliceAt X t ≠ 0 ∧ s ≤ t := by
  by_contra! g
  have zero (s t : ℝ) (le : s ≤ t) : (F.kernel m imp s t).hit X Y s t = 0 := by
    by_cases y : sliceAt Y s = 0
    · simp [SpK.hit, y]
    · have x : sliceAt X t = 0 := by_contra fun x => not_lt_of_ge le (g s t y x)
      simp [SpK.hit, testSlice, x]
      exact map_zero intV
  have z (t : ℝ) : (∫ s in Set.Iic t, (F.kernel m imp s t).hit X Y s t) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic
      (g := fun _ => 0) (fun s le => zero s t le)]
    simp
  exact h (by simp [Sym.retarded, z])

/-- Focuses overlapping and the retarded pairing nonzero
force timestamp agreement to packet precision. Here we
need it only when both packets are narrow. -/
lemma time_overlap [TestAPI] (src : Focused σ u b Y) (tgt : Focused σ' u' b' X)
    {F : Hy Sym} {s t : Hy ℝ}
    (ne : Ev (F.retarded 1 true X Y ≠ 0))
    (hs : Ev (sliceAt Y s ≠ 0)) (ht : Ev (sliceAt X t ≠ 0)) (le : Ev (t ≤ s))
    (ok : Scale.Ok) {a : Hy ℝ} (ea : Ev (a ≤ min σ σ')) :
    b'.time - b.time ≲[sub] hh ^ a := by
  obtain ⟨s', o⟩ := ev_exists.mp (ne.mono (Sym.order_of_retarded F _ _))
  obtain ⟨t', o⟩ := ev_exists.mp o
  have c : Ev (|b'.time - b.time| ≤
      (|s - b.time| + |t - b'.time|) + (|t' - b'.time| + |s' - b.time|)) := by
    filter_upwards [le,o.right.right] with _ le le'
    rw [abs_eq_max_neg, max_le_iff]
    constructor
    · exact le_add_of_le_of_nonneg
        (by linarith only [le, le_abs_self (s-b.time), neg_le_abs (t-b'.time)]) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (by linarith only [le', le_abs_self (t'-b'.time), neg_le_abs (s'-b.time)])
  ugrow [c, (src.slice hs).bound, (tgt.slice ht).bound, (src.slice o.left).bound,
    (tgt.slice o.right.left).bound, ok.rpow_le (ea.mono (le_trans · (min_le_left ..))),
    ok.rpow_le (ea.mono (le_trans · (min_le_right ..)))]

lemma choose_sketch [Gait] [Master] [Clock] [Drum] [Graphite] [SketchAPI]
    {n : Hy Fld} {x : Hy (V 4)} (h : Showing n l r) (hx : Inner x) :
    ∃ (r1 r2 : Hy ℝ) (F : Hy Sym), Sketch n l r r1 r2 F ∧
      ∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp x) ≤ d ∧ d < r1) := by
  obtain ⟨d, sd, hd⟩ := hx
  let r1 : Hy ℝ := (max 0.12 d + Rcpu) / 2
  let r2 : Hy ℝ := (r1 + Rcpu) / 2
  have s : Std YY r1 := sd.map (fun x => (max 0.12 x + Rcpu) / 2)
  have e : Ev (max 0.12 d < r1 ∧ r1 < r2 ∧ r2 < Rcpu) := by
    filter_upwards [hd.left] with _ lt
    have g : max 0.12 d < Rcpu := max_lt (by norm_num [Rcpu]) lt
    unfold r2 r1
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [g]
  obtain ⟨F, sk⟩ := SketchAPI.exists_sketch h (r1 := @r1) (r2 := @r2)
    ⟨s, s.map (fun x => (x + Rcpu) / 2), e.mono fun e => ⟨(max_lt_iff.mp e.1).1, e.2⟩⟩
  exact ⟨_, _, _, sk, d, sd, hd.right.and (e.left.mono fun x => (max_lt_iff.mp x).2)⟩

end Ch

/-! ## Zero length travel -/

lemma Freq.nonzero_of_pos {E : Type} [NormedAddCommGroup E] {k : Hy E}
    (fr : Freq k u) (ok : Scale.Ok) (pos : Ev (0 < u)) : Ev (k ≠ 0) := by
  have g : Ev (0 < ‖k‖) := by ugrow [fr.same_norm ok pos, ok.pos]
  exact g.mono norm_pos_iff.mp

lemma OnBeam.ray_self [Clock] [Drum] {f : Hy Track} {s a : Hy ℝ}
    (g : OnBeam a b (f.beam g₀ s)) (ok : Ev (f.Ok s)) :
    RayRel a b b := by
  have zero {u v : Hy ℝ} (hu : Ev (u ∈ Set.Icc s s)) (hv : Ev (v ∈ Set.Icc s s)) :
      Ev (f.err g₀ u v = 0) := by
    filter_upwards [hu, hv] with _ hu hv
    simp [Track.err, hu.2.antisymm hu.1, hv.2.antisymm hv.1, phaseErr]
  refine ⟨s, s, f, ⟨?_, ?_, ?_⟩, ?_, g, g⟩
  · simpa [Follows]
  · simp only [sub_self]
    ugrow []
  · intro _ _ hu hv _
    ugrow [zero hu hv]
  · intro _ _ hu hv _
    ugrow [zero hu hv]

omit [Scale] in
private lemma gap_cov (B : Beam) (g : Met) {σ : ℝ} (s : σ = 1 ∨ σ = -1) (n : B.k ≠ 0) :
    let p := (sp B.x, σ • sp B.k)
    B.gap (onRay g B.time p) ≤
      2 * (‖σ • B.k - cov g B.time p‖ / ‖B.k‖) := by
  intro p
  rcases s with rfl|rfl
  · simpa [onRay, p, Beam.diff, Beam.time, Beam.freq, tx_sp]
      using B.gap_le_diff (onRay g B.time p) n
  · simpa [onRay, p, Beam.gap_neg_left, Beam.neg_x, Beam.neg_k, Beam.diff, Beam.time,
      Beam.freq, tx_sp] using B.neg.gap_le_diff (onRay g B.time p) (neg_ne_zero.mpr n)

lemma NearCone.ray_self [Clock] [Drum] [Gait] [Master] [Soundstage]
    (cone : NearCone b) (hx : InCh b.x)
    (freq : Freq b.k u) (spat : Freq (sp b.k) u) (pos : Ev (0 < u)) :
    RayRel (u - 1/3) b b := by
  have sk := spat.nonzero_of_pos hx.ok pos
  have nk := freq.nonzero_of_pos hx.ok pos
  obtain ⟨σ, s, bd⟩ := (art_lc hx.alive).gap (z := b.x) (.refl _) sk
  let p : Hy Phase := (sp b.x, σ • sp b.k)
  refine OnBeam.ray_self (s := b.time) (f := fun _ => p) ⟨nk, ?_⟩ ?_
  · change b.gap (onRay (metric (lc 0)) (b.x 0) p) ≲[sub] _
    refine .trans (.of_le (.of_forall (Beam.gap_nonneg ..))
      ((s.and nk).mono (fun h => gap_cov b _ h.1 h.2))) ?_
    have e : Ev (bil (clip (lc 0) b.x).a b.k b.k = beamSym b) := by
      filter_upwards [hx.inner.lt] with _ g
      rw [clip_eq _ (g.le.trans (by norm_num [Rcpu]))]
      rfl
    unfold NearCone Beam.freq at cone
    unfold Beam.time
    ugrow [cone, bd, e, freq.same_norm hx.ok pos, hx.ok.pos, level_le_sub,
      hx.ok.strict_rpow freq.std pos]
  · exact filter_all _ => ⟨smul_ne_zero ((¡s).elim (by rintro h; rw [h]; norm_num)
      (by rintro h; rw [h]; norm_num)) ¡sk, (¡hx.inner.lt).le.trans (by norm_num [Rcpu])⟩

namespace Packet

variable [Clock] [Drum]

/-- Ray geometry off diagonal. A strict frequency drop
will put the source on the red horizon. -/
structure Flight (b b' : Hy Beam) (u u' : Hy ℝ) : Prop where
  mono : Ev (u' ≤ u)
  spatial : Freq (sp b.k) u
  ray : Ev (0.40 < u') → RayRel (matchRate (1/3) u') b b'
  drop : Ev (u' < u) →
    ∃ (s t : Hy ℝ) (f : Hy Track), Alive s ∧ Travels g₀ s t f ∧
      f.freq t ≺[sub] f.freq s ∧
      (f.beam g₀ s).gap b ≺[Budget.level YY] 1
  seen : Ev (0.998 < u ∧ u' ≤ 0.01) → Seen b

omit [Clock] [Drum] in
private lemma flip_onBeam {a : Hy ℝ} : OnBeam a b.neg b' ↔ OnBeam a b b' := by
  simp only [OnBeam, Beam.neg_k, Beam.gap_neg_left, ne_eq, neg_eq_zero]

private lemma flip_ray {a : Hy ℝ} : RayRel a b.neg b'.neg ↔ RayRel a b b' := by
  simp only [RayRel, flip_onBeam]

lemma Flight.of_neg (h : Flight b.neg b'.neg u u') : Flight b b' u u' := by
  refine ⟨h.mono, ?_, ?_, ?_, ?_⟩
  · simpa only [Beam.neg_neg] using h.spatial.sp_neg
  · exact fun hi => flip_ray.mp (h.ray hi)
  · simpa only [Beam.gap_neg] using h.drop
  · intro hi
    obtain ⟨s,t,f,tr,g,more⟩ := h.seen hi
    exact ⟨s,t,f,tr,flip_onBeam.mp g,more⟩

omit [Clock] [Drum] [Scale] in
lemma le_matchRate {x y c : ℝ} (h : x ≤ y)
    (lo : c ≤ 1/3 ∧ c ≤ x - 1/3 ∧ c ≤ 0.45*x) :
    c ≤ matchRate (1/3) y :=
  le_min (le_min lo.1 (lo.2.1.trans (by gcongr))) (lo.2.2.trans (by gcongr))

/-! ## Ordered timestamps -/

private lemma flight_long [ClockOK] [Gait] [Built] [Geo.TravelAPI]
    {D : Hy Paths.Shot} {T : Hy Paths.Trace}
    (v : Paths.Viable D T)
    (es : Ev (0.40 < D.u) → Ev (D.σ = 1/3))
    (et : Ev (0.40 < D.u') → Ev (D.σ' = 1/3)) :
    Flight D.b D.b' D.u D.u' := by
  refine ⟨v.mono, v.src.spatial, ?_, ?_, ?_⟩
  · intro hi
    apply v.rayRel
    · filter_upwards [es ((hi.and v.mono).mono (fun g => g.1.trans_le g.2)), v.mono] with _ e le
      rw [e]
      exact min_le_min (min_le_min le_rfl (by gcongr)) (by gcongr)
    · exact (et hi).mono fun e => by rw [e]
  · intro lt
    refine ⟨_, _, _, v.alive, v.travels, ?_, ?_⟩
    · have g := (v.ok.rpow_lt_rpow (v.tgt.std.map (-·)) (v.src.std.map (-·))).mpr
        (lt.mono neg_lt_neg)
      ugrow [g, v.tgt.rate, v.src.rate]
    · simpa only [Beam.gap_comm] using v.src.small
  · intro h
    refine ⟨_, _, _, v.travels, v.src.onBeam.of_le v.ok ?_,
      (v.ok.rpow_le (h.left.mono fun g => neg_le_neg g.le)).trans v.src.rate.2,
      v.tgt.rate.1.trans (v.ok.rpow_le (h.right.mono neg_le_neg)), ?_⟩
    · filter_upwards [h.left, es (h.left.mono (lt_trans (by norm_num)))] with _ hi e
      rw [e]
      exact le_matchRate hi.le (by norm_num)
    · intro u w hu hw small high
      refine (v.interp.err hu hw small).trans ?_
      ugrow [high, v.travels.follows.pos hu, v.ok.pos, v.ok.strict_rpow (.const 1) (.of_forall zero_lt_one)]

variable [Gait] [Master] [Graphite] [SketchAPI] [EngineTheory]
variable {n : Hy Fld} {r1 r2 : Hy ℝ} {F : Hy Ch.Sym}

lemma flight_pos [ClockOK] [Built] [Geo.TravelAPI]
    (sk : Sketch n l r r1 r2 F) (src : Focused σ u b Y) (tgt : Focused σ' u' b' X)
    (es : Ev (0.40 < u) → Ev (σ = 1/3))
    (et : Ev (0.40 < u') → Ev (σ' = 1/3))
    {G : Hy Grid} (grid : Grid.Welcomes G (stage l r) X Y)
    (nn : 1 ≲[powb] ‖pair X (F.act 1 G Y)‖) :
    Flight b b' u u' := by
  let D : Hy Paths.Shot := ⟨l, r, F, G, b, b', u, u', σ, σ', Y, X⟩
  obtain ⟨_, v, -⟩ := (Paths.rolling (D := @D) sk src tgt grid).viable AllowsAt.one nn
  exact flight_long v es et

/-! ## Overlapping timestamps -/

lemma flight_overlap [TestAPI]
    (sk : Sketch n l r r1 r2 F) (src : Focused σ u b Y) (tgt : FocusedHigh σ' u' b' X)
    (es : Ev (0.40 < u) → Ev (σ = 1/3))
    (et : Ev (0.40 < u') → Ev (σ' = 1/3))
    (selfRay : Ev (0.40 < u') → RayRel (u'-1/3) b' b')
    {s t : Hy ℝ}
    (hs : Ev (sliceAt Y s ≠ 0)) (ht : Ev (sliceAt X t ≠ 0)) (le : Ev (t ≤ s))
    (ret : Ev ((stage l r).Retards X Y))
    (nn : 1 ≲[powb] ‖F.retarded 1 true X Y‖) :
    Flight b b' u u' := by
  have ok := sk.engine.ok
  obtain ⟨e, sp, df⟩ := sk.engine.trace_retarded tgt src ret Band.MaskAt.one nn
  refine ⟨e.mono le_of_eq, sp.congr e, ?_, ?_, ?_⟩
  · intro hi
    have srcHigh : Ev (0.40 < u) := (hi.and e).mono fun g => g.1.trans_eq g.2
    have ray := (selfRay hi).of_le ok (c := matchRate (1/3) u') (.of_forall
      ((min_le_left ..).trans (min_le_right ..)))
    apply ray.transfer _ _ (src.freq.nonzero_of_pos ok (srcHigh.mono (lt_trans (by norm_num))))
      ray.nonzero.2
    · refine .trans (.of_le (.of_forall (Beam.gap_nonneg ..))
        (ray.nonzero.2.mono (b'.gap_le_diff b))) ?_
      have me : Ev (min (matchRate σ' u') (matchRate σ u) = matchRate (1/3) u') := by
        filter_upwards [es srcHigh, et hi, e] with _ a c d
        rw [a, c, d, min_self]
      have ma : Ev (matchRate (1/3) u' ≤ min σ σ') := by
        filter_upwards [es srcHigh, et hi] with _ a c
        rw [a, c, min_self]
        exact (min_le_left ..).trans (min_le_left ..)
      have nn' : Ev (0 < ‖F.retarded 1 true X Y‖) := by ugrow [nn]
      have bd := time_overlap src tgt.toFocused (nn'.mono norm_pos_iff.mp) hs ht le ok ma
      ugrow [df, bd, ok.rpow_le (me.mono (fun g => g.ge))]
    · simp only [Beam.gap_self]
      ugrow []
  · exact fun lt => (ev_not.mp (lt.mono ne_of_lt) e).elim
  · intro d
    obtain ⟨_, ⟨a,c⟩, g⟩ := (d.and e).exists
    linarith only [a,c,g]

end Packet

lemma w_branch {a f g : Hy ℂ} (nn : 1 ≲[powb] ‖a‖)
    (cmp : ‖a - (f + star g)‖ ≺[powb] 1) :
    (‖a‖ ≲[sub] ‖f‖ ∧ 1 ≲[powb] ‖f‖) ∨
    (‖a‖ ≲[sub] ‖g‖ ∧ 1 ≲[powb] ‖g‖) := by
  have tri : Ev (‖a‖ ≤ ‖a - (f + star g)‖ + (‖f‖ + ‖g‖)) := by
    apply Ev.of_forall
    intro
    exact (norm_le_insert' a (f + star g)).trans (by rw [add_comm]; gcongr; simpa using norm_add_le f (star g))
  by_cases h : ‖a‖ ≲[sub] ‖f‖
  · exact .inl ⟨h, nn.trans (h.mono sub_le_powb)⟩
  · have j : ‖f‖ ≺[sub] ‖a‖ := h
    have k : ‖a‖ ≲[sub] ‖g‖ := by ugrow [tri, nn, cmp, j, sub_le_powb]
    exact .inr ⟨k, nn.trans (k.mono sub_le_powb)⟩

/-! ## Two branches -/

variable [Clock] [Drum] {n : Hy Fld}

lemma WPair.pos (h : WPair n l r b b' u u' Y X) : Ev (0 < u') :=
  have a : Ev (0 < Param.b/4) := by upar
  (a.and h.high).mono (fun g => g.1.trans_le g.2)

section

variable [ClockOK] [TestAPI] [BoxChartAPI] [ThinAPI] [Built] [Geo.TravelAPI]
  [Gait] [Tempo] [Master] [Soundstage] [Graphite] [SketchAPI] [EngineTheory]
  [Green] [Latency] [Act3]

lemma WPair.flight_of_lit (h : WPair n l r b b' u u' Y X)
    (nn : 1 ≲[powb] ‖pair X (Ch.w n l Y)‖) (lit : Lit b b' u u') :
    Flight b b' u u' := by
  have ok := h.window.ok
  obtain ⟨σ, src, es⟩ := h.src.focused
  obtain ⟨σ', tgt, et⟩ := h.tgt.focused
  have high : FocusedHigh σ' u' b' X := by
    have v : Ev (Param.b/10 ≤ Param.b/4) := by upar
    exact ⟨tgt, (v.and h.high).mono (fun g => g.1.trans g.2), lit.spatial⟩
  have ceiling : Ev (u ≤ 1.1) := h.src.range.right.mono (fun g => g.trans (by norm_num))
  obtain ⟨_, _, F, sk, rad⟩ := choose_sketch h.window h.tgt.center.inner
  by_cases ord : ∀ s t : Hy ℝ, Ev (sliceAt Y s ≠ 0) → Ev (sliceAt X t ≠ 0) → Ev (s ≤ t)
  · have grid := bridge_welcomes src tgt h.src.time.left h.tgt.time.right ord
    rcases w_branch nn (sk.pair_w high h.high h.tgt.center h.tgt.time rad
        src ceiling h.src.center h.src.time grid) with p | p
    · exact flight_pos sk src tgt es et grid p.2
    · exact .of_neg (flight_pos sk (src.conj ok) (tgt.conj ok) es et grid.conj p.2)
  · push Not at ord
    obtain ⟨s,t,hs,ht,g⟩ := ord
    have le : Ev (t ≤ s) := (ev_not.mpr g).mono le_of_not_ge
    have ret := retards src tgt h.src.time.left h.tgt.time.right hs ht le
    have ray (h' : Ev (0.40 < u')) : RayRel (u'-1/3) b' b' :=
      (lit.cone' h').ray_self h.tgt.center tgt.freq lit.spatial h.pos
    rcases w_branch nn (sk.retarded_w high h.high h.tgt.center h.tgt.time rad
        src ceiling h.src.center h.src.time ret) with p | p
    · exact flight_overlap sk src high es et ray hs ht le ret p.2
    · refine .of_neg (flight_overlap sk (src.conj ok) (high.conj ok) es et ?_ ?_ ?_ le
        (ret.mono Studio.Retards.conj) p.2)
      · exact fun hi => flip_ray.mpr (ray hi)
      · simpa only [sliceAt_conj, ne_eq, star_eq_zero]
      · simpa only [sliceAt_conj, ne_eq, star_eq_zero]

end

namespace Packet

class FlightAPI [Green] : Prop where
  projection [Scale] {n : Hy Fld} {l r : Hy ℝ} {b b' : Hy Beam}
      {u u' : Hy ℝ} {Y X : Hy CFld} :
    WPair n l r b b' u u' Y X → 1 ≲[powb] ‖pair X (Ch.w n l Y)‖ →
    Ev (u' ≤ u) ∧ (Touch b b' u u' ∨ (Lit b b' u u' ∧ Flight b b' u u'))

omit [Scale] in
lemma makeFlightAPI [ClockOK] [TestAPI] [BoxChartAPI] [ThinAPI] [Built] [Geo.TravelAPI]
    [Gait] [Tempo] [Master] [Soundstage] [Graphite] [SketchAPI] [EngineTheory]
    [Green] [Latency] [Act3] [Volume] [Act2] [Act1] [DrumOK] [CbLow] [FocusTheory] :
    FlightAPI where
  projection h nn := by
    rcases touch_or_lit h nn with t | lit
    · exact ⟨t.freq.mono Eq.ge, .inl t⟩
    · have f := h.flight_of_lit nn lit
      exact ⟨f.mono, .inr ⟨lit, f⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeFlightAPI

lemma Touch.gap (t : Touch b b' u u') (ok : Scale.Ok)
    (fr : Freq b'.k u') (pos : Ev (0 < u')) :
    b.gap b' ≺[Budget.level YY] 1 := by
  have cmp : Ev (0 ≤ b.gap b' ∧ b.gap b' ≤ 2 * b'.diff b b'.freq) :=
    (fr.nonzero_of_pos ok pos).mono fun h => ⟨Beam.gap_nonneg ..,
      (Beam.gap_comm ..).trans_le (b'.gap_le_diff b h)⟩
  have tiny : hh ^ thinWidth ≺[sub] 1 := ok.strict_rpow (by show_std []) (by upar)
  unfold Beam.diff Beam.freq at cmp
  ugrow [cmp, t.mic.tiny, t.diff, fr.same_norm ok pos, tiny, ok.pos, level_le_sub]

omit [Scale] in
lemma makeWPairAPI [Green] [FlightAPI] : WPairAPI where
  geometry h nn := by
    have ok := h.window.ok
    obtain ⟨m, t | ⟨lit,f⟩⟩ := FlightAPI.projection h nn
    · exact ⟨m, .inl (t.gap ok h.tgt.freq h.pos)⟩
    · refine ⟨m, .inr ⟨lit.spatial, fun hi => (f.ray hi).of_le ok ?_, fun hi =>
        (f.ray (hi.mono (lt_of_lt_of_le (by norm_num)))).of_le ok ?_⟩⟩
      · exact hi.mono (fun hi => le_matchRate hi.le (by norm_num))
      · exact hi.mono (fun hi => le_matchRate hi (by norm_num))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeWPairAPI

end Packet

lemma WPair.choose_sketch [Gait] [Master] [Graphite] [SketchAPI]
    (h : WPair n l r b b' u u' Y X) :
    ∃ (r1 r2 : Hy ℝ) (F : Hy Ch.Sym), Sketch n l r r1 r2 F ∧
      (∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp b.x) ≤ d ∧ d < r1)) ∧
      (∃ d : Hy ℝ, Std YY d ∧ Ev (rad (sp b'.x) ≤ d ∧ d < r1)) := by
  by_cases le : Ev (rad (sp b.x) ≤ rad (sp b'.x))
  · obtain ⟨_,_,_,sk,d,s,hd⟩ := Ch.choose_sketch h.window h.tgt.center.inner
    exact ⟨_,_,_,sk, ⟨d,s, filter_all _ => ⟨(¡le).trans (¡hd).1, (¡hd).2⟩⟩, d,s,hd⟩
  · obtain ⟨_,_,_,sk,d,s,hd⟩ := Ch.choose_sketch h.window h.src.center.inner
    exact ⟨_,_,_,sk, ⟨d,s,hd⟩, d,s, filter_all _ =>
      ⟨(le_of_not_ge ¡(ev_not.mpr le)).trans (¡hd).1, (¡hd).2⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
