module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.RawGreen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# The beam decomposition and route criterion

We define the operators of the beam decomposition (Ch7–8).
We prove the route lifting criterion (Ci6), comparing masked
raw inverses with candidate kernels on individual packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open Param Ultra Ch Packet.Frame Ultra.Frame
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

/-! ## Decomposition -/

section
variable [Clock] [Drum]

def ellipticMask : Hy (Beam → Prop) := fun b =>
  hc b.time ^ (-1.84 : ℝ) ≤ |beamSym b|

def lightBand : Hy (Beam → Prop) := fun b =>
  hc b.time ^ (-0.445 : ℝ) ≤ b.freq

def stableBand : Hy (Beam → Beam → Prop) := fun b c =>
  b.freq + 1 ≤ (c.freq + 1) * hc c.time ^ (-(1/(S:ℝ)))

variable [Green] [Latency]

def ell : Hy (Fld → CFld →ₗ[ℂ] CFld) :=
  fun n => (tint ellipticMask).comp (raw n)

def mix : Hy ((Beam → Beam → Prop) → Fld → CFld →ₗ[ℂ] CFld) :=
  fun p n => narrow.render.comp (LinearMap.pi fun c =>
    (raw n).comp (tint (p · c)))

variable [Ribbons] [Built] [Badges]

def amp : Hy (Beam → Beam → Prop) := fun b c =>
  lightBand c ∧ imprint b c

def light : Hy (Beam → Beam → Prop) := fun b c =>
  lightBand c ∧ ¬imprint b c ∧ stableBand b c

def either : Hy (Beam → Beam → Prop) := fun b c =>
  amp b c ∨ light b c

def remnant : Hy (Fld → CFld →ₗ[ℂ] CFld) :=
  fun n => raw n - mix either n

@[instance_reducible] def makeGreenOps : GreenOps :=
  ⟨raw,mix amp,mix light,remnant,ell⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeGreenOps

end

/-! ## Route lifting

First, two frame estimates at the two ends of a route.
At the input end we can expand the entire compact signal.
At the output end we can test for pointwise cancellation
using individual beams. -/

section
open scoped Ultra.Grow
variable [Scale]
variable {l r σ d : Hy ℝ} {s t : Hy (V 4)} {f g X : Hy CFld}
variable {p q : Hy (Beam → Prop)} {b b' : Hy Beam} {a : Hy Dart}

lemma routeSub [Fact Scale.Ok]
    (h : RouteSource σ s f) (j : RouteSource σ s g) :
    RouteSource σ s (f - g) where
  smooth := (h.smooth.and j.smooth).mono fun v => v.1.sub v.2
  moderate := by
    obtain ⟨_,sd,t⟩ := h.moderate
    obtain ⟨_,se,v⟩ := j.moderate
    exact ⟨_,sd.map₂ se min, fun y =>
      ((t y).mono_cost (.of_forall (min_le_left ..))).sub
        ((v y).mono_cost (.of_forall (min_le_right ..)))⟩
  supp y mem := by
    by_cases nz : Ev (f y ≠ 0)
    · exact h.supp y nz
    · exact j.supp y ((mem.and (ev_not.mpr nz)).mono fun v eq =>
        v.1 (sub_eq_zero.mpr ((not_ne_iff.mp v.2).trans eq.symm)))

lemma routeFeed (h : RouteSource σ s f) : MicTyped (1/3) 1 f t := by
  obtain ⟨_,sd,u⟩ := h.moderate
  exact ⟨_,sd,fun y _ => u y⟩

lemma band_freq (ok : Scale.Ok) (band : b.freq ≲[sub] hh⁻¹) :
    ∃ u : Hy ℝ, Freq b.k u ∧ Ev (u ≤ 1) := by
  have v : ‖b.k‖ ≲[sub] hh ^ (-(1:ℝ)) := by simpa only [Real.rpow_neg_one] using! band
  obtain ⟨u,fr⟩ := Freq.exists ok
    ((v.mono sub_le_powb).trans (ok.powb_rpow (.const _)).1)
  exact ⟨_,fr,(fr.bound_iff ok (.const _) (.of_forall zero_le_one)).mp v⟩

lemma sum_tiny {ι E : Type} [SeminormedAddCommGroup E] (ok : Scale.Ok)
    {I : Hy (Finset ι)} {f : Hy (ι → E)}
    (card : ↑I.card ≲[sub] hh ^ (-20 : ℝ))
    (tiny : ∀ i : Hy ι, Ev (i ∈ I) → ‖f i‖ ≺[powb] 1) :
    ‖∑ i ∈ I, f i‖ ≺[powb] 1 := by
  intro nn
  obtain ⟨_,sd,pay⟩ := cost_exists ok nn
  obtain ⟨_,hi,pay⟩ := sum_paid ok card pay
  exact tiny _ hi (pay_nn ok (sd.map (· + 20)) pay)

lemma tiny_triangle {E : Type} [SeminormedAddCommGroup E] {x y z : Hy E}
    (h : ‖x-y‖ ≺[powb] 1) (j : ‖y-z‖ ≺[powb] 1) : ‖x-z‖ ≺[powb] 1 := by
  have le : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h,j,le]

variable [Clock] [Drum]

section
variable {ι : Type} {I : Hy (Finset ι)} {row : Hy (ι → Dart)}
variable (h : narrow.Slice (Function.support f) I row)
include h

lemma slice_eq : Ev (narrow.render (fun _ => f) = ∑ i ∈ I, (row i).emit (fun _ => f)) :=
  h.eq.mono fun eq => funext fun _ => eq _ _ (.inr fun _ _ m => m)

lemma slice_tint : Ev (tint p f = ∑ i ∈ I, (row i).emit (shade p f)) :=
  h.eq.mono fun eq => funext fun _ => eq _ _ (.inr fun b y => by
    by_cases m : p b <;> simp [shade,m])

variable (src : RouteSource σ s f) (le : Ev (σ ≤ 1/3))
include src le

lemma slice_site [Fact Scale.Ok] (i : Hy ι) (hi : Ev (i ∈ I)) :
    Mic σ s (row i).b.x := by
  obtain ⟨_,_,mem,v⟩ := h.site i hi
  exact (src.supp _ mem).trans (v.mono le)

omit h src in
lemma emit_supp [Fact Scale.Ok] (active : narrow.Active a) (m : Mic σ s a.b.x)
    (y : Hy (V 4)) (nz : Ev (a.emit (fun _ => f) y ≠ 0)) :
    Mic σ s y := by
  have nz' : Ev (a.out y ≠ 0) :=
    nz.mono fun n z => n (by rw [Dart.emit_apply, Pi.smul_apply, z, smul_zero])
  exact m.trans ((Bent.supp active.out y nz').mono le)

variable [Fact Scale.Ok]

lemma render_supp (y : Hy (V 4)) (nz : Ev (narrow.render (fun _ => f) y ≠ 0)) :
    Mic σ s y := by
  have : Ev (∃ i ∈ I, (row i).emit (fun _ => f) y ≠ 0) := by
    filter_upwards [slice_eq h,nz] with _ eq nz
    rw [eq,Finset.sum_apply] at nz
    by_contra! bad
    exact nz (Finset.sum_eq_zero bad)
  obtain ⟨i,v⟩ := ev_exists.mp this
  exact emit_supp le (h.site i v.left).1 (slice_site h src le _ v.left) y v.right

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory]

lemma render_source : RouteSource σ s (narrow.render fun _ => f) where
  smooth := .of_forall (narrow.smooth _)
  supp := render_supp h src le
  moderate := by
    obtain ⟨d,sd,u⟩ := src.moderate
    have := h.nonempty
    refine ⟨_,sd.map (· - 20), fun y => (Typed.sum (a := d)
      (f := fun i => (row i).emit (fun _ => f)) ?_ h.card).congr
        ((slice_eq h).mono fun e => Filter.Eventually.of_forall
          (fun z => by rw [e, Finset.sum_apply]))⟩
    intro i hi
    exact (h.site i hi).1.typed (F := fun _ => f) sd (routeFeed src) (fun _ _ => (u _).val) y

lemma render_error (hs : InCh s) (y : Hy (V 4)) :
    ‖narrow.render (fun _ => f) y - f y‖ ≺[powb] 1 := by
  by_cases m : Mic σ s y
  · exact narrow.inversion (hs.mic m) (routeFeed src)
  · have eq : Ev (narrow.render (fun _ => f) y - f y = 0) :=
      (ev_not.mpr (mt ((routeSub (render_source h src le) src).supp y) m)).mono
        (fun v => not_ne_iff.mp v)
    have e := eq.mono (congrArg norm)
    simp only [norm_zero] at e
    ugrow [e]

end

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory]

lemma tint_window (sd : Std YY d) (h : WindowCh l d f) :
    WindowCh l (d-20) (tint p f) := by
  intro y hy nt
  have := hy.ok.fact
  have j := h.near nt
  exact ⟨tint_point hy ((j.waveWindow sd).micTyped hy) sd
    (fun _ m => (j.mic hy m).1.val), .of_forall (narrow.smooth _).contDiffAt⟩

lemma tint_wave (h : WaveWindow l f) : WaveWindow l (tint p f) := by
  obtain ⟨_,sd,h⟩ := h
  exact ⟨_,sd.map (· - 20), tint_window sd h⟩

lemma render_tiny (ht : InCh t) {F : Hy Palette}
    (feed : ∀ b : Hy Beam, Mic (1/3) t b.x → MicTyped (1/3) 1 (F b) b.x)
    (tiny : ∀ (b : Hy Beam) (X : Hy CFld) (u : Hy ℝ), Mic (1/3) t b.x →
      narrow.Test b X → Freq b.k u → Ev (u ≤ 1) → ‖pair X (F b)‖ ≺[powb] 1) :
    ‖narrow.render F t‖ ≺[powb] 1 := by
  obtain ⟨ι,I,row,sl,site⟩ := narrow.local_slice ht (K := {t})
    (fun _ m => Mic.of_eq (m.mono fun v => (Set.mem_singleton_iff.mp v).symm))
  have eq : Ev (‖narrow.render F t‖ = ‖∑ i ∈ I, (row i).emit F t‖) :=
    sl.eq.mono fun e => by rw [e F t (.inl rfl), Finset.sum_apply]
  have v : ‖∑ i ∈ I, (row i).emit F t‖ ≺[powb] 1 := by
    refine sum_tiny ht.ok sl.card (fun i hi => ?_)
    obtain ⟨h,m⟩ := site i hi
    have k : ‖pair (row i).rd (F (row i).b)‖ ≺[powb] 1 := by
      intro nn
      obtain ⟨_,fr,le⟩ := band_freq ht.ok (h.rd.bound h.center (feed _ m) nn)
      exact tiny _ _ _ m h.rd fr le nn
    simp only [Dart.emit_apply, Pi.smul_apply, norm_smul]
    have := ht.ok.fact
    ugrow [k, (Bent.value h.out t).mono sub_le_powb]
  ugrow [eq,v]

def valve (p : Beam → Prop) (b : Beam) : CFld →ₗ[ℂ] CFld where
  toFun f := shade p f b
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

section
omit [Scale] [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] [FocusTheory]

lemma valve_yes {p : Beam → Prop} {b : Beam} (h : p b) (f : CFld) :
    valve p b f = f := by simp [valve,shade,h]

lemma valve_no {p : Beam → Prop} {b : Beam} (h : ¬p b) (f : CFld) :
    valve p b f = 0 := by simp [valve,shade,h]

end

omit [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] [FocusTheory] in
lemma valve_typed [Fact Scale.Ok] (h : Typed 1 d f t) : Typed 1 d (valve p b f) t := by
  by_cases yes : Ev (p b)
  · exact h.congr (yes.mono fun j => Filter.EventuallyEq.of_eq (valve_yes j f))
  · exact Typed.zero.congr ((ev_not.mpr yes).mono fun j =>
      Filter.EventuallyEq.of_eq (valve_no j f))

lemma tint_compare (ht : InCh t)
    (h : MicTyped (1/3) 1 f t) (j : MicTyped (1/3) 1 g t)
    (tiny : ∀ (b : Hy Beam) (X : Hy CFld) (u : Hy ℝ), Mic (1/3) t b.x →
      narrow.Test b X → Freq b.k u → Ev (u ≤ 1) →
      ‖pair X (valve q b f - g)‖ ≺[powb] 1) :
    ‖tint q f t - g t‖ ≺[powb] 1 := by
  have := ht.ok.fact
  have e := narrow.inversion ht j
  have feed (b : Hy Beam) (m : Mic (1/3) t b.x) :
      MicTyped (1/3) 1 (valve q b f - g) b.x :=
    feed_minus (by
      obtain ⟨_,sd,ty⟩ := h
      exact ⟨_,sd,fun _ k => valve_typed (ty _ (m.trans k))⟩)
      (micTyped_move j m)
  have v := render_tiny (F := fun b => valve q b f - g) ht feed tiny
  have eq (q : Beam → Prop) (f g : CFld) :
      (fun b => valve q b f - g) = shade q f - (fun _ => g) := rfl
  simp only [eq,map_sub,Pi.sub_apply] at v
  simp only [tint_apply]
  exact tiny_triangle v e

omit [Scale] [Clock] [Drum] [ClockOK] [DrumOK] [CbLow] [FocusTheory] in
lemma emit_valve (a : Dart) (p : Beam → Prop) (f : CFld) :
    a.emit (shade p f) = valve p a.b (a.emit (fun _ => f)) := by
  rw [Dart.emit_apply,Dart.emit_apply]
  by_cases h : p a.b
  · rw [valve_yes h]; simp [shade,h]
  · rw [valve_no h]; simp [shade,h]

section
omit [FocusTheory]

lemma emit_tiny (active : narrow.Active a) (le : Ev (σ ≤ 1/3))
    (m : Mic σ s a.b.x) (tiny : ‖pair a.rd f‖ ≺[powb] 1) :
    RouteSource σ s (a.emit (fun _ => f)) ∧
    ∀ d : Hy ℝ, Std YY d → ∀ y : Hy (V 4), Typed 1 d (a.emit (fun _ => f)) y := by
  have := active.center.ok.fact
  have ty (d : Hy ℝ) (sd : Std YY d) (y : Hy (V 4)) :=
    amplify_tiny active.center.ok (active.wide y) tiny sd
  exact ⟨⟨(Bent.smooth active.out).mono (fun c => c.const_smul (pair a.rd f)),
    ⟨0,.const _,ty _ (.const _)⟩, emit_supp le active m⟩,ty⟩

end

variable [Green]
variable {n : Hy Fld} {K : Hy (CFld →ₗ[ℂ] CFld)} {u' : Hy ℝ}

omit [ClockOK] [DrumOK] [CbLow] [FocusTheory] in
lemma stable_pair (h : RouteMatch n l σ s t p q f K)
    (test : narrow.Test b' X) (near : Mic (1/3) t b'.x)
    (ok : Scale.Ok) (src : RouteSource σ s g)
    (tiny : ∀ y : Hy (V 4), ‖g y‖ ≺[powb] 1) :
    ‖pair X (K g)‖ ≺[powb] 1 :=
  have := ok.fact
  let v := h.stable g src tiny
  pair_tiny test (fun _ m => (v _ (near.trans m)).1)
    (fun _ m => (v _ (near.trans m)).2)

omit [Drum] [Green] [DrumOK] [CbLow] [FocusTheory] [ClockOK] in
lemma valve_window (h : WindowCh l d f) :
    WindowCh l d (valve p b f) := by
  intro y hy nt
  have := hy.ok.fact
  obtain ⟨ty,cd⟩ := h y hy nt
  refine ⟨valve_typed ty,cd.mono fun c => ?_⟩
  change ContDiffAt ℝ ∞ (valve p b f) y
  by_cases k : p b
  · rw [valve_yes k]; exact c
  · rw [valve_no k]; exact contDiffAt_const

variable [Latency] [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3]

lemma row_tiny (h : RouteMatch n l σ s t p q f K)
    (vn : ValidN n) (ht : InCh t)
    (test : narrow.Test b' X) (near : Mic (1/3) t b'.x)
    (src : RouteSource σ s g)
    (tiny : ∀ d : Hy ℝ, Std YY d → ∀ y : Hy (V 4), Typed 1 d g y) :
    ‖pair X (valve q b' (raw n (valve p b g))) - pair X (K g)‖ ≺[powb] 1 := by
  have := ht.ok.fact
  have k := stable_pair h test near ht.ok src
    (fun _ => ht.ok.negl_iff.mpr fun _ sd => (tiny _ sd _).val)
  have left : ‖pair X (valve q b' (raw n (valve p b g)))‖ ≺[powb] 1 := by
    apply ht.ok.negl_iff.mpr
    intro d sd
    have s' := sd.map₂ raw_law.fee_std (· + ·)
    have win : WindowCh b'.time d (valve q b' (raw n (valve p b g))) := by
      apply valve_window
      exact (raw_law.window vn s' (valve_window fun _ _ _ =>
        ⟨tiny _ s' _,src.smooth.mono fun c => c.contDiffAt⟩)).mono
          (.of_forall (add_sub_cancel_right ..).ge)
    exact pair_bound test
      (fun _ j => (win.mic (ht.mic near) j).2.mono fun c => c.continuousAt)
      (fun _ j => (win.mic (ht.mic near) j).1.val)
  exact tiny_triangle (y := 0) (by simpa only [sub_zero]) (by simpa only [zero_sub,norm_neg])

variable [ThinAPI] [NeumannAPI] [NarrowAPI]
section
variable (h : RouteMatch n l σ s t p q f K)
  (o : Showing n l r) (rs : Row l r s) (rt : Row l r t)
include h o rs rt

lemma per_beam {u : Hy ℝ} {Y : Hy CFld}
    (test : narrow.Test b Y) (test' : narrow.Test b' X)
    (m : Mic σ s b.x) (m' : Mic (1/3) t b'.x)
    (fr : Freq b.k u) (le : Ev (u ≤ 1)) (fr' : Freq b'.k u') (le' : Ev (u' ≤ 1))
    (sd : Std YY d) (hit : Narrow f b d) :
    ‖pair X (valve q b' (raw n (valve p b Y))) - pair X (K Y)‖ ≺[powb] 1 := by
  obtain ⟨yes,no⟩ := h.per_test _ _ _ _ _ _ _ m m' fr le fr' le' test test' sd hit
  by_cases k : Ev (p b ∧ q b')
  · obtain ⟨hi,tiny⟩ := yes k
    simp only [map_sub] at tiny
    refine tiny_triangle ?_ tiny
    have win : WindowCh (t 0) 0 Y := by
      intro y _ _
      have := o.ok.fact
      have band := fr.bound.trans (o.ok.rpow_le (le.mono neg_le_neg))
      simp only [Real.rpow_neg_one] at band
      exact ⟨test.std_type (rs.chamber.mic m) band y,
        (Bent.smooth test).mono fun c => c.contDiffAt⟩
    have van : ∀ y : Hy (V 4), Ev (y 0 ≤ l → Y y = 0) := by
      intro y
      refine ev_imp.mpr fun lte => ?_
      by_contra nz
      have supp := Bent.supp test y (ev_not.mpr nz)
      exact ev_not.mp ((rs.open_mic (m.zero.trans supp.zero)).mono fun j => not_le.mpr j.1) lte
    have clr := clear_retarded o.valid (win.waveWindow (.const _)) rt.chamber
      (o.near rt.halo).symm (fun y _ _ => van y)
      ((rt.open_mic (p := 0) (.refl _)).mono fun j => j.1.le)
    have big : Ev (1/3 < u') := hi.mono fun v => lt_of_lt_of_le (by norm_num) v
    have e := clr.narrow_pair m'.zero fr' big le' test'
    simp only [map_sub] at e
    have eq : Ev (‖pair X (valve q b' (raw n (valve p b Y))) - pair X (w n l Y)‖ =
        ‖pair X (raw n Y) - pair X (w n l Y)‖) :=
      k.mono fun k => by rw [valve_yes k.1, valve_yes k.2]
    ugrow [e,eq]
  · have nk := ev_not.mpr k
    have eq : Ev (‖pair X (valve q b' (raw n (valve p b Y))) - pair X (K Y)‖ =
        ‖pair X (K Y)‖) := by
      filter_upwards [nk] with _ v
      by_cases a : p b
      · rw [valve_no (fun j => v ⟨a,j⟩), map_zero, zero_sub, norm_neg]
      · rw [valve_no a,map_zero,map_zero,map_zero,zero_sub,norm_neg]
    ugrow [eq, no nk]

variable (le : Ev (σ ≤ 1/3)) (src : RouteSource σ s f)
include le src

lemma per_dart (test : narrow.Test b' X)
    (near : Mic (1/3) t b'.x) (fr' : Freq b'.k u') (le' : Ev (u' ≤ 1))
    (active : narrow.Active a) (m : Mic σ s a.b.x) :
    ‖pair X (valve q b' (raw n (a.emit (shade p f)))) -
      pair X (K (a.emit (fun _ => f)))‖ ≺[powb] 1 := by
  simp only [emit_valve]
  have := o.ok.fact
  by_cases nn : 1 ≲[powb] ‖pair a.rd f‖
  · have feed := routeFeed (t := a.b.x) src
    obtain ⟨_,fr,small⟩ := band_freq o.ok (active.rd.bound active.center feed nn)
    obtain ⟨_,sd,pay⟩ := cost_exists o.ok nn
    have hit := (narrow_iff_pair active.center sd (feed.mod o.ok)).mpr ⟨_,active.rd,pay⟩
    have tiny := per_beam h o rs rt active.out test m near fr small fr' le' sd hit
    simp only [Dart.emit_apply, map_smul, ← smul_sub, norm_smul]
    ugrow [tiny,pair_finite active.rd feed]
  · obtain ⟨g,j⟩ := emit_tiny active le m nn
    exact row_tiny h o.valid rt.chamber test near g j

lemma per_output (test : narrow.Test b' X)
    (near : Mic (1/3) t b'.x) (fr : Freq b'.k u') (le' : Ev (u' ≤ 1)) :
    ‖pair X (valve q b' (raw n (tint p f))) - pair X (K f)‖ ≺[powb] 1 := by
  have := o.ok.fact
  obtain ⟨ι,I,row,sl⟩ := narrow.slice (K := Function.support f) o.left o.right
    (fun _ mem => rs.chamber.mic (src.supp _ mem))
    (fun _ mem => (rs.open_mic (src.supp _ mem)).mono fun j => ⟨j.1.le,j.2.le⟩)
  have v := stable_pair h test near o.ok (routeSub (render_source sl src le) src)
    (render_error sl src le rs.chamber)
  simp only [map_sub] at v
  apply tiny_triangle _ v
  have eq : Ev (‖pair X (valve q b' (raw n (tint p f))) -
      pair X (K (narrow.render (fun _ => f)))‖ =
      ‖∑ i ∈ I, (pair X (valve q b' (raw n ((row i).emit (shade p f)))) -
        pair X (K ((row i).emit (fun _ => f))))‖) := by
    filter_upwards [slice_tint (p := p) sl,slice_eq sl] with _ a b
    simp only [a,b,map_sum,Finset.sum_sub_distrib]
  intro nn
  refine sum_tiny o.ok sl.card ?_ (nn.trans (.of_ev_eq eq))
  exact fun i hi => per_dart h o rs rt le src test near fr le'
    (sl.site i hi).1 (slice_site sl src le i hi)

lemma route_lift : ‖tint q (raw n (tint p f)) t - K f t‖ ≺[powb] 1 := by
  obtain ⟨_,sd,j⟩ := src.moderate
  have hf : WaveWindow (t 0) f :=
    ⟨_,sd,fun y _ _ => ⟨j y,src.smooth.mono fun c => c.contDiffAt⟩⟩
  refine tint_compare rt.chamber
    ((raw_law.waveWindow o.valid (tint_wave hf)).micTyped rt.chamber) h.moderate ?_
  intro _ _ _ near test fr le'
  simpa only [map_sub] using per_output h o rs rt le src test near fr le'

end

variable [Ribbons] [Built] [Badges]

omit [Scale] in
lemma makeRouteLiftAPI : @RouteLiftAPI _ _ _ makeFilters makeGreenOps := by
  let := makeFilters
  let := makeGreenOps
  constructor
  intro _ _ l r _ _ _ _ _ _ _ h o _ le hs s0 ht t0 src
  have row (x : Hy (V 4)) (hx : InCh x)
      (e : Ev (x 0 ∈ Set.Icc (l+2) (r-2))) : Row l r x :=
    ⟨hx,e.mono fun j => by constructor <;> linarith only [j.1,j.2]⟩
  exact route_lift h o (row _ hs s0) (row _ ht t0) le.right src

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeRouteLiftAPI

end

/-! ## First bounds: coarse costs and path laws

The raw solver and the palette operations compose.
Later the costs will sharpen by packet price geometry. -/

variable [Clock] [Drum] [Green] [Latency]

section
variable [UIdx]

lemma mix_apply (p : Beam → Beam → Prop) (n : Fld) (f : CFld) :
    mix p n f = narrow.render (fun c => raw n (tint (p · c) f)) := rfl

lemma ell_apply (n : Fld) (f : CFld) :
    ell n f = tint ellipticMask (raw n f) := rfl

variable [Ribbons] [Built] [Badges]

omit [Green] [Latency] in
lemma tint_either (c : Beam) :
    tint (either · c) = tint (amp · c) + tint (light · c) :=
  tint_add (fun _ a l => l.2.1 a.2)

lemma mix_either (n : Fld) : mix either n = mix amp n + mix light n := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.add_apply, mix_apply, mix_apply,mix_apply, ← map_add]
  congr 1
  funext c
  rw [Pi.add_apply, tint_either, LinearMap.add_apply, map_add]

lemma raw_split (n : Fld) :
    raw n = mix amp n + remnant n + mix light n := by
  rw [remnant,mix_either]
  abel

end

section
omit [Green] [Latency]

lemma elliptic_flip [UIdx] :
    (fun b : Beam => ellipticMask b.neg) = ellipticMask := by
  funext b
  simp [ellipticMask, beamSym, Beam.neg, Beam.time, bil, Matrix.mulVec_neg]

def Flips (p : Hy (Beam → Beam → Prop)) :=
  Ev (∀ b c : Beam, p b.neg c.neg ↔ p b c)

variable [Ribbons] [Built] [Badges]

lemma amp_flips : Flips amp :=
  Ev.of_forall fun b c => by
    simp only [amp,imprint_neg,imprint_neg_left,lightBand,freq_neg]
    rfl

lemma light_flips : Flips light :=
  Ev.of_forall fun b c => by
    simp only [light,imprint_neg,imprint_neg_left,lightBand,stableBand,freq_neg]
    rfl

lemma either_flips : Flips either :=
  (Ev.and amp_flips light_flips).mono fun j b c =>
    or_congr (j.1 b c) (j.2 b c)

end

variable [ClockOK] [DrumOK] [CbLow] [FocusTheory]

omit [Green] [Latency] in
lemma tint_ch {d : Hy ℝ} {f : Hy CFld} (sd : Std YY d) (h : Ch 1 d f)
    (p : Hy (Beam → Prop)) :
    Ch 1 (d-20) (tint p f) := by
  refine ⟨.of_forall (narrow.smooth _), ?_⟩
  intro s x hx
  let : Scale := ⟨s⟩
  exact (tint_window sd h.windowCh x hx (.refl _)).1

omit [Green] [Latency] in
lemma tint_path [Scale] {d c : Hy ℝ} {F : Hy (ℝ → CFld)} {p : Hy (Beam → Prop)}
    (sd : Std YY d) (hf : ∀ t : Hy ℝ, Lim t → Ch 1 d (F t))
    (h : ChPath c F) :
    ChPath c (fun t => tint p (F t)) :=
  fun _ hx z => tint_reg hx sd
    (fun _ ht _ m => (hf _ ht).2 hh _ (hx.mic m))
    (fun _ m => h _ (hx.mic m) (z.mic hx.ok m.time))

variable [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3]

lemma ell_law : GreenLaw ell (rawFee+20) where
  fee_std := raw_law.fee_std.map (· + 20)
  smooth := .of_forall (fun _ _ => narrow.smooth _)
  conj := by
    filter_upwards [raw_law.conj] with _ h
    intro n f
    rw [ell_apply,tint_conj,elliptic_flip,h,ell_apply]
  window := by
    intro _ _ _ _ _ vn sd hf
    simp only [← sub_sub]
    exact tint_window (sd.map₂ raw_law.fee_std (· - ·)) (raw_law.window vn sd hf)
  path := by
    intro _ _ _ _ _ a sd j cn cf
    exact tint_path (sd.map₂ raw_law.fee_std (· - ·))
      (fun _ ht => raw_law.ch (j _ ht).1 sd (j _ ht).2)
      (raw_law.path a sd j cn cf)

lemma mix_feed [Scale] {p : Hy (Beam → Beam → Prop)}
    {n : Hy Fld} {f : Hy CFld} {d : Hy ℝ} {x : Hy (V 4)}
    (vn : ValidN n) (sd : Std YY d) (hf : WindowCh (x 0) d f) (hx : InCh x) :
    narrow.LitAt (d-20-rawFee)
      (fun c => raw n (tint (p · c) f)) x :=
  fun _ m _ k =>
    ((raw_law.window vn (sd.map (· - 20)) (tint_window sd hf)).mic hx (m.trans k)).1

def mixFee : Hy ℝ := 20 + rawFee + 20

lemma mix_law {p : Hy (Beam → Beam → Prop)} (flip : Flips p) :
    GreenLaw (mix p) mixFee where
  fee_std := raw_law.fee_std.map (fun a => 20+a+20)
  smooth := .of_forall (fun _ _ => narrow.smooth _)
  conj := by
    unfold Flips at flip
    filter_upwards [raw_law.conj, flip] with _ h k
    intro n f
    rw [mix_apply,mix_apply,narrow.conj]
    congr 1
    funext c
    have eq : (fun b : Beam => p b.neg c.neg) = (p · c) := funext fun b => propext (k b c)
    rw [h, tint_conj, eq]
  window := by
    intro _ _ _ _ _ vn sd hf x hx nt
    simp only [mixFee, ← sub_sub]
    exact ⟨point_typed hx (sd.map₂ raw_law.fee_std (fun d a => d-20-a))
      (mix_feed vn sd (hf.near nt) hx),
      .of_forall (narrow.smooth _).contDiffAt⟩
  path := by
    intro _ _ _ _ _ a sd j cn cf x hx z
    refine regular hx (sd.map₂ raw_law.fee_std (fun d a => d-20-a))
      (fun _ ht => mix_feed (j _ ht).1 sd (j _ ht).2.windowCh hx)
      (fun c m _ k => ?_)
    exact raw_law.path a (sd.map (· - 20))
      (fun _ ht => ⟨(j _ ht).1, tint_ch sd (j _ ht).2 _⟩)
      cn (tint_path sd (fun _ ht => (j _ ht).2) cf)
      _ (hx.mic (m.trans k)) (z.mic hx.ok (m.trans k).time)

variable [Ribbons] [Built] [Badges]

lemma remnant_law : GreenLaw remnant mixFee where
  fee_std := (mix_law either_flips).fee_std
  smooth := .of_forall (fun n f => (raw_cd n f).sub (narrow.smooth _))
  conj := by
    filter_upwards [raw_law.conj,(mix_law either_flips).conj] with _ h j
    intro n f
    rw [remnant, LinearMap.sub_apply, star_sub,h,j]
    rfl
  window := by
    intro _ _ _ _ _ vn sd hf
    refine WindowCh.sub ((raw_law.window vn sd hf).mono ?_)
      ((mix_law either_flips).window vn sd hf)
    exact .of_forall (by intro; rw [mixFee]; linarith)
  path := by
    intro _ _ _ _ _ a sd j cn cf
    exact (raw_law.path a sd j cn cf).sub ((mix_law either_flips).path a sd j cn cf)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
