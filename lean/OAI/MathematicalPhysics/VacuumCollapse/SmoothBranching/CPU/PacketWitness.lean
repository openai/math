module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketFlight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Packet witnesses across the wave solver

To analyze a detection on the global Green output we may use an
appropriately positioned local wave inverse. This file performs
packetization on the *input* side of this solver, splitting between
thin and narrow packets, so that we are in position to apply the
geometry and price lemmas for a genuine packet-pair interaction.

We also verify the elliptic rules (including local WKB inversion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

section
namespace Packet

open Param Ultra Ch Packet.Frame Ultra.Frame
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

lemma flipTiny {E : Type} [SeminormedAddCommGroup E] [Scale] {x y : Hy E}
    (h : ‖x-y‖ ≺[powb] 1) : ‖y-x‖ ≺[powb] 1 := by
  simpa only [norm_sub_rev] using h

variable [Scale]
variable {f g X : Hy CFld} {n : Hy Fld} {x k : Hy (V 4)} {b c : Hy Beam}
variable {p u u' d a t l r : Hy ℝ}

lemma sp_gap (bd : ‖k-b.k‖ ≲[sub] hh ^ (-p)) :
    ‖sp k - sp b.k‖ ≲[sub] hh ^ (-p) := by
  have le : Ev (‖sp k - sp b.k‖ ≤ ‖k-b.k‖) :=
    .of_forall (by intro; rw [← sp_sub]; exact norm_sp_le _)
  ugrow [bd,le]

section
variable [Clock]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.WaveWindow.mod [ClockOK] (h : WaveWindow (x 0) f) (hx : InCh x) :
    MicMod p f x := (h.micTyped hx).mod hx.ok

/-! ## Ordinary and narrow detections on the source -/

def Heard (f : Hy CFld) (b : Hy Beam) (u a : Hy ℝ) :=
  ∃ k : Hy (V 4), Found 0 f b.x k a ∧ Freq k u ∧
    (Freq (sp b.k) u → Freq (sp k) u)

omit [Clock] in
lemma Heard.mono (h : Heard f b u a) (ok : Scale.Ok) (le : Ev (a ≤ d)) :
    Heard f b u d :=
  let ⟨_,g,q⟩ := h
  ⟨_,g.mono ok le,q⟩

variable [Drum]

structure Pickup (f : Hy CFld) (b : Hy Beam) (u a : Hy ℝ) : Prop where
  heard : Ev (Param.b/4 ≤ u) → Heard f b u a
  narrow : Ev (0.40 < u) → Narrow f b a

section
omit [Clock] [Drum] [Scale]

lemma cut_smul (l : ℝ) (f : CFld) :
    cut l f = (fun y => (fade l y : ℂ) • f y) := by
  funext y
  rw [Complex.coe_smul]
  rfl

end

variable [ClockOK]

lemma Pickup.of_cut [FocusTheory] [BoxChartAPI]
    (h : Pickup (cut l f) b u a) (hx : InCh b.x) (sa : Std YY a)
    (hf : WaveWindow b.time f) : Pickup f b u a := by
  have := hx.ok.fact
  have ty {p : Hy ℝ} (nn : Ev (0 ≤ p)) (y : Hy (V 4)) (_ : Mic p b.x y) :
      Typed p 0 (fun z => (fade l z : ℂ)) y :=
    (fade_typed nn).clm (m := Complex.ofRealCLM) (.const _)
  constructor
  · intro hi
    obtain ⟨k,g,q⟩ := h.heard hi
    simp only [cut_smul] at g
    refine ⟨k,?_,q⟩
    simpa only [sub_zero] using FoundK.of_bilinear_right (B := ContinuousLinearMap.lsmul ℂ ℂ)
      g hx.ok (.const _) (.of_forall le_rfl) sa (.const _) (ty (.of_forall le_rfl))
      (hf.mod hx) (.const _)
  · intro hi
    have g := h.narrow hi
    simp only [cut_smul] at g
    simpa only [sub_zero] using NarrowK.of_smul_slow g hx sa (.const _)
      (ty (by upar)) (hf.mod hx)

section
omit [Drum]

variable [CbLow]

lemma half (hx : InCh x) : LowAt 0.40 x (EAlg.Ten ℂ) :=
  low_at (.const _) (.of_forall (by intro; norm_num)) hx.alive

lemma low_point (hx : InCh x) (h : WindowCh (x 0) d f) :
    Typed 0.40 d (low 0.40 f) x :=
  (half hx).typed (fun _ m => (h.mic hx m).2.mono fun c => c.continuousAt)
    (fun _ m => (h.mic hx m).1.val)

lemma low_feed (hx : InCh x) (h : WaveWindow (x 0) f) :
    MicTyped p 0.40 (low 0.40 f) x :=
  let ⟨_,sd,h⟩ := h
  ⟨_,sd,fun _ m => low_point (hx.mic m) (h.near (.of_mic hx.ok m.time))⟩

lemma low_wave (h : WaveWindow t f) : WaveWindow t (low 0.40 f) := by
  obtain ⟨_,sd,h⟩ := h
  refine ⟨_,sd,?_⟩
  intro x hx nt
  have := hx.ok.fact
  exact ⟨(low_point hx (h.near nt)).mono (.of_forall (by intro; norm_num)) (.of_forall le_rfl),
    (low_cd _ _).mono fun c => c.contDiffAt⟩

lemma low_found (hx : InCh x) (h : WaveWindow (x 0) f)
    (sa : Std YY a) (g : Found 0 (low 0.40 f) x k a) :
    Found 0 f x k a :=
  (half hx).found g (.const _) (.of_forall le_rfl) (.of_forall (by intro; norm_num)) sa (h.mod hx)

lemma residual_high (hx : InCh x) (h : WaveWindow (x 0) f)
    (sa : Std YY a) (g : Found 0 (low 0.40 f - f) x k a) :
    hh ^ (-0.40 : ℝ) ≲[sub] ‖k‖ :=
  Classical.byContradiction fun tiny =>
    (half hx).not_found_error (.const _) (.of_forall le_rfl)
      (.of_forall (by intro; norm_num)) sa (h.mod hx) tiny g

end

section
omit [Clock] [Drum] [ClockOK]

def Shear (k l : Hy (V 4)) (u : Hy ℝ) : Prop :=
  ‖l - k‖ ≲[sub] hh ^ (-max (1/3) (u - 1/3))

lemma shear_bound (ok : Scale.Ok) (fr : Freq x u) (e : Shear x k u) :
    ‖k‖ ≲[sub] hh ^ (-max (1/3) u) := by
  have le : Ev (‖k‖ ≤ ‖k-x‖ + ‖x‖) := .of_forall (norm_le_norm_sub_add ..)
  have bx := fr.bound.trans (ok.rpow_le
    (.of_forall (neg_le_neg (le_max_right (1/3) u))))
  unfold Shear at e
  have gap := e.trans (ok.rpow_le
    (.of_forall (neg_le_neg (max_le_max le_rfl (sub_le_self u (by norm_num))))))
  ugrow [le,bx,gap]

lemma high_of_shear (ok : Scale.Ok) (fr : Freq x u) (e : Shear x k u)
    (h : hh ^ (-0.40 : ℝ) ≲[sub] ‖k‖) : Ev (0.40 ≤ u) :=
  ((ok.rpow_le_rpow (.const _) (by show_std [fr.std])).mp
    (h.trans (shear_bound ok fr e))).mono fun j =>
    (le_max_iff.mp (neg_le_neg_iff.mp j)).resolve_left (by norm_num)

end

variable [CbLow] [FocusTheory]

lemma pickup_low (hx : InCh b.x) (hf : WaveWindow b.time f)
    (sa : Std YY a) (fr : Freq b.k u)
    (hit : Found thinWidth (low 0.40 f) b.x b.k a) :
    Ev (u ≤ 0.40) ∧ Pickup f b u (a+4) := by
  have band := hit.freq hx.ok thin.std thin.nn sa (.const _) (low_feed hx hf)
  have le : Ev (u ≤ 0.40) :=
    (fr.bound_iff hx.ok (.const _) (.of_forall (by intro; norm_num))).mp
      (band.trans (hx.ok.rpow_le (thin.third.mono fun v =>
        neg_le_neg (max_le (v.trans (by norm_num)) le_rfl))))
  refine ⟨le,?_,fun hi => False.elim
    (ev_not.mp (le.mono not_lt.mpr) hi)⟩
  intro high
  obtain ⟨k,gap,g⟩ := hit.coarser hx.ok thin.std sa (.const 0)
    (.of_forall le_rfl) thin.nn ((low_wave hf).mod hx)
  exact ⟨k,(low_found hx hf sa g).mono hx.ok (.of_forall (by intro; linarith)),
    fr.perturb_of_bound hx.ok thin.std (thin_lt high) gap,
    fun hs => hs.perturb_of_bound hx.ok thin.std (thin_lt high) (sp_gap gap)⟩

lemma pickup_high [NarrowAPI] [BoxChartAPI]
    (hx : InCh b.x) (hf : WaveWindow b.time f)
    (sa : Std YY a) (fr : Freq b.k u) (le : Ev (u ≤ 1))
    (hit : Narrow (low 0.40 f - f) b a) :
    Ev (0.40 ≤ u) ∧ Pickup f b u (a+4) := by
  obtain ⟨k,gap,g⟩ := NarrowK.found hit hx sa fr le (.const 0) (by upar)
    (((low_wave hf).sub hf).mod hx)
  have sd := sa.map (· + 4)
  have high := high_of_shear hx.ok fr gap (residual_high hx hf sd g)
  have third : Ev (1/3 < u) := high.mono fun h => lt_of_lt_of_le (by norm_num) h
  refine ⟨high, fun _ => ⟨k,g.of_sub.elim (low_found hx hf sd) id,
    fr.box_perturb hx.ok third gap,fun hs => hs.box_perturb hx.ok third (sp_gap gap)⟩, ?_⟩
  intro big
  rcases NarrowK.of_sub hit with low | h
  · have pos : Ev ((0:ℝ) ≤ 0.40) := .of_forall (by intro; norm_num)
    have band := low.freq hx sa (.const _) pos (low_feed hx hf)
    simp only [max_eq_right (by norm_num : (1:ℝ)/3 ≤ 0.40)] at band
    exact False.elim (ev_not.mp (big.mono not_le.mpr)
      ((fr.bound_iff hx.ok (.const _) pos).mp band))
  · exact h.mono hx.ok (.of_forall (by intro; linarith))

end

/-! ## Packetization in a wave window -/

variable [Clock]

lemma row_barrel (row : Row l r x) :
    ∃ d : Hy ℝ, Bowl d ∧ ∀ y : Hy (V 4), Mic p x y → Ev (y ∈ barrel l r d) := by
  -- Same midpoint thickening as `Inner.mic`
  obtain ⟨d,b,e⟩ := bowl row.chamber.inner
  refine ⟨_,⟨b.std.map (fun r => (r+Rcpu)/2),b.edges.mono (fun j => by
    constructor <;> linarith only [j.1,j.2])⟩,fun y m => ?_⟩
  have tiny : rad (sp y) - rad (sp x) ≺[Budget.level YY] 1 := by
    have h : Ev (|rad (sp y)-rad (sp x)| ≤ ‖sp y-sp x‖ * Real.sqrt ((3:ℕ):ℝ)) :=
      .of_forall ((abs_rad_sub_rad_le ..).trans ((rad_le _).trans_eq (mul_comm ..)))
    ugrow [m.sp.tiny,h]
  have v := Budget.infinitesimal_level_iff.mp tiny _ (b.std.map (fun r => (Rcpu-r)/2))
    (b.edges.mono fun j => half_pos (sub_pos.mpr j.2))
  filter_upwards [row.open_mic m,e,v] with _ tm e v
  exact ⟨⟨tm.1.le,tm.2.le⟩, by linarith only [e,(abs_lt.mp v).2]⟩

structure Reel (l : Hy ℝ) (f : Hy CFld) : Prop where
  wave : WaveWindow l f
  blank {x : Hy (V 4)} :
    InCh x → NearTime l (x 0) → Ev (x 0 ≤ l+3) → Ev (f x = 0)

lemma cut_reel (h : WaveWindow l f) : Reel l (cut l f) := by
  obtain ⟨_,sd,h⟩ := h
  exact ⟨⟨_,sd,cut_window h⟩, fun _ _ le => le.mono fun j =>
    cut_vanish _ (j.trans (by linarith))⟩

lemma reel_sub (h : Reel l f) (j : Reel l g) : Reel l (f-g) :=
  ⟨h.wave.sub j.wave, fun hx nt le => ((h.blank hx nt le).and (j.blank hx nt le)).mono
    fun v => sub_eq_zero.mpr (v.1.trans v.2.symm)⟩

section
variable [ClockOK]

lemma low_reel [CbLow] (h : WaveWindow l f) : Reel l (low 0.40 (cut l f)) := by
  refine ⟨low_wave (cut_reel h).wave, ?_⟩
  intro x hx nt le
  have cont := (((cut_reel h).wave.near nt).mod (p := 0.40) hx).1
  have v := (half hx).congr (g := cut l f - cut l f) cont (fun y m => by
    filter_upwards [le,mic_time m] with _ le j
    rw [sub_self]
    exact cut_vanish _ (by linarith only [le,j.2]))
  filter_upwards [v,(half hx).sub cont cont] with _ v k
  rw [v.self_of_nhds,k.self_of_nhds,sub_self]
  rfl

/-- Wave solver preserves window errors smaller than every power. -/
lemma tiny_solve [Green] [Volume] [Act2]
    (o : Showing n l r) (src : Src l r f) (h : WaveWindow l f)
    (tiny : ∀ y : Hy (V 4), InCh y → NearTime l (y 0) → ‖f y‖ ≺[powb] 1)
    (hx : InHall l r x) :
    ‖w n l f x‖ ≺[powb] 1 := by
  have := o.ok.fact
  obtain ⟨_,sd,h⟩ := h
  obtain ⟨a,c⟩ := overhead o
  apply o.ok.negl_iff.mpr
  intro e se
  have sv := se.map₂ c.std (fun e a => e+10+a)
  have cost : Cost l r 1 (e+10+a) f := by
    intro y hy
    have j (z : Hy (V 4)) (hz : InHall l r z) := h z (o.inCh hz) (o.near hz.halo)
    exact typed_sharpen sd sv (.of_forall zero_le_one)
      (fun _ m => (j _ (hall_mic hy m)).1)
      (fun _ m => let hz := hall_mic hy m
                  (o.ok.negl_iff.mp (tiny _ (o.inCh hz) (o.near hz.halo))) _ sv)
  exact (c.value (weight o sv ⟨src,cost⟩ sv (toWeighted cost o.ok)) o.ok hx).trans
    (o.ok.rpow_le (.of_forall (by intro; linarith)))

variable [Drum]
variable {m m' : Frame}

section
variable [Green] [Volume] [Act1] [Act2]

lemma tiny_pair (o : Showing n l r) (row : Row l r c.x) (test : m'.Test c X)
    (src : Src l r f) (h : WaveWindow l f)
    (tiny : ∀ y : Hy (V 4), InCh y → NearTime l (y 0) → ‖f y‖ ≺[powb] 1) :
    ‖pair X (w n l f)‖ ≺[powb] 1 :=
  have := o.ok.fact
  pair_tiny test
    (fun _ k => (src_cd (src_w o src) (row.inHall k)).mono fun cd => cd.continuousAt)
    (fun _ k => tiny_solve o src h tiny (row.inHall k))

end

namespace Reel

variable (h : Reel l f)
include h

omit [Drum] in
lemma src (o : Showing n l r) : Src l r f := by
  obtain ⟨_,_,j⟩ := h.wave
  exact (toSource j o (.refl _) (fun _ hx => ev_imp.mpr fun le =>
    h.blank (o.inCh hx) (o.near hx.halo) (le.mono fun z => z.trans (by linarith)))).src

section
variable [CbLow] [DrumOK]

lemma rendered_src (o : Showing n l r) : Src l r (m.render fun _ => f) := by
  intro x hx
  refine ev_and.mpr ⟨.of_forall (m.smooth _).contDiffAt, ev_imp.mpr fun le => ?_⟩
  have v := m.exact_at (F := fun _ => f) (G := 0) (o.inCh hx)
    (fun _ j _ k =>
      let hz := hall_mic hx (j.trans k)
      h.blank (o.inCh hz) (o.near hz.halo)
        ((le.and (mic_time (j.trans k))).mono fun v => by linarith only [v.1,v.2.2]))
  simpa only [map_zero, Pi.zero_apply] using v

variable [FocusTheory]

lemma rendered_wave : WaveWindow l (m.render fun _ => f) := by
  obtain ⟨_,sd,wf⟩ := h.wave
  exact ⟨_,sd.map (· - 20), fun x hx nt =>
    ⟨point_typed hx sd (fun _ k _ j => ((wf.near nt).mic hx (k.trans j)).1),
      .of_forall (m.smooth _).contDiffAt⟩⟩

lemma rendered_pay [Green] [Volume] [Act1] [Act2]
    (o : Showing n l r) (row : Row l r c.x) (test : m'.Test c X)
    (sd : Std YY d) (pay : hh ^ d ≲[sub] ‖pair X (w n l f)‖) :
    hh ^ d ≲[sub] ‖pair X (w n l (m.render fun _ => f))‖ := by
  have v := tiny_pair o row test ((h.rendered_src (m := m) o).sub (h.src o))
    (h.rendered_wave.sub h.wave) (fun y hy nt => m.inversion hy ((h.wave.near nt).micTyped hy))
  simp only [map_sub] at v
  exact pay_transfer o.ok sd pay (flipTiny v)

end

variable {z : Hy Dart}

lemma emit_time (o : Showing n l r) (act : m.Active z) (hall : InHall l r z.b.x)
    (nz : Ev (pair z.rd f ≠ 0)) : Ev (l+2 ≤ z.b.time) := by
  by_contra nl
  have eq := pair_eq_of_eq (g := 0) (Bent.supp act.rd)
    (fun _ k =>
      let hy := hall_mic hall k
      h.blank (o.inCh hy) (o.near hy.halo)
        (((ev_not.mpr nl).and (mic_time k)).mono fun v => by
            simp only [Beam.time] at v
            linarith only [v.1,v.2.2]))
  simp only [map_zero] at eq
  exact ev_not.mp nz eq

lemma emit_src (o : Showing n l r) (act : m.Active z) (hall : InHall l r z.b.x) :
    Src l r (z.emit fun _ => f) := by
  intro x _
  refine ev_and.mpr ⟨(Bent.smooth act.out).mono
    (fun cd => (cd.const_smul (pair z.rd f)).contDiffAt), ev_imp.mpr fun le => ?_⟩
  change Ev (z.emit (fun _ => f) x = 0)
  by_cases eq : Ev (pair z.rd f = 0)
  · exact eq.mono fun v => by rw [Dart.emit_apply,v,zero_smul,Pi.zero_apply]
  have tm := h.emit_time o act hall (ev_not.mpr eq)
  have eq : Ev (z.out x = 0) := by
    by_contra nz
    have ts := mic_time (Bent.supp act.out x (ev_not.mpr nz))
    simp only [Beam.time] at tm
    exact ev_not.mp ((tm.and ts).mono fun v => not_le.mpr (by linarith only [v.1,v.2.1])) le
  exact eq.mono fun v => by rw [Dart.emit_apply,Pi.smul_apply,v,smul_zero]

omit h [Scale] [Clock] [Drum] [ClockOK] in
lemma sum_src {ι : Type} [Nonempty ι] {I : Hy (Finset ι)} {F : Hy (ι → CFld)}
    (src : ∀ i : Hy ι, Ev (i ∈ I) → Src l r (F i)) :
    Src l r (∑ i ∈ I, F i) := by
  intro x hx
  have v : Ev (∀ i ∈ I, ContDiffAt ℝ ∞ (F i) x ∧ (x 0 ≤ l → F i x = 0)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => src i hi hx
  change Ev (ContDiffAt ℝ ∞ (∑ i ∈ I, F i) x ∧ (x 0 ≤ l → (∑ i ∈ I, F i) x = 0))
  filter_upwards [v] with _ j
  have eq : (∑ i ∈ I, F i) = fun y => ∑ i ∈ I, F i y := by funext y; rw [Finset.sum_apply]
  rw [eq]
  exact ⟨.sum (fun i hi => (j i hi).1), fun le => Finset.sum_eq_zero fun i hi => (j i hi).2 le⟩

variable [Green] [Volume] [Act1] [Act2] [DrumOK] [CbLow] [FocusTheory]
variable (o : Showing n l r) (row : Row l r c.x) (test : m'.Test c X)
include o row test

lemma winning (m : Frame) (sd : Std YY d) (pay : hh ^ d ≲[sub] ‖pair X (w n l f)‖) :
    ∃ z : Hy Dart, m.Active z ∧ InHall l r z.b.x ∧
      hh ^ (d+20) ≲[sub] ‖pair X (w n l (z.emit fun _ => f))‖ := by
  obtain ⟨ρ,bowl,contain⟩ := row_barrel (p := m'.width) row
  obtain ⟨ι,I,T,s⟩ := m.slice (K := barrel l r ρ) o.left o.right
    (fun _ mem => o.inCh (bowl.hall mem)) (fun _ mem => mem.mono fun j => j.1)
  have site (i : Hy ι) (hi : Ev (i ∈ I)) : InHall l r (T i).b.x := by
    obtain ⟨_,_,mem,near⟩ := s.site i hi
    exact hall_mic (bowl.hall mem) near
  have := s.nonempty
  have sum : Src l r (∑ i ∈ I, (T i).emit fun _ => f) :=
    sum_src fun i hi => h.emit_src o (s.site i hi).1 (site i hi)
  have cong := barrel_congr o bowl (h.rendered_src (m := m) o) sum (fun _ mem =>
    (s.eq.and mem).mono fun j => j.1 _ _ (.inl j.2))
  have eq := (pair_eq_of_eq (Bent.supp test) (fun _ k => cong _ (contain _ k))).mono (congrArg norm)
  simp only [map_sum] at eq
  obtain ⟨i,hi,g⟩ := sum_paid o.ok s.card
    ((h.rendered_pay o row test sd pay).trans (.of_ev_eq eq))
  exact ⟨_,(s.site i hi).1,site i hi,g⟩

omit [FocusTheory] in
lemma reads (act : m.Active z) (hall : InHall l r z.b.x)
    (nn : 1 ≲[powb] ‖pair X (w n l (z.emit fun _ => f))‖) :
    1 ≲[powb] ‖pair z.rd f‖ := by
  have := o.ok.fact
  by_contra tiny
  have ty (a : Hy ℝ) (sa : Std YY a) (y : Hy (V 4)) :
      Typed 1 a (z.emit fun _ => f) y :=
    amplify_tiny o.ok (act.wide y) tiny sa
  exact tiny_pair o row test (h.emit_src o act hall)
    ⟨0,.const _,fun y _ _ => ⟨ty 0 (.const _) y,
      (Bent.smooth act.out).mono fun cd => (cd.const_smul (pair z.rd f)).contDiffAt⟩⟩
    (fun y _ _ => o.ok.negl_iff.mpr fun _ sa => (ty _ sa y).val) nn

lemma bid (m : Frame) (sd : Std YY d) (pay : hh ^ d ≲[sub] ‖pair X (w n l f)‖) :
    ∃ (z : Hy Dart) (u a : Hy ℝ), m.Active z ∧ NearTime l z.b.time ∧
      Ev (l+1 ≤ z.b.time ∧ z.b.time ≤ r+1) ∧ Freq z.b.k u ∧ Ev (u ≤ 1) ∧
      Std YY a ∧ hh ^ a ≲[sub] ‖pair z.rd f‖ ∧
      hh ^ (d+20+4-(a+4)) ≲[sub] ‖pair X (w n l z.out)‖ := by
  have := o.ok.fact
  obtain ⟨z,act,hall,p⟩ := h.winning o row test m sd pay
  have nn := h.reads o row test act hall (pay_nn o.ok (sd.map (· + 20)) p)
  have nt := o.near hall.halo
  have feed := (h.wave.near nt).micTyped (σ := m.width) act.center
  obtain ⟨_,fr,le⟩ := band_freq o.ok (act.rd.bound act.center feed nn)
  obtain ⟨_,sa,v⟩ := o.ok.exists_exponent ⟨pair_finite act.rd feed,nn⟩
  have pos : Ev (0 < ‖pair z.rd f‖) := by ugrow [nn]
  have tm := h.emit_time o act hall (pos.mono norm_pos_iff.mp)
  refine ⟨z,_,_,act,nt,ev_and.mpr
    ⟨tm.mono (fun j => by linarith only [j]), (halo_time hall.halo).right⟩,
    fr,le,sa,v.2,?_⟩
  simp only [Dart.emit_apply,map_smul,norm_smul] at p
  ugrow [p,v,o.ok.pos]

end Reel

/-! ## Witness extraction -/

structure Tip (b : Hy Beam) (u : Hy ℝ) : Prop where
  center : InCh b.x
  freq : Freq b.k u
  le : Ev (u ≤ 1)

variable [Green]

/-- A substantial interaction across the wave solver which
pays a certain amount. -/
structure SpanPay (n : Hy Fld) (b c : Hy Beam) (u u' d : Hy ℝ) : Prop where
  src : Tip b u
  tgt : Tip c u'
  near : NearTime c.time b.time
  high : Ev (Param.b/4 ≤ u')
  order : Ev (u' ≤ u)
  geometry : Touch b c u u' ∨ (Lit b c u u' ∧ Flight b c u u')
  std : Std YY d
  ample : ∃ (l r : Hy ℝ) (Y X : Hy CFld), WPair n l r b c u u' Y X ∧
    hh ^ d ≲[sub] ‖pair X (w n l Y)‖

def EchoPay (n : Hy Fld) (f : Hy CFld) (c : Hy Beam) (u' d : Hy ℝ) :=
  ∃ (b : Hy Beam) (u a : Hy ℝ), Std YY a ∧ SpanPay n b c u u' (d-a) ∧ Pickup f b u a

def readBand [UIdx] (f : CFld) : Frame → CFld
  | .thin => low 0.40 f
  | .narrow => low 0.40 f - f

omit [Drum] [Green] in
lemma read_reel [CbLow] (hf : WaveWindow l f) :
    Reel l (readBand (cut l f) m) := by
  cases m
  · exact low_reel hf
  · exact reel_sub (low_reel hf) (cut_reel hf)

omit [Drum] [ClockOK] in
lemma read_bid (pay : hh ^ d ≲[sub] ‖pair X (w n l f)‖) :
    ∃ m : Frame, hh ^ d ≲[sub] ‖pair X (w n l (readBand f m))‖ := by
  have eq : Ev (‖pair X (w n l f)‖ ≤ ‖pair X (w n l (readBand f thin))‖ +
      ‖pair X (w n l (readBand f narrow))‖) :=
    .of_forall (by
      intro
      convert norm_sub_le _ _ using 1
      rw [← map_sub, ← map_sub]
      simp [readBand])
  by_cases p : ‖pair X (w n l (readBand f narrow))‖ ≲[sub] ‖pair X (w n l (readBand f thin))‖
  · exact ⟨thin, by ugrow [eq,pay,p]⟩
  · refine ⟨narrow,?_⟩
    have v : ‖pair X (w n l (readBand f thin))‖ ≺[sub] ‖pair X (w n l (readBand f narrow))‖ := p
    ugrow [eq,pay,v]

variable [ThinAPI] [NarrowAPI] [BoxChartAPI] [CbLow] [FocusTheory]

omit [Green] in
lemma read_pickup {z : Hy Dart} (act : m.Active z) (wf : WaveWindow z.b.time f)
    (tm : Ev (z.b.time ∈ Set.Icc (l+1) (r-1))) (fr : Freq z.b.k u) (le : Ev (u ≤ 1))
    (sa : Std YY a) (pay : hh ^ a ≲[sub] ‖pair z.rd (readBand f m)‖) :
    WTest l r z.b u z.out ∧ Pickup f z.b u (a+4) := by
  have w := low_wave wf
  have hx := act.center
  have range := ev_and.mpr ⟨fr.nonneg hx.ok,le⟩
  cases m
  · have j := w.mod (p := thinWidth) hx
    obtain ⟨lo,p⟩ := pickup_low hx wf sa fr ((ThinAPI.found_iff hx.ok sa
      (fun _ k => ⟨j.1 _ k,j.2 _ k⟩)).mpr ⟨_,act.rd,pay⟩)
    exact ⟨⟨hx,tm,fr,range,.inl ⟨lo,act.out⟩⟩,p⟩
  · obtain ⟨hi,p⟩ := pickup_high hx wf sa fr le
      ((narrow_iff_pair hx sa ((w.sub wf).mod hx)).mpr ⟨_,act.rd,pay⟩)
    exact ⟨⟨hx,tm,fr,range,.inr ⟨hi,act.out⟩⟩,p⟩

variable [FlightAPI] [DrumOK] [Volume] [Act1] [Act2]

lemma reel_echo (o : Showing n l r) (wf : WaveWindow l f) (tgt : WTest l r c u' X)
    (hi : Ev (Param.b/4 ≤ u')) (sd : Std YY d)
    (pay : hh ^ d ≲[sub] ‖pair X (w n l (cut l f))‖) :
    EchoPay n f c u' (d+20+4) := by
  have o' : Showing n l (r+8) :=
    ⟨o.valid,o.left,o.right.trans (near_eight o.ok),
      o.le.mono fun v => v.trans (by linarith)⟩
  have row : Row l r c.x := ⟨tgt.center,tgt.time⟩
  obtain ⟨m',test⟩ : ∃ m' : Frame, m'.Test c X :=
    tgt.packet.elim (fun v => ⟨thin,v.2⟩) fun v => ⟨narrow,v.2⟩
  obtain ⟨m,p⟩ := read_bid pay
  obtain ⟨z,u,a,act,nt,tm,fr,le,sa,g,h⟩ := (read_reel wf).bid o row test m sd p
  obtain ⟨src,pk⟩ := read_pickup (l := l) (r := r+8) act ((cut_reel wf).wave.near nt)
    (tm.mono fun j => ⟨j.1,j.2.trans (by linarith)⟩) fr le sa g
  have pair : WPair n l (r+8) z.b c u u' z.out X :=
    ⟨o',src,{ tgt with time := tgt.time.mono fun j => ⟨j.1,j.2.trans (by linarith)⟩ },hi⟩
  have s := sa.map (· + 4)
  have se := sd.map₂ sa (fun d a => d+20+4-(a+4))
  obtain ⟨ord,geo⟩ := FlightAPI.projection pair (pay_nn o.ok se h)
  exact ⟨_,_,_,s,⟨⟨src.center,fr,le⟩,⟨tgt.center,tgt.freq,tgt.range.right⟩,
    (o.near row.halo).symm.trans nt,hi,ord,geo,se,_,_,_,_,pair,h⟩,
    pk.of_cut act.center s (wf.near nt)⟩

end

variable [Drum] [Green]

lemma SpanPay.mono (h : SpanPay n b c u u' a) (sd : Std YY d) (le : Ev (a ≤ d)) :
    SpanPay n b c u u' d :=
  let ⟨_,_,_,_,p,g⟩ := h.ample
  { h with std := sd, ample := ⟨_,_,_,_,p,(p.window.ok.rpow_le le).trans g⟩ }

lemma EchoPay.mono (h : EchoPay n f c u' a) (sd : Std YY d) (le : Ev (a ≤ d)) :
    EchoPay n f c u' d :=
  let ⟨_,_,_,s,p,g⟩ := h
  ⟨_,_,_,s,p.mono (sd.map₂ s (· - ·)) (le.mono fun v => sub_le_sub v le_rfl),g⟩

variable [ClockOK] [FocusTheory]

section
omit [Green]

lemma narrow_band [BoxChartAPI] (wf : WaveWindow b.time f) (hx : InCh b.x)
    (sd : Std YY d) (hit : Narrow f b d) : b.freq ≲[sub] hh⁻¹ := by
  simpa only [max_eq_right (by norm_num : (1:ℝ)/3 ≤ 1),Real.rpow_neg_one] using!
    NarrowK.freq hit hx sd (.const _) (.of_forall zero_le_one) (wf.micTyped hx)

lemma narrow_le [BoxChartAPI] (wf : WaveWindow b.time f) (hx : InCh b.x)
    (sd : Std YY d) (hit : Narrow f b d) (fr : Freq b.k u) : Ev (u ≤ 1) := by
  apply (fr.bound_iff hx.ok (.const _) (.of_forall zero_le_one)).mp
  simpa only [Real.rpow_neg_one] using! narrow_band wf hx sd hit

omit [Drum] in
lemma found_le (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (hit : Found 0 f x k d) (fr : Freq k u) : Ev (u ≤ 1) := by
  apply (fr.bound_iff hx.ok (.const _) (.of_forall zero_le_one)).mp
  simpa only [max_eq_right zero_le_one] using
    hit.freq hx.ok (.const _) (.of_forall le_rfl) sd (.const _) (wf.micTyped hx)

lemma zoom_found [NarrowAPI] (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (hit : Found 0 f x k d) (fr : Freq k u) :
    ∃ b : Hy Beam, Mic 0 x b.x ∧ Shear k b.k u ∧ Narrow f b (d+6) := by
  obtain ⟨y,z,m,e,h⟩ := hit.narrow hx sd fr (found_le wf hx sd hit fr)
    (.const _) (by upar) (wf.mod hx)
  exact ⟨⟨y,z⟩,m,e,h⟩

end

variable [DrumOK] [CbLow] [FlightAPI]
variable [Latency] [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3]
variable [NeumannAPI] [ThinAPI] [NarrowAPI] [BoxChartAPI]

lemma raw_high (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x)
    (sd : Std YY d) (fr : Freq c.k u') (hi : Ev (0.40 < u'))
    (hit : Narrow (raw n f) c d) :
    EchoPay n f c u' (d+24) := by
  have w := raw_law.waveWindow vn wf
  have le := narrow_le w hx sd hit fr
  obtain ⟨_,test,pay⟩ := (narrow_iff_pair hx sd (w.mod hx)).mp hit
  have v := (clear_anchor vn wf hx).narrow_pair (.refl _) fr
    (hi.mono fun j => lt_trans (by norm_num) j) le test
  simp only [map_sub] at v
  have lo : Ev (Param.b/4 ≤ 0.40) := by
    have s : Ev (Param.b/4 ≤ 1/3) := by upar
    exact s.mono fun j => j.trans (by norm_num)
  exact (reel_echo (start_show vn hx.alive) (wf.near (start_near hx.alive))
    ⟨hx,(start_row hx).time,fr,ev_and.mpr ⟨fr.nonneg hx.ok,le⟩,.inr ⟨hi.mono le_of_lt,test⟩⟩
    ((lo.and hi).mono fun j => j.1.trans j.2.le) sd
    (pay_transfer hx.ok sd pay v)).mono (sd.map (· + 24)) (.of_forall (by intro; linarith))

lemma raw_found (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (fr : Freq k u') (hit : Found 0 (raw n f) x k d) :
    ∃ c : Hy Beam, NearTime (x 0) c.time ∧ EchoPay n f c u' (d+50) := by
  have s := sd.map (· + 50)
  have w := raw_law.waveWindow vn wf
  by_cases hi : Ev (0.40 < u')
  · obtain ⟨c,m,e,g⟩ := zoom_found w hx sd hit fr
    have nt := NearTime.of_mic hx.ok m.time
    exact ⟨c,nt,(raw_high vn (wf.near nt) (hx.mic m) (sd.map (· + 6))
      (fr.box_perturb hx.ok (hi.mono fun j => lt_trans (by norm_num) j) e)
      hi g).mono s (.of_forall (by intro; linarith))⟩
  · obtain ⟨lo,c,_,m,q,test,pay⟩ := raw_thin vn wf hx sd fr hit
    have nt := NearTime.of_mic hx.ok m.time
    have hc := hx.mic m
    exact ⟨c,nt,(reel_echo (start_show vn hc.alive)
      (wf.near (nt.trans (start_near hc.alive)))
      ⟨hc,(start_row hc).time,q,ev_and.mpr ⟨q.nonneg hx.ok, found_le w hx sd hit fr⟩,
       .inl ⟨(ev_not.mpr hi).mono not_lt.mp,test⟩⟩ lo
      (sd.map fun d => d+2+20) pay).mono s (.of_forall (by intro; linarith))⟩

variable [Ribbons] [Built] [Badges]

omit [Scale] in
lemma makeGreenPairAPI : @GreenPairAPI _ _ makeGreenOps _ := by
  let := makeGreenOps
  constructor
  · intro _ _ _ _ _ _ vn wf hx sd fr hi hit
    obtain ⟨_,_,_,sa,p,g⟩ := raw_high vn wf hx sd fr hi hit
    obtain ⟨_,_,_,_,q,pay⟩ := p.ample
    have le : Ev (24 ≤ packetFee) := by upar
    exact ⟨_,_,_,_,_,_,_,q,p.near,p.order,sa,
      g.narrow ((hi.and p.order).mono fun j => j.1.trans_le j.2),
      (hx.ok.rpow_le (le.mono fun v => by linarith only [v])).trans pay,pay_nn hx.ok p.std pay⟩
  · intro _ _ _ _ _ _ _ _ vn wf hx nt van le fr hi sd
    exact (clear_retarded vn wf hx nt van le).not_found (.refl _) sd fr hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Packet.makeGreenPairAPI

end Packet
end

/-!
# Elliptic part

On a deep elliptic band the interaction producing an output
packet of the Green operator must be diagonal. Thus a mask on
the *output* gives an operator that is strongly local.
We also show that it's a good inverse for local WKB calculations.
-/

namespace Packet

open Param Ultra Packet.Frame Ultra.Frame Ch
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable [Scale]
variable {b c : Hy Beam} {x : Hy (V 4)}
variable {u u' d a : Hy ℝ} {f g : Hy CFld} {n : Hy Fld}

variable [Clock]

lemma Tip.fr_bd (h : Tip b u) : b.freq ≲[sub] hh ^ (-u) := h.freq.bound

lemma Tip.band (h : Tip b u) : b.freq ≲[sub] hh⁻¹ := by
  simpa only [Real.rpow_neg_one] using
    h.fr_bd.trans (h.center.ok.rpow_le (h.le.mono neg_le_neg))

lemma hc_beam [ClockOK] (h : InCh b.x) (sd : Std YY d) :
    hc b.time ^ d ≐[sub] hh ^ d :=
  let v := h.alive.same_rpow sd
  ⟨v.1.mono level_le_sub,v.2.mono level_le_sub⟩

variable [Drum]

lemma narrow_pass (h : Narrow f b d) (k : ¬ Narrow (f-g) b d) : Narrow g b d := by
  have j : Narrow (f-g+g) b d := by simpa only [sub_add_cancel]
  exact (NarrowK.of_add j).resolve_left k

lemma narrow_rotate {r : Hy CFld} (h : Narrow (g-f) b d)
    (k : ¬ Narrow (r-f) b d) : Narrow (r-g) b d := by
  have j : Narrow ((r-f)-(r-g)) b d := by simpa using h
  exact (NarrowK.of_sub j).resolve_left k

def Loud (b : Hy Beam) := hh ^ (-1.84 : ℝ) ≲[sub] beamSym b
def Dull (b : Hy Beam) := beamSym b ≲[sub] hh ^ (-1.84 : ℝ)

lemma Loud.rate [NarrowAPI] (l : Loud b) (h : Tip b u) :
    Ev (0.90 ≤ u) := by
  have bd : hh ^ (-1.84 : ℝ) ≲[sub] hh ^ (-(2*u)) := by
    unfold Loud at l
    ugrow [l,beamSym_bound h.center,h.fr_bd,h.center.ok.pos]
  exact ((h.center.ok.rpow_le_rpow (.const _) (by show_std [h.freq.std])).mp bd).mono
    fun v => by linarith only [v]

lemma Loud.off (l : Loud b) (h : Tip b u) : ¬ NearCone b := by
  intro cone
  have bd : hh ^ (-1.84 : ℝ) ≲[sub] hh ^ (-(1+1/3 : ℝ)) := by
    unfold Loud at l
    unfold NearCone at cone
    ugrow [l,cone,h.band,h.center.ok.pos]
  exact ev_not.mp (.of_forall (by intro; norm_num))
    ((h.center.ok.rpow_le_rpow (.const _) (.const _)).mp bd)

section
variable [NarrowAPI] [BoxChartAPI] [TestAPI]

lemma dull_gap (h : Tip b u) (m : BeamClose b c) :
    beamSym c - beamSym b ≺[sub] hh ^ (-1.84 : ℝ) := by
  have cb := m.bound h.center (.const 1) (by upar)
    (by simpa only [Real.rpow_neg_one] using h.band)
  have gap : beamSym c - beamSym b ≲[sub] hh ^ (-(1+1/3 : ℝ)) := by
    ugrow [m.symbol h.center h.band,h.band,cb,h.center.ok.pos]
  intro r
  exact ev_not.mp (.of_forall (by intro; norm_num))
    ((h.center.ok.rpow_le_rpow (.const _) (.const _)).mp (r.trans gap))

variable [ClockOK]

lemma loud_of_mask (h : Tip b u) (m : BeamClose b c) (yes : Ev (ellipticMask c)) :
    Loud b := by
  have v := hc_beam (m.inCh h.center) (.const (-1.84))
  unfold ellipticMask at yes
  unfold Loud
  ugrow [yes,dull_gap h m,v,h.center.ok.pos,hc_pos c.time]

lemma dull_of_not (h : Tip b u) (m : BeamClose b c) (no : Ev (¬ ellipticMask c)) :
    Dull b := by
  have v := hc_beam (m.inCh h.center) (.const (-1.84))
  unfold ellipticMask at no
  unfold Dull
  ugrow [no,dull_gap h m,v,h.center.ok.pos,hc_pos c.time]

end

lemma narrow_tip [ClockOK] [FocusTheory] [BoxChartAPI]
    (wf : WaveWindow b.time f) (hx : InCh b.x) (sd : Std YY d)
    (hit : Narrow f b d) : ∃ u : Hy ℝ, Tip b u :=
  let ⟨_,fr,le⟩ := band_freq hx.ok (narrow_band wf hx sd hit)
  ⟨_,hx,fr,le⟩

lemma Loud.of_not_dull (h : ¬Dull b) : Loud b := by
  unfold Dull at h
  unfold Loud
  ugrow [h]

section
variable [Green] [Volume] [ClockOK] [DrumOK] [CbLow] [Act1] [Act2]

lemma SpanPay.short (p : SpanPay n b c u u' d) (le : Ev (c.time ≤ b.time + 1)) :
    Ev (-10 ≤ d) :=
  let ⟨_,_,_,_,q,h⟩ := p.ample
  (p.src.center.ok.rpow_le_rpow p.std (.const _)).mp (h.trans (short_price q le))

variable [Latency] [Gait] [Graphite] [Act3]
variable [FocusTheory] [BoxChartAPI] [TestAPI] [NarrowAPI]

lemma ell_hit (vn : ValidN n) (wf : WaveWindow b.time f) (hx : InCh b.x) (sd : Std YY d)
    (hit : Narrow (ell n f) b d) :
    Loud b ∧ Narrow (raw n f) b (d+20) := by
  have w := raw_law.waveWindow vn wf
  obtain ⟨g,_,m,yes⟩ := tint_narrow hx (w.micTyped hx) sd hit
  obtain ⟨_,t⟩ := narrow_tip w hx (sd.map (· + 20)) g
  exact ⟨loud_of_mask t m yes,g⟩

lemma ell_skip (vn : ValidN n) (wf : WaveWindow b.time f) (hx : InCh b.x) (sd : Std YY d)
    (hit : Narrow (raw n f - ell n f) b d) :
    Dull b := by
  have w := raw_law.waveWindow vn wf
  obtain ⟨g,_,m,no⟩ := tint_narrow_compl hx (w.micTyped hx) sd hit
  obtain ⟨_,t⟩ := narrow_tip w hx (sd.map (· + 20)) g
  exact dull_of_not t m no

variable [NeumannAPI] [ThinAPI] [FlightAPI]

lemma ell_narrow (vn : ValidN n) (wf : WaveWindow c.time f) (hx : InCh c.x) (sd : Std YY d)
    (hit : Narrow (ell n f) c d) :
    Narrow f c (d+54) ∧ ∃ u : Hy ℝ, Tip c u ∧ Ev (0.90 ≤ u) := by
  obtain ⟨l,g⟩ := ell_hit vn wf hx sd hit
  have se := sd.map (· + 20)
  obtain ⟨u',t⟩ := narrow_tip (raw_law.waveWindow vn wf) hx se g
  have high := l.rate t
  refine ⟨?_,u',t,high⟩
  have hi : Ev (0.40 < u') := high.mono fun j => lt_of_lt_of_le (by norm_num) j
  obtain ⟨_,_,_,sa,p,k⟩ := raw_high vn wf hx se t.freq hi g
  have touch := p.geometry.resolve_right (fun j => l.off t (j.1.cone' hi))
  have le := p.short (mic_time touch.mic).right
  have h := k.narrow ((hi.and p.order).mono fun v => v.1.trans_le v.2)
  exact NarrowK.mono (NarrowK.move h p.src.center sa p.src.band
    ((wf.near p.near).mod p.src.center) (touch.close hi)) hx.ok
    (le.mono fun v => by linarith only [v])

end

section
variable [ClockOK] [FocusTheory] [BoxChartAPI]

lemma narrow_sharpen (wf : WaveWindow (x 0) f) (hx : InCh x) (sd : Std YY d)
    (miss : ∀ b : Hy Beam, Mic (1/3) x b.x → ¬Narrow f b (d+4)) :
    Typed 1 d f x := by
  obtain ⟨_,sa,ty⟩ := wf.micTyped (σ := 1) hx
  have := hx.ok.fact
  refine typed_sharpen sa sd (.of_forall zero_le_one) ty (fun y m => ?_)
  by_contra h
  have pay : hh ^ d ≲[sub] ‖f y‖ := by ugrow [h]
  have v := exists_narrowK ℂ (hx.mic m) sd (.const _) (.of_forall zero_le_one)
    ((wf.near (.of_mic hx.ok m.time)).micTyped (hx.mic m)) pay
  simp only [max_eq_right (by norm_num : (1:ℝ)/3 ≤ 1),mul_one] at v
  obtain ⟨k,g⟩ := v
  exact miss ⟨y,k⟩ (m.mono (by upar)) g

variable [Green] [Volume] [DrumOK] [CbLow] [Act1] [Act2]
variable [Latency] [Gait] [Graphite] [Act3] [TestAPI] [NarrowAPI]
variable [NeumannAPI] [ThinAPI] [FlightAPI]

lemma ell_point (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x) (sd : Std YY d)
    (v : ∀ y : Hy (V 4), Mic (1/3) x y → ‖f y‖ ≲[sub] hh ^ d) :
    Typed 1 (d-60) (ell n f) x := by
  refine narrow_sharpen (ell_law.waveWindow vn wf) hx (sd.map (· - 60)) ?_
  intro b m hit
  have hb := hx.mic m
  have j := wf.near (.of_mic hx.ok m.time)
  have g := (ell_narrow vn j hb (by show_std [sd]) hit).1
  have p := NarrowK.price g hb (by show_std [sd]) sd (j.mod hb).1
    (fun _ k => v _ (m.trans k))
  exact ev_not.mp (.of_forall (by intro; linarith)) p

/-! ## Inverse on off-cone waves -/

omit [FlightAPI] in
lemma ell_inverse (vn : ValidN n) (wf : WaveWindow b.time f) (hx : InCh b.x)
    (sd : Std YY d)
    (loud : ∀ a : Hy ℝ, Std YY a → Narrow f b a → ¬Dull b) :
    ¬Narrow (ell n (linWave n f) - f) b d := by
  intro hit
  have w := wave_lin vn wf
  obtain ⟨_,t⟩ := narrow_tip ((ell_law.waveWindow vn w).sub wf) hx sd hit
  have l : Loud b := by
    rcases NarrowK.of_sub hit with h | h
    · exact (ell_hit vn w hx sd h).1
    · exact .of_not_dull (loud d sd h)
  have miss (a : Hy ℝ) (sa : Std YY a) :=
    (clear_lin vn wf hx).not_narrow (.refl _) sa t.freq
      ((l.rate t).mono fun v => lt_of_lt_of_le (by norm_num) v) t.le
  have dull := ell_skip vn w hx sd (narrow_rotate hit (miss _ sd))
  rcases NarrowK.of_sub hit with h | h
  · have se := sd.map (· + 20)
    exact loud _ se (narrow_pass (ell_hit vn w hx sd h).2 (miss _ se)) dull
  · exact loud _ sd h dull

lemma ell_compare (vn : ValidN n) (wf : WaveWindow (x 0) f) (wg : WaveWindow (x 0) g)
    (hx : InCh x) (sd : Std YY d)
    (loud : ∀ b : Hy Beam, Mic (1/3) x b.x → ∀ a : Hy ℝ, Std YY a → Narrow g b a → ¬Dull b)
    (v : ∀ y : Hy (V 4), Mic (1/3) x y → ‖linWave n g y - f y‖ ≲[sub] hh ^ d) :
    Typed 1 (d-60) (ell n f - g) x := by
  have w := wave_lin vn wg
  have z := narrow_sharpen ((ell_law.waveWindow vn w).sub wg) hx (sd.map (· - 60))
    (fun _ m => ell_inverse vn (wg.near (.of_mic hx.ok m.time))
      (hx.mic m) (by show_std [sd]) (loud _ m))
  have := hx.ok.fact
  simpa only [map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] using! z.sub (ell_point vn (w.sub wf) hx sd v)

end

section
omit [Drum]
open scoped Topology

lemma local_extend [FocusTheory] (hx : InCh x) (sd : Std YY d)
    (h : ∀ y : Hy (V 4), Mic 0.1 x y → Typed 1 d f y ∧ Ev (ContDiffAt ℝ ∞ f y)) :
    ∃ g : Hy CFld, WaveWindow (x 0) g ∧
      ∀ y : Hy (V 4), Mic (1/3) x y → Ev (g =ᶠ[𝓝 y] f) := by
  have ok := hx.ok
  have := ok.fact
  have s : MicSet 0.1 x {y | ‖y-x‖ ≤ hh ^ (0.1 : ℝ)} := by
    intro y mem
    change Ev (‖y-x‖ ≤ hh ^ (0.1 : ℝ)) at mem
    constructor
    · ugrow [ok.strict_rpow (.const 0.1) (.of_forall (by intro; norm_num)),mem,level_le_sub]
    · ugrow [mem]
  obtain ⟨χ,m,cd,e⟩ := s.plateau ok (.const _) (.of_forall (by intro; norm_num))
  refine ⟨fun y => χ y • f y, ⟨_,sd,?_⟩,?_⟩
  · intro y _ _
    by_cases k : Mic 0.1 x y
    · have v : Typed 1 0 χ y := (m.1 y).mono_p (.of_forall (by intro; norm_num))
      exact ⟨(v.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (h y k).1).congr_cost
          (.of_forall (zero_add _)),
        (cd.and (h y k).2).mono fun j => j.1.contDiffAt.smul j.2⟩
    · have eq : Ev ((fun y => χ y • f y) =ᶠ[𝓝 y] (fun _ => 0)) := by
        refine Mic.eventuallyEq (p := 0.1) fun z j => ?_
        have zv : Ev (χ z = 0) := by
          by_contra nz
          exact k ((m.2 z (ev_not.mpr nz)).trans j.symm)
        exact zv.mono fun v => by rw [v,zero_smul]
      exact ⟨Typed.zero.congr eq,eq.mono fun v => contDiffAt_const.congr_of_eventuallyEq v⟩
  · intro y k
    have mem : Ev (‖y-x‖ ≤ hh ^ (0.1 : ℝ)) := by
      have gap := (ok.rpow_lt_rpow (.const (1/3)) (.const 0.1)).mpr
        (.of_forall (by intro; norm_num))
      ugrow [gap,k.2,ok.pos]
    filter_upwards [e,mem] with _ e mem
    filter_upwards [e y mem] with z eq
    rw [eq,one_smul]

end

variable {φ : Hy (V 4 → ℝ)} {h p q : Hy ℝ} {A : Hy CFld}

omit [Clock] [Drum] in
lemma local_cis [Fact Scale.Ok] (e : h ≐[sub] hh) (T : Typed 0 0 φ x)
    (U : Typed p a A x) (le : Ev (p ≤ 1)) :
    Typed 1 a (fun y => Micro.cis (φ y / h) • A y) x := by
  have ok : Scale.Ok := Fact.out
  have k : ‖h⁻¹‖ ≲[sub] hh ^ (-1 : ℝ) := by ugrow [e,ok.pos]
  simp only [div_eq_mul_inv]
  exact (((T.mul (Typed.const k)).cis_finer (.of_forall zero_le_one)
    (.of_forall (by intro; norm_num))).bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      (U.mono_p le)).congr_cost (.of_forall (zero_add _))

variable [ClockOK] [DrumOK] [CbLow]

lemma dull_quad (vn : ValidN n) (hx : InCh b.x)
    (band : ‖b.k‖ ≲[sub] hh ^ (-1 : ℝ)) (e : h ≐[sub] hh) (g : Dull b) :
    bil (topCoeff n b.x) (h • b.k) (h • b.k) ≲[sub] hh ^ (2 + (-1.84) : ℝ) := by
  have v := (packet_error_adapted vn hx band (.refl _)).val
  simp only [packetSym, grad_base] at v
  unfold Dull at g
  simp only [bil_scale]
  have r : hh ^ (2/3 - 2*1 : ℝ) ≲[sub] hh ^ (-1.84 : ℝ) :=
    hx.ok.rpow_le (.of_forall (by intro; norm_num))
  ugrow [g,e,v,hx.ok.pos,r]

lemma off_quad (vn : ValidN n) (hx : InCh b.x)
    (band : ‖b.k‖ ≲[sub] hh ^ (-1 : ℝ)) (e : h ≐[sub] hh)
    {z : Hy (V 4)}
    (near : ‖h • b.k - z‖ ≺[sub] hh ^ q)
    (sq : Std YY q) (range : Ev (0 ≤ q ∧ q ≤ 0.02))
    (lo : hh ^ q ≲[sub] bil (topCoeff n b.x) z z) : ¬Dull b := by
  intro g
  have bd : ‖h • b.k‖ ≲[sub] 1 := by
    simp only [norm_smul]
    ugrow [band,e,hx.ok.pos]
  have le : Ev (‖z‖ ≤ ‖h • b.k‖ + ‖h • b.k-z‖) :=
    .of_forall (by intro; rw [norm_sub_rev,add_comm]; exact norm_le_norm_sub_add ..)
  have c : hh ^ q ≲[sub] 1 := by simpa using hx.ok.rpow_le range.left
  have sm : hh ^ (2 + (-1.84) : ℝ) ≺[sub] hh ^ q :=
    (hx.ok.rpow_lt_rpow (.const _) sq).mpr
      (range.right.mono fun j => lt_of_le_of_lt j (by norm_num))
  have err := norm_diff_bil (top_bound vn hx) (h • b.k) z
  have tiny : bil (topCoeff n b.x) z z ≺[sub] hh ^ q := by
    ugrow [dull_quad vn hx band e g,near,bd,le,c,sm,err]
  exact tiny lo

variable [Green] [Latency] [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3] [FocusTheory] [TestAPI]
variable [BoxChartAPI] [NarrowAPI] [ThinAPI] [NeumannAPI] [FlightAPI]

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

lemma typed_wkb (vn : ValidN n) (wf : WaveWindow (x 0) f) (hx : InCh x)
    (e : h ≐[sub] hh)
    (sp' : Std YY p) (sq : Std YY q) (sa : Std YY a)
    (range : Ev (0.7 ≤ p ∧ 0 ≤ q ∧ q ≤ 0.02 ∧ p + q < 1))
    (form : ∀ y : Hy (V 4), Mic 0.1 x y →
      Typed 0 0 φ y ∧ Typed p a A y ∧
      Ev (g y = Micro.cis (φ y / h) • A y) ∧
      hh ^ q ≲[sub] bil (lc n y).1 (grad φ y) (grad φ y))
    (cd : ∀ y : Hy (V 4), Mic 0.1 x y → Ev (ContDiffAt ℝ ∞ g y))
    (sd : Std YY d)
    (v : ∀ y : Hy (V 4), Mic 0.1 x y → ‖linWave n g y - f y‖ ≲[sub] hh ^ d) :
    Typed 1 (d-60) (ell n f - g) x := by
  have := hx.ok.fact
  have hp : Ev (0 ≤ p ∧ p ≤ 1) :=
    range.mono fun j => by constructor <;> linarith only [j.1,j.2.1,j.2.2.2]
  obtain ⟨U,wU,eq⟩ := local_extend hx sa (f := g) (fun y m => by
    obtain ⟨t,w,_⟩ := form y m
    exact ⟨(local_cis e t w hp.right).congr (Mic.eventuallyEq (p := 0.1) fun _ k =>
      (form _ (m.trans k)).2.2.1),cd y m⟩)
  have third : Ev ((0.1:ℝ) ≤ 1/3) := .of_forall (by intro; norm_num)
  refine (ell_compare vn wf wU hx sd ?_ ?_).congr
    ((eq x (.refl _)).mono fun j => Filter.EventuallyEq.rfl.sub j.symm)
  · intro b m _ se hit
    have hb := hx.mic m
    have band := narrow_band (wU.near (.of_mic hx.ok m.time)) hb se hit
    refine off_quad vn hb (by simpa only [Real.rpow_neg_one] using! band) e ?_ sq
      (ev_and.mpr ⟨range.right.left,range.right.right.left⟩) (form _ (m.mono third)).2.2.2
    have z := NarrowK.carrier
      (NarrowK.congr hit hb (fun _ k => let j := m.trans k
        ((eq _ j).and (form _ (j.mono third)).2.2.1).mono
          fun v => v.1.self_of_nhds.trans v.2))
      hb se sp' hp sa e
      (fun _ k => let v := form _ ((m.trans k).mono third)
        ⟨v.1.mono_p (.of_forall (by intro; norm_num)),v.1 2 (.const _),v.2.1⟩)
    have sm : hh ^ (1 - max (2/3) p) ≺[sub] hh ^ q :=
      (hx.ok.rpow_lt_rpow (by show_std [sp']) sq).mpr (range.mono fun j => by
        rw [max_eq_right ((show (2:ℝ)/3 ≤ 0.7 from by norm_num).trans j.1)]
        linarith only [j.2.2.2])
    ugrow [z,sm]
  · intro y m
    exact Budget.Bound.trans (.of_ev_eq ((eq y m).mono fun j =>
      congrArg (fun z => ‖z - f y‖) (slate_congr _ j))) (v y (m.mono third))

omit [Scale] in
lemma ell_rule : GreenLaw ell packetFee := by
  refine ⟨packetFee_std,ell_law.smooth,ell_law.conj,?_,ell_law.path⟩
  intro _ _ _ _ _ vn sd wf x hx nt
  have := hx.ok.fact
  have j := wf.near nt
  have le : Ev (60 ≤ packetFee) := by upar
  exact ⟨(ell_point vn (j.waveWindow sd) hx sd (fun _ m => (j.mic hx m).1.val)).mono_cost
    (le.mono fun v => sub_le_sub le_rfl v), ell_law.smooth_at x⟩

omit [Scale] in
lemma complete_green [Ribbons] [Built] [Badges]
    (h : GreenLaw raw (3*S)) (ha : GreenLaw (mix amp) (3*S))
    (hr : GreenLaw remnant (3*S)) (hz : GreenLaw (mix light) packetFee) :
    @GreenAPI _ _ makeGreenOps := by
  let := makeGreenOps
  have le : Ev (62 ≤ packetFee) := by upar
  refine ⟨h,ha,hr,hz,ell_rule,.of_forall raw_split,?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ _ _ _ vn wf hx fr hi sd
    exact (clear_lin vn wf hx).not_found (.refl _) sd fr hi
  · intro _ _ _ _ _ _ _ vn
    exact lin_raw vn
  · intro _ _ _ _ _ vn wf hx sd v
    have := hx.ok.fact
    exact (ell_point vn wf hx sd v).mono_cost (le.mono fun j => by linarith only [j])
  · intro _ _ _ _ _ vn wf hx sd hit
    obtain ⟨g,_,t,r⟩ := ell_narrow vn wf hx sd hit
    exact ⟨NarrowK.mono g hx.ok (le.mono fun j => by linarith only [j]),
      _,t.freq,ev_and.mpr ⟨r,t.le⟩⟩
  · intro _ n f _ x _ _ _ _ _ _ _ vn wf hx _ e sp sq sa range form cd sd v
    have := hx.ok.fact
    have t := typed_wkb vn wf hx e sp sq sa range form cd sd v
    have eq := ((ell_law.smooth_at (n := n) (f := f) x).and (cd x (.refl _))).mono
      (fun j => congrArg norm (j2_sub_germ
        (j.1.of_le (by decide)) (j.2.of_le (by decide))).self_of_nhds.symm)
    exact Budget.Bound.trans (.of_ev_eq eq)
      ((t.j2 (.of_forall zero_le_one)).val.trans
        (hx.ok.rpow_le (le.mono fun j => by linarith only [j])))

end Packet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
