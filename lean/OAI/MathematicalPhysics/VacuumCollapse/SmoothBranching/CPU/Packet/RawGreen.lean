module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.WBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet.Mask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Global high inverse

Ch2, Ch7–8. We apply wave operators in sufficiently deep windows
and assemble their high output by frame synthesis. The result compares
well locally with any deep enough solve. In particular this gives
both inverse identities in the high region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.Grow Ultra.ShowStd Ultra.UPar

open Param Ultra Ch Packet.Frame Ultra.Frame
open Filter Topology
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

section
variable [Clock] [Green] [Latency]

def keep : Hy (Beam → Prop) := fun c =>
  hc c.time ^ (-(b/4)) ≤ c.freq

/-- Reference solve anchored at a time. -/
def anchor : Hy (ℝ → Fld → CFld →ₗ[ℂ] CFld) :=
  fun t n => (w n (start t)).comp (cut (start t))

open Classical in
def field : Hy (Fld → CFld →ₗ[ℂ] Palette) :=
  fun n => LinearMap.pi fun c => if keep c then anchor c.time n else 0

variable [Drum]

def raw : Hy (Fld → CFld →ₗ[ℂ] CFld) :=
  fun n => thin.render.comp (field n)

section
variable [UIdx]

lemma raw_apply (n : Fld) (f : CFld) :
    raw n f = thin.render (field n f) := rfl

lemma raw_cd (n : Fld) (f : CFld) : ContDiff ℝ ∞ (raw n f) := thin.smooth _

omit [Drum]

lemma field_yes {b : Beam} (h : keep b) (n : Fld) (f : CFld) :
    field n f b = anchor b.time n f := by simp [field,h]

lemma field_no {b : Beam} (h : ¬keep b) (n : Fld) (f : CFld) :
    field n f b = 0 := by simp [field,h]

omit [Clock] [Green] [Latency] [UIdx] in
lemma freq_neg (b : Beam) : b.neg.freq = b.freq := norm_neg _

end

variable [Volume]

def rawFee : Hy ℝ := 10 + runtime + 20

variable [Scale] [Gait] [Graphite]
variable [Act1] [Act2] [Act3]
variable [ClockOK]
variable {n : Hy Fld} {f g X : Hy CFld} {x y k : Hy (V 4)}
variable {t l r p d a u : Hy ℝ} {b c : Hy Beam}

section
omit [Drum] [Act1]

lemma anchor_typed (vn : ValidN n) (hx : InCh x)
    (sd : Std YY d) (hf : WindowCh (x 0) d f) (m : Mic p x y) :
    Typed 1 (d-10-runtime) (anchor (x 0) n f) y :=
  let o := start_show vn hx.alive
  (cut_source hf o (start_near hx.alive)).solve_cost o
    (runtime_cost hx.alive) sd ((start_row hx).inHall m)

lemma anchor_feed (vn : ValidN n) (hx : InCh x) (hf : WaveWindow (x 0) f) :
    MicTyped p 1 (anchor (x 0) n f) x := by
  obtain ⟨_,sd,h⟩ := hf
  exact ⟨_,sd.map₂ runtime_std (fun d a => d-10-a), fun _ => anchor_typed vn hx sd h⟩

lemma field_typed (vn : ValidN n) (hx : InCh b.x)
    (sd : Std YY d) (hf : WindowCh b.time d f) (m : Mic p b.x y) :
    Typed 1 (d-10-runtime) (field n f b) y := by
  have := hx.ok.fact
  by_cases k : Ev (keep b)
  · exact (anchor_typed vn hx sd hf m).congr (k.mono fun h => by
      rw [field_yes h]; rfl)
  · exact Typed.zero.congr ((ev_not.mpr k).mono fun h => by rw [field_no h]; rfl)

lemma field_feed (vn : ValidN n) (hx : InCh b.x) (hf : WaveWindow b.time f) :
    MicTyped p 1 (field n f b) b.x := by
  obtain ⟨_,sd,h⟩ := hf
  exact ⟨_,sd.map₂ runtime_std (fun d a => d-10-a), fun _ => field_typed vn hx sd h⟩

lemma field_lit (vn : ValidN n) (hx : InCh x)
    (sd : Std YY d) (hf : WindowCh (x 0) d f) :
    thin.LitAt (d-10-runtime) (field n f) x :=
  fun _ near _ => field_typed vn (hx.mic near) sd
    (hf.near (.of_mic hx.ok near.time))

end

variable [DrumOK] [CbLow]

lemma field_path {N : Hy (ℝ → Fld)} {F : Hy (ℝ → CFld)}
    (hx : InCh b.x) (zone : Zone t b.time)
    (vn : ∀ t : Hy ℝ, Lim t → ValidN (N t))
    (sd : Std YY d) (hf : ∀ t : Hy ℝ, Lim t → Ch 1 d (F t))
    (cn : ChPath t N) (cf : ChPath t F) (m : Mic p b.x y) :
    Regular (fun t => field (N t) (F t) b y) := by
  have := hx.ok.fact
  by_cases k : Ev (keep b)
  · have o := start_show .zero hx.alive
    have h : Flowing (start b.time) (b.time+8) d (fun t => cut (start b.time) (F t)) :=
      ⟨sd,fun _ ht => cut_source (hf _ ht).windowCh o (.refl _),
        fun _ hz => cut_reg (cf _ (o.inCh hz) (zone.trans (start_zone hx.alive hz.halo)))⟩
    have j : Flowing.FlowBackground (start b.time) (b.time+8) N :=
      ⟨fun _ ht => start_show (vn _ ht) hx.alive,
        fun _ hz => cn.lc vn _ (o.inCh hz) (zone.trans (start_zone hx.alive hz.halo))⟩
    exact (h.regular j ((start_row hx).inHall m)).congr (fun _ _ => k.mono fun h => by
      rw [field_yes h]; rfl)
  · exact Regular.zero.congr (fun _ _ => (ev_not.mpr k).mono fun h => by
      rw [field_no h]; rfl)

variable [FocusTheory]

omit [Scale] in
lemma raw_law : GreenLaw raw rawFee where
  fee_std := runtime_std.map (fun a => 10+a+20)
  smooth := .of_forall raw_cd
  conj := by
    filter_upwards [star_w] with _ conj
    intro n f
    rw [raw_apply, raw_apply, thin.conj]
    congr 1
    funext b
    have neg : keep b.neg ↔ keep b := by rw [keep,keep,freq_neg]; rfl
    by_cases k : keep b
    · rw [field_yes (neg.mpr k), field_yes k, anchor, LinearMap.comp_apply, conj, cut_star]
      rfl
    · rw [field_no (mt neg.mp k), field_no k, star_zero]
  window := by
    intro _ _ _ _ _ vn sd hf x hx nt
    refine ⟨?_,.of_forall (raw_cd ..).contDiffAt⟩
    simp only [rawFee, ← sub_sub]
    exact point_typed hx (sd.map₂ runtime_std (fun d a => d-10-a))
      (field_lit vn hx sd (hf.near nt))
  path := by
    intro _ _ _ N F _ sd h cn cf x hx z
    exact regular hx (sd.map₂ runtime_std (fun d a => d-10-a))
      (fun _ ht => field_lit (h _ ht).1 hx sd (h _ ht).2.windowCh)
      (fun _ m _ => field_path (hx.mic m) (z.mic hx.ok m.time)
        (fun _ ht => (h _ ht).1) sd (fun _ ht => (h _ ht).2) cn cf)

end

/-! ## Replicas of the retarded solution -/

variable [Scale]
variable {n : Hy Fld} {f g g' X : Hy CFld} {x y k : Hy (V 4)}
variable {t l r p d a u : Hy ℝ} {b c : Hy Beam}

lemma mic_time (m : Mic p x y) : Ev (x 0 - 1 ≤ y 0 ∧ y 0 ≤ x 0 + 1) := by
  have j : Ev (|y 0 - x 0| ≤ 1) := by ugrow [m.time.1]
  exact j.mono fun h => by constructor <;> linarith only [abs_le.mp h]

section
variable [Clock] [Green] [Latency]

/-- A solution which can be rendered by an exact solve from
any sufficiently early start, provided we're allowed to change the
source at remote times. Thus any two replicas agree on high test
output (by exclusion of long links). -/
def Replica (n : Hy Fld) (x : Hy (V 4)) (f g : Hy CFld) :=
  ∃ r : Hy ℝ, NearTime (x 0) r ∧
    ∀ l : Hy ℝ, Showing n l (x 0 + 8) → Ev (l ≤ r ∧ l + 4 ≤ x 0) →
      ∃ (Y : Hy CFld) (d : Hy ℝ), Std YY d ∧ Source l (x 0 + 8) d Y ∧
        (∀ y : Hy (V 4), InHall l (x 0 + 8) y →
          Ev (x 0 ≤ y 0 + (wait+1)*L) → Ev (Y y = f y)) ∧
        (∀ y : Hy (V 4), Mic 0 x y → Ev (w n l Y y = g y))

variable [ClockOK]

section
omit [Green] [Latency]

omit [ClockOK] in
lemma row (hx : InCh x) (le : Ev (l+4 ≤ x 0)) :
    Row l (x 0+8) x :=
  ⟨hx,le.mono fun h => by constructor <;> linarith only [h]⟩

omit [Clock] [ClockOK] in
lemma deeper {r' : Hy ℝ} (h : NearTime t r) (j : NearTime t r') :
    ∃ l : Hy ℝ, NearTime t l ∧ Ev (l ≤ r ∧ l ≤ r') := by
  rcases ev_or.mp (.of_forall (le_total r r')) with hr|hr
  · exact ⟨_,h,hr.mono fun v => ⟨le_rfl,v⟩⟩
  · exact ⟨_,j,hr.mono fun v => ⟨v,le_rfl⟩⟩

lemma deep_show (vn : ValidN n) (ht : Alive t) (h : NearTime t r) :
    ∃ l : Hy ℝ, Showing n l (t+8) ∧ Ev (l ≤ r ∧ l+4 ≤ t) := by
  have j : NearTime t (t-4) := by
    apply NearTime.of_lim ht.ok
    simp only [Lim, sub_right_comm (b := (4:ℝ)), sub_self]
    ugrow []
  obtain ⟨l,nt,e⟩ := deeper h j
  exact ⟨l, ⟨vn,nt.alive ht, nt.symm.trans (near_eight ht.ok),
    e.mono fun v => by linarith only [v.2]⟩,
    e.mono fun v => ⟨v.1, le_sub_iff_add_le.mp v.2⟩⟩

omit [ClockOK] in
lemma deep_near (o : Showing n l (t+8)) : NearTime t l :=
  (near_eight o.ok).trans o.right.symm

end

section
variable [Drum] [Act1]

lemma replica_of_solve (hx : InCh x) (nt : NearTime (x 0) r) (le : Ev (r ≤ x 0))
    (hg : WaveWindow (x 0) g)
    (van : ∀ y : Hy (V 4), InCh y → NearTime (x 0) (y 0) →
      Ev (y 0 ≤ r → g y = 0))
    (eq : ∀ y : Hy (V 4), InCh y → NearTime (x 0) (y 0) →
      Ev (x 0 ≤ y 0 + (wait+1)*L) → Ev (g y = f y)) :
    Replica n x f (w n r g) := by
  obtain ⟨_,sd,hg⟩ := hg
  refine ⟨r,nt,fun l o gap => ?_⟩
  have near (y : Hy (V 4)) (hy : InHall l (x 0 + 8) y) :=
    (deep_near o).trans (o.near hy.halo)
  have zero (y : Hy (V 4)) (hy : InHall l (x 0 + 8) y) (e : Ev (y 0 ≤ r)) :=
    ev_imp.mp (van y (o.inCh hy) (near y hy)) e
  have src := toSource hg o (deep_near o) (fun y hy =>
    ev_imp.mpr fun e => zero y hy ((e.and gap).mono fun h => h.1.trans h.2.1))
  refine ⟨_,_,sd,src,fun _ hy => eq _ (o.inCh hy) (near _ hy), fun y m => ?_⟩
  have plt : Ev (x 0 ≤ x 0 + 8) := .of_forall (le_add_of_nonneg_right (by norm_num))
  have h : InHall r (x 0 + 8) x :=
    ⟨hx.inner,.of_mem (ev_and.mpr ⟨le,plt⟩)⟩
  exact w_shrink o (((gap.and le).and plt).mono fun j =>
    ⟨j.1.1.1,j.1.2.trans j.2⟩) src.src zero (hall_mic h m)
    ((mic_time m).mono fun j => by linarith only [j.2])

lemma replica_retarded (hx : InCh x) (nt : NearTime (x 0) r) (le : Ev (r ≤ x 0))
    (hf : WaveWindow (x 0) f)
    (van : ∀ y : Hy (V 4), InCh y → NearTime (x 0) (y 0) → Ev (y 0 ≤ r → f y = 0)) :
    Replica n x f (w n r f) :=
  replica_of_solve hx nt le hf van (fun _ _ _ _ => .of_forall rfl)

end

variable [Gait] [Graphite] [Act3]

lemma replica_anchor [Drum] [Act1] (hx : InCh x) (hf : WaveWindow (x 0) f)
    (m : Mic 0 x y) : Replica n x f (anchor (y 0) n f) := by
  obtain ⟨_,sd,h⟩ := hf
  have hy := (hx.mic m).alive
  refine replica_of_solve hx ((NearTime.of_mic hx.ok m.time).trans (start_near hy))
    ?_ ⟨_,sd,cut_window h⟩
    (fun _ _ _ => .of_forall fun le => cut_vanish _ (by linarith only [le]))
    (fun z _ _ le => cut_eq ?_)
  · exact ((start_margin hy).and (mic_time m)).mono fun j => by
      linarith only [j.1,j.2.2]
  · filter_upwards [start_far hy, mic_time m, L_big hx.ok, le] with _ far tm big le
    linarith only [far,tm.2,big,le]

variable [Drum] [Act1]

lemma replica_lin [DrumOK] [CbLow] (hx : InCh x)
    (hf : WaveWindow (x 0) f) : Replica n x (linWave n f) f := by
  obtain ⟨_,sd,h⟩ := hf
  refine ⟨_,start_near hx.alive,fun l o gap => ?_⟩
  have cut_far : Ev (l+(wait+4)*L ≤ x 0) :=
    ((start_far hx.alive).and gap).mono fun j => by linarith only [j.1,j.2.1]
  have src := cut_source h o (deep_near o)
  have := hx.ok.fact
  refine ⟨_,_,sd.map (· - 2),src.lin o,fun y _ le => ?_, fun y m => ?_⟩
  · have germ : Ev (cut l f =ᶠ[𝓝 y] f) := by
      refine Mic.eventuallyEq (p := 0) fun z m => cut_eq ?_
      filter_upwards [mic_time m,le,cut_far,L_big hx.ok] with _ tm le far big
      linarith only [tm.1,le,far,big]
    exact germ.mono (slate_congr _)
  · have eq : Ev (cut l f y = f y) := by
      refine cut_eq ?_
      filter_upwards [mic_time m,gap,start_margin hx.alive] with _ tm gap mag
      linarith only [tm.1,gap.1,mag]
    exact ((w_linWave o src.src ((row hx gap.right).inHall m)).and eq).mono
      fun j => j.1.trans j.2

lemma Replica.reg (rep : Replica n x f g) (vn : ValidN n) (hx : InCh x) :
    MicTyped 0 1 g x ∧ Shiny 0 x g := by
  obtain ⟨_,nt,rep⟩ := rep
  obtain ⟨l,o,gap⟩ := deep_show vn hx.alive nt
  obtain ⟨Y,_,sd,h,_,eq⟩ := rep l o gap
  have := hx.ok.fact
  have germ (y : Hy (V 4)) (m : Mic 0 x y) : Ev (g =ᶠ[𝓝 y] w n l Y) :=
    Mic.eventuallyEq (fun _ k => (eq _ (m.trans k)).mono Eq.symm)
  have rx := row hx gap.right
  obtain ⟨_,sa,t⟩ := cost_w o h.src h.cost (.const _) (.of_forall (by norm_num)) sd
  exact ⟨⟨_,sa,fun _ m => (t (rx.inHall m)).congr (germ _ m)⟩,fun _ m =>
    ((src_cd (src_w o h.src) (rx.inHall m)).and (germ _ m)).mono fun j =>
      j.1.congr_of_eventuallyEq j.2⟩

variable [ThinAPI] [NeumannAPI]

lemma remote (o : Showing n l r) (rx : Row l r b.x)
    (fr : Freq b.k u) (hi : Ev (Param.b / 4 ≤ u)) (test : ThinTest b X)
    (sd : Std YY d) (h : Source l r d f)
    (van : ∀ y : Hy (V 4), InHall l r y →
      Ev (b.time ≤ y 0 + wait*L) → Ev (f y = 0)) :
    ‖pair X (w n l f)‖ ≺[powb] 1 := by
  have := o.ok.fact
  intro nn
  have tenth : Ev (Param.b / 10 ≤ u) :=
    (ev_and.mpr ⟨show Ev (Param.b / 10 ≤ Param.b / 4) by upar,hi⟩).mono fun j => j.1.trans j.2
  have lt : Ev (thinWidth < u) :=
    (ev_and.mpr ⟨show Ev (thinWidth < Param.b / 4) by upar,hi⟩).mono
      fun j => j.1.trans_le j.2
  have focused : Focused thinWidth u b X :=
    ⟨thin.std, thin.pos, lt.mono Or.inr, fr,test.boxTest⟩
  have sp : Freq (sp b.k) u := by
    obtain ⟨_,sa,t⟩ := cost_w o h.src h.cost (.const _) (.of_forall (by norm_num)) sd
    refine NeumannAPI.spatial o.valid rx.chamber fr test thin.std
      (ev_and.mpr ⟨.of_forall le_rfl,lt⟩) sa (fun y m => ?_) nn
    refine ⟨src_cd (src_w o h.src) (rx.inHall m), (t (rx.inHall m)).val,
      Typed.zero.congr (Mic.eventuallyEq (p := thinWidth) fun z j => ?_)⟩
    have hz := rx.inHall (m.trans j)
    have e : Ev (b.x 0 ≤ z 0 + wait*L) := by
      filter_upwards [mic_time (m.trans j), wait_ge, L_big o.ok] with _ tm pos big
      have v : (1:ℝ)*20 ≤ wait*L := by gcongr
      linarith only [tm.1,v]
    exact ((linWave_w o h.src hz).and (van _ hz e)).mono fun v => v.1.trans v.2
  have high : FocusedHigh thinWidth u b X := ⟨focused,tenth,sp⟩
  refine remote_w o h.src (fun _ hy => (h.cost hy).mono_p (.of_forall (by norm_num)))
    sd high hi rx.chamber rx.time (fun y hy ne => ?_) nn
  have lt := ev_not.mpr (fun e => ev_not.mp ne (van _ hy e))
  exact lt.mono le_of_not_ge

lemma replicas (h : Replica n x f g) (j : Replica n x f g') (vn : ValidN n)
    (hx : InCh x) (m : Mic 0 x b.x)
    (fr : Freq b.k u) (hi : Ev (Param.b / 4 ≤ u)) (test : ThinTest b X) :
    ‖pair X (g - g')‖ ≺[powb] 1 := by
  obtain ⟨_,nt,h⟩ := h
  obtain ⟨_,nt',j⟩ := j
  obtain ⟨_,early,le⟩ := deeper nt nt'
  obtain ⟨l,o,gap⟩ := deep_show vn hx.alive early
  obtain ⟨Y,_,sd,hY,fY,gY⟩ := h l o ((le.and gap).mono fun v =>
    ⟨v.2.1.trans v.1.1,v.2.2⟩)
  obtain ⟨Z,_,sa,hZ,fZ,gZ⟩ := j l o ((le.and gap).mono fun v =>
    ⟨v.2.1.trans v.1.2,v.2.2⟩)
  have eq : Ev (pair X (g - g') = pair X (w n l (Y-Z))) := by
    refine pair_eq_of_eq (Bent.supp test) fun y k => ?_
    filter_upwards [gY y (m.trans k.zero),gZ y (m.trans k.zero)] with _ y z
    rw [map_sub, Pi.sub_apply, Pi.sub_apply,y,z]
  have := hx.ok.fact
  have rx : Row l (x 0+8) b.x := by
    refine ⟨hx.mic m, ?_⟩
    filter_upwards [mic_time m,gap.right] with _ tm g
    constructor <;> linarith only [g,tm.1,tm.2]
  have v : ‖pair X (w n l (Y-Z))‖ ≺[powb] 1 := by
    refine remote o rx fr hi test (sd.map₂ sa min)
      ((hY.mono (.of_forall (min_le_left ..))).minus
        (hZ.mono (.of_forall (min_le_right ..)))) ?_
    intro y hy late
    change Ev (b.x 0 ≤ _) at late
    have late' : Ev (x 0 ≤ y 0 + (wait+1)*L) := by
      filter_upwards [mic_time m, late,L_big hx.ok] with _ tm le big
      linarith only [tm.1,le,big]
    exact ((fY _ hy late').and (fZ _ hy late')).mono
      fun v => sub_eq_zero.mpr (v.1.trans v.2.symm)
  have eq' := eq.mono (congrArg norm)
  ugrow [eq',v]

end

/-! ## High comparison on thin tests -/

lemma feed_minus [Fact Scale.Ok] (h : MicTyped p 1 f x) (g' : MicTyped p 1 g x) :
    MicTyped p 1 (f-g) x := by
  obtain ⟨_,sd,h⟩ := h
  obtain ⟨_,sa,t⟩ := g'
  exact ⟨_,sd.map₂ sa min, fun y m =>
    ((h y m).mono_cost (.of_forall (min_le_left ..))).sub
      ((t y m).mono_cost (.of_forall (min_le_right ..)))⟩

lemma feed_any (h : MicTyped 0 1 f x) (m : Mic 0 x y) :
    MicTyped p 1 f y := by
  obtain ⟨_,sd,h⟩ := h
  exact ⟨_,sd, fun _ k => h _ (m.trans k.zero)⟩

omit [Scale] in
lemma thin_lt (hi : Ev (Param.b / 4 ≤ u)) : Ev (thinWidth < u) :=
  (ev_and.mpr ⟨show Ev (thinWidth < Param.b / 4) by upar,hi⟩).mono
    fun j => j.1.trans_le j.2

lemma freq_thin (ok : Scale.Ok) (fr : Freq b.k u)
    (hi : Ev (Param.b / 4 ≤ u)) (h : Aligned thinWidth 0 b 0 c) :
    Freq c.k u := by
  have := ok.fact
  refine fr.perturb_of_bound ok thin.std (thin_lt hi) ?_
  simpa only [Bend.grad_phase, Bend.shift_zero_left, add_zero] using! h.close

omit [Scale] in
lemma floor_std : Std YY (Param.b/4) := by show_std []

section
variable [Clock] [ClockOK]

lemma threshold (hx : InCh b.x) (fr : Freq b.k u)
    (sd : Std YY d) (hi : Ev (d < u)) (pos : Ev (0 < u)) :
    Ev (hc b.time ^ (-d) ≤ b.freq) := by
  have gap := (hx.ok.rpow_lt_rpow (sd.map (-·)) (fr.std.map (-·))).mpr
    (hi.mono neg_lt_neg)
  have cmp : hc b.time ^ (-d) ≲[sub] hh ^ (-d) :=
    (hx.alive.same_rpow (sd.map (-·))).1.mono level_le_sub
  unfold Beam.freq
  ugrow [cmp,gap,fr.same_norm hx.ok pos]

lemma threshold_le (hx : InCh b.x) (fr : Freq b.k u)
    (sd : Std YY d) (hi : Ev (hc b.time ^ (-d) ≤ b.freq)) :
    Ev (d ≤ u) := by
  have cmp : hh ^ (-d) ≲[sub] hc b.time ^ (-d) :=
    (hx.alive.same_rpow (sd.map (-·))).2.mono level_le_sub
  unfold Beam.freq at hi
  exact fr.ge hx.ok sd (by ugrow [cmp,hi,hc_pos b.time])

lemma kept (hx : InCh b.x) (fr : Freq b.k u) (hi : Ev (Param.b/4 < u)) :
    Ev (keep b) :=
  threshold hx fr floor_std hi
    ((thin.pos.and (thin_lt (hi.mono le_of_lt))).mono fun j => j.1.trans j.2)

variable [Green] [Latency] [Volume] [Drum] [Gait] [Graphite]
variable [DrumOK] [CbLow] [Act1] [Act2] [Act3]
variable [FocusTheory] [ThinAPI] [NeumannAPI]

/-- No thin pairing at high frequency in the microscopic
neighborhood; implies absence of high-frequency detections, also
for the narrower-curvature-chart tests in their high regime. -/
structure Clear (x : Hy (V 4)) (f : Hy CFld) : Prop where
  chamber : InCh x
  feed : MicTyped 0 1 f x
  thinPair {b : Hy Beam} {X : Hy CFld} {u : Hy ℝ} :
    Mic 0 x b.x → Freq b.k u → Ev (Param.b/4 < u) → ThinTest b X →
      ‖pair X f‖ ≺[powb] 1

lemma raw_clear (vn : ValidN n) (hx : InCh x) (hf : WaveWindow (x 0) f)
    (rep : Replica n x f g) :
    Clear x (raw n f - g) := by
  have := hx.ok.fact
  have feed := (rep.reg vn hx).1
  refine ⟨hx,feed_minus ((raw_law.waveWindow vn hf).micTyped hx) feed,?_⟩
  intro b X u m fr hi test nn
  obtain ⟨_,sd,pay⟩ := cost_exists hx.ok nn
  obtain ⟨c,Y,e,value⟩ := mismatch (m := thin) (hx.mic m) test sd
    (feed_any feed m) (F := field n f)
    (fun c j =>
      let k := m.trans j.zero
      feed_minus
        (field_feed vn (hx.mic k) (hf.near (.of_mic hx.ok k.time)))
        (feed_any feed k)) pay
  have mc := m.trans e.near.1.zero
  have hi' := hi.mono le_of_lt
  have fc := freq_thin hx.ok fr hi' e.near
  apply replicas (replica_anchor hx hf mc) rep vn hx mc fc hi' e.test
  refine (pay_nn hx.ok (sd.map (· + 20)) value).trans (.of_ev_eq ?_)
  exact (kept e.center fc hi).mono fun h => by rw [field_yes h]; rfl

end

lemma to_thin [FocusTheory] [ThinAPI] (ok : Scale.Ok) (sd : Std YY d)
    (h : MicTyped 0 1 f x) (found : Found 0 f x k d) :
    ∃ (y : Hy (V 4)) (X : Hy CFld), Mic 0 x y ∧ ThinTest ⟨y,k⟩ X ∧
      hh ^ (d+2) ≲[sub] ‖pair X f‖ := by
  obtain ⟨y,m,j⟩ := found.finer ok (.const _) (.of_forall le_rfl) thin.std thin.nn h.cont
  have j : Found thinWidth f y k (d+2) := j.mono ok (thin.third.mono fun e => by
    change d + (4:ℝ)*(thin.width - 0) ≤ d+2; linarith only [e])
  have g := (feed_any (p := thinWidth) h m).mod ok
  obtain ⟨X,test,pay⟩ := (ThinAPI.found_iff (b := ⟨y,k⟩) ok (sd.map (· + 2))
    (fun _ v => ⟨g.1 _ v, g.2 _ v⟩)).mp j
  exact ⟨y,X,m,test,pay⟩

section
variable [Clock] [FocusTheory] [ThinAPI]

lemma Clear.not_found (h : Clear x f) (m : Mic 0 x y) (sd : Std YY d)
    (fr : Freq k u) (hi : Ev (Param.b/4 < u)) :
    ¬Found 0 f y k d := by
  intro found
  have ok := h.chamber.ok
  obtain ⟨z,_,j,test,pay⟩ := to_thin ok sd (feed_any h.feed m) found
  exact h.thinPair (b := ⟨z,k⟩) (m.trans j) fr hi test (pay_nn ok (sd.map (· + 2)) pay)

variable [ClockOK] [Drum] [NarrowAPI]

lemma Clear.not_narrow (h : Clear x f) (m : Mic 0 x b.x) (sd : Std YY d)
    (fr : Freq b.k u) (hi : Ev (1/3 < u)) (le : Ev (u ≤ 1)) :
    ¬Narrow f b d := by
  intro narrow
  have hx := h.chamber.mic m
  obtain ⟨_,gap,found⟩ := narrow.found hx sd fr le (.const 0) (.of_forall (by norm_num))
    ((feed_any h.feed m).mod hx.ok)
  have low : Ev (Param.b/4 ≤ 1/3) := by upar
  exact h.not_found m (sd.map (· + 4)) (fr.box_perturb hx.ok hi gap)
    ((low.and hi).mono fun j => j.1.trans_lt j.2) found

lemma Clear.narrow_pair (h : Clear x f) (m : Mic 0 x b.x)
    (fr : Freq b.k u) (hi : Ev (1/3 < u)) (le : Ev (u ≤ 1))
    (test : NarrowTest b X) : ‖pair X f‖ ≺[powb] 1 := by
  intro nn
  have hx := h.chamber.mic m
  obtain ⟨_,sd,pay⟩ := cost_exists hx.ok nn
  exact h.not_narrow m sd fr hi le
    ((narrow_iff_pair hx sd ((feed_any h.feed m).mod hx.ok)).mpr ⟨X,test,pay⟩)

end

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

lemma RateBent.formal_adj [Fact Scale.Ok] {γ : Hy Bend} {c : Hy Coeff}
    (h : RateBent γ p b 0 X) (v : VelRate γ p b r) (hc : Rate p b.x 0 c) :
    RateBent γ p b (-(r+r)) (formalAdj c X) := by
  have j : RateBent γ p b (0-r-r) (principalAdj c X) :=
    sum fun i => sum fun j => ((h.base (hc.aCoeff i j)).pd v i).pd v j
  have low : Ev (0-r-r ≤ 0-r) :=
    (v.pos.and v.le).mono fun j => sub_le_self _ (j.1.trans j.2)
  exact ((j.add ((h.lower_adj v hc).mono low)).neg).mono (.of_forall (by intro; linarith))

omit [Scale] in
lemma pair_scale (X f : CFld) (z : ℝ) :
    ‖pair (z • X) f‖ = ‖z‖ * ‖pair X f‖ := by
  rw [norm_pair_comm, LinearMap.map_smul_of_tower, norm_smul, norm_pair_comm]

variable [Clock] [Drum] [ClockOK] [DrumOK] [CbLow]

lemma Clear.wave (h : Clear x g) (vn : ValidN n) (cd : Shiny 0 x g) :
    Clear x (linWave n g) := by
  have := h.chamber.ok.fact
  obtain ⟨_,sd,j⟩ := h.feed
  refine ⟨h.chamber,⟨_,sd.map (· - 2),
    fun _ m => typed_lin vn (h.chamber.mic m) (j _ m)⟩,?_⟩
  intro b X u m fr hi test
  have v : VelRate 0 thinWidth b u :=
    .of_bound lim_zero fr.bound thin.nn
      ((thin_lt (hi.mono le_of_lt)).mono le_of_lt)
  have t := RateBent.of_bent test
  have c := lc_rate (p := thinWidth) vn (h.chamber.mic m) (by upar)
  have tiny := h.thinPair m fr hi (t.formal_adj v c).normalize
  simp only [pair_scale] at tiny
  have eq : Ev (‖pair X (linWave n g)‖ = ‖pair (formalAdj (lc n) X) g‖) :=
    (adjoint c t.disk (fun _ k => cd _ (m.trans k.zero))).mono (congrArg norm)
  ugrow [eq,tiny,h.chamber.ok.powb_rpow (fr.std.map (fun r => r+r))]

variable [Green] [Latency] [Volume] [Gait] [Graphite]
variable [Act1] [Act2] [Act3]
variable [FocusTheory] [ThinAPI] [NeumannAPI]

lemma clear_lin (vn : ValidN n) (hf : WaveWindow (x 0) f) (hx : InCh x) :
    Clear x (raw n (linWave n f) - f) :=
  raw_clear vn hx (wave_lin vn hf) (replica_lin hx hf)

lemma clear_retarded (vn : ValidN n) (hf : WaveWindow (x 0) f)
    (hx : InCh x) (nt : NearTime (x 0) l)
    (van : ∀ y : Hy (V 4), InCh y → NearTime (x 0) (y 0) → Ev (y 0 ≤ l → f y = 0))
    (le : Ev (l ≤ x 0)) :
    Clear x (raw n f - w n l f) :=
  raw_clear vn hx hf (replica_retarded hx nt le hf van)

lemma clear_anchor (vn : ValidN n) (hf : WaveWindow (x 0) f) (hx : InCh x) :
    Clear x (raw n f - anchor (x 0) n f) :=
  raw_clear vn hx hf (replica_anchor hx hf (.refl _))

lemma lin_raw (vn : ValidN n) (hf : WaveWindow (x 0) f) (hx : InCh x)
    (fr : Freq k u) (hi : Ev (Param.b/4 < u)) (sd : Std YY d) :
    ¬Found 0 (linWave n (raw n f) - f) x k d := by
  have h := clear_anchor vn hf hx
  obtain ⟨_,_,wf⟩ := hf
  have o := start_show vn hx.alive
  have src := (cut_source wf o (start_near hx.alive)).src
  have cd : Shiny 0 x (anchor (x 0) n f) :=
    fun _ m => src_cd (src_w o src) ((start_row hx).inHall m)
  have j := h.wave vn (fun _ m => (cd _ m).mono fun c =>
    (raw_cd ..).contDiffAt.sub c)
  intro found
  apply j.not_found (.refl x) sd fr hi
  refine found.congr (fun y m => ?_)
  have eq : Ev (linWave n (anchor (x 0) n f) y = f y) := by
    have le : Ev (start (x 0) + 5 ≤ y 0) :=
      ((start_margin hx.alive).and (mic_time m)).mono fun v => by
        linarith only [v.1,v.2.1]
    exact ((linWave_w o src ((start_row hx).inHall m)).and (cut_eq le)).mono
      fun v => v.1.trans v.2
  filter_upwards [eq,cd y m] with _ eq cd
  rw [Pi.sub_apply, ← eq]
  exact (slate_sub (lc n) (raw_cd n f).contDiffAt cd).symm

omit [NeumannAPI] in
lemma raw_thin (vn : ValidN n) (hf : WaveWindow (x 0) f) (hx : InCh x)
    (sd : Std YY d) (fr : Freq k u) (found : Found 0 (raw n f) x k d) :
    Ev (Param.b/4 ≤ u) ∧
    ∃ (b : Hy Beam) (X : Hy CFld), Mic 0 x b.x ∧ Freq b.k u ∧ thin.Test b X ∧
      hh ^ (d+2+20) ≲[sub] ‖pair X (anchor b.time n f)‖ := by
  have := hx.ok.fact
  obtain ⟨y,Y,m,test,pay⟩ :=
    to_thin hx.ok sd ((raw_law.waveWindow vn hf).micTyped hx) found
  obtain ⟨b,X,e,p⟩ := hear (m := thin) (b := ⟨y,k⟩) (F := field n f)
    (hx.mic m) test (sd.map (· + 2))
    (fun _ j => let a := m.trans j.zero
                field_feed vn (hx.mic a) (hf.near (.of_mic hx.ok a.time))) pay
  have keep' : Ev (keep b) := by
    have pos : Ev (0 < ‖pair X (field n f b)‖) := by ugrow [p,hx.ok.pos]
    filter_upwards [pos] with _ pos
    by_contra h
    rw [field_no h, map_zero, norm_zero] at pos
    exact lt_irrefl _ pos
  obtain ⟨a,fa⟩ := Freq.exists (k := b.k) hx.ok
    ((e.band.mono sub_le_powb).trans (by
      simpa only [Real.rpow_neg_one] using (hx.ok.powb_rpow (.const (-1))).1))
  have high := threshold_le e.center fa floor_std keep'
  have fy := freq_thin hx.ok fa high e.near.symm
  have fb : Freq b.k u := fa.congr (fy.unique hx.ok fr)
  exact ⟨threshold_le e.center fb floor_std keep',
    b,X,m.trans e.near.1.zero,fb,e.test,
    p.trans (.of_ev_eq (keep'.mono fun h => by rw [field_yes h]))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Packet
