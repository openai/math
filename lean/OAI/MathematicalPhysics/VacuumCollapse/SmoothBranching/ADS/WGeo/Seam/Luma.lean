module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam.Vertex

/-!
# The sheet gauge

After vertex normalization, straighten the marked cuts by moving
each empty characteristic label separately in the polar chart.
One adjustment near the wall: for the outgoing and ingoing sheets
we have two proposals for the time shift at the wall, agreeing
**only to high order in the small parameter in our active range**.
Thus for one direction use near the wall the correction from the other
direction via mirroring. This preserves regularity on the double.
This file only makes the map (`Lit.align_change`). The estimate of
the defects after this adjustment (and putting the metric into exact
alignment via projection) comes later.

See ADS optical alignment and the Y setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter _root_.Matrix Ultra DiskChart
open scoped Real Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ray
open Yard (time flip)

/-- True delay (in the doubled metric; orientation `s` refers to travel in time). -/
def lag (g : Rep) (s : Sense) (q : S3) (j : ℤ) (y : S3) :=
  arrival (doubled g) s (time j) q y - (time j + s.val * arc q y)

section
open Ultra.Extensions
open scoped Ultra.Auction

variable [Request] [Design] [Scene]

/-- Pass to uniform bounds over an internal set. -/
lemma pin {X : Type} [Nonempty X] (p : Hy (X → Prop)) (f : Hy (X → ℝ)) {a : Hy ℝ}
    (h : ∀ x : Hy X, Ev (p x) → f x ≲[coin] a) :
    ∃ b : Hy ℝ, b ≲[coin] a ∧ Ev (0 ≤ b) ∧ Ev (∀ x, p x → f x ≤ b) := by
  obtain ⟨C,hC,hp,e⟩ := coin.uniform p f (fun _ => a) h
  exact ⟨C * |a|, by aprice [coin.bound_one.mpr hC],
    hp.mono (fun h => mul_nonneg h.le (abs_nonneg _)),
    e.mono fun e x hx => (le_abs_self _).trans (e x hx)⟩

section

variable [DoubleTheory] [CutTheory] [Sparse]
variable {g : Hy Rep} {q y : Hy S3}

lemma Ready.stable (hg : Ready g) {f : Hy Rep} (hf : Ready f) (t u : Hy ℝ)
    {a : Hy ℝ} (ha : ∀ x : Hy (V 4), Ev (|x 0 - t| ≤ 2.6 ∧ 0 ≤ defZ x) →
      ‖f (x + tx u 0) - g x‖ ≲[coin] a)
    (s : Sense) (hy : Ev (arc q y ≤ 2.3)) :
    arrival (doubled f) s (t+u) q y - (arrival (doubled g) s t q y + u) ≲[coin] a := by
  obtain ⟨δ,d,-,e⟩ := pin (fun x : V 4 => |x 0 - t| ≤ 2.6 ∧ 0 ≤ defZ x)
    (fun x => ‖f (x + tx u 0) - g x‖) ha
  obtain ⟨ρ,C,h⟩ := CutTheory.radius
  obtain ⟨K,b⟩ := DoubleTheory.bounds 0
  have hd : C * (K * δ) ≲[coin] a := by aprice [d]
  refine .trans (.of_abs_le ?_) hd
  filter_upwards [hg.mild h.pos,hf.mild h.pos,e,hy] with i hg hf e hy
  rw [abs_sub_comm]
  refine (h.stable u hg hf ?_ s hy).trans (le_abs_self _)
  intro v hv z
  rw [show (v+u,z) = ESU.shift u (v,z) from rfl, doubled_shift,
    norm_sub_rev, ← Pi.sub_apply, ← doubled_sub]
  refine (b.norm ..).trans (mul_le_mul_of_nonneg_left ?_ b.pos.le)
  exact e _ ⟨by rw [foldDisk_time]; exact hv, tube_iff.mp (foldDisk_mem _)⟩

lemma Ready.lag_delta (hg : Ready g) (s : Sense) (j : Hy ℤ)
    (hy : Ev (arc q y ≤ 2.3)) {r : ℝ} (hr : r ∈ Ioo 0 1.4) :
    lag g s q (j+2) y - lag g s q j y ≲[coin] M ^ r := by
  refine .trans (.of_ev_eq ?_) (hg.stable hg (time j) (2*π) ?_ s hy)
  · exact .of_forall (by
      intro; rw [lag,lag,time_add,show time 2 = 2*π by simp [time]]; ring)
  · intro x _
    simpa only [beat_bg] using! (hg.light.echo x hr).val

end

/-! ## Extending delay from the north -/

open Seeley

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev page (E : Type) := (univ : Set E) ×ˢ Ici (0:ℝ)

lemma extend_est [Theory] (k : ℕ) (f : Hy (E × ℝ → ℝ)) (x : Hy (E × ℝ)) {a : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ touch x.2) →
      Ev (ContDiffWithinAt ℝ k f (page E) (x.1,t)) ∧
      jnormWithin k f (page E) (x.1,t) ≲[coin] a) :
    jnorm k (extend f) x ≲[coin] a := by
  have hc : Ev (∀ t ∈ touch x.2, ContDiffWithinAt ℝ k f (page E) (x.1,t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).1
  obtain ⟨b,hb,b0,e⟩ := pin (fun t => t ∈ touch x.2)
    (fun t => jnormWithin k f (page E) (x.1,t)) (fun t ht => (h t ht).2)
  have hb' : cost k * b ≲[coin] a := by aprice [hb]
  refine .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) hb'
  filter_upwards [hc,b0,e] with i hc b0 e using jnorm_extend_le hc b0 e

structure Ink (f : Hy (ℤ → E × ℝ → ℝ)) (x : Hy (E × ℝ)) : Prop where
  cd (j : Hy ℤ) : Ev (ContDiffWithinAt ℝ ∞ (f j) (page E) x)
  size (j : Hy ℤ) (k : ℕ) : jnormWithin k (f j) (page E) x ≲[coin] √M
  delta (j : Hy ℤ) {r : ℝ} (hr : r ∈ Ioo 0 1.4) : f (j+2) x - f j x ≲[coin] M ^ r

lemma seeley [Theory] [Sparse] {f : Hy (ℤ → E × ℝ → ℝ)} {p : E × ℝ}
    (h : ∀ x : Hy (E × ℝ), Near (𝓝 p) x →
      ∀ t : Hy ℝ, Ev (t ∈ touch x.2) → Ink f (x.1,t)) :
    Says p (fun _ => 0) (fun j => extend (f j)) := by
  refine .zero fun j x hx => ?_
  have hc : Ev (∀ t ∈ touch x.2, ContDiffWithinAt ℝ ∞ (f j) (page E) (x.1,t)) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h x hx t ht).cd j
  have hd : Ev (ContDiffAt ℝ ∞ (extend (f j)) x) := hc.mono (fun hc => contDiffAt_extend le_rfl hc)
  refine ⟨hd, fun k => ?_, fun r hr => ?_⟩
  · have hk : (k:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ⟨hd.mono (fun h => h.of_le hk), extend_est k _ _ fun t ht =>
      let b := h x hx t ht
      ⟨(b.cd j).mono (fun h => h.of_le hk),b.size j k⟩⟩
  · simp only [← extend_sub, ← jnorm_zero]
    refine extend_est 0 _ _ fun t ht => ?_
    have b := h x hx t ht
    refine ⟨((b.cd _).and (b.cd j)).mono fun h => (h.1.sub h.2).of_le (by simp),?_⟩
    simp only [jnormWithin_zero,Real.norm_eq_abs]
    aprice [b.delta j hr]

end

section
omit [Request] [Design] [Scene]

def tip (x : V 3 × ℝ) : S3 := S3.exp ((π/2-x.2) • dir x.1)

def seat (v : V 3) : V 3 × ℝ := (v,π/2 - rad v)

lemma tip_seat (v : V 3) : tip (seat v) = S3.exp v := by
  simp only [tip,seat,sub_sub_cancel, rad_smul_dir]

def sampleLag (g : Rep) (s : Sense) (q : S3) (j : ℤ) (x : V 3 × ℝ) :=
  lag g s q j (tip x)

def layer (g : Rep) (s : Sense) (q : S3) (j : ℤ) (v : V 3) :=
  extend (sampleLag g s q j) (seat v)

variable {p : V 3 × ℝ} {v : V 3}

lemma exp_cd : ContDiff ℝ ∞ (fun v => (S3.exp v).1) :=
  cm_flat_iff.mp (sph.cm_incl.comp S3.cd_exp)

lemma tip_cd (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ (fun x => (tip x).1) p :=
  exp_cd.contDiffAt.comp _ ((contDiffAt_const.sub contDiffAt_snd).smul
    ((contDiffAt_dir hp).comp p contDiffAt_fst))

lemma seat_cd (hv : v ≠ 0) : ContDiffAt ℝ ∞ seat v :=
  contDiffAt_id.prodMk (contDiffAt_const.sub (contDiffAt_rad hv))

lemma tip_chi (hp : p.1 ≠ 0) (ht : p.2 ∈ Icc 0 (π/2)) :
    S3.chi (tip p) = π/2 - p.2 := by
  have e : rad ((π/2-p.2) • dir p.1) = π/2 - p.2 := by
    rw [rad_smul,rad_dir hp,mul_one,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (S3.chi_exp (e.trans_le (by rarith [ht.1,Real.pi_pos]))).trans e

lemma layer_on (g : Rep) (s : Sense) (q : S3) (j : ℤ) (hv : rad v ≤ π/2) :
    layer g s q j v = lag g s q j (S3.exp v) := by
  rw [layer,extend_nonneg (by exact sub_nonneg.mpr hv),sampleLag,tip_seat]

def select (q : S3) (x : V 3 × ℝ) : CutArgs := (0,q.1,(tip x).1)
def launch (j : ℤ) : CutArgs := (time j,0,0)

lemma reset (q : S3) (j : ℤ) (x : V 3 × ℝ) :
    launch j + select q x = (time j,q.1,(tip x).1) := by simp [launch,select]

lemma select_cd (hp : p.1 ≠ 0) (q : S3) : ContDiffAt ℝ ∞ (select q) p :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk (tip_cd hp))

lemma sample_eq (g : Rep) (s : Sense) (q : S3) (j : ℤ) (x : V 3 × ℝ) :
    sampleLag g s q j x =
    liftError (doubled g) s (launch j + select q x) := by
  simp [sampleLag,reset,liftError,liftArrival,lag]

lemma sample_germ {g : Rep} {s : Sense} {q : S3} {j : ℤ} {k : ℕ} {E : ℝ}
    (h : CutGerm (liftError (doubled g) s) (time j,q.1,(tip p).1) k E)
    (hp : p.1 ≠ 0) (ht : p.2 ∈ Ico 0 (π/2)) :
    ContDiffWithinAt ℝ ∞ (sampleLag g s q j) (page _) p ∧
    jnormWithin k (sampleLag g s q j) (page _) p ≤
      (k.factorial : ℝ) * E * max 1 (jnorm k (select q) p) ^ k := by
  rw [← reset] at h
  obtain ⟨F,hF,hg⟩ := h.extension .pos
  have hs := select_cd hp q
  let f (z : CutArgs) := F (launch j + z)
  have e : sampleLag g s q j =ᶠ[𝓝[page _] p] f ∘ select q := by
    have hg' := (continuousAt_const.add hs.continuousAt).continuousWithinAt
      (s := page _) |>.eventually hg
    filter_upwards [hg', self_mem_nhdsWithin,
      continuousAt_snd.continuousWithinAt.eventually (ge_mem_nhds ht.2),
      (continuousAt_fst.eventually_ne hp).filter_mono nhdsWithin_le_nhds]
        with x hg hx hx' h₀
    rw [sample_eq]; apply hg.2
    rw [Pi.add_apply,reset,Sense.val,one_mul]
    apply chi_north.mp
    rw [tip_chi h₀ ⟨hx.2,hx'⟩]
    exact sub_le_self _ hx.2
  have hf : ContDiffAt ℝ ∞ f (select q p) :=
    hg.self_of_nhds.1.comp _ (contDiffAt_const.add contDiffAt_id)
  have hc := hf.comp p hs
  have hm : p ∈ page _ := ⟨trivial,ht.1⟩
  refine ⟨hc.contDiffWithinAt.congr_of_eventuallyEq_of_mem e hm, ?_⟩
  have hu : UniqueDiffOn ℝ (page (V 3)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have l : (k:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [jnormWithin_congr e hm, jnormWithin_eq_jnorm hu hm (hc.of_le l)]
  refine (jnorm_comp (hf.of_le l) (hs.of_le l)).trans ?_
  unfold f
  rw [jnorm_comp_add_left]
  gcongr

end

variable [Sparse] [DoubleTheory] [CutTheory]

abbrev detections : Set ℝ := Icc 0.1 2.3

lemma Ready.germs {g : Hy Rep} (hg : Ready g) (k : ℕ) :
    ∃ E : Hy ℝ, E ≲[coin] √M ∧ Ev (∀ t s q y, 0.1 ≤ |S3.z q| → arc q y ∈ detections →
      CutGerm (liftError (doubled g) s) (t,q.1,y.1) k E) := by
  obtain ⟨ρ,C,hρ,_,h⟩ := CutTheory.germ 0.1 (by norm_num) k
  obtain ⟨ε,hε,hd⟩ := hg.bounds (k+4)
  have hl : Ev (ε ≤ ρ) := by price [hε,hρ]
  exact ⟨C*ε,by aprice [hε], (hd.and hl).mono fun r t s q y hp ha =>
    h r.1.1 r.2 r.1.2 s t ha hp⟩

variable {g : Hy Rep}

lemma Ready.ink (hg : Ready g) (s : Sense)
    {q : S3} (hq : 0.1 ≤ |S3.z q|) {x : Hy (V 3 × ℝ)}
    {p : V 3 × ℝ} (hp : p.1 ≠ 0) (hx : Near (𝓝 p) x)
    (ht : Ev (x.2 ∈ Ico 0 (π/2) ∧ arc q (tip x) ∈ detections)) :
    Ink (sampleLag g s q) x := by
  have he := hx.mem (continuousAt_fst.eventually_ne hp)
  have ha (j : Hy ℤ) (k : ℕ) :
      Ev (ContDiffWithinAt ℝ ∞ (sampleLag g s q j) (page _) x) ∧
      jnormWithin k (sampleLag g s q j) (page _) x ≲[coin] √M := by
    obtain ⟨E,hE,h⟩ := hg.germs k
    have hb := ((h.and he).and ht).mono
      (fun [i : UIdx] h => sample_germ (j := j) (h.1.1 _ s _ _ hq h.2.2) h.1.2 h.2.1)
    obtain ⟨hc,hb⟩ := ev_and.mp hb
    have hj := (JetAt.of_near (b := coin) (k := k)
      ((select_cd hp q).of_le (WithTop.coe_le_coe.mpr le_top)) hx).bound
    exact ⟨hc,.trans (.of_le (.of_forall (jnormWithin_nonneg ..)) hb) (by aprice [hE,hj])⟩
  exact ⟨(ha · 0 |>.1), fun j k => (ha j k).2, fun j _ hr =>
    hg.lag_delta s j (ht.mono fun h => h.2.2) hr⟩

lemma Ready.layer_says [Theory] (hg : Ready g)
    {q : S3} (hq : 0.1 ≤ |S3.z q|) (s : Sense) {b : ℝ}
    (hb : 0 < b) (hu : b ≤ 1)
    (ha : ∀ y, S3.chi y ∈ Icc b (π/2) → arc q y ∈ detections)
    {v : V 3} (hv : b < rad v) :
    Says v (fun _ => 0) (layer g s q) := by
  have hn := rad_pos_iff.mp (hb.trans hv)
  refine (seeley (p := seat v) ?_).comp (.fixed ((eventually_ne_nhds hn).mono fun _ => seat_cd))
  intro x hx t ht
  have hx' : Near (𝓝 v) x.1 := hx.map_nhds continuousAt_fst
  have ht' : Ev (t ∈ Icc 0 (π/2-b)) := by
    have hv' : (seat v).2 < π/2-b := sub_lt_sub_left hv _
    filter_upwards [ht,hx.mem (continuousAt_snd.eventually (ge_mem_nhds hv'))] with i ht hu'
    refine ⟨nonneg_of_mem ht, ?_⟩
    rcases le_or_gt 0 x.2 with h|h
    · rw [touch_nonneg h,mem_singleton_iff] at ht
      exact ht.trans_le hu'
    · exact (touch_bounds h ht).2.1.trans (by rarith [Real.pi_gt_three,hu])
  obtain ⟨p,_,hp⟩ := isCompact_Icc.exists_near ht'
  refine hg.ink s hq hn (hx'.prodMk hp) ?_
  filter_upwards [ht',hx'.mem (eventually_ne_nhds hn)] with i ht hx
  have hl := ht.2.trans_lt (sub_lt_self _ hb)
  refine ⟨⟨ht.1,hl⟩, ha _ ?_⟩
  rw [tip_chi (p := (x.1,t)) hx ⟨ht.1,hl.le⟩]
  exact ⟨le_sub_comm.mp ht.2, sub_le_self _ ht.1⟩

end

/-! ### Adjusting the second label at the wall

For negative direction we will use near the wall the lag from
south in positive direction at the **preceding** mark. On the north
side these corrections are literal lag values, or blends of two of
them. Off the north side they are just smooth extensions. -/

def shade (g : Rep) (s : Sense) (q : S3) (j : ℤ) (v : V 3) :=
  (1/2:ℝ) • (layer g s q j v + layer g s q j (-v))

def dimmer (x : ℝ) := 1 - shutter 1.1 1.2 x
def blend (x a b : ℝ) := a + dimmer x • (b - a)

def luma (g : Rep) : Sense → ℤ → V 3 → ℝ
  | .pos => shade g .pos 1
  | .neg => fun j v =>
      blend (rad v) (shade g .neg 1 j v) (shade g .pos (-1) (-1+j) v)

lemma half_small : π/2 ≤ 2.3 := by linarith only [Real.pi_lt_four]
lemma low_small : (0.4:ℝ) ≤ π/2 := by linarith only [Real.pi_gt_three]
lemma pi_one : π - 1 ≤ 2.3 := by linarith only [Real.pi_lt_d2]

lemma arc_south (y : S3) : arc (-1) y = π - S3.chi y := by
  rw [arc_eq,show (-1:S3).1 = -(1:S3).1 from rfl,dotProduct_neg, Real.arccos_neg,← arc_eq,arc_one]

lemma dimmer_cd : ContDiff ℝ ∞ dimmer := contDiff_const.sub (shutter_CD ..)

lemma blend_first {x a b : ℝ} (h : x ≤ 1.1) : blend x a b = a := by
  rw [blend,dimmer,shutter_one (by norm_num) h,sub_self,zero_smul,add_zero]

lemma blend_last {x a b : ℝ} (h : 1.2 ≤ x) : blend x a b = b := by
  rw [blend,dimmer,shutter_zero (by norm_num) h,sub_zero,one_smul,add_sub_cancel]

lemma shade_neg (g : Rep) (s : Sense) (q : S3) (j : ℤ) (v : V 3) :
    shade g s q j (-v) = shade g s q j v := by rw [shade,neg_neg,add_comm]; rfl

lemma luma_flip (g : Rep) (s : Sense) (j : ℤ) (v : V 3) :
    luma g s j (-v) = luma g s j v := by cases s <;> simp [luma,shade_neg,rad_neg]

lemma layer_off (g : Rep) (s : Sense) (q : S3) (j : ℤ) {v : V 3}
    (hv : π/2 + 1/8 < rad v) : layer g s q j v = 0 := by
  apply Seeley.extend_far
  simp only [seat]
  rarith [hv]

lemma luma_off (g : Rep) (s : Sense) (j : ℤ) {v : V 3}
    (hv : π/2 + 1/8 < rad v) : luma g s j v = 0 := by
  have hv' : π/2 + 1/8 < rad (-v) := by rwa [rad_neg]
  cases s <;> simp [luma,shade,layer_off _ _ _ _ hv,layer_off _ _ _ _ hv',blend]

lemma arc_inv (q y : S3) : arc q⁻¹ y⁻¹ = arc q y := by
  rw [arc_eq,arc_eq]
  exact congrArg _ (dot_conjQ ..)

lemma negOne_inv : (-1:S3)⁻¹ = -1 := by
  apply Subtype.ext
  change conjQL (-(1:S3).1) = -(1:S3).1
  rw [map_neg]
  change -(1⁻¹:S3).1 = _
  rw [inv_one]

lemma mirror_one : S3.mirror 1 = -1 := by
  change -(1:S3)⁻¹ = _
  rw [inv_one]

lemma mirror_south : S3.mirror (-1) = 1 := by rw [← mirror_one,S3.mirror_mirror]

lemma chi_mirror (y : S3) : S3.chi (S3.mirror y) = π - S3.chi y := by
  rw [← arc_one,← mirror_south,arc_mirror,arc_south]

structure PolarLamp (g : Rep) : Prop where
  zero (j : ℤ) (s : Sense) (y : S3) : S3.chi y ≤ 0.4 → lag g s 1 j y = 0
  inversion (s : Sense) (q : S3) (j : ℤ) (y : S3) : arc q y ≤ 2.3 →
    lag g s q⁻¹ j y⁻¹ = lag g s q j y
  mirror (s : Sense) (j : ℤ) (y : S3) : arc (-1) y ≤ 2.3 →
    lag g s 1 j (S3.mirror y) = lag g s (-1) j y
  cd (s : Sense) (t : ℝ) (y : S3) : S3.chi y ∈ detections →
    ContDiffAt ℝ 3 (liftError (doubled g) s) (t,(1:S3).1,y.1)

namespace PolarLamp

variable {g : Rep} (h : PolarLamp g)
include h

lemma lit (s : Sense) {q : S3} (hq : q⁻¹ = q) (j : ℤ)
    {v : V 3} (hv : rad v ≤ π/2) (ha : arc q (S3.exp v) ≤ 2.3) :
    shade g s q j v = lag g s q j (S3.exp v) := by
  have he := h.inversion s q j _ ha
  rw [hq] at he
  rw [shade,layer_on _ _ _ _ hv,layer_on _ _ _ _ (by rwa [rad_neg]),S3.exp_neg,he,smul_eq_mul]
  ring

lemma north (s : Sense) (j : ℤ) {v : V 3} (hv : rad v ≤ π/2) :
    shade g s 1 j v = lag g s 1 j (S3.exp v) :=
  h.lit s (inv_one) j hv (by
    rw [arc_one,S3.chi_exp (hv.trans (half_le_self Real.pi_pos.le))]
    exact hv.trans half_small)

lemma pos (j : ℤ) {v : V 3} (hv : rad v ≤ π/2) :
    luma g .pos j v = lag g .pos 1 j (S3.exp v) :=
  h.north .pos j hv

lemma neg (j : ℤ) {v : V 3} (hv : rad v ≤ π/2) :
    luma g .neg j v = blend (rad v) (lag g .neg 1 j (S3.exp v))
      (lag g .pos (-1) (-1+j) (S3.exp v)) := by
  simp only [luma,h.north _ _ hv]
  rcases le_or_gt (rad v) 1.1 with hl|hl
  · rw [blend_first hl,blend_first hl]
  · rw [h.lit _ negOne_inv _ hv]
    rw [arc_south, S3.chi_exp (hv.trans (half_le_self Real.pi_pos.le))]
    exact (sub_le_sub_left ((show (1:ℝ) ≤ 1.1 by norm_num).trans hl.le) _).trans pi_one

lemma thru (j : ℤ) {v : V 3} (hv : rad v ∈ Icc 1.2 (π/2)) :
    luma g .neg j v = lag g .pos 1 (-1+j) (S3.mirror (S3.exp v)) := by
  rw [h.neg _ hv.2,blend_last hv.1,h.mirror]
  rw [arc_south,S3.chi_exp (hv.2.trans (half_le_self Real.pi_pos.le))]
  exact (sub_le_sub_left ((show (1:ℝ) ≤ 1.2 by norm_num).trans hv.1) _).trans pi_one

lemma low (j : ℤ) (s : Sense) {v : V 3} (hv : rad v ≤ 0.4) : luma g s j v = 0 := by
  have hl := hv.trans low_small
  have he : S3.chi (S3.exp v) ≤ 0.4 := by
    rwa [S3.chi_exp (hl.trans (half_le_self Real.pi_pos.le))]
  cases s
  · rw [h.pos _ hl,h.zero _ _ _ he]
  · rw [h.neg _ hl,blend_first (hv.trans (by norm_num)),h.zero _ _ _ he]

end PolarLamp

section

variable [Request] [Design] [Scene] [Sparse]

structure Lit (g : Hy Rep) : Prop extends Ready g where
  lamp : Ev (PolarLamp g)

variable [DoubleTheory] [CutTheory] {g : Hy Rep}

lemma Ready.lightUp [FlowTheory] [GaugeTheory] (hg : Ready g)
    (hs : Ev (Silent (doubled g) 0.4)) : Lit g := by
  obtain ⟨ρ,C,h⟩ := CutTheory.radius
  obtain ⟨E,-,he⟩ := hg.germs 0
  refine ⟨hg,?_⟩
  filter_upwards [hg.mild h.pos,hg.even,hg.modes,hs,he] with i hd hg hm hs he
  constructor
  · intro j s y hy
    rw [lag,hs.arrive h hd j s hy (hy.trans (by norm_num)),chime,arc_one,sub_self]
  · intro s q j y ha
    have ho := inversionSym.oriented hd.good
      (h := doubled g) (fun x => doubled_inversion (fun x _ => hm.parity x) x)
    have ee := h.gauge hd hd ho (s := s) (s' := s) (t := time j) (one_mul _).symm ha
      ((arc_inv q y).trans_le ha)
    rw [lag,lag,arc_inv]
    exact congrArg (· - _) ee
  · intro s j y ha
    nth_rw 1 [← mirror_south]
    rw [lag, h.mirror hd hg.mirror _ _ ha, arc_mirror]
    rfl
  · intro s t y hy
    exact (he t s _ _ (by rw [S3.z_one]; norm_num) (by rwa [arc_one])).cd

lemma Lit.luma_says [Seeley.Theory] (hg : Lit g) (v : V 3) (s : Sense) :
    Says v (fun _ => 0) (luma g s) := by
  by_cases h : 0.1 < rad v
  case neg =>
    have hv := (not_lt.mp h).trans_lt (show (0.1:ℝ)<0.4 by norm_num)
    exact (Says.const _).as fun j _ hx =>
      (hg.lamp.and (hx.mem (continuous_rad.continuousAt.eventually (ge_mem_nhds hv)))).mono
        fun p => p.1.low j s p.2
  have f {q : S3} {b : ℝ} (s : Sense) (hq : 0.1 ≤ |S3.z q|) (hb : 0 < b) (hu : b ≤ 1)
      (ha : ∀ y, S3.chi y ∈ Icc b (π/2) → arc q y ∈ detections)
      (hv : b < rad v) : Says v (fun _ => 0) (shade g s q) := by
    have hf := (hg.layer_says hq s hb hu ha hv).add ((hg.layer_says hq s hb hu ha
      (v := -v) (by rwa [rad_neg])).comp (.standard contDiff_id.neg))
    exact ((Says.const (1/2)).smul hf).change (by simp)
  have n : Says v (fun _ => 0) (shade g s 1) :=
    f s (by rw [S3.z_one]; norm_num) (by norm_num) (by norm_num)
      (fun y hy => by rw [arc_one]; exact ⟨hy.1,hy.2.trans half_small⟩) h
  cases s
  · exact n
  · rcases le_or_gt (rad v) 1 with hv|hv
    · have hv' := hv.trans_lt (show (1:ℝ)<1.1 by norm_num)
      exact n.as fun _ _ hx =>
        (hx.mem (continuous_rad.continuousAt.eventually (ge_mem_nhds hv'))).mono
          fun h => blend_first h
    · have u : Says v (fun _ => 0) (shade g .pos (-1)) := by
        refine f _ ?_ zero_lt_one le_rfl (fun y hy => ?_) hv
        · change 0.1 ≤ |-S3.z 1|
          rw [S3.z_one]; norm_num
        · rw [arc_south]
          exact ⟨(show (0.1:ℝ) ≤ π - π/2 by linarith only [Real.pi_gt_three]).trans
            (sub_le_sub_left hy.2 _), (sub_le_sub_left hy.1 _).trans pi_one⟩
      have hv₀ := rad_pos_iff.mp (zero_lt_one.trans hv)
      refine (n.add ((Says.fixed ?_).smul ((u.offset (-1)).sub n))).change ?_
      · exact (eventually_ne_nhds hv₀).mono fun _ e => dimmer_cd.contDiffAt.comp _ (contDiffAt_rad e)
      · simp

end

/-! ## The two-label map

Define first in polar coordinates. -/

def flash (g : Rep) (s : Sense) (p : V 4) :=
  schedule (label s p) (fun j => luma g s j (sp p))

def radialNew (p : V 4) (a b : ℝ) :=
  width p + (a-b)/2

def apart (p : V 4) (a b : ℝ) :=
  tx (co p - (a+b)/2) (radialNew p a b • dir (sp p))

def slide (g : Rep) (p : V 4) :=
  apart p (flash g .pos p) (flash g .neg p)

/-- Second change in the disk. Goes **to** final coordinates. -/
def align (g : Rep) (x : V 4) :=
  PD (slide g (PD.symm x))

lemma apart_zero (p : V 4) : apart p 0 0 = p := by
  simp [apart,radialNew,width,rad_smul_dir,co,tx_sp]

lemma apart_row (j : ℤ) (p : V 4) (a b : ℝ) :
    apart (tick j + p) a b = tick j + apart p a b := by
  simp only [apart,radialNew,width,sp_row,co,time_row,add_sub_assoc]
  rw [tick,← tx_add,zero_add]

lemma slide_flip (g : Rep) (p : V 4) : slide g (flip p) = flip (slide g p) := by
  simp only [slide,flash,label_flip,flip_sp,luma_flip,apart,radialNew,width_flip,
    dir_neg,smul_neg,co,flip_0]
  rw [Yard.flip,tx_zero,sp_tx]

lemma slide_quiet (g : Rep) (p : V 4) (he : ∀ s j, luma g s j (sp p) = 0) :
    slide g p = p := by simp [slide,flash,schedule,he,apart_zero]

lemma align_off (g : Rep) {x : V 4} (hx : defZ x < -0.22) :
    align g x = x := by
  rw [align,slide_quiet,pdr]
  intro s j
  apply luma_off
  by_contra h
  have hl := not_lt.mp h
  let r := rad (sp (PD.symm x))
  have hc : -(1/8:ℝ) ≤ Real.cos r := by
    have e : -(1/8:ℝ) ≤ Real.cos (π/2+1/8) := by
      rw [add_comm,Real.cos_add_pi_div_two,neg_le_neg_iff]
      exact Real.sin_le (by norm_num)
    exact e.trans (Real.cos_le_cos_of_nonneg_of_le_pi (rad_nonneg _)
      (by rarith [Real.pi_gt_three]) hl)
  unfold r at hc
  rw [← defZ_polarToDisk (pdmem x), pdr] at hc
  exact ((show (-0.22:ℝ) ≤ -(1/8) by norm_num).trans hc).not_gt hx

section

variable {x : ESU}

lemma log_sp (x : ESU) : sp (ESU.log x) = S3.log x.2 := by rw [ESU.log,vecT_eq_tx,sp_tx]
lemma log_time (x : ESU) : co (ESU.log x) = x.1 := by rw [ESU.log,co,vecT_zero]
lemma width_log (hx : S3.chi x.2 < π) : width (ESU.log x) = S3.chi x.2 := by
  rw [width,log_sp,S3.rad_log hx]

lemma pd_log_mem (hx : S3.chi x.2 < π) : ESU.log x ∈ PD.source :=
  mem_polarToDisk.mpr ((width_log hx).trans_lt hx)

lemma pd_log (hx : S3.chi x.2 < π) : PD (ESU.log x) = ESU.stereo x :=
  congrArg ESU.stereo (ESU.exp_log hx)

def tag (s : Sense) (x : ESU) := x.1 - s.val * S3.chi x.2

lemma label_log (hx : S3.chi x.2 < π) (s : Sense) :
    label s (ESU.log x) = tag s x := by rw [label,log_time,width_log hx]; rfl

/-- The correction to the positive label. -/
def go (g : Rep) (x : ESU) :=
  schedule (tag .pos x) (fun j => lag g .pos 1 j x.2)

lemma jump_pi (t : ℝ) (a : ℤ → ℝ) :
    schedule (t+π) a = schedule t (fun j => a (1+j)) := by
  let j := key t
  have e : t+π - time (1+j) = t - time j := by
    rw [time_add,show time 1 = π by simp [time]]; ring
  rw [schedule_eq (j := 1+j) (by rw [e]; exact (key_lt t).le),e]
  rfl

lemma half_pi_lt : π/2 < π := half_lt_self Real.pi_pos

lemma tag_mirror (x : ESU) : tag .neg x = tag .pos (ESU.mirror x) + π := by
  change x.1 - -1 * S3.chi x.2 = x.1 - 1 * S3.chi (S3.mirror x.2) + π
  rw [chi_mirror]; ring

namespace PolarLamp

variable {g : Rep} (h : PolarLamp g)
include h

lemma flash_pos (hx : S3.chi x.2 ≤ π/2) :
    flash g .pos (ESU.log x) = go g x := by
  have hl := hx.trans_lt half_pi_lt
  have hv := (S3.rad_log hl).trans_le hx
  simp only [flash,label_log hl,log_sp,h.pos _ hv,S3.exp_log hl,go]

lemma flash_neg (hx : S3.chi x.2 ∈ Icc 1.2 (π/2)) :
    flash g .neg (ESU.log x) = go g (ESU.mirror x) := by
  have hl := hx.2.trans_lt half_pi_lt
  have hv : rad (S3.log x.2) ∈ Icc 1.2 (π/2) := by rwa [S3.rad_log hl]
  rw [flash,label_log hl,tag_mirror,jump_pi]
  simp only [log_sp,h.thru _ hv,S3.exp_log hl,neg_add_cancel_left]
  rfl

lemma slide_low {p : V 4} (hp : width p ≤ 0.4) : slide g p = p :=
  slide_quiet g p (fun s j => h.low j s hp)

end PolarLamp
end

structure Soft (g : Rep) : Prop extends PolarLamp g where
  bound (s : Sense) (p : V 4) (hp : width p ≤ π/2) : |flash g s p| ≤ 1/100

namespace Soft

variable {g : Rep} (h : Soft g) {p : V 4} (hp : width p ≤ π/2)
include h

lemma flash_low (s : Sense) (hl : width p ≤ 0.4) : flash g s p = 0 := by
  rw [flash,schedule,h.low _ _ hl,smul_zero]

include hp

lemma radial_bound :
    |radialNew p (flash g .pos p) (flash g .neg p) - width p| ≤ 1/100 := by
  rw [radialNew,add_sub_cancel_left,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e := (abs_sub (flash g .pos p) (flash g .neg p)).trans
    (add_le_add (h.bound _ _ hp) (h.bound _ _ hp))
  rarith [e]

lemma radial_width :
    width (slide g p) = radialNew p (flash g .pos p) (flash g .neg p) := by
  rcases le_or_gt (width p) 0.4 with hl|hl
  · rw [h.slide_low hl,h.flash_low _ hl,h.flash_low _ hl,radialNew,sub_self,zero_div,add_zero]
  · have hl' : (1/100:ℝ) < width p := lt_trans (by norm_num) hl
    have hs := rad_pos_iff.mp (lt_trans (by norm_num) hl')
    rw [width,slide,apart,sp_tx,rad_smul,rad_dir hs,mul_one]
    exact abs_of_nonneg (by rarith [hl',(abs_le.mp (h.radial_bound hp)).1])

lemma mem : slide g p ∈ PD.source := by
  rw [mem_polarToDisk,← width,h.radial_width hp]
  rarith [Real.pi_gt_three,hp,(abs_le.mp (h.radial_bound hp)).2]

omit hp
variable {x : ESU} (hx : S3.chi x.2 ≤ π/2)

omit h in
lemma north_width (hx : S3.chi x.2 ≤ π/2) : width (ESU.log x) ≤ π/2 := by
  rwa [width_log (hx.trans_lt half_pi_lt)]

include hx

lemma north :
    castDiffeo (align g) x = ESU.exp (slide g (ESU.log x)) := by
  have hl := hx.trans_lt half_pi_lt
  rw [cast_north (show 0 ≤ ESU.z x from chi_north.mp hx),align,← pd_log hl,
    PD.left_inv (pd_log_mem hl)]
  exact ESU.stereo.left_inv (h.mem (north_width hx)).2

lemma north_chi :
    S3.chi (castDiffeo (align g) x).2 =
      radialNew (ESU.log x) (flash g .pos (ESU.log x)) (flash g .neg (ESU.log x)) := by
  rw [h.north hx]
  exact (S3.chi_exp (mem_polarToDisk.mp (h.mem (north_width hx))).le).trans
    (h.radial_width (north_width hx))

lemma tag_north (s : Sense) :
    tag s (castDiffeo (align g) x) = tag s x - flash g s (ESU.log x) := by
  have e : (castDiffeo (align g) x).1 = x.1 - (flash g .pos (ESU.log x) +
      flash g .neg (ESU.log x)) / 2 := by
    rw [h.north hx]; change slide g (ESU.log x) 0 = _
    rw [slide,apart,tx_zero,log_time]
  rw [tag,h.north_chi hx,e,radialNew,width_log (hx.trans_lt half_pi_lt),tag]
  cases s <;> rw [Sense.val] <;> ring

omit hx

lemma wall {t : ℝ} {y : S3} (hy : S3.z y = 0) :
    castDiffeo (align g) (t,y) = (t - go g (t,y), y) := by
  have hz : S3.chi (t,y).2 = π/2 := by rw [S3.chi, hy, Real.arccos_zero]
  have hw : S3.chi (t,y).2 ∈ Icc 1.2 (π/2) :=
    ⟨hz.ge.trans' (by linarith only [Real.pi_gt_three]),hz.le⟩
  rw [h.north hz.le,slide,h.flash_pos hz.le,h.flash_neg hw,
    ESU.mirror_eq_self_iff.mpr (show ESU.z (t,y) = 0 from hy)]
  rw [apart,log_time,radialNew,sub_self,zero_div,add_zero,width,rad_smul_dir,
    log_sp,add_self_div_two]
  have e := ESU.exp_log (p := (t - go g (t,y),y)) (hz.trans_lt half_pi_lt)
  rwa [ESU.log,vecT_eq_tx] at e

lemma align_wall (x : V 4) (hx : defZ x = 0) : defZ (align g x) = 0 := by
  have hz : ESU.z (ESU.stereo.symm x) = 0 := by rwa [z_unstereo]
  rw [← z_unstereo,← cast_unstereo (tube_iff.mpr hx.ge)]
  generalize ESU.stereo.symm x = y at *
  rcases y with ⟨t,y⟩
  rw [h.wall hz]
  exact hz

lemma vertex {y : S3} (hy : S3.chi y ≤ 0.4) (t : ℝ) :
    castDiffeo (align g) (t,y) = (t,y) := by
  have hl := (hy.trans low_small).trans_lt half_pi_lt
  rw [h.north (x := (t,y)) (hy.trans low_small),h.slide_low,ESU.exp_log (p := (t,y)) hl]
  rw [width_log (x := (t,y)) hl]
  exact hy

end Soft

lemma apart_cd (x : V 4 × ℝ × ℝ) (hx : sp x.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => apart x.1 x.2.1 x.2.2) x := by
  have hs := ((contDiff_sp (n := 3) (m := ∞)).comp contDiff_fst).contDiffAt (x := x)
  have h₁ := (contDiff_fst.comp (𝕜 := ℝ) contDiff_snd (n := ∞)).contDiffAt (x := x)
  have h₂ := (contDiff_snd.comp (𝕜 := ℝ) contDiff_snd (n := ∞)).contDiffAt (x := x)
  exact ((co_cd.comp contDiff_fst).contDiffAt.sub ((h₁.add h₂).div_const _)).tx
    ((((contDiffAt_rad hx).comp (g := rad) x hs).add ((h₁.sub h₂).div_const _)).smul
      ((contDiffAt_dir hx).comp (g := dir) x hs))

/-! ### The overlap

Near the wall the formula itself extends evenly: mirror is exchange
of labels with mark shift. The delays we're using extend to genuine
cuts south of the wall, C³ (the source is off-wall). -/

section

def overlap (g : Rep) (x : ESU) :=
  ESU.exp (apart (ESU.log x) (go g x) (go g (ESU.mirror x)))

variable {x : ESU}

lemma apart_orbit (hx : S3.chi x.2 < π) (n : S2) (hn : dir (S3.log x.2) = n.1)
    (a b : ℝ) :
    ESU.exp (apart (ESU.log x) a b) =
    (x.1 - (a+b)/2, S3.polar (S3.chi x.2 + (a-b)/2) n) := by
  rw [apart,log_time,radialNew,width_log hx,log_sp,hn,S3.polar_exp]
  change ((tx _ _) 0,S3.exp (sp (tx _ _))) = _
  rw [tx_zero,sp_tx]

lemma polar_mirror (t : ℝ) (n : S2) : S3.mirror (S3.polar t n) = S3.polar (π-t) n :=
  S3.ext_xyz_z (by simp [S3.xyz_mirror,S3.xyz_polar]) (by simp [S3.z_mirror,S3.z_polar])

lemma chi_ref (x : ESU) : S3.chi (ESU.mirror x).2 = π - S3.chi x.2 := chi_mirror _

lemma overlap_mirror (g : Rep) (hx : S3.chi x.2 ∈ Ioo 0 π) :
    overlap g (ESU.mirror x) = ESU.mirror (overlap g x) := by
  have hm : S3.chi (ESU.mirror x).2 < π := by rw [chi_ref]; exact sub_lt_self _ hx.1
  let n : S2 := ⟨dir (S3.log x.2), rad_eq_one.mp (rad_dir (S3.log_ne_zero hx))⟩
  have hn : dir (S3.log (ESU.mirror x).2) = n.1 := by
    rw [S3.dir_log hm]
    change dir (S3.xyz (S3.mirror x.2)) = dir (S3.log x.2)
    rw [S3.xyz_mirror,S3.dir_log hx.2]
  rw [overlap,ESU.mirror_mirror,apart_orbit hm n hn,overlap,apart_orbit hx.2 n rfl,chi_ref]
  change (_,_) = (_,S3.mirror (S3.polar _ n))
  rw [polar_mirror,show (ESU.mirror x).1 = x.1 from rfl]
  ring_nf

lemma PolarLamp.go_cm {g : Rep} (h : PolarLamp g) (hx : S3.chi x.2 ∈ detections) :
    CmAt ESU 3 (go g) x := by
  let j := key (tag .pos x)
  have hi := ESU.cm_incl (k := 3) x
  have hu : CmAt ESU 3 (fun y => tag .pos y - time j) x := by
    have hm : S3.chi x.2 ∈ Ioo 0 π := ⟨lt_of_lt_of_le (by norm_num) hx.1,
      lt_of_le_of_lt hx.2 (lt_trans (by norm_num) Real.pi_gt_three)⟩
    exact (hi.fst.sub (cmAt_const.mul (ESU.cmAt_chi hm))).sub cmAt_const
  have hl : CmAt ESU 3 (fun y => lag g .pos 1 j y.2) x := by
    have ha : CmAt ESU 3 (fun y => (time j,(1:S3).1,y.2.1)) x :=
      cmAt_const.prodMk (cmAt_const.prodMk hi.snd)
    simpa [Function.comp_def,lag,liftError,liftArrival] using ha.postcomp (h.cd .pos (time j) x.2 hx)
  refine ((hu.postcomp (hood_CD.of_le (by decide)).contDiffAt).smul hl).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.abs.eventually (ge_mem_nhds (key_lt _))] with y hy
  exact schedule_eq hy _

lemma Soft.overlap_north {g : Rep} (h : Soft g) (hx : S3.chi x.2 ∈ Icc 1.2 (π/2)) :
    castDiffeo (align g) x = overlap g x := by
  rw [h.north hx.2,slide,h.flash_pos hx.2,h.flash_neg hx]; rfl

lemma Soft.even {g : Rep} (h : Soft g) (hs : SideMap (align g)) :
    EvenMap (align g) := by
  refine hs.even_of_wall fun x hx => ?_
  have hm := ESU.mirror_eq_self_iff.mpr hx
  have he : S3.chi x.2 = π/2 := by
    rw [S3.chi,show S3.z x.2 = 0 from hx,Real.arccos_zero]
  have ht : S3.chi x.2 ∈ detections := ⟨(low_small.trans he.ge).trans' (by norm_num),
    he.le.trans half_small⟩
  have hn : S3.chi x.2 ∈ Ioo 0 π :=
    ⟨he.ge.trans_lt' (by positivity), he.trans_lt half_pi_lt⟩
  have ha : CdAt ESU ESU 3 (overlap g) x := by
    have hf := ((ESU.cdAt_log (p := x) hn.2).cmAt).prodMk
      ((h.go_cm ht).prodMk ((h.go_cm (x := ESU.mirror x) (by rwa [hm])).comp x (ESU.cd_mirror x)))
    have hp : sp (ESU.log x) ≠ 0 := by rw [log_sp]; exact S3.log_ne_zero hn
    exact (ESU.cd_exp _).comp x
      ((hf.postcomp ((apart_cd _ hp).of_le (by decide))).cdAt (flat 4))
  apply ha.congr_of_eventuallyEq
  have hr : ∀ᶠ y : ESU in 𝓝 x, S3.chi y.2 ∈ Ioo 1.2 π :=
    (ESU.cmAt_chi (k := 1) hn).continuousAt.eventually (Ioo_mem_nhds
      (he.ge.trans_lt' (by linarith only [Real.pi_gt_three])) hn.2)
  have hm' := (ESU.cd_mirror (k := 1) x).continuousAt.eventually (p := fun y => S3.chi y.2 ∈ Ioo 1.2 π)
    (by rwa [hm])
  filter_upwards [hr,hm'] with y hy hz
  rcases le_total (S3.chi y.2) (π/2) with hp|hp
  · exact h.overlap_north ⟨hy.1.le,hp⟩
  · apply Function.Involutive.injective ESU.mirror_mirror
    rw [← hs.cast_mirror,← overlap_mirror g ⟨hy.1.trans' (by norm_num),hy.2⟩]
    exact h.overlap_north ⟨hz.1.le, by rw [chi_ref]; rarith [hp]⟩

end

namespace Soft

variable {g : Rep} (h : Soft g)
include h

lemma travel_north (x : ESU) (hx : S3.chi x.2 ≤ π/2) :
    |S3.chi (castDiffeo (align g) x).2 - S3.chi x.2| ≤ 1/100 := by
  simpa only [← h.north_chi hx, width_log (hx.trans_lt half_pi_lt)] using
    h.radial_bound (north_width hx)

variable (hs : SideMap (align g))
include hs

lemma travel (x : ESU) :
    |S3.chi (castDiffeo (align g) x).2 - S3.chi x.2| ≤ 1/100 := by
  rcases le_total (S3.chi x.2) (π/2) with hx|hx
  · exact h.travel_north x hx
  · have he := h.travel_north (ESU.mirror x) (by rw [chi_ref]; rarith [hx])
    rwa [hs.cast_mirror,chi_ref,chi_ref,sub_sub_sub_cancel_left,abs_sub_comm] at he

lemma tag_pos (x : ESU) (hx : S3.chi x.2 ≤ π - 1.2) :
    tag .pos (castDiffeo (align g) x) = tag .pos x - go g x := by
  rcases le_total (S3.chi x.2) (π/2) with hp|hp
  · rw [h.tag_north hp,h.flash_pos hp]
  · have hm : S3.chi (ESU.mirror x).2 ∈ Icc 1.2 (π/2) :=
      by rw [chi_ref]; exact ⟨le_sub_comm.mp hx,by rarith [hp]⟩
    have he := h.tag_north hm.2 .neg
    rw [h.flash_neg hm,hs.cast_mirror,tag_mirror,tag_mirror,
      ESU.mirror_mirror,ESU.mirror_mirror] at he
    rarith [he]

end Soft

/-! ### Estimates for the map -/

namespace Lit

variable [Request] [Design] [Scene] [Sparse]
  [DoubleTheory] [CutTheory] [Seeley.Theory] {g : Hy Rep} (hg : Lit g)
include hg

lemma soft : Ev (Soft g) := by
  have hu (s : Sense) :
      Ev (∀ p, width p ≤ π/2 → |flash g s p| ≤ 1/100) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    obtain ⟨v, hv⟩ := exists_near_of_norm_le
      (show Ev (‖sp p‖ ≤ π/2) from hp.mono fun h => (norm_le_rad _).trans h)
    have he := (hg.luma_says v s).near (key (label s p)) hv
    filter_upwards [he.map_nhds continuous_abs.continuousAt |>.mem
      (ge_mem_nhds (show |(0:ℝ)| < 1/100 by norm_num))] with i h
    rw [flash,schedule,smul_eq_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h
    rw [hood,shutter,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  filter_upwards [hg.lamp,hu .pos,hu .neg] with i hl h₁ h₂
  exact ⟨hl, fun s => by cases s; exact h₁; exact h₂⟩

lemma flash_says {p : V 4} (hp : sp p ≠ 0) (s : Sense) :
    Says p (fun _ => 0) (row (flash g s)) := by
  unfold row flash
  simp only [sp_row]
  have he := (contDiff_sp (m := ∞)).continuous.continuousAt.eventually_ne hp
  refine scheduled (t₀ := label s) ?_ ?_
  · exact (Says.fixed (he.mono fun _ h => label_cd h s)).as
      fun _ _ _ => .of_forall (label_row ..)
  · exact fun l _ => ((hg.luma_says (sp p) s).offset l).comp (.standard contDiff_sp)

lemma slide_says (p : V 4) : Says p id (lane (slide g)) := by
  by_cases hp : sp p = 0
  · refine Says.id.as fun j _ hx => ?_
    have hw : width p < 0.4 := by rw [width,hp]; norm_num
    filter_upwards [hg.lamp,hx.mem (width_cont.continuousAt.eventually (ge_mem_nhds hw))]
      with i hl hw
    rw [lane,hl.slide_low,add_sub_cancel_left,id_eq]
    rwa [width,sp_row]
  · have f := Says.id.prodMk ((hg.flash_says hp .pos).prodMk (hg.flash_says hp .neg))
    refine (f.post (fun x => apart x.1 x.2.1 x.2.2) ?_).via
      (.of_forall fun x => (apart_zero x).symm)
      (fun _ _ _ => .of_forall (by intro; rw [lane,slide,apart_row,add_sub_cancel_left]; rfl))
    have hf : Continuous (fun x : V 4 × ℝ × ℝ => sp x.1) :=
      (contDiff_sp (m := ∞)).continuous.comp continuous_fst
    exact (hf.continuousAt.eventually_ne hp).mono apart_cd

lemma align_change : Change (align g) (Function.invFun (align g)) := by
  have ha : Gentle (align g) (Function.invFun (align g)) := by
    refine Gentle.intro (v := 0) ?_ ?_ ?_ (hg.soft.mono fun h => h.align_wall) ?_
    · simp only [norm_zero]
      exact .zero
    · exact .of_forall ⟨rfl,fun x hx => by rw [align_off g hx,zero_add]⟩
    · exact .of_forall fun x => by rw [align,disk_flip_symm,slide_flip,disk_flip]; rfl
    · intro x
      have hf := (hg.slide_says (PD.symm x)).comp (.standard contDiff_polarToDisk_symm)
      refine (hf.post PD ?_).via (.of_forall fun x => (pdr x).symm) ?_
      · exact (PD.open_source.eventually_mem (pdmem x)).mono (fun _ => contDiffAt_polarToDisk)
      · exact fun j _ _ => .of_forall (by
          intro; rw [lane,align,disk_tick_symm]
          rw [sub_eq_iff_eq_add,add_comm _ (tick j),← disk_tick,lane,add_sub_cancel])
  exact ⟨ha,(hg.soft.and ha.dressed.1).mono fun h => h.1.even h.2.side⟩

end Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam
