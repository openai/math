module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner.Start
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Log commutant as a value function

The kicks in the ray test allow a particularly direct construction
of the exponential weight. Put an endpoint penalty, vanishing in
the final high frequency region; reward forward time and frequency
gain. Take the supremum of payoffs over tracks; thus the value has
properties:

* large in the final high frequency region;
* small in all regions from which the final high frequency region
  can only be reached with a large frequency loss;
* strictly decreasing along tracks (after incorporating the
  log-frequency term from energy order).

More precisely this is done in full phase space with log-frequency.
Only near the characteristic set is the decreasing property needed.
We arrange good symbol bounds by sup-convolution and standard
regularization. This preserves the decrease property, with kicks of
the size in the ray test.

We state below the local velocity criterion which gives us this
decrease property. Its verification (transport in the reference metric)
is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped FastInstances.Normed

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Ultra

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "Mat4" => Mat 4 4

open scoped Topology

/-! ## Track properties -/

namespace Track

variable {J : Set X} {g : X → Mat4} {η s t u : ℝ} {y p : ℝ → Y}

lemma restrict (h : Track J g η s t y p) {s' t' : ℝ} (hs : s ≤ s')
    (ht : t' ≤ t) (hst : s' ≤ t') : Track J g η s' t' y p where
  ord := hst
  mem _ ha := h.mem _ (Icc_subset_Icc hs ht ha)
  nz _ ha := h.nz _ (Icc_subset_Icc hs ht ha)
  continuous_y := h.continuous_y.mono (Icc_subset_Icc hs ht)
  continuous_p := h.continuous_p.mono (Icc_subset_Icc hs ht)
  vel _ ha := h.vel _ (Ico_subset_Ico hs ht ha)
  force _ ha := h.force _ (Ico_subset_Ico hs ht ha)

lemma congr (h : Track J g η s t y p) {y' p' : ℝ → Y}
    (hy : EqOn y' y (Icc s t)) (hp : EqOn p' p (Icc s t)) :
    Track J g η s t y' p' where
  ord := h.ord
  mem _ ha := by rw [hy ha]; exact h.mem _ ha
  nz _ ha := by rw [hp ha]; exact h.nz _ ha
  continuous_y := h.continuous_y.congr hy
  continuous_p := h.continuous_p.congr hp
  vel a ha := by
    obtain ⟨v, hv, he⟩ := h.vel a ha
    rw [hy (Ico_subset_Icc_self ha), hp (Ico_subset_Icc_self ha)]
    refine ⟨v, hv.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici, he⟩
    filter_upwards [Icc_mem_nhdsGE ha.2] with b hb
    exact hy (Icc_subset_Icc ha.1 le_rfl hb)
  force a ha := by
    obtain ⟨f, hf, he⟩ := h.force a ha
    rw [hy (Ico_subset_Icc_self ha), hp (Ico_subset_Icc_self ha)]
    refine ⟨f, hf.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici, he⟩
    filter_upwards [Icc_mem_nhdsGE ha.2] with b hb
    exact hp (Icc_subset_Icc ha.1 le_rfl hb)

lemma trans (h : Track J g η s t y p) (h' : Track J g η t u y p) :
    Track J g η s u y p where
  ord := h.ord.trans h'.ord
  mem a ha := (le_total a t).elim
    (fun r => h.mem a ⟨ha.1,r⟩) (fun r => h'.mem a ⟨r,ha.2⟩)
  nz a ha := (le_total a t).elim
    (fun r => h.nz a ⟨ha.1,r⟩) (fun r => h'.nz a ⟨r,ha.2⟩)
  continuous_y := by
    rw [← Icc_union_Icc_eq_Icc h.ord h'.ord]
    exact h.continuous_y.union_of_isClosed h'.continuous_y isClosed_Icc isClosed_Icc
  continuous_p := by
    rw [← Icc_union_Icc_eq_Icc h.ord h'.ord]
    exact h.continuous_p.union_of_isClosed h'.continuous_p isClosed_Icc isClosed_Icc
  vel a ha := (lt_or_ge a t).elim
    (fun r => h.vel a ⟨ha.1,r⟩) (fun r => h'.vel a ⟨r,ha.2⟩)
  force a ha := (lt_or_ge a t).elim
    (fun r => h.force a ⟨ha.1,r⟩) (fun r => h'.force a ⟨r,ha.2⟩)

lemma join (h : Track J g η s t y p) {y' p' : ℝ → Y}
    (h' : Track J g η t u y' p') (hy : y t = y' t) (hp : p t = p' t) :
    ∃ z m, Track J g η s u z m ∧
      z s = y s ∧ z u = y' u ∧ m s = p s ∧ m u = p' u := by
  let join (f g : ℝ → Y) (a : ℝ) := if a ≤ t then f a else g a
  have left (f g : ℝ → Y) : EqOn (join f g) f (Icc s t) :=
    fun _ ha => ite_eq_left ha.2
  have right {f g : ℝ → Y} (he : f t = g t) : EqOn (join f g) g (Icc t u) := by
    intro a ha
    unfold join
    split_ifs with r
    · rw [r.antisymm ha.1, he]
    · rfl
  have hl := left_mem_Icc.mpr h.ord
  have hr := right_mem_Icc.mpr h'.ord
  exact ⟨_, _, (h.congr (left ..) (left ..)).trans (h'.congr (right hy) (right hp)),
    left _ _ hl, right hy hr, left _ _ hl, right hp hr⟩

lemma out (h : Track J g η s t y p) {r c : ℝ} (ho : Out J g r c) (hr : 0 < r)
    (hk : r * (√3 * η) < c) (hs : r ≤ rad (y s)) :
    r ≤ rad (y t) := by
  have hc : IsClosed ({a | r ≤ rad (y a)} ∩ Icc s t) := by
    rw [inter_comm]
    exact (continuous_rad.comp_continuousOn h.continuous_y).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  refine hc.Icc_subset_of_forall_mem_nhdsWithin hs ?_ (right_mem_Icc.mpr h.ord)
  rintro a ⟨ha,ha'⟩
  change r ≤ rad (y a) at ha
  obtain ⟨v, hv, he⟩ := h.vel a ha'
  have hn := rad_pos_iff.mp (hr.trans_le ha)
  have hd := (differentiableAt_rad hn).hasFDerivAt.comp_hasDerivWithinAt a hv
  rcases ha.lt_or_eq with ha|ha
  · exact (hd.mono Ioi_subset_Ici_self).continuousWithinAt (Ici_mem_nhds ha)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left, fderiv_rad hn] at hd
  have hp : 0 < dir (y a) ⬝ᵥ v := by
    rw [dir, smul_dotProduct, ← ha, smul_eq_mul]
    apply mul_pos (inv_pos.mpr hr)
    let V := Bichar.vel (g (tx a (y a))) (p a)
    have hb := Ico_subset_Icc_self ha'
    have hout := ho _ (h.mem a hb) (by rw [sp_tx, ← ha]) _ (h.nz a hb)
    rw [sp_tx] at hout
    have hd' : y a ⬝ᵥ (V - v) < c := by
      refine (dotProduct_le ..).trans_lt ?_
      rw [← ha, rad_sub_comm]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hr.le) hk
      apply (rad_le _).trans
      norm_num
      exact he
    rw [dotProduct_sub] at hd'
    change c ≤ y a ⬝ᵥ V at hout
    rarith [hd', hout]
  change ∀ᶠ b in 𝓝[>] a, r ≤ rad (y b)
  filter_upwards [self_mem_nhdsWithin, hd.eventually (le_mem_nhds hp)] with b hb hd'
  change 0 ≤ _ at hd'
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hb), zero_mul] at hd'
  rw [ha]
  exact sub_nonneg.mp hd'

end Track

namespace Inner.Bellman
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow

open Real (exp log)

section
variable [Lab] [Scene]

/-! ## Parameters -/

def μ : ℝ := q.m-1/2

def top : ℝ := μ*q.ε/6 + 2*S*q.D

lemma level : (110:ℝ) ≤ q.m := by exact_mod_cast Scene.level

lemma μ_pos : 0 < μ := by
  unfold μ
  rarith [level]

lemma high : 16 * (S+1) ≤ μ*l.κ := by
  unfold μ
  rarith [Scene.high, level * hl.κ, hl.κ]

def slack : Hy ℝ := q.ε/100 * L

def η : Hy ℝ := L ^ (-q.Q)

def r : Hy ℝ := η/L

def M : Hy ℝ := 3*L^2/r

structure OK [UIdx] : Prop where
  good : w.Good q l
  out : q.r₁ * (√3 * η) < q.c
  inc : halo 10 ⊆ core 10
  wide : r ≤ pad/100
  freq : r ≤ q.ε * L/100
  long : 10*q.d ≤ q.D * L
  cap : top ≤ L/2
  loss : q.A + q.P₀ + 2 ≤ L/2
  lp : 0 < L
  rp : 0 < r

lemma ηpos : Ev (0 < η) := Lp.mono fun hi => Real.rpow_pos_of_pos hi _

lemma ηsmall : η ≺ 1 := by
  have hs := (Lhuge.rpow_lt_rpow (.const (-q.Q)) (.const 0)).mpr
    (.of_forall (neg_neg_of_pos hq.Q))
  simpa only [η, Real.rpow_zero] using hs.strict

lemma ηsub : η ≐[b] 1 := by
  have h : L ≐[b] 1 := by ugrow [Lsub, Lbig]
  have he := h.rpow (Budget.subpow_powers ..) (.const (-q.Q)) Lp (.of_forall one_pos)
  simpa only [η, Real.one_rpow] using he

lemma rsub : r ≐[b] 1 := by
  unfold r
  ugrow [ηsub, Lsub, Lbig]

lemma ok : Ev OK := by
  have ho : Ev (q.r₁ * (√3 * η) < q.c) := by ugrow [ηsmall, hq.c]
  have rs : r ≺ 1 := by unfold r; ugrow [ηsmall, Lbig]
  have rp : Ev (0 < r) := by unfold r; ugrow [ηpos, Lp]
  have rw : Ev (r ≤ pad/100) := by ugrow [rs, pad_pos]
  have rf : Ev (r ≤ q.ε * L/100) := by ugrow [rs, hq.ε.1, Lbig, Lp]
  have le : Ev (10*q.d ≤ q.D * L) := by ugrow [D_pos, Lbig, Lp]
  have cap : Ev (top ≤ L/2) := by ugrow [Lbig, Lp]
  have los : Ev (q.A + q.P₀ + 2 ≤ L/2) := by ugrow [Lbig, Lp]
  exact filter_all _ => ⟨¡hw, ¡ho, ¡halo_core, ¡rw, ¡rf, ¡le, ¡cap, ¡los, ¡Lp, ¡rp⟩

section
variable [UIdx]

lemma OK.nonneg (ok : OK) : 0 ≤ M :=
  div_nonneg (by positivity) ok.rp.le

/-! ## Frequency gain -/

abbrev Run := Track (w.full q) w.g η

lemma OK.log_test (ok : OK) {s t : ℝ} {y p : ℝ → Y}
    (h : Run s t y p) (hst : t-s ≤ q.C*L) :
    log ‖p t‖ - log ‖p s‖ ≤ q.ε/8*L ∧
    (t-s = q.C*L → log ‖p t‖ - log ‖p s‖ ≤ -(l.κ*q.C)*L) := by
  have hp := ok.good.h.1
  have conv {a : ℝ} (ht : ‖p t‖ ≤ w.h ^ a * ‖p s‖) :
      log ‖p t‖ - log ‖p s‖ ≤ -a*L := by
    have hl := Real.log_le_log (norm_pos_iff.mpr (h.nz t (right_mem_Icc.mpr h.ord))) ht
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne'
      (norm_ne_zero_iff.mpr (h.nz s (left_mem_Icc.mpr h.ord))), Real.log_rpow hp] at hl
    change _ ≤ -a*log w.h⁻¹
    rw [Real.log_inv]
    rarith [hl]
  obtain ⟨h₁,h₂⟩ := ok.good.test h hst
  exact ⟨by rarith [conv h₁], fun e => conv (h₂ e)⟩

lemma OK.gain (ok : OK) {s t : ℝ} {y p : ℝ → Y} (h : Run s t y p) :
    log ‖p t‖ - log ‖p s‖ ≤ q.ε/8*L ∧
    log ‖p t‖ - log ‖p s‖ ≤ q.ε/8*L - l.κ*(t-s-q.C*L) := by
  have hc := mul_pos hq.C ok.lp
  obtain ⟨n, hn⟩ := exists_nat_gt ((t-s)/(q.C*L))
  rw [div_lt_iff₀ hc] at hn
  induction n generalizing s with
  | zero =>
    push_cast at hn
    exfalso
    rarith [hn, h.ord]
  | succ n ih =>
    rcases le_total (t-s) (q.C*L) with hst|hst
    · have hs := (ok.log_test h hst).1
      exact ⟨hs, by rarith [hs, hl.κ * hst]⟩
    · have e : (s+q.C*L)-s=q.C*L := by rarith
      have hs : s ≤ s+q.C*L := by rarith [hc]
      have ht : s+q.C*L ≤ t := by rarith [hst]
      have hi := (ok.log_test (h.restrict le_rfl ht hs) e.le).2 e
      push_cast at hn
      obtain ⟨h₁,h₂⟩ := ih (h.restrict hs le_rfl ht) (by rarith [hn])
      exact ⟨by rarith [hi, h₁, hl.κ * hc], by rarith [hi, h₂]⟩

/-! ## Value function -/

def sign (z : Z) : ℝ :=
  if ((ag z.1).mulVec z.2.1) 0 ≤ 0 then 1 else -1

omit [Lab] [Scene] [UIdx] in
def mom (σ : ℝ) (z : Z) : Y := exp z.2.2 • σ • sp z.2.1

/-- Track from `z` to the point of `e`, ending with at least the
indicated log frequency (up to slack). -/
def Packed (z e : Z) : Prop :=
  z.1 ∈ core 2 ∧
  ∃ y p, Run (z.1 0) (e.1 0) y p ∧ y (z.1 0) = sp z.1 ∧ y (e.1 0) = sp e.1 ∧
    p (z.1 0) = mom (sign z) z ∧
    log ‖p (z.1 0)‖ ≤ z.2.2 + slack ∧ e.2.2 ≤ log ‖p (e.1 0)‖ + slack

def Action (z e : Z) : Prop := z = e ∨ Packed z e

def Success (e : Z) : Prop :=
  e.1 ∈ halo 3 ∧ (1+3*q.ε/5)*L ≤ e.2.2

open Classical in
def penalty (e : Z) : ℝ :=
  if Success e then 0 else L^2

lemma penalty_mem (e : Z) : penalty e ∈ Icc 0 (L^2) := by
  unfold penalty
  split
  · exact left_mem_Icc.mpr (sq_nonneg _)
  · exact right_mem_Icc.mpr (sq_nonneg _)

def score (x z e : Z) : ℝ :=
  μ * (e.2.2-z.2.2) + S * (e.1 0 - z.1 0) - penalty e - M * dist z x

def value (x : Z) : ℝ :=
  sSup {v | ∃ z e, Action z e ∧ score x z e = v}

variable {x z e : Z}

structure Gain (z e : Z) : Prop where
  time : z.1 0 ≤ e.1 0
  duration : e.1 0 - z.1 0 ≤ 2*q.D*L
  out : rad (sp e.1) < q.r₁ → rad (sp z.1) < q.r₁
  freq : e.2.2 - z.2.2 ≤ q.ε/6*L
  long : e.2.2 - z.2.2 ≤ q.ε/6*L - l.κ*(e.1 0 - z.1 0 - q.C*L)

lemma Action.gain (hs : Action z e) (ok : OK) : Gain z e := by
  rcases hs with rfl|⟨hz,y,p,h,yz,ye,-,hp,hf⟩
  · have he := mul_pos hq.ε.1 ok.lp
    have hc := mul_pos hq.C ok.lp
    exact ⟨le_rfl, by rarith [D_pos * ok.lp], id,
      by rarith [he], by rarith [he, hl.κ * hc]⟩
  obtain ⟨h₁,h₂⟩ := ok.gain h
  unfold slack at hp hf
  refine ⟨h.ord, ?_, ?_, ?_, ?_⟩
  · have ez := (core_sub (by norm_num) hz).2.1
    have ee := (h.mem _ (right_mem_Icc.mpr h.ord)).2.2
    change e.1 0 ≤ w.t at ee
    have ht : w.t - w.s ≤ 2*q.D*L := ok.good.length.2
    rarith [ez, ee, ht]
  · rw [← ye, ← yz]
    exact fun he => lt_of_not_ge fun hs =>
      he.not_ge (h.out ok.good.out (hq.r.trans hq.r₁) ok.out hs)
  · rarith [hp, hf, h₁, hq.ε.1 * ok.lp]
  · rarith [hp, hf, h₂, hq.ε.1 * ok.lp]

namespace OK

variable (ok : OK)
include ok

lemma score_bound (x : Z) (hs : Action z e) :
    score x z e ≤ top*L - penalty e - M * dist z x := by
  have g := hs.gain ok
  unfold score top
  rarith [μ_pos * g.freq, hS * g.duration]

lemma score_upper (x : Z) (hs : Action z e) :
    score x z e ≤ top*L := by
  rarith [ok.score_bound x hs, (penalty_mem e).1, mul_nonneg ok.nonneg (dist_nonneg (x:=z) (y:=x))]

lemma le_value (x : Z) (hs : Action z e) : score x z e ≤ value x :=
  le_csSup ⟨top*L, by rintro _ ⟨z,e,hs,rfl⟩; exact ok.score_upper x hs⟩ ⟨z,e,hs,rfl⟩

lemma lower (x : Z) : -penalty x ≤ value x := by
  simpa [score] using ok.le_value x (Or.inl (rfl : x=x))

lemma floor (x : Z) : -L^2 ≤ value x :=
  (neg_le_neg (penalty_mem x).2).trans (ok.lower x)

omit ok in
lemma value_le {a : ℝ} (ha : ∀ z e, Action z e → score x z e ≤ a) :
    value x ≤ a :=
  csSup_le ⟨_,x,x,Or.inl rfl,rfl⟩ (by rintro _ ⟨z,e,hs,rfl⟩; exact ha z e hs)

lemma value_le_near {a : ℝ}
    (ha : ∀ z e, Action z e → dist z x ≤ r → score x z e ≤ a) :
    value x ≤ a := by
  refine value_le fun z e hs => ?_
  rcases le_total (dist z x) r with hd|hd
  · exact ha z e hs hd
  have hm : M*r = 3*L^2 := div_mul_cancel₀ _ ok.rp.ne'
  have hl := ha x x (Or.inl rfl) (by simpa using ok.rp.le)
  simp [score] at hl
  rarith [ok.score_bound x hs, hl, hm, ok.nonneg * hd, ok.cap * ok.lp,
    (penalty_mem e).1, (penalty_mem x).2, sq_nonneg L]

lemma upper (x : Z) : value x ≤ top*L :=
  value_le fun _ _ hs => ok.score_upper x hs

lemma continuous : Continuous value := by
  have h (x y : Z) : value x - value y ≤ M * dist x y := by
    refine sub_le_iff_le_add.mpr (value_le fun z e hs => ?_)
    have h := ok.le_value y hs
    unfold score at *
    rarith [h, ok.nonneg * dist_triangle z x y]
  refine LipschitzWith.continuous (K:=⟨M,ok.nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h x y, dist_comm y x ▸ h y x⟩

end OK

omit [Lab] [Scene] [UIdx] in
lemma fst_dist (x y : Z) : dist x.1 y.1 ≤ dist x y := le_max_left _ _

/-! ## Size properties -/

def ψ : Z → ℝ := Mol.avg r value

namespace OK

variable (ok : OK)
include ok

lemma ready : Mol.Ready r value := Mol.ready r ok.continuous

lemma ψ_upper (x : Z) : ψ x ≤ top*L :=
  ok.ready.upper ok.rp (fun _ _ => ok.upper _)

omit ok [Lab] [Scene] [UIdx] in
lemma last_dist (x y : Z) : y.2.2 - x.2.2 ≤ dist y x :=
  (le_abs_self _).trans ((le_max_right (dist y.2.1 x.2.1) _).trans (le_max_right ..))

lemma ψ_final (hx : x.1 ∈ halo 2) (hf : (1+2*q.ε/3)*L ≤ x.2.2) :
    0 ≤ ψ x := by
  refine ok.ready.lower ok.rp fun y hd => le_trans ?_ (ok.lower y)
  have hy : Success y := by
    refine ⟨halo_near hx ((fst_dist ..).trans ?_), ?_⟩
    · rarith [hd, ok.wide, ok.rp]
    · rarith [last_dist y x, dist_comm y x, hd, ok.freq, hf, ok.rp]
  simp [penalty, hy]

lemma starts (hs : Action z e) (he : Success e) : z.1 ∈ core 2 := by
  rcases hs with rfl|p
  · exact core_mono (by norm_num)
      (ok.inc (halo_mono (by norm_num) he.1))
  · exact p.1

lemma ψ_trim (hx : x.1 ∉ core 1) : ψ x = -L^2 := by
  refine le_antisymm (ok.ready.upper ok.rp ?_)
    (ok.ready.lower ok.rp (fun _ _ => ok.floor _))
  intro y hd
  refine ok.value_le_near fun z e hs hz => ?_
  have hout : z.1 ∉ core 2 := by
    intro h
    apply hx
    refine core_near h ((fst_dist ..).trans ?_)
    rarith [dist_comm x z, dist_triangle z y x, hd, hz, ok.wide, ok.rp]
  have hn : ¬Success e := fun he => hout (ok.starts hs he)
  rcases hs with rfl|p
  · rw [score, penalty, ite_eq_right hn]
    rarith [mul_nonneg ok.nonneg (dist_nonneg (x:=z) (y:=y))]
  · exact (hout p.1).elim

lemma ψ_le {a : ℝ} (ha : -(L^2/2) ≤ a)
    (hs : ∀ z e, Action z e → Success e → dist z x ≤ 2*r →
      μ * (e.2.2-z.2.2) + S * (e.1 0 - z.1 0) ≤ a) :
    ψ x ≤ a := by
  refine ok.ready.upper ok.rp fun y hd =>
    ok.value_le_near fun z e h hz => ?_
  have hm := mul_nonneg ok.nonneg (dist_nonneg (x:=z) (y:=y))
  by_cases he : Success e
  · unfold score
    rarith [hs z e h he (by rarith [dist_triangle z y x, hd, hz]),
      (penalty_mem e).1, hm]
  · have hb := ok.score_bound y h
    rw [penalty, ite_eq_right he] at hb
    rarith [hb, ok.cap * ok.lp, ha, hm]

lemma ψ_low (hx : x.2.2 ≤ (1+q.ε/3)*L) : ψ x ≤ -(L^2/2) := by
  refine ok.ψ_le le_rfl fun z e h he hd => ?_
  exfalso
  rarith [he.2, (h.gain ok).freq, hx, hd, last_dist x z, ok.freq, ok.rp]

lemma early_long (hx : x.1 ∉ core 6) (hs : Action z e) (he : Success e)
    (hd : dist z x ≤ 2*r) :
    x.1 ∈ early ∧ q.D*L/2 ≤ e.1 0 - z.1 0 := by
  have g := hs.gain ok
  have dx : dist x.1 z.1 ≤ pad/2 := by
    refine (fst_dist ..).trans ?_
    rarith [dist_comm x z, hd, ok.wide, ok.rp]
  have ht : z.1 0 < w.s + 7*pad := by
    by_contra! hn
    have hz : z.1 ∈ core 7 := by
      refine ⟨?_, hn, ?_⟩
      · have hr : rad (sp e.1) < q.r₁ := by rarith [he.1.1, pad_r, pad_pos]
        rarith [g.out hr, pad_R, pad_pos]
      · rarith [g.time, he.1.2.2, pad_time, pad_pos]
    exact hx (core_near hz (by rarith [dx]))
  refine ⟨⟨core_near (ok.starts hs he) (by rarith [dx]), ?_⟩, ?_⟩
  · rarith [(abs_le.mp (time_lip x.1 z.1)).2, dx, ht, pad_time, pad_pos]
  · have len : q.D*L ≤ w.t - w.s := ok.good.length.1
    rarith [he.1.2.1, len, ht, pad_time, ok.long, pad_pos]

lemma ψ_far (hx : x.1 ∉ core 6) (hn : x.1 ∉ early) : ψ x ≤ -(L^2/2) :=
  ok.ψ_le le_rfl fun _ _ hs he hd => (hn (ok.early_long hx hs he hd).1).elim

lemma ψ_edge (hx : x.1 ∉ core 6) : ψ x ≤ -(q.A + q.P₀ + 2) * L := by
  refine ok.ψ_le (by rarith [ok.loss * ok.lp]) fun z e hs he hd => ?_
  have g := hs.gain ok
  have ht := (ok.early_long hx hs he hd).2
  have hD := div_pos (by norm_num : (0:ℝ)<100) hl.κ
  have ha : q.A + q.P₀ + 2 ≤ q.D := by rarith [hq.D, hD, hq.C]
  have hf : e.2.2 - z.2.2 ≤ -(l.κ*q.D*L/4) := by
    have he' : q.C + (q.ε/6)/l.κ ≤ q.D/4 := by
      have hr : (q.ε/6)/l.κ ≤ (100/l.κ)/4 := by
        rw [div_right_comm (100:ℝ)]
        exact div_le_div_of_nonneg_right (by rarith [hq.ε.2]) hl.κ.le
      rarith [hq.D, hr, hq.A, hq.P₀, hq.C]
    have h : q.ε/6 + l.κ*q.C ≤ l.κ*(q.D/4) := by
      rarith [hl.κ * he', div_mul_cancel₀ (q.ε/6) hl.κ.ne']
    rarith [g.long, hl.κ * ht, h * ok.lp]
  have dl := mul_pos D_pos ok.lp
  rarith [μ_pos * hf, high * dl, hS * g.duration, ha * ok.lp, hS * dl, dl]

end OK

/-! ## Decrease along tracks -/

omit [Lab] [Scene] [UIdx] in
def momD (σ : ℝ) (z v : Z) : Y :=
  exp z.2.2 • (σ • sp v.2.1 + v.2.2 • σ • sp z.2.1)

structure Admissible (z v : Z) (σ : ℝ) : Prop where
  mem : z.1 ∈ core 2
  sheet : sign z = σ
  nz : mom σ z ≠ 0
  lower : z.2.2 ≤ log ‖mom σ z‖ + slack
  upper : log ‖mom σ z‖ ≤ z.2.2 + slack
  vel : ‖sp v.1 - Bichar.vel (w.g z.1) (mom σ z)‖ ≤ η
  force : ‖momD σ z v - Bichar.force w.g z.1 (mom σ z)‖ ≤ η * ‖mom σ z‖

/-- Constant direction and sheet, admissible on a ball. -/
def Tube (x v : Z) : Prop :=
  v.1 0 = 1 ∧ ∃ σ, ∀ z, dist z x ≤ 4*r → Admissible z v σ

omit [Lab] [Scene] [UIdx] in
lemma line_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (z v : F) (t a : ℝ) :
    HasDerivAt (fun b => z + (b-t) • v) v a := by
  simpa only [one_smul] using!
    (((hasDerivAt_id a).sub_const t).smul_const v).const_add z

variable {v : Z} {d : ℝ}

lemma Tube.prepend (ht : Tube x v) (hs : Action z e)
    (hz : dist z x ≤ 3*r) (hd : 0 ≤ d) (hv : d * ‖v‖ ≤ r) :
    Action (z - d • v) e := by
  obtain ⟨ht,σ,hσ⟩ := ht
  let z₀ := z - d • v
  let t := z.1 0
  let s := z₀.1 0
  have st : s=t-d := by
    change t-d*v.1 0=_
    rw [ht, mul_one]
  have le : s ≤ t := by rarith [st,hd]
  let c (a : ℝ) := z + (a-t) • v
  let y (a : ℝ) := sp (c a).1
  let p (a : ℝ) := mom σ (c a)
  have adm {a} (ha : a ∈ Icc s t) : Admissible (c a) v σ := by
    apply hσ
    refine (dist_triangle _ z x).trans ?_
    unfold c
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hb : |a-t| ≤ d :=
      abs_le.mpr ⟨by rarith [st, ha.1], by rarith [ha.2, hd]⟩
    rarith [hb * norm_nonneg v, hv, hz]
  have ey (a : ℝ) : tx a (y a) = (c a).1 := by
    have h : (c a).1 0 = a := by
      change t + (a-t) * v.1 0 = _
      rw [ht]
      rarith
    exact (congrArg (tx · (y a)) h.symm).trans (tx_sp _)
  have dy (a : ℝ) : HasDerivAt y (sp v.1) a :=
    (line_deriv z.1 v.1 t a).sp
  have dp (a : ℝ) : HasDerivAt p (momD σ (c a) v) a := by
    rw [momD, smul_add, ← mul_smul (exp _) v.2.2]
    exact (line_deriv z.2.2 v.2.2 t a).exp.smul
      ((line_deriv z.2.1 v.2.1 t a).sp.const_smul σ)
  have run : Run s t y p := by
    refine ⟨le, ?_, fun _ ha => (adm ha).nz,
      fun a _ => (dy a).continuousAt.continuousWithinAt,
      fun a _ => (dp a).continuousAt.continuousWithinAt, ?_, ?_⟩
    · intro a ha
      rw [ey]
      exact core_sub (by norm_num) (adm ha).mem
    · intro a ha
      rw [ey]
      exact ⟨_, (dy a).hasDerivWithinAt, (adm (Ico_subset_Icc_self ha)).vel⟩
    · intro a ha
      rw [ey]
      exact ⟨_, (dp a).hasDerivWithinAt, (adm (Ico_subset_Icc_self ha)).force⟩
  have cs : c s = z₀ := by
    unfold c z₀
    rw [show s-t=-d by rarith [st], neg_smul, sub_eq_add_neg]
  have ct : c t = z := by simp [c]
  have zs : Admissible z₀ v σ := cs ▸ adm (left_mem_Icc.mpr le)
  have zt : Admissible z v σ := ct ▸ adm (right_mem_Icc.mpr le)
  have ys : y s = sp z₀.1 := congrArg (sp <| ·.1) cs
  have yt : y t = sp z.1 := congrArg (sp <| ·.1) ct
  have ps : p s = mom σ z₀ := congrArg (mom σ) cs
  have pt : p t = mom σ z := congrArg (mom σ) ct
  change Action z₀ e
  apply Or.inr
  unfold Packed
  rw [zs.sheet]
  rcases hs with rfl|⟨-,y',p',run',yt',ye',pt',-,pf⟩
  · exact ⟨zs.mem, y,p,run,ys,yt,ps, ps.symm ▸ zs.upper, pt.symm ▸ zt.lower⟩
  · rw [zt.sheet] at pt'
    obtain ⟨_,_,run'',ay,by',ap,bp⟩ := run.join run'
      (yt.trans yt'.symm) (pt.trans pt'.symm)
    exact ⟨zs.mem, _, _, run'', ay.trans ys, by'.trans ye', ap.trans ps,
      (ap.trans ps).symm ▸ zs.upper, bp.symm ▸ pf⟩

lemma Tube.step (ht : Tube x v) (ok : OK) (hd : 0 ≤ d) (hv : d * ‖v‖ ≤ r) :
    ψ (x + d • v) + d * (S + μ*v.2.2) ≤ ψ x := by
  refine ok.ready.compare ok.ready ok.rp fun w hw => ?_
  refine le_sub_iff_add_le.mp (ok.value_le_near fun z e hs dz => ?_)
  have hz : dist z x ≤ 3*r := by
    refine (dist_triangle z _ x).trans
      ((add_le_add dz (dist_triangle _ (x + d • v) x)).trans ?_)
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    rarith [hv, hw]
  have lo := ok.le_value (x-w) (ht.prepend hs hz hd hv)
  have he : dist (z-d • v) (x-w) = dist z (x+d • v-w) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  unfold score at lo ⊢
  rw [he, show (z-d • v).1 0 = z.1 0 - d*v.1 0 from rfl, ht.1,
    show (z-d • v).2.2 = z.2.2 - d*v.2.2 from rfl] at lo
  rarith [lo]

lemma Tube.decrease (ht : Tube x v) (ok : OK) :
    fderiv ℝ ψ x v + μ*v.2.2 ≤ -S := by
  have hd : Differentiable ℝ ψ := ok.ready.smooth.differentiable (by simp)
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [sub_zero] using line_deriv x v 0 0
  have he := (hd _).hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  simp only [zero_smul, add_zero] at he
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp
    he.hasDerivWithinAt
  refine le_sub_iff_add_le.mp (le_of_tendsto hs ?_)
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ), d * ‖v‖ ≤ r :=
    (continuousWithinAt_id.mul continuousWithinAt_const)
      (Iic_mem_nhds (by simpa using ok.rp))
  filter_upwards [self_mem_nhdsWithin, hv] with d hd hv
  simp only [slope_def_field, Function.comp_apply, zero_smul, add_zero, sub_zero]
  rw [div_le_iff₀ (mem_Ioi.mp hd)]
  rarith [ht.step ok (mem_Ioi.mp hd).le hv]

end

/-! ## Criterion for the escape weight -/

def Criterion : Prop :=
  ∀ (x n v f : Hy X) (a s : Hy ℝ), RayStep x n v f a →
    Ev (Tube (x,n,s) (kick n v f))

lemma bound {z : Hy Z} {N : ℝ} (hz : Ev (ψ z ≤ -N*L)) :
    exp (ψ z) ≲[b] h^N := by
  refine .of_le (.of_forall (Real.exp_pos _).le) ?_
  filter_upwards [hz, hpow_log N] with i hi he
  exact (Real.exp_le_exp.mpr hi).trans_eq he.symm

lemma bound_small {z : Hy Z} {N : ℝ} (hz : Ev (ψ z ≤ -(L^2/2))) :
    exp (ψ z) ≲[b] h^N := by
  apply bound
  filter_upwards [hz, Lp, Lhuge.const_lt (2*N)] with i hi hp hn
  rarith [hi, hp * hn]

theorem escape (hc : Criterion) : Escape ψ where
  reg z k := by
    obtain ⟨C,hC⟩ := Mol.avg_jet Z k
    have hb : max 1 |r⁻¹| ^ k * (C * L^2) ≲[b] 1 := by
      refine .mul_left (Budget.PowClosed.const k (.max .rfl ?_)) ?_
      · ugrow [rsub]
      · ugrow [Lsub]
    apply JetAt.of_bound hb
    filter_upwards [ok] with i ok
    refine ⟨(ok.ready.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      hC _ _ ok.ready _ (fun x => ?_) z⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨ok.floor x, by rarith [ok.upper x, ok.cap * ok.lp, sq_nonneg L]⟩
  trim := ok.mono fun hi _ => hi.ψ_trim
  upper := ⟨top, fun z => bound (by
    simp only [neg_neg]
    exact ok.mono fun hi => hi.ψ_upper z)⟩
  low _ _ hz := bound_small (filter_all _ => (¡ok).ψ_low ¡hz)
  edge _ hz := bound (filter_all _ => (¡ok).ψ_edge ¡hz)
  far _ _ hz hn := bound_small (filter_all _ => (¡ok).ψ_far ¡hz ¡hn)
  final _ hz hf := .of_le (.of_forall zero_le_one)
    (filter_all _ => Real.one_le_exp_iff.mpr ((¡ok).ψ_final ¡hz ¡hf))
  decrease x n v f a s hs :=
    filter_all _ => (¡(hc x n v f a s hs)).decrease ¡ok

end

/-! ## Verifying the criterion

Near the characteristic set, choose a sheet; we compare the given
direction to normalized bicharacteristic motion. Only low regularity
and a quadratic cone calculation are required; we keep errors smaller
than η throughout.
-/

open Bichar hiding mom

lemma quad_diff {A : Mat4} (ha : A.IsSymm) {n m : X} (he : sp n = sp m) :
    (n 0 - m 0) * (α A n + α A m) = 2 * (quad A n - quad A m) := by
  have hd (v : X) :
      (n 0 - m 0) * A.mulVec v 0 = bil A n v - bil A m v := by
    rw [← bil_sub_left]
    have hs : sp (n-m) = 0 := by rw [sp_sub, he, sub_self]
    rw [← tx_sp (n-m), hs, tx_single_zero, bil, single_dotProduct]
    rfl
  change _ * (2*A.mulVec n 0 + 2*A.mulVec m 0) = 2 * (bil A n n - bil A m m)
  rarith [hd n, hd m, bil_comm ha m n]

lemma wav_error {G : Mat4} (hg : Sliced G) (k : X)
    (hn : sp k ≠ 0) (ht : α G⁻¹ k ≤ 0) :
    dist k (wav G (sp k)) * |α G⁻¹ k| ≤ 2 * |quad G⁻¹ k| := by
  let m := wav G (sp k)
  have he : sp k = sp m := (sp_tx ..).symm
  have hd := quad_diff hg.isSymm.inv he
  have hw := wav_spec hg hn
  rw [show quad G⁻¹ m = 0 from hw.null, sub_zero] at hd
  have hm : α G⁻¹ m ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2) hw.neg.le
  have hs : sp (k-m) = 0 := by rw [sp_sub, he, sub_self]
  have hk : dist k m = |k 0 - m 0| := by
    rw [dist_eq_norm, ← tx_sp (k-m), hs, norm_tx, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_eq_abs]
    rfl
  change dist k m * _ ≤ _
  rw [hk]
  calc
    _ ≤ |k 0 - m 0| * |α G⁻¹ k + α G⁻¹ m| := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonpos ht, abs_of_nonpos (add_nonpos ht hm)]
      rarith [hm]
    _ = _ := by rw [← abs_mul, hd, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- Differentiate the dispersion relation at the lifted covector. -/
lemma lifted_force {g : Met} {x : X} (hx : Regular g x) {p : Y} (hp : p ≠ 0) :
    α (g x)⁻¹ (wav (g x) p) • force g x p =
      -sp (qGrad (grad (fun y => (g y)⁻¹) x) (wav (g x) p)) := by
  let A (y) := (g y)⁻¹
  let H (y) := ham (g y) p
  let k (y) := wav (g y) p
  have da : DifferentiableAt ℝ A x :=
    (hx.cd.matrix_inv hx.sliced.det_ne).differentiableAt (by decide)
  have dh : DifferentiableAt ℝ H x :=
    ((cd_ham hx.sliced hp).comp x (f:=fun y => (g y,p))
      (hx.cd.prodMk (contDiffAt_const (c:=p)))).differentiableAt (by decide)
  have dk : DifferentiableAt ℝ k x := dh.neg.tx (differentiableAt_const p)
  have he : (fun y => bil (A y) (k y) (k y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    hx.sliced_near.mono fun _ hy => (wav_spec hy hp).null
  ext i
  have dp : pd i.succ k x = tx (-pd i.succ H x) 0 :=
    (pd_tx dh.neg (differentiableAt_const p)).trans (by rw [pd_neg, pd_const])
  have hz : pd i.succ (fun y => bil (A y) (k y) (k y)) x = 0 := by
    unfold pd
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl
  rw [pd_bil da dk dk, bil_comm (show (A x).IsSymm from hx.sliced.isSymm.inv) (k x) (pd _ _ _),
    dp, tx_single_zero] at hz
  change 2 * (A x).mulVec (k x) 0 * (-pd i.succ H x) =
    -(bil (pd i.succ A x) (k x) (k x))
  simp only [bil, single_dotProduct] at hz ⊢
  rarith [hz]

lemma rise_smul (A : Mat4) (n : X) (c : ℝ) :
    rise A (c • n) = c • rise A n := by
  rw [rise, Matrix.mulVec_smul, smul_comm, rise]

lemma α_smul (A : Mat4) (n : X) (c : ℝ) : α A (c • n) = c * α A n := by
  rw [α, rise_smul]
  rfl

lemma qGrad_smul (D : GradMat) (n : X) (c : ℝ) :
    qGrad D (c • n) = c^2 • qGrad D n :=
  funext fun i => bil_smul_smul (D i) c n n

lemma signed_vel {G : Mat4} (hg : Sliced G) {p : Y} (hp : p ≠ 0) (σ : ℝ) :
    α G⁻¹ (σ • wav G p) • Bichar.vel G p = sp (rise G⁻¹ (σ • wav G p)) := by
  rw [α_smul, rise_smul, mul_smul, sp_smul, rise, raise_wav hg hp, sp_smul,
    sp_smul, tang, sp_tx, ← mul_smul (2:ℝ)]
  rfl

lemma signed_force {g : Met} {x : X} (hx : Regular g x) {p : Y}
    (hp : p ≠ 0) (σ : ℝ) :
    α (g x)⁻¹ (σ • wav (g x) p) • σ • force g x p =
      -sp (qGrad (grad (fun y => (g y)⁻¹) x) (σ • wav (g x) p)) := by
  rw [α_smul, qGrad_smul, sp_smul, ← smul_neg, ← lifted_force hx hp, smul_smul,
    smul_smul, show σ * _ * σ = σ^2 * α (g x)⁻¹ (wav (g x) p) by rarith]

lemma signed_dist {G : Mat4} (hg : Sliced G) (k : X) (σ : ℝ) (hs : |σ| = 1)
    (hn : sp (σ • k) ≠ 0) (ht : α G⁻¹ (σ • k) ≤ 0) :
    dist k (σ • wav G (sp (σ • k))) * |α G⁻¹ k| ≤ 2 * |quad G⁻¹ k| := by
  have hσ : σ^2 = 1 := by rw [← sq_abs, hs, one_pow]
  have he := wav_error hg _ hn ht
  have eq : quad G⁻¹ (σ • k) = quad G⁻¹ k := by
    change bil G⁻¹ _ _ = bil G⁻¹ k k
    rw [bil_smul_smul, hσ, one_mul]
  rw [eq, α_smul, abs_mul, hs, one_mul] at he
  have ed (w : X) : dist (σ • k) w = dist k (σ • w) := by
    calc
      _ = dist (σ • (σ • k)) (σ • w) := by rw [dist_smul₀, Real.norm_eq_abs, hs, one_mul]
      _ = _ := by rw [smul_smul, ← sq, hσ, one_smul]
  rwa [← ed]

section STEP
variable [Lab] [Scene]

abbrev slow : Accuracy := ⟨.base, η, ηpos, by ugrow [ηsmall]⟩

lemma down {d : Hy ℝ} (hd : d ≺[b] 1) : d ≺[slow.u] slow.e := by ugrow [hd,ηsub]

variable {x n v f : Hy X} {c : Hy ℝ} {P : Frame}

lemma near_coeff (hx : Ev (x ∈ core 4)) (hf : OnFrame x n P)
    (y : Hy X) (hd : dist x y ≺[slow.u] slow.e) :
    Ev (y ∈ core 2) ∧ Match slow P.1 (jet ag x) (jet ag y) := by
  have hpad : Ev (dist x y ≤ pad) := by ugrow [hd,ηsmall,pad_pos]
  have hy : Ev (y ∈ core 2) :=
    filter_all _ => core_near ¡hx (by rw [dist_comm]; rarith [¡hpad])
  refine ⟨hy, ?_⟩
  have m : Match slow P.1 (jet ag x) (jet w.a x) :=
    ⟨hf.principal.right, down hf.principal.symm.error⟩
  have hxy : dist (jet w.a x) (jet w.a y) ≺[slow.u] slow.e := by
    ugrow [hd, coeff_lip hx hpad, Match.distp (jet w.a x) (jet w.a y)]
  exact (m.trans_dist hxy).trans_dist (down (coeff_close
    (filter_all _ => core_sub (by norm_num) ¡hy)))

variable {y m : Hy X} {σ : ℝ}

lemma aligned (hs : RayStep x n v f c) (hf : OnFrame x n P)
    (hm : Match slow P.N n m)
    (hA : Match slow P.1 (jet ag x) (jet ag y))
    (hy : Ev (y ∈ w.full q)) (hσ : |σ| = 1)
    (ht : Ev (α (ag y) (σ • m) ≤ 0)) (hn : Ev (sp (σ • m) ≠ 0)) :
    ‖sp v - Bichar.vel (w.g y) (sp (σ • m))‖ ≺ η ∧
    ‖sp f - σ • force w.g y (sp (σ • m))‖ ≺ η ∧
    (n ⬝ᵥ f) ≲ 1 := by
  let p : Hy Y := sp (σ • m)
  let u : Hy Y := Bichar.vel (w.g y) p
  let g : Hy Y := σ • force w.g y p
  let k : Hy X := σ • wav (w.g y) p
  have ha : Match slow P.A (ag x) (ag y) := hA.fst
  have hd : Match slow P.D (grad ag x) (grad ag y) := hA.snd
  have hr : Ev (Regular w.g y) :=
    filter_all _ => (¡hw).regular _ ¡hy
  have ha₀ := Frame.α_ne hf.mem
  have ha₁ := near_unit (ha.α hm).right ha₀
  have hq : quad (ag y) m ≺[slow.u] slow.e := by
    have hh := (ha.quad hm).diff
    have he := down hs.char
    ugrow [hh,he]
  have hdist : Ev (dist m k * |α (ag y) m| ≤ 2 * |quad (ag y) m|) :=
    filter_all _ => signed_dist (¡hr).sliced m σ hσ ¡hn ¡ht
  have hk : Match slow P.N n k :=
    hm.trans_dist (by ugrow [ha₁,hq,hdist, Match.distp m k])
  have hc : Match slow (α P.A P.N) c (α (ag y) k) := by
    have hx : Match slow (α P.A P.N) c (α (ag x) n) :=
      (show Match slow _ (α (ag x) n) c from
        (Match.refl slow (ha.α hm).left).trans_dist
          (by simpa only [dist_comm] using down hs.alpha)).symm
    exact hx.trans (ha.α hk)
  have ci := hc.inv ha₀
  have cleft := hc.left.ev_ne (.const 0) ha₀
  have cright := hc.right.ev_ne (.const 0) ha₀
  have hv : Match slow ((α P.A P.N)⁻¹ • rise P.A P.N)
      v ((α (ag y) k)⁻¹ • rise (ag y) k) := by
    have m := ha.rise hk
    have he : dist (c • v) (rise (ag x) n) ≺[slow.u] slow.e := by
      simp only [dist_eq_norm]
      exact down hs.vel
    have he' : dist (rise (ag x) n) (c • v) ≺[slow.u] slow.e := by
      simpa only [dist_comm] using he
    exact ((ci.smul (m.symm.trans_dist he').symm).symm.replace
      (filter_all _ => inv_smul_smul₀ ¡cleft _)).symm
  have hf : Match slow ((α P.A P.N)⁻¹ • -qGrad P.D P.N)
      f ((α (ag y) k)⁻¹ • -qGrad (grad ag y) k) := by
    have m := (hd.qGrad hk).neg
    have he : dist (c • f) (-qGrad (grad ag x) n) ≺[slow.u] slow.e := by
      simp only [dist_eq_norm, sub_neg_eq_add]
      exact down hs.force
    have he' : dist (-qGrad (grad ag x) n) (c • f) ≺[slow.u] slow.e := by
      simpa only [dist_comm] using he
    exact ((ci.smul (m.symm.trans_dist he').symm).symm.replace
      (filter_all _ => inv_smul_smul₀ ¡cleft _)).symm
  have hve : Ev (α (ag y) k • u = sp (rise (ag y) k)) :=
    filter_all _ => signed_vel (¡hr).sliced ¡hn σ
  have hfe : Ev (α (ag y) k • g = -sp (qGrad (grad ag y) k)) :=
    filter_all _ => signed_force ¡hr ¡hn σ
  refine ⟨(hv.sp.replace (z:=u) ?_).sub_err.strict,
    (hf.sp.replace (z:=g) ?_).sub_err.strict, ?_⟩
  · filter_upwards [hve, cright] with i hi hc
    rw [sp_smul, ← hi, inv_smul_smul₀ hc]
  · filter_upwards [hfe, cright] with i hi hc
    rw [sp_smul, sp_neg, ← hi, inv_smul_smul₀ hc]
  · exact near_bound ((hm.left.prodMk hf.left).map_nhds
      (continuous_fst.dotProduct continuous_snd).continuousAt)

lemma to_admissible [UIdx] (y m : X) (l : ℝ) (n v f : X)
    (hy : y ∈ core 2) (he : sign (y,m,l) = σ) (hσ : |σ| = 1)
    (hp : sp (σ • m) ≠ 0)
    (hfq : |log ‖sp (σ • m)‖| ≤ slack)
    (hv : ‖sp v - Bichar.vel (w.g y) (sp (σ • m))‖ ≤ η)
    (hf : ‖sp f - σ • force w.g y (sp (σ • m))‖ +
      |n ⬝ᵥ f| * ‖m-n‖ ≤ η * ‖sp (σ • m)‖) :
    Admissible (y,m,l) (kick n v f) σ := by
  let p := sp (σ • m)
  let t := exp l
  let g := force w.g y p
  let d := n ⬝ᵥ f
  have ht : 0 < t := Real.exp_pos _
  have eq : log ‖t • p‖ = l + log ‖p‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      Real.log_mul ht.ne' (norm_ne_zero_iff.mpr hp), Real.log_exp]
  change |log ‖p‖| ≤ slack at hfq
  obtain ⟨hl,hu⟩ := abs_le.mp hfq
  refine ⟨hy, he, smul_ne_zero ht.ne' hp, ?_, ?_, ?_, ?_⟩
  · change l ≤ log ‖t • p‖ + slack
    rarith [hl, eq]
  · change log ‖t • p‖ ≤ l + slack
    rarith [hu, eq]
  · change ‖sp v - Bichar.vel (w.g y) (t • p)‖ ≤ η
    rw [vel_smul _ _ ht]
    exact hv
  · change ‖t • (σ • (sp f - d • sp n) + d • σ • sp m) -
      force w.g y (t • p)‖ ≤ η * ‖t • p‖
    rw [force_smul _ _ _ ht.le, ← smul_sub, norm_smul, norm_smul,
      mul_left_comm η]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    change ‖σ • (sp f - d • sp n) + d • σ • sp m - g‖ ≤ _
    have hσg : σ • σ • g = g := by
      rw [smul_smul, ← sq, ← sq_abs, hσ, one_pow, one_smul]
    rw [← hσg, smul_comm d σ, ← smul_add, ← smul_sub, norm_smul,
      Real.norm_eq_abs, hσ, one_mul]
    rw [show _ - d • sp n + d • sp m - σ • g =
      (sp f - σ • g) + d • sp (m-n) by rw [sp_sub, smul_sub]; abel]
    refine (norm_add_le ..).trans (le_trans ?_ hf)
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (norm_sp_le _) (abs_nonneg _))

lemma criterion : Criterion := by
  intro x n v f c s hs
  have hx : Ev (x ∈ w.full q) := filter_all _ => core_sub (by norm_num) ¡hs.mem
  obtain ⟨P,hP⟩ := exists_frame hx hs.unit hs.char
  obtain ⟨σ,hσ,hneg⟩ : ∃ σ : ℝ, |σ|=1 ∧ σ * α P.A P.N < 0 := by
    rcases (Frame.α_ne hP.mem).lt_or_gt with h|h
    · exact ⟨1, abs_one, by rarith [h]⟩
    · exact ⟨-1, by simp, by rarith [h]⟩
  suffices h : Ev (∀ z : Z, dist z (x,n,s) ≤ 4*r →
      Admissible z (kick n v f) σ) from
    filter_all _ => ⟨¡hs.time, σ, ¡h⟩
  refine ev_forall.mpr fun z => ev_imp.mpr fun hd => ?_
  let y : Hy X := z.1
  let m : Hy X := z.2.1
  let t : Hy ℝ := z.2.2
  have hr : r ≺[slow.u] slow.e := by unfold r; ugrow [ηpos,Lbig]
  have hx : Ev (dist x y ≤ 4*r) :=
    filter_all _ => by
      rw [dist_comm]
      exact (fst_dist z (x,n,s)).trans ¡hd
  obtain ⟨hy,hA⟩ := near_coeff hs.mem hP y (by ugrow [hr,hx,Match.distp x y])
  have hm : Match slow P.N n m := by
    refine ⟨hP.direction, ?_⟩
    have hn : Ev (dist n m ≤ 4*r) :=
      filter_all _ => by
        rw [dist_comm]
        exact le_trans ((le_max_left _ (dist t s)).trans (le_max_right (dist y x) _)) ¡hd
    ugrow [hr,hn,Match.distp n m]
  have ha : Match slow P.A (ag x) (ag y) := hA.fst
  have ht := ((Near.const σ).mul (ha.α hm).right).ev_lt (.const 0) hneg
  have ht' : Ev (α (ag y) (σ • m) ≤ 0) :=
    filter_all _ => by rw [α_smul]; exact (¡ht).le
  have he : Ev (sign (y,m,t) = σ) := by
    filter_upwards [ht] with i hi
    change σ * (2 * (ag y).mulVec m 0) < 0 at hi
    change (if (ag y).mulVec m 0 ≤ 0 then 1 else -1) = σ
    rcases (abs_eq zero_le_one).mp hσ with rfl|rfl
    · exact ite_eq_left (by rarith [hi])
    · exact ite_eq_right (by rarith [hi])
  have hp := ((Match.const slow σ).smul hm).sp.right
  have hpn : sp (σ • P.N) ≠ 0 :=
    smul_ne_zero (abs_pos.mp (hσ.symm ▸ one_pos)) (Frame.sp_ne hP.mem)
  have np := hp.ev_ne (.const 0) hpn
  have np₀ := (norm_pos_iff.mpr hpn).ne'
  obtain ⟨hv,hf,hb⟩ := aligned hs hP hm hA
    (filter_all _ => core_sub (by norm_num) ¡hy) hσ ht' np
  have hl := near_bound (hp.norm.map_nhds (Real.continuousAt_log np₀))
  have e₁ : Ev (|log ‖sp (σ • m)‖| ≤ slack) := by
    unfold slack
    ugrow [hl,hq.ε.1,Lbig,Lp]
  have e₂ : Ev (‖sp v - Bichar.vel (w.g y) (sp (σ • m))‖ ≤ η) := by ugrow [hv,ηpos]
  have e₃ : Ev (‖sp f - σ • force w.g y (sp (σ • m))‖ +
      |n ⬝ᵥ f| * ‖m-n‖ ≤ η * ‖sp (σ • m)‖) := by
    ugrow [hf,hb,near_unit hp.norm np₀,hm.symm.sub_err.strict,ηpos]
  exact filter_all _ => to_admissible y m t n v f ¡hy ¡he hσ ¡np ¡e₁ ¡e₂ ¡e₃

end STEP

end Inner.Bellman

namespace Inner

theorem makeWeightTheory : WeightTheory where
  escape := ⟨Bellman.ψ, Bellman.escape Bellman.criterion⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.High.Inner.makeWeightTheory

end Inner

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High
