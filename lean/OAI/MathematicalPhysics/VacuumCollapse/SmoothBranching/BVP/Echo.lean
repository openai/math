module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Travel

/-!
# Lateral variations: exponential transmission estimate

Given two exact paths and estimates of their separation at the
ends, with a decaying exponential weight from one end to the
other, we show that the estimate propagates along the flight for
*relative* separation (directions and log frequencies).
By also charging for frequency changes, this gives a decaying
estimate for absolute separation, as needed in calibrations.

The basic argument at the seams is about two-sided recurrence
rather than either stable or unstable propagation separately:
the near diagonal step estimate has a gap around the chosen
exponential rate. A weighted maximum cannot occur in between.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow Ultra.UPar

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar

def distance (s : End) (l t v : ℝ) : ℝ :=
  match s with
  | .stable => v-l
  | .unstable => t-v

variable {s : End} {l t u v x : Hy ℝ}

lemma distance_nonneg (s : End) (h : Ev (v ∈ Icc l t)) : Ev (0 ≤ distance s l t v) := by
  cases s
  · exact h.mono fun g => sub_nonneg.mpr g.1
  · exact h.mono fun g => sub_nonneg.mpr g.2

def echo (d : Hy ℝ) : Hy ℝ := Real.exp (-0.4 * Λ * d)

variable [Scale] [Rig]

def tail : Hy (ℝ → ℝ) := fun d => Real.exp (-0.6 * r.rate * d)
def tone : Hy (End → ℝ → ℝ → ℝ → ℝ) := fun s l t v => tail (distance s l t v)
abbrev note (s : End) (l t x v : Hy ℝ) : Cut := toll (tone s l t v * x)

lemma tail_pos : Ev (0 < tail v) := .of_forall (Real.exp_pos _)
lemma tone_pos : Ev (0 < tone s l t v) := tail_pos

lemma tail_zero : Ev (tail 0 = 1) := .of_forall (by simp [tail])
lemma tail_add {a b c : Hy ℝ} (e : Ev (a + b = c)) : Ev (tail a * tail b = tail c) :=
  e.mono fun g => by rw [← g]; simp only [tail,mul_add,Real.exp_add]

lemma tail_period : Ev (tail r.P = ripple) :=
  .of_forall (by intro; simp only [tail,ripple,pulse,mul_assoc])

lemma tail_less (g : Ev (u ≤ v)) : tail v ≲[Y] tail u := by
  have h : Ev (tail v ≤ tail u) := filter_all _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ¡g (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (¡rate.pos).le))
  ugrow [h,tail_pos (v := v)]

lemma tone_cost (s : End) (m : Ev (v ∈ Icc l t)) : tone s l t v ≲[Y] 1 :=
  (tail_less (distance_nonneg s m)).trans (by ugrow [tail_zero])

lemma tail_echo (g : Ev (0 ≤ v)) :
    tail v ≲[Y] echo v ∧ Real.exp v * tail v ≲[Y] echo v := by
  have a : Ev (1 + -0.6 * r.rate ≤ -0.4 * Λ) := by upar [raw.rate]
  have h : Ev (Real.exp v * tail v ≤ echo v) := filter_all _ => by
    rw [tail, ←Real.exp_add]
    apply Real.exp_le_exp.mpr
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right ¡a ¡g
  constructor <;> ugrow [h,tail_pos (v := v),g.mono Real.one_le_exp]

lemma tail_short (e : Short u v) : tail u ≐[Y] tail v := by
  have b : Lim (-0.6 * r.rate * (v-u)) :=
    Lim.of_real (by unfold Short at e; ugrow [e,rate.unit])
  have g : Clear (tail (v-u)) := b.exp
  ugrow [tail_add (.of_forall (sub_add_cancel v u)),g.unit]

lemma tone_short (s : End) (l t : Hy ℝ) (e : Short u v) :
    tone s l t u ≐[Y] tone s l t v := by
  apply tail_short
  unfold Short at *
  cases s
  · simpa only [distance, sub_sub_sub_cancel_right] using e
  · simpa only [distance, sub_sub_sub_cancel_left] using Short.symm e

lemma note_tiny (s : End) (m : Ev (v ∈ Icc l t)) (e : x ≈₀ 0) :
    tone s l t v * x ≺[Y] 1 := by ugrow [tone_cost s m,e.tiny_zero]

lemma Gap.shift {E : Type} [NormedAddCommGroup E] {a b : Hy E}
    (g : Gap (note s l t x u) a b) (e : Short u v) :
    Gap (note s l t x v) a b :=
  g.bound.trans (by ugrow [tone_short s l t e])

/-- Endpoint weight. -/
lemma tone_lower (s : End) (m : Ev (v ∈ Icc l t)) :
    tail (t - l) ≲[Y] tone s l t v :=
  tail_less (m.mono fun m => by
    cases s
    · exact sub_le_sub_right m.2 _
    · exact sub_le_sub_left m.1 _)

lemma tone_left : Ev (tone .stable l t l = 1) := by simpa only [tone,distance,sub_self] using tail_zero
lemma tone_right : Ev (tone .unstable l t t = 1) := by simpa only [tone,distance,sub_self] using tail_zero

lemma tone_step_left (e : Ev (r.P + u = v)) :
    Ev (ripple * tone .stable l t u = tone .stable l t v) :=
  filter_all _ => by
    rw [← ¡tail_period]
    exact ¡(tail_add (show Ev (r.P + (u-l) = v-l) from e.mono fun g => by rw [←g]; ring))

lemma tone_step_right (e : Ev (r.P + u = v)) :
    Ev (ripple * tone .unstable l t v = tone .unstable l t u) :=
  filter_all _ => by
    rw [← ¡tail_period]
    exact ¡(tail_add (show Ev (r.P + (t-v) = t-u) from e.mono fun g => by rw [←g]; ring))

/-! ## Weighted maximum principle -/

/-- The middle value is a maximum with respect to one of the weights. -/
def crest [UIdx] (a b c : ℝ) : Prop :=
  (ripple * a ≤ b ∧ c ≤ ripple * b) ∨ (a ≤ ripple * b ∧ ripple * c ≤ b)

section
variable [UIdx] {a b c : ℝ}

lemma crest.left (k : crest a b c) (p : 0 < ripple) (r : ripple < 1) (h : 0 ≤ b) :
    ripple * a ≤ b := by
  rcases k with h|⟨e,_⟩
  · exact h.1
  have g : ripple * b ≤ b := mul_le_of_le_one_left h r.le
  exact (mul_le_mul_of_nonneg_left (e.trans g) p.le).trans g

lemma crest.symm (k : crest a b c) : crest c b a :=
  (Or.symm k).imp And.symm And.symm

lemma crest_left {x y z : ℝ} (yg : 0 < y) (xg : 0 < x) (zg : 0 < z)
    (p : ripple * x = y) (q : ripple * y = z)
    (ha : a / x ≤ b / y) (hc : c / z ≤ b / y) :
    crest a b c := by
  rw [div_le_div_iff₀ xg yg, ← p] at ha
  rw [div_le_div_iff₀ zg yg, ← q] at hc
  exact Or.inl ⟨le_of_mul_le_mul_right (by rarith [ha]) xg,
    le_of_mul_le_mul_right (by rarith [hc]) yg⟩
end

lemma tone_crest {w a b c : Hy ℝ} (p : Ev (r.P + u = v)) (q : Ev (r.P + v = w))
    (left : Ev (a / tone s l t u ≤ b / tone s l t v))
    (right : Ev (c / tone s l t w ≤ b / tone s l t v)) :
    Ev (crest a b c) := by
  cases s
  · exact filter_all _ => crest_left ¡tone_pos ¡tone_pos ¡tone_pos
      ¡(tone_step_left p) ¡(tone_step_left q) ¡left ¡right
  · exact filter_all _ => (crest_left ¡tone_pos ¡tone_pos ¡tone_pos
      ¡(tone_step_right q) ¡(tone_step_right p) ¡right ¡left).symm

variable [Span] {i : Hy ℤ} {k : Hy ℕ}

omit [Scale] [Rig] in
lemma Ix.max (f : Hy (ℕ → ℝ)) :
    ∃ j : Hy ℕ, Ix j ∧ Ev (∀ k ≤ n, f k ≤ f j) := by
  simpa only [ev_exists,ev_and, Ix,Finset.mem_Iic] using
    Ev.of_forall ((Finset.Iic n).exists_max_image f ⟨n,Finset.mem_Iic.mpr le_rfl⟩)

omit [Scale] [Rig] in
lemma peak_trichotomy (f : Hy (ℕ → ℝ)) :
    Ev (∀ k ≤ n, f k ≤ f 0) ∨ Ev (∀ k ≤ n, f k ≤ f n) ∨
    ∃ j : Hy ℕ, Pre j ∧ Pre (j+1) ∧ Ev (∀ k ≤ n, f k ≤ f (j+1)) := by
  obtain ⟨j,hj,h⟩ := Ix.max f
  suffices Ev ((∀ k ≤ n, f k ≤ f 0) ∨ (∀ k ≤ n, f k ≤ f n) ∨
      ∃ j, j < n ∧ j+1 < n ∧ ∀ k ≤ n, f k ≤ f (j+1)) by
    simpa only [Pre,ev_or,ev_exists,ev_and] using this
  filter_upwards [hj.ev,h] with _ g h
  by_cases e : j = n
  · exact Or.inr (Or.inl (by rw [e] at h; exact h))
  cases v : j with
  | zero => rw [v] at h; exact Or.inl h
  | succ u =>
    rw [v] at h
    exact Or.inr (Or.inr ⟨u,by omega,by omega,h⟩)

lemma peak {E : Type} [NormedAddCommGroup E] (f g : Hy (ℕ → E))
    (left : Gap (note s l t x (slot i 0)) (f 0) (g 0))
    (right : Gap (note s l t x (slot i n)) (f n) (g n))
    (step : ∀ j : Hy ℕ, Pre j → Pre (j+1) →
      Ev (crest ‖f j - g j‖ ‖f (j+1) - g (j+1)‖ ‖f (j+2) - g (j+2)‖) →
      Gap (note s l t x (slot i (j+1))) (f (j+1)) (g (j+1)))
    (hk : Ix k) :
    Gap (note s l t x (slot i k)) (f k) (g k) := by
  let q : Hy (ℕ → ℝ) := fun j => ‖f j - g j‖ / tone s l t (slot i j)
  have p (j : Hy ℕ) : Ev (0 < tone s l t (slot i j)) := tone_pos
  suffices ∃ j : Hy ℕ, Ev (∀ k ≤ n, q k ≤ q j) ∧
      Gap (note s l t x (slot i j)) (f j) (g j) by
    obtain ⟨j,h,m⟩ := this
    have e : Ev (q k ≤ q j) := filter_all _ => (¡h) k ¡hk.ev
    unfold q at e
    change _ ≲[Y] _
    ugrow [e,m.bound,p k,p j]
  rcases peak_trichotomy q with a|a|⟨j,u,v,a⟩
  · exact ⟨_,a,left⟩
  · exact ⟨_,a,right⟩
  · refine ⟨_,a,step j u v (tone_crest (s := s) (l := l) (t := t)
      (u := slot i j) slot_next slot_next ?_ ?_)⟩
    · exact filter_all _ => (¡a) j ¡u.here.ev
    · exact filter_all _ => (¡a) _ ¡v.next.ev

omit [Span] in
lemma crest_cost {c : Cut} {u v w u' v' w' : Hy ℝ}
    (k : Ev (crest ‖u-u'‖ ‖v-v'‖ ‖w-w'‖))
    (a : Gap c (v-u) (v'-u')) (b : Gap c (w-v) (w'-v')) :
    Gap c v v' := by
  have t : Ev ((1-ripple) * ‖v-v'‖ ≤ ‖v-u-(v'-u')‖ + ‖w-v-(w'-v')‖) := by
    filter_upwards [k] with _ k
    rw [sub_sub_sub_comm, sub_sub_sub_comm w]
    rcases k with ⟨_,k⟩ | ⟨k,_⟩
    · rarith [k,(norm_gain (w-w') (v-v')).2,norm_nonneg (v-v'-(u-u'))]
    · rarith [k,(norm_gain (v-v') (u-u')).1,norm_nonneg (w-w'-(v-v'))]
  exact c.pair a b (by ugrow [t,ripple_slack.pos,ripple_slack.unit])

omit [Span] in
lemma crest_BP [UIdx] {a b : BP × BP} {x y z : BP}
    (k : crest ‖x‖ ‖y‖ ‖z‖) (r : ripple < 1) (p : 0 < σ) (q : σ < ripple)
    (e : deviation a < 1 - ripple) (g : deviation b < 1 - ripple)
    (h : Step a x) (j : Step b y) (A : T a x = y) (B : T b y = z) :
    y = 0 := by
  by_contra f
  have m := norm_pos_iff.mpr f
  have left := k.left (p.trans q) r m.le
  have right := k.symm.left (p.trans q) r m.le
  suffices ‖y‖ < ‖y‖ from lt_irrefl _ this
  have lt (u : ℝ) (l : ripple * u ≤ ‖y‖) : σ * u < ‖y‖ := by
    rcases le_or_gt u 0 with v|v
    · exact (mul_nonpos_of_nonneg_of_nonpos p.le v).trans_lt m
    · exact (mul_lt_mul_of_pos_right q v).trans_le l
  nth_rw 1 [Prod.norm_def]
  refine max_lt ?_ ?_
  swap
  · by_contra! cone
    have rise := (j.exact cone).2.trans (norm_snd_le _)
    rw [B,inv_mul_le_iff₀ p] at rise
    exact (lt _ right).not_ge rise
  rcases k with ⟨_,zlo⟩|⟨xlo,_⟩
  · rw [Prod.norm_def]
    refine max_lt ?_ ((A ▸ h.px).trans_lt (lt _ left))
    have u := norm_gain z.1.1 y.1.1
    have ax := j.ax; rw [B, ← Real.norm_eq_abs] at ax
    rarith [zlo, norm_fst_le z.1, norm_fst_le z, ax, u.2,g*m]
  · have u := h.fore; rw [A] at u
    have xm : ‖x‖ < ‖y‖ := xlo.trans_lt (mul_lt_of_lt_one_left m r)
    rarith [xlo,r*xm,e*(norm_nonneg x),u]

lemma adjacent_symm (e : Ev (adjacent i l t u v)) :
    Ev (adjacent i l t v u) :=
  e.mono fun g => ⟨g.2.1,g.1,by rw [abs_sub_comm]; exact g.2.2⟩

variable {f g : Hy Track}

lemma Train.clean {c : Cut} (h : Train i l t 0 f)
    (m : Ev (adjacent i l t u v)) :
    Beat c u v f := by
  have e : Ev (|f.err r.clamp u v| ≤ |0|) :=
    filter_all _ => (¡h.cost) u v ¡m
  exact { h.beat m with fee := c.down c.zero (by ugrow [e]) }

def Flags (c : Cut) (e e' : Hy Phase) :=
  Gap c (normed e) (normed e') ∧ Gap c (ℓ e) (ℓ e')

omit [Scale] [Rig] [Span] in
lemma flags {a : Hy ℝ} {e e' : Hy Phase} (p : Bright e')
    (h : Gap (toll a) e e') (small : a ≺[Y] 1) :
    Flags (toll a) e e' :=
  let q := p.halo (h.halo small)
  ⟨h.normed q p,h.ell q p⟩

variable [Room] {a b : Hy (ℕ → BP)}

structure Twins (i : Hy ℤ) (s : End) (l t x : Hy ℝ) (f g : Hy Track)
    (a b : Hy (ℕ → BP)) : Prop where
  tiny : x ≈₀ 0
  fwd : Ride i l t 0 f a
  ctr : Ride i l t 0 g b
  left : Flags (note s l t x l) (f l) (g l)
  right : Flags (note s l t x t) (f t) (g t)

namespace Twins

variable (h : Twins i s l t x f g a b)
include h

lemma strip : Strip i l t := h.fwd.strip

lemma move (m : Ev (adjacent i l t u v))
    (d : Flags (note s l t x u) (f u) (g u)) :
    Flags (note s l t x v) (f v) (g v) :=
  let j := h.strip.short m
  ⟨((h.fwd.clean m).compare (h.ctr.clean m) (d.1.shift j)).1,
    (h.fwd.clean m).propagate (h.ctr.clean m) (d.1.shift j) (d.2.shift j)⟩

lemma first : Flags (note s l t x (slot i 0)) (f (slot i 0)) (g (slot i 0)) :=
  h.move (adjacent_symm (h.strip.first Ix.zero.stop)) h.left

lemma last : Flags (note s l t x (slot i n)) (f (slot i n)) (g (slot i n)) :=
  h.move (adjacent_symm (h.strip.last Ix.last.stop)) h.right

lemma deck (hk : Ix k) : In 2 (a k,b k) :=
  ((h.fwd.size hk).pair (h.ctr.size hk)).widen _

variable [CellAPI]

lemma recover (hk : Ix k)
    (d : Flags (note s l t x (slot i k)) (f (slot i k)) (g (slot i k))) :
    Gap (note s l t x (slot i k)) (a k) (b k) :=
  let dn := (Gap.eq (h.fwd.sample hk)).symm.trans (d.1.via (h.ctr.sample hk))
  let nr := dn.halo (note_tiny s (h.strip.mem hk.stop) h.tiny)
  (Gap.eq (coord_dir (h.deck hk).fst)).symm.trans (coord_gap (h.deck hk).snd nr dn)

variable [Cabin]

lemma chord (hk : Pre k) :
    Ev (T (a k,b k) (a k - b k) = a (k+1) - b (k+1)) :=
  let d := h.deck hk.here
  filter_all _ => by rw [¡(h.fwd.step hk).exact_of_zero, ¡(h.ctr.step hk).exact_of_zero,
    ¡(chord_F d.fst d.snd)]

lemma pass (hk : Ix k) :
    Gap (note s l t x (slot i k)) (a k) (b k) := by
  refine peak a b (h.recover .zero h.first) (h.recover .last h.last) ?_ hk
  intro j u v c
  have dev {k : Hy ℕ} (hk : Ix k) : Ev (deviation (a k,b k) < 1 - ripple) :=
    filter_all _ => by
      rarith [¡(deviation_slack (h.deck hk)), (¡slack_spec).2.2.2.2, ¡ripple_lt]
  refine Gap.eq ?_
  exact filter_all _ => sub_eq_zero.mp
    (crest_BP ¡c ¡ripple_lt ¡σ_pos ¡σ_ripple ¡(dev u.here) ¡(dev v.here)
      ((¡(step (h.deck u.here))) _) ((¡(step (h.deck v.here))) _) ¡(h.chord u) ¡(h.chord v))

lemma dir (hk : Ix k) :
    Gap (note s l t x (slot i k)) (f.dir (slot i k)) (g.dir (slot i k)) :=
  let d := dir_gap (h.deck hk).fst (h.deck hk).snd (h.pass hk)
  ((Gap.eq (h.fwd.sample hk)).trans d).trans (Gap.eq (h.ctr.sample hk)).symm

lemma seam (hk : Ix k) :
    Flags (note s l t x (slot i k)) (f (slot i k)) (g (slot i k)) := by
  let p : Hy (ℕ → ℝ) := fun j => ℓ (f (slot i j))
  let q : Hy (ℕ → ℝ) := fun j => ℓ (g (slot i j))
  have shift {k : Hy ℕ} (hk : Pre k) :
      Gap (note s l t x (slot i k)) (p (k+1) - p k) (q (k+1) - q k) :=
    let m := h.strip.step hk
    ((h.fwd.clean m).compare (h.ctr.clean m) (h.dir hk.here)).2
  exact ⟨h.dir hk, peak p q h.first.2 h.last.2
    (fun _ u v c => crest_cost c ((shift u).shift (h.strip.short (h.strip.step u))) (shift v)) hk⟩

lemma relative (m : Ev (v ∈ Icc l t)) : Flags (note s l t x v) (f v) (g v) :=
  let ⟨_,hk,j⟩ := h.strip.reach m
  h.move j (h.seam hk)

lemma absolute (m : Ev (v ∈ Icc l t))
    (cost : ‖(g v).2‖ ≲[Y] Real.exp (distance s l t v)) :
    Gap (toll (echo (distance s l t v) * x)) (f v) (g v) := by
  obtain ⟨d,e⟩ := h.relative m
  have p : tone s l t v ≲[Y] echo (distance s l t v) :=
    (tail_echo (distance_nonneg s m)).1
  have q : Real.exp (distance s l t v) * tone s l t v ≲[Y] echo (distance s l t v) :=
    (tail_echo (distance_nonneg s m)).2
  refine Gap.pair (d.fst.bound.trans (by ugrow [p]))
    ((momentum_gap (h.fwd.ne m) (h.ctr.ne m) ?_).trans ?_)
  · exact Lim.of_real (by ugrow [(e.halo (note_tiny s m h.tiny)).tiny])
  · ugrow [q,d.bound,e.bound,cost,rad_size (g v).2]

end Twins

/-! ### Comparing the last weight with the exponential seam error -/

omit [Room]

lemma Strip.time_tail (h : Strip i l t) :
    tail (t-l) ≐[Y] Real.exp (-(0.6*pulse)*n) := by
  have p : Short (n*r.P) (t-l) := by
    have a := h.front
    have b := h.back
    have e : Ev ((t-l)-n*r.P = (slot i 0 - l) + (t - slot i n)) :=
      .of_forall (by intro; unfold slot Reel.seam; push_cast; ring)
    unfold Short at *
    ugrow [a,b,e]
  have e : Ev (tail (n*r.P) = Real.exp (-(0.6*pulse)*n)) :=
    .of_forall (by intro; unfold tail pulse; congr 1; ring)
  ugrow [e, tail_short p]

lemma Strip.faint (h : Strip i l t) : tail (t-l) ≺[Y] 1 :=
  fun e => exp_tiny ((Clear.const 0.6).mul pulse_clear) ((e.trans h.time_tail.1).mono pay)

lemma Strip.overtone (h : Strip i l t) : S ≺[poly] tail (t-l) := by
  have a : Clear (1 - haze/2 - 0.6) :=
    .std (std_haze.map fun x => 1-x/2-0.6) (by upar)
  have e : Ev (S = Real.exp (-((1 - haze/2 - 0.6)*pulse)*n) * Real.exp (-(0.6*pulse)*n)) :=
    .of_forall (by
      intro; unfold S σ; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring)
  ugrow [exp_tiny (a.mul pulse_clear),e,h.time_tail.2.mono pay,
    show Ev (0 < tail (t-l)) from tail_pos]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
