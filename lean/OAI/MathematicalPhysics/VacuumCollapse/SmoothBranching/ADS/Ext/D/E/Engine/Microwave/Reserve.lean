module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Display
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Latch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Mosaic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The reserve launches

Implementing the blank-plus-marker Star rule. Including analytic checks
on the Spark side and joint readability. We describe the design for
a fixed day and take its leaf-price and currency parameters as inputs;
comparison with actual economics comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Place Aurora
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

structure Reserve (a : Atlas b) (d : Date b.page) where
  fee : Part → ℝ
  base : Part → K
  price (i) : Price (fee i) (base i)
  apron : a.Cell → K
  apron_lift : Lifts apron
  apron_price (c) : Price 0 (apron c)
  apron_book {c} : apron c ≠ 0 → Age.Ap b (d.val + 0.85) (a.y c)
  apron_one {c} : Age.Ap b (d.val + 0.75) (a.y c) → apron c = 1
  stencil : Stencil a.hush
  rates : Display.Rates b
  beta : a.Cell → K
  beta_exact (c) : ExactPrice 0 (beta c)
  ready {c} : a.purpose c = .star d → Display.Ready a c d
  lift (p z) : LiftsOn (fun c => Display.mask rates a c d stencil (beta c) p z)
    {c | a.purpose c = .star d}

namespace Reserve

variable {a : Atlas b} {d : Date b.page}
variable (r : Reserve a d)
variable (c : a.Cell) (p : Pixel b.page) (F : AXJet b.page)

def mask := Display.mask r.rates a c d r.stencil (r.beta c) p

def order : Text :=
  fun v x => tile a c x • ∑ z, r.mask c p z • F v x z

lemma order_zero : r.order c p 0 = 0 := by
  funext v x; simp [order]

lemma order_add (G) : r.order c p (F+G) = r.order c p F + r.order c p G := by
  funext v x; simp [order, smul_add, Finset.sum_add_distrib]

lemma order_smul (q : KC) : r.order c p (q • F) = q • r.order c p F := by
  funext v x
  simp only [order,Pi.smul_apply,smul_comm _ q,Finset.smul_sum]

section Order

variable (m : Mosaic a)
include m

lemma order_price [IntegrationTheory] (hc : a.purpose c = .star d) {q} (hp : Price q F)
    (v x) : Price (-(3*b.i 9)+q) (r.order c p F v x) := by
  have h z : Price (-(3*b.i 9)) (r.mask c p z) :=
    (r.ready hc).mask_price p r.rates r.stencil (r.beta_exact c) z
  simpa only [zero_add, order] using (m.price c x).smul
    (Price.sum (s := Finset.univ) fun z _ => (h z).smul (hp v x z))

lemma order_focus {v x} (ne : r.order c p F v x ≠ 0) :
    Focus a c x ∧ F v x ≠ 0 := by
  constructor
  · exact m.focus fun e => ne (by rw [order,e,zero_smul])
  · exact fun e => ne (by simp [order,e])

variable {F} {w : Widths} (hf : F.Valid a d w)
include hf

lemma order_valid (le : b.blank ≤ w.x) : Text.Valid b (r.order c p F) w where
  lift :=
    ((LiftsOn.const c).pair LiftsOn.id.snd |>.post m.lift).smul
      (.sum fun z _ => (LiftsOn.const _).smul (hf.page z).lift)
  deck ht hz v x := by
    unfold order; rw [m.slide]
    congr 1
    exact Finset.sum_congr rfl fun z _ => congrArg (_ • ·) ((hf.page z).deck ht hz v x)
  hol v x :=
    ((m.hol w le c x).comp (Hol.id.snd) (fun _ hz => hz.2)).smul
      (.sum fun z _ => (Hol.const _).smul ((hf.page z).hol v x))

omit m in
lemma order_real (v x) : conj (r.order c p F v x) = r.order c p F v x := by
  have s z : conj (F v x z) = F v x z := by
    apply KC.ext
    · simp
    · simp [hf.real]
  simp only [order, KC.smul_def, map_mul, map_sum, KC.conj_ofK, s]

lemma order_mean (v x) : zmean b (r.order c p F) v x = 0 := by
  simp only [zmean, order, m.slide, integralZ_smul, integralZ_sum]
  have e := fun z => hf.mean z v x
  unfold zmean at e
  simp only [e,smul_zero,Finset.sum_const_zero]

lemma order_lift :
    LiftsOn (fun z : a.Cell × K × KV 4 => r.order z.1 p F z.2.1 z.2.2)
      {z | a.purpose z.1 = .star d} :=
  ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post m.lift).smul
    (.sum fun z _ => ((r.lift p z).comp LiftsOn.id.fst (fun _ h => h)).smul
      (LiftsOn.id.snd.post (hf.page z).lift))

end Order

section Emit
open Latch
variable (d)

abbrev endDay := (d.val : ℝ) + 0.775

def skirt (k : K × K) : K :=
  patch (-b.dayT (endDay d)) (k.1 * b.cashUnit) * patch (-b.dayX (endDay d)) k.2

abbrev ask := (node d p).ask ()

variable {d}

def signal (k) := msg a c (ask d p) (r.order c p F) k

def light (k) (i) := lamps a c (ask d p) (r.order c p F) k i

def scale (i) (k) := r.base i * (r.apron c * skirt d k)

def lightSpark (i : Part) (k : K × K) : Spark :=
  fun u => r.light c p F k i u • ![1,0]

def buttonSpark (i : Part) (x : Chit b.page K) : Spark :=
  let k := pair d x
  (↑(button r.stencil d p i x * r.scale c i k) : KC) • r.lightSpark c p F i k

def lamp (i : Part) (x : Chit b.page K) : Spark :=
  if a.purpose c = .star d then r.buttonSpark c p F i x else 0

def emit (i : Part) : Kick a :=
  fun k => ∑ j, if k.2.1 = ray d j i then r.lamp k.1 j F i k.2.2 else 0

lemma is_ray {i k} (h : r.emit F i k ≠ 0) : ∃ j, k.2.1 = ray d j i := by
  by_contra! e
  exact h (by simp [emit,e])

lemma emit_lamp (i x) :
    r.emit F i (c,ray d p i,x) = r.lamp c p F i x := by
  rw [emit,Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  · exact fun j _ ne => ite_eq_right (fun e => ne (Job.star.inj
        (congrArg (fun r => r.node.job) e.symm)).2)

lemma light_mark (k) : r.light c p F k dims.mark = r.signal c p F k :=
  ite_eq_left rfl

def pitch (k : K × K) (i : Part) := if i = dims.mate then k.2 else 0

lemma light_other (k) {i} (ne : i ≠ dims.mark) :
    r.light c p F k i = still b (pitch k i) :=
  ite_eq_right ne

lemma other {i} (ne : i ≠ dims.mark) :
    r.emit F i = r.emit 0 i := by
  funext k
  unfold emit lamp buttonSpark lightSpark
  simp only [r.light_other _ _ _ _ ne]

lemma emit_add (G) :
    r.emit (F+G) dims.mark = r.emit F dims.mark + r.emit G dims.mark := by
  funext k
  rw [Pi.add_apply,emit,emit,emit,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · unfold lamp
    split
    · funext u
      simp only [buttonSpark,Pi.smul_apply,lightSpark,light_mark,signal,
        order_add,msg_add,Pi.add_apply,add_smul,smul_add]
    · rw [add_zero]
  · rw [add_zero]

lemma emit_smul (q : KC) :
    r.emit (q • F) dims.mark = q • r.emit F dims.mark := by
  funext k
  rw [Pi.smul_apply,emit,emit,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · unfold lamp
    split
    · funext u
      simp only [buttonSpark,Pi.smul_apply,lightSpark,light_mark,signal,order_smul,msg_smul]
      rw [smul_assoc,smul_comm _ q]
    · rw [smul_zero]
  · rw [smul_zero]

def tick : AXJet b.page →ₗ[KC] Kick a :=
  ⟨⟨fun G => r.emit G dims.mark,r.emit_add⟩,fun q G => r.emit_smul G q⟩

lemma light_ne {i k} (h : r.lightSpark c p F i k ≠ 0) :
    r.light c p F k i ≠ 0 :=
  fun e => h (funext fun _ => by simp [lightSpark,e])

structure Enabled (i : Part) (x : Chit b.page K) : Prop where
  purpose : a.purpose c = .star d
  apron : r.apron c ≠ 0
  permit : Permit r.stencil d p i x
  skirt : skirt d (pair d x) ≠ 0
  light : r.light c p F (pair d x) i ≠ 0

variable {F p c}

lemma enabled {i x} (h : r.lamp c p F i x ≠ 0) : r.Enabled c p F i x := by
  unfold lamp at h
  split at h
  · refine ⟨‹_›,fun e => h (by simp [buttonSpark,scale,e]),
      permit _ _ _ _ (fun e => h (by simp [buttonSpark,e])),
      fun e => h (by simp [buttonSpark,scale,e]),
      r.light_ne _ _ _ (fun e => h (by simp [buttonSpark,e]))⟩
  · exact (h rfl).elim

lemma skirt_price (d : Date b.page) (k) : Price 0 (skirt d k) :=
  zero_add (0:ℝ) ▸ (price_patch _ _).mul (price_patch _ _)

omit [Request] [Design] [Forecast] in
lemma patch_neg (q : ℝ) (x) : patch q (-x) = patch q x := by
  simp [patch,neg_div,← sub_eq_add_neg,mul_comm]

variable (c p)

lemma scale_neg (i k) : r.scale c i (-k) = r.scale c i k := by
  simp [scale,skirt,patch_neg]

lemma scale_price (i k) : Price (r.fee i) (r.scale c i k) := by
  simpa only [scale,add_zero] using
    (r.price i).mul ((r.apron_price c).mul (skirt_price d k))

variable {w : Widths} (hf : F.Valid a d w)
include hf

lemma light_pair (i k u) : conj (r.light c p F k i u) = r.light c p F (-k) i u := by
  by_cases ne : i = dims.mark
  · simp only [ne,light_mark,signal,conj_msg,r.order_real c p hf]
  · rw [r.light_other _ _ _ _ ne, r.light_other _ _ _ _ ne, conj_still]
    unfold pitch
    split
    · rfl
    · rw [neg_zero]

lemma lamp_pair (i x u j) : conj (r.lamp c p F i x u j) = r.lamp c p F i (-x) u j := by
  have pk : pair d (-x) = -pair d x := rfl
  have g : conj (![1,0] j : KC) = ![1,0] j := by fin_cases j <;> simp
  unfold lamp
  split
  · simp only [buttonSpark,Pi.smul_apply,lightSpark,smul_eq_mul,
      map_mul, KC.conj_ofK, r.light_pair c p hf, g, pk, scale_neg, button_neg]
  · simp

lemma pair_emits (i) : (r.emit F i).Pair (r.emit F i) := by
  intro c R x u j
  simp only [emit, Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  · exact r.lamp_pair c p hf ..
  · simp

omit hf
variable (h : Pane a)
include h

lemma visit (e : a.purpose c = .star d) : Visit a c (ask d p) :=
  ⟨h.venue.star p e,rfl⟩

variable [MosaicLaw] [BlinkLaw]
include hf

lemma delivery (hw : Gentle b w) (e : a.purpose c = .star d) :
    Delivery a c (ask d p) w (r.order c p F) :=
  h.blink.deliver (visit c p h e) hw (r.order_valid c p h.mosaic hf hw.1)
    (fun _ _ ne => (r.order_focus c p F h.mosaic ne).1)

section Lift

variable {A B : Type} [Reps A B] {U : Set A}

lemma signal_lift {C : A → a.Cell} (hc : LiftsOn C U) (good : ∀ z ∈ U, a.purpose (C z) = .star d)
    {k u} (hk : LiftsOn k U) (hu : LiftsOn u U) :
    LiftsOn (fun z => r.signal (C z) p F (k z) (u z)) U := by
  unfold signal
  refine h.blink.msg_liftsOn (F := fun z => r.order (C z) p F)
    (e := fun _ => ask d p) hc (.const _) (fun z hz => visit _ _ h (good z hz)) ?_ hk hu
  have g : LiftsOn (fun z : A × K × KV 4 => (C z.1,z.2)) (U ×ˢ Set.univ) :=
    ((hc.comp LiftsOn.id.fst fun _ hz => hz.1).pair LiftsOn.id.snd)
  have hh := (r.order_lift p h.mosaic hf).comp g (fun z hz => good z.1 hz.1)
  exact hh

lemma light_lift {C : A → a.Cell} (hc : LiftsOn C U) (good : ∀ z ∈ U, a.purpose (C z) = .star d)
    {k u} (hk : LiftsOn k U) (hu : LiftsOn u U) (i) :
    LiftsOn (fun z => r.light (C z) p F (k z) i (u z)) U := by
  by_cases e : i = dims.mark
  · simp only [e,light_mark]
    exact r.signal_lift p hf h hc good hk hu
  · simp only [r.light_other _ _ _ _ e]
    exact (((LiftsOn.const _).if_then_else hk.snd (.const _)).pair hu).post h.blink.still_lift

omit h hf [BlinkLaw] [MosaicLaw] in
lemma scale_lift {C : A → a.Cell} (hc : LiftsOn C U)
    {k} (hk : LiftsOn k U) (i) :
    LiftsOn (fun z => r.scale (C z) i (k z)) U :=
  (LiftsOn.const _).mul ((hc.post r.apron_lift).mul
    (((hk.fst.mul (.const _)).post (lifts_patch _)).mul (hk.snd.post (lifts_patch _))))

lemma buttonSpark_lift {C : A → a.Cell} (hc : LiftsOn C U)
    (good : ∀ z ∈ U, a.purpose (C z) = .star d)
    {x u} (hx : LiftsOn x U) (int : ∀ z ∈ U, CartInt (x z)) (hu : LiftsOn u U) (i) :
    LiftsOn (fun z => r.buttonSpark (C z) p F i (x z) (u z)) U := by
  have hk : LiftsOn (fun z => pair d (x z)) U := (hx.apply _).pair (hx.apply _)
  exact (((button_lift r.stencil d p i hx int).mul
    (r.scale_lift hc hk i)).ofK).smul
    ((r.light_lift p hf h hc good hk hu i).smul (.const _))

lemma lamp_lift {C : A → a.Cell} (hc : LiftsOn C U)
    {x u} (hx : LiftsOn x U) (int : ∀ z ∈ U, CartInt (x z)) (hu : LiftsOn u U) (i) :
    LiftsOn (fun z => r.lamp (C z) p F i (x z) (u z)) U := by
  apply ((hc.post h.venue.read.purpose).eq (LiftsOn.const (.star d))).split
  · refine (r.buttonSpark_lift p hf h (hc.mono fun _ g => g.1)
      (fun _ g => g.2) (hx.mono fun _ g => g.1) (fun z g => int z g.1)
      (hu.mono fun _ g => g.1) i).congr ?_
    intro z g
    dsimp only
    rw [lamp, ite_eq_left g.2]
  · refine (LiftsOn.const 0).congr fun z g => ?_
    rw [lamp, ite_eq_right g.2]; rfl

lemma emit_lift (i) :
    LiftsOn (fun z : Stem a × KV 4 => r.emit F i z.1 z.2)
      {z | ∀ j, IntK (z.1.2.2 j)} := by
  simp only [emit,Finset.sum_apply, ite_apply, Pi.zero_apply]
  exact LiftsOn.sum fun p _ =>
    (LiftsOn.id.fst.snd.fst.eq (.const _)).if_then_else
      (r.lamp_lift p hf h (U := {z : Stem a × KV 4 | ∀ j, IntK (z.1.2.2 j)})
         LiftsOn.id.fst.fst LiftsOn.id.fst.snd.snd
        (fun _ g => cartInt_pi.mpr fun j => cartInt_k.mpr (g j)) LiftsOn.id.snd i)
      (.const _)

end Lift

def loss (b : Book) := 3*b.i 9 + 4*b.pulse

def share (b : Book) (q : ℝ) (i : Part) := if i = dims.mark then q - loss b else (0 : ℝ)

section Price
variable [IntegrationTheory]
variable (hw : Gentle b w) {q : ℝ} (hp : Price q F)
include hw hp

lemma signal_price (k) (hc : a.purpose c = .star d) :
    Price (q - loss b) (r.signal c p F k) := by
  rw [loss, ← sub_sub, sub_eq_neg_add q]
  exact (r.delivery c p hf h hw hc).price (r.order_price c p F h.mosaic hc hp) k

lemma light_price (i k) (hc : a.purpose c = .star d) :
    Price (share b q i) (r.light c p F k i) := by
  by_cases e : i = dims.mark
  · rw [e,light_mark,share,ite_eq_left rfl]
    exact r.signal_price c p hf h hw hp k hc
  · rw [share, ite_eq_right e,r.light_other _ _ _ _ e]
    exact h.blink.still_price _

lemma lamp_price (i x) : Price (r.fee i + share b q i) (r.lamp c p F i x) := by
  unfold lamp
  split
  · rename_i hc
    intro u j
    have w : Price (r.fee i)
        (↑(button r.stencil d p i x * r.scale c i (pair d x)) : KC) :=
      price_ofK_iff.mpr (by simpa only [zero_add] using
        (button_price r.stencil d p i x).mul (r.scale_price c i (pair d x)))
    refine w.mul ?_
    change Price _ (_ * ![(1:KC),0] j)
    fin_cases j
    · change Price _ (_ * (1:KC))
      rw [mul_one]
      exact r.light_price c p hf h hw hp _ _ hc u
    · change Price _ (_ * (0:KC))
      rw [mul_zero]; exact .zero
  · exact .zero

lemma emit_price (i) : Price (r.fee i + share b q i) (r.emit F i) := by
  intro k
  exact Price.sum fun _ _ => by
    split
    · exact r.lamp_price _ _ hf h hw hp _ _
    · exact .zero

end Price

section Mark

omit hf [BlinkLaw] in
lemma mark_near (k)
    (ne : r.light c p F k dims.mark ≠ 0) :
    ∃ v x, Focus a c x ∧ F v x ≠ 0 := by
  rw [light_mark, signal] at ne
  have e : r.order c p F ≠ 0 := fun eq => ne (by rw [eq,msg_zero]; rfl)
  obtain ⟨v,ev⟩ := Function.ne_iff.mp e
  obtain ⟨x,ex⟩ := Function.ne_iff.mp ev
  exact ⟨v,x,r.order_focus c p F h.mosaic ex⟩

variable (hw : Gentle b w)
include hw

lemma marker (hc : a.purpose c = .star d)
    {k} (ik : CartInt k) (ne : r.light c p F k dims.mark ≠ 0) :
    k.1 ≠ 0 ∧ Price (-w.time) (k.1*b.cashUnit) ∧ Price (-w.x) k.2 := by
  rw [light_mark] at ne
  have t := r.delivery c p hf h hw hc
  refine ⟨fun e => ne ?_, t.money ik ne⟩
  rw [show k = (0,k.2) from Prod.ext e rfl]
  exact t.mean (r.order_mean c p h.mosaic hf) _

lemma spark_soft (i k) (hc : a.purpose c = .star d) :
    Soft b w (pitch k i) (r.light c p F k i) := by
  by_cases e : i = dims.mark
  · rw [e, light_mark, pitch, ite_eq_right dims.mate_ne.symm]
    exact (r.delivery c p hf h hw hc).soft k
  · rw [r.light_other _ _ _ _ e]
    exact h.blink.still_soft hw.1 _

end Mark

end Emit

section Digit
open Latch

variable (h : Pane a)
include h

lemma hush : KHuge a.hush :=
  (khuge_iff h.venue.hush_pos.le).mpr h.venue.hush_long

def Small (S : Stencil a.hush) := S.m ≺ₖ knob a.hush 0

lemma exists_small [IntegrationTheory] : ∃ S : Stencil a.hush, Small S := by
  have l : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have k := knob_huge (hush h) l
  have z := (knob_lt (hush h) l).lt.le
  obtain ⟨S⟩ := Stencil.exists_stencil k.pos ((khuge_iff k.pos.le).mp k)
    (h.venue.hush.of_abs_le z)
  rw [abs_of_pos k.pos, abs_of_pos h.venue.hush_pos] at z
  have m : KHuge S.m := fun x =>
    (K.real_strictMono (lt_add_one x)).trans_le ((S.big _).trans S.nm)
  have g := (mul_kstrict_mul_iff_right S.pos.ne').mpr ((khuge_iff S.pos.le).mp m)
  rw [one_mul,←sq] at g
  exact ⟨{ S with safe := fun n => (S.safe n).trans z },
    g.trans_bound (.of_le (sq_nonneg _) (S.safe _))⟩

variable {r c p F} {i : Part} {x : Chit b.page K}

omit h in
lemma cutoff (e : r.Enabled c p F i x) :
    Price (-b.dayT (endDay d)) ((pair d x).1 * b.cashUnit) ∧
    Price (-b.dayX (endDay d)) (pair d x).2 :=
  ⟨patch_support (left_ne_zero_of_mul e.skirt), patch_support (right_ne_zero_of_mul e.skirt)⟩

omit h in
lemma endDay_range (d : Date b.page) :
    endDay d ∈ Set.Icc 0 (Rung.steps b.page + 1 : ℝ) := by
  have le : (d.val : ℝ) ≤ Rung.steps b.page :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)
  exact ⟨add_nonneg (Nat.cast_nonneg _) (by norm_num), add_le_add le (by norm_num)⟩

lemma tones_price {k : K × K}
    (u : Price (-b.dayT (endDay d)) (k.1*b.cashUnit))
    (v : Price (-b.dayX (endDay d)) k.2) : Price (-b.i 2) k := by
  have ex := u.div h.cash
  rw [mul_div_cancel_right₀ _ h.cash.ne_zero] at ex
  have t := (Book.dayT_range h.pos (endDay_range d)).2
  have x := (Book.dayX_range h.pos (endDay_range d)).2
  exact ⟨ex.mono (le_trans (by eprice [h.pos]) (sub_le_sub_right (neg_le_neg t) _)),
    v.mono (neg_le_neg (x.trans (by eprice [h.pos])))⟩

variable (e : r.Enabled c p F i x)
include e

lemma digit_price : Price (-b.i 2) x := by
  obtain ⟨-,s,a,w,v,-⟩ := e.permit.1
  have t := tones_price h (cutoff e).1 (cutoff e).2
  have n : -b.i 2 ≤ 0 := by eprice [h.pos]
  intro j
  by_cases hj : j.1 = d
  · rw [show j = (d,j.2) from Prod.ext hj rfl]
    cases j.2
    · apply Price.mono _ n
      unfold sign at s
      rcases s with g | g <;> rw [g]
      · exact .one
      · exact Price.one.neg
    · exact t.1
    · rw [w]; exact .zero
    · rw [v]; exact .zero
    · exact t.2
    · rename_i k
      have y := r.stencil.point (e.permit.2 k)
      unfold pick at y
      rcases s with g | g
      · rw [g, one_mul] at y
        exact y.mono n
      · rw [g, neg_one_mul] at y
        exact (show Price 0 (foil d x k) from neg_neg (foil d x k) ▸ y.neg).mono n
  · rw [a _ hj]; exact .zero

lemma budget (hs : Small r.stencil) (g) {σ : ℝ} (u : σ ∈ Set.Icc 0 1) :
    Budget a g σ (.star d p) x := by
  obtain ⟨ix,s,prev,-⟩ := e.permit.1
  have t := cutoff e
  have le : endDay d ≤ vintage d.val σ :=
    le_add_of_le_of_nonneg (add_le_add le_rfl (by norm_num)) (by have := u.1; positivity)
  rintro ⟨d',j⟩
  by_cases hd : d' = d
  · subst d'
    refine ⟨cartInt_k.mp (cartInt_pi.mp ix _), (digit_price h e _).mono (neg_le_neg
      (le_trans (by eprice [h.pos]) ((cost_strict h.pos).monotone u.1))),
      ?_, ?_, ?_, ?_, by simp, by simp, by simp⟩
    · rintro rfl
      exact t.1.mono (neg_le_neg ((dayT_strict h.pos).monotone le))
    · rintro rfl
      exact t.2.mono (neg_le_neg ((dayX_strict h.pos).monotone le))
    · rintro _ eq
      cases eq
      have k := knob_huge (hush h) u
      have g := ((khuge_iff k.pos.le).mp k).little
      unfold sign at s
      rcases s with v|v <;> rw [v]
      · exact g
      · exact g.neg
    · intro tag _ eq
      cases eq
      have t := (e.permit.2 tag).2
      unfold Small at hs
      have g := ((KBound.of_le t.1 (t.2.trans r.stencil.nm)).trans_little hs.little).trans_bound
        (knob_mono (hush h) le_rfl u.2 u.1)
      unfold pick at g
      rcases s with v|v
      · rw [v,one_mul] at g; exact g
      · rw [v,neg_one_mul] at g
        exact (show foil d x tag ≺ₖ₀ knob a.hush σ from neg_neg (foil d x tag) ▸ g.neg)
  · rw [prev _ hd]
    exact .zero

end Digit

section SetUp

open Latch

lemma lamp_first (i x u) (hc : a.purpose c = .star d) :
    r.lamp c p F i x u 0 =
      (button r.stencil d p i x * r.scale c i (pair d x)) •
      r.light c p F (pair d x) i u := by
  rw [lamp, ite_eq_left hc]
  simp only [buttonSpark,Pi.smul_apply,lightSpark]
  simp [KC.smul_def]

lemma lamp_second (i x u) : r.lamp c p F i x u 1 = 0 := by
  unfold lamp
  split
  · simp [buttonSpark,lightSpark]
  · rfl

variable {F}
variable [MosaicLaw] [BlinkLaw] {e : Age} (he : e.Valid b)
  (le : e.j ≤ d.val) (h : Pane a) (hs : Small r.stencil)
  {w : Widths} (hf : F.Valid a d w)
  (lo : b.blank ≤ w.x) (hw : Gentle b w ∨ F = 0)
include he le h hs hf lo hw

lemma setUp (i : Part) (g) : Kick.SetUp (e.program a) g w (r.emit F i) := by
  have sound := he.program_sound h.pos a
  refine ⟨?_,?_,r.emit_lift hf h i⟩
  · intro c R x ne
    obtain ⟨p,hp⟩ := r.is_ray F ne
    change R = _ at hp
    subst R
    have ne₀ := ne
    rw [emit_lamp] at ne
    have n := r.enabled ne
    obtain ⟨ix,s,-,-,-,v⟩ := n.permit.1
    refine ⟨h.venue.star p n.purpose,r.apron_book n.apron,.inl rfl,?_,v,
      budget h n hs _ he.level,?_⟩
    · intro eq
      simp [eq,sign] at s
    · rintro _ (eq : i = _)
      subst i
      rcases hw with hw|rfl
      · have pk : CartInt (pair d x) :=
          cartInt_prod.mpr ⟨cartInt_pi.mp ix _,cartInt_pi.mp ix _⟩
        exact (r.marker _ _ hf h hw n.purpose pk n.light).2.2
      · exact (ne₀ (congrFun (map_zero r.tick) _)).elim
  · intro c R x
    by_cases z : r.emit F i (c,R,x) = 0
    · rw [z]; exact .zero
    have m : ¬(i = dims.mark ∧ F = 0) := by
      rintro ⟨rfl,rfl⟩
      exact z (congrFun (map_zero r.tick) _)
    obtain ⟨p,hp⟩ := r.is_ray F z
    change R = _ at hp
    subst R
    rw [emit_lamp] at z ⊢
    have n := r.enabled z
    have toll : Spark.toll (e.program a) (ray d p i) x = pitch (pair d x) i := by
      have delay : (e.program a).delay (ray d p i).node.job = true :=
        decide_eq_true ⟨.inr rfl,le⟩
      unfold Spark.toll
      simp only [delay,true_and]
      split
      · exact (ite_eq_left ‹(ray d p i).part = dims.mate›).symm
      · exact (ite_eq_right ‹(ray d p i).part ≠ dims.mate›).symm
    rw [toll,lamp,ite_eq_left n.purpose]
    have soft : Soft b w (pitch (pair d x) i) (r.light c p F (pair d x) i) := by
      rcases hw with hw|e
      · exact r.spark_soft c p hf h hw i _ n.purpose
      · rw [r.light_other _ _ _ _ (fun he => m ⟨he,e⟩)]
        exact h.blink.still_soft lo _
    exact Spark.Shape.smul _ (soft.shape sound.pad.2 sound.pulse.2 _)

end SetUp

section Hollow
open Latch

variable (t : Tag)

def strike (x) (i) := r.emit F i (c,ray d p i,lid d p i x)

lemma strike_lamp (x i) : r.strike c p F x i = r.lamp c p F i (lid d p i x) :=
  emit_lamp ..

lemma strike_value (hc : a.purpose c = .star d) (x i) :
    r.strike c p F x i =
    (↑(button r.stencil d p i (lid d p i x) * r.scale c i (pair d x)) : KC) •
      r.lightSpark c p F i (pair d x) := by
  rw [strike_lamp,lamp,ite_eq_left hc]
  simp only [buttonSpark,pair_lid]

open Elastic

lemma hollow [IntegrationTheory] (x : Chit b.page K) :
    let w := r.strike c p F
    let j := dims.badge t
    let u : Index b.page := (d,.foil t)
    CartInt x → w x j ≠ 0 → ∃ (rail : Rail) (g : K → KC),
      rail.wage = 0 ∧ x u ∈ rail.set ∧
      LiftsOn g {y | IntK y} ∧
      (∃ q, Price q g) ∧
      (∀ n : ℕ, (∫ᶻ y : K, g y * (y : KC)^n ∂gridZ) = 0) ∧
      (∀ y, g y ≠ 0 ↔ y ∈ rail.set) ∧
      (∀ y ∈ rail.set, IntK y) ∧
      (∀ y, IntK y → w (Function.update x u y) j = g y • w x j) ∧
      (∀ y ∈ rail.set, ∀ i ≠ j, w (Function.update x u y) i = w x i) := by
  dsimp only
  intro ix ne
  rw [strike_lamp] at ne
  have n := r.enabled ne
  have hs := n.permit.1.2.1
  rw [sign_lid] at hs
  have ht := n.permit.2 t
  rw [badge_pick] at ht
  obtain ⟨g,lg,pg,mg,sg,wg⟩ := r.stencil.refund hs (x := x (d,.foil t)) ht
  have ii {y} (hy : y ∈ (r.stencil.rail hs).set) : IntK y := by
    have iy : IntK (sign d x * y) := hy.1
    rcases hs with e|e
    · simpa [e] using iy
    · simpa [e] using iy.neg
  let f := Function.update x (d,.foil t)
  have eq y j (ne : j ≠ (d,.foil t)) : f y j = x j := Function.update_of_ne ne ..
  have pk y : pair d (f y) = pair d x := by simp [f,pair]
  have pick' y : pick d (f y) t = sign d x * y := by simp [pick,sign,foil,f]
  have int y (iy : IntK y) : CartInt (f y) := by
    refine cartInt_pi.mpr fun j => ?_
    by_cases e : j = (d,.foil t)
    · simpa [e,f] using cartInt_k.mpr iy
    · rw [eq y j e]; exact cartInt_pi.mp ix j
  refine ⟨r.stencil.rail hs,g,rfl,ht,lg,⟨_,pg⟩,mg,sg,fun _ => ii,?_,?_⟩
  · intro y iy
    rw [strike_value _ _ _ _ n.purpose, strike_value _ _ _ _ n.purpose,
      renew_badge _ _ _ _ n.permit (eq y) (int y iy), pick' y,
      renew_badge _ _ _ _ n.permit (fun _ _ => rfl) ix, pk y,
      wg y iy, smul_smul, ← KC.ofK_mul, ← mul_assoc]
    have low := (r.stencil.wt_low ht).ne_zero
    unfold pick foil at low ⊢
    rw [div_mul_cancel₀ _ low]
  · intro y hy i ne
    rw [strike_value _ _ _ _ n.purpose, strike_value _ _ _ _ n.purpose,
      renew_other _ _ _ _ _ (eq y) ix (int y (ii hy)) ht (by rw [pick' y]; exact hy) ne, pk y]

end Hollow
end Reserve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
