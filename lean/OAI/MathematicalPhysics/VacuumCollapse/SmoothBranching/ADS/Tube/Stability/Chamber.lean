module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Overture
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sampling boxes

For freezing coefficients in integral estimates. A sample gives a scalar
multiplier `m`, and we'll refer to the region where it is nonzero as a box.
These can be boxes in values rather than physical space. All the desired
slowly varying fields (say `f`) will have oscillation with power gain in
the box. Moreover `m` normalizes the data in the box, so an L² estimate
for `u` yields an equally good estimate for `m • u`.

These properties hold at the generic sample, in a filter that we set up.
Conversely, if `∫ m² a` generically has power gain, then so does `∫ a`.
The argument is just a partition of unity (finite family of `f`'s and
`u`'s).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Stability.Gather Toll.Tactic DecArith FilterAll PolyFamily RealArith
  Ultra.Grow

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open MeasureTheory

/-! ## Sampling filter -/

variable [Setup]

structure Width where
  d : ℝ
  pos : 0 < d
  small : d ≤ 0.001

structure Chamber where
  width : Width
  m : HF ℝ
  spot : Spot slab 0.01 (-0.01) m

abbrev Chamber.d (c : Chamber) : ℝ := c.width.d

def lit [UIdx] (m : Fld ℝ) : Set (V 4) := {x ∈ slab | m x ≠ 0}

def listen [UIdx] (m : Fld ℝ) : Receiver (V 4) := mean.test fun x => m x ^ 2

def Narrow {E : Type} [NormedAddCommGroup E] (d : ℝ) (m : HF ℝ) (f : HF E) : Prop :=
  ∀ x y : Hy (V 4), Ev (x ∈ lit m) → Ev (y ∈ lit m) → Size d (f x - f y)

abbrev Chamber.Flat {E : Type} [NormedAddCommGroup E] (c : Chamber) : HF E → Prop :=
  Narrow c.d c.m

/-! Filter basis: finite list of quantities to freeze, plus energy
density normalizing multipliers (can be chosen after box width). -/

abbrev Dial := {f : HF ℝ // Spot slab 0.001 0 f}

structure Meter where
  val : HF ℝ
  net : Net 0 val
  nn : Ev (∀ x ∈ slab, 0 ≤ val x)

namespace Meter

def zero : Meter := ⟨0,.zero,.of_forall fun _ _ => le_rfl⟩

def add (a b : Meter) : Meter :=
  ⟨a.val + b.val, a.net.add b.net, filter_all _ => fun x hx => add_nonneg ((¡a.nn) x hx) ((¡b.nn) x hx)⟩

lemma listen_nn (a : Meter) {m : HF ℝ} (hm : Ev (Fine m)) :
    Ev (0 ≤ listen m a.val) := by
  filter_upwards [a.nn,a.net.fine,hm] with _ hn ha hm
  change 0 ≤ mean (m ^ 2 * a.val)
  rw [mean_eq ((hm.cont.pow 2).mul ha.cont)]
  exact integral_nonneg_of_ae (ae_slab.mono fun x hx => mul_nonneg (sq_nonneg _) (hn x hx))

def Paid (a : Meter) (c : Chamber) : Prop := Size 0 (listen c.m a.val)

lemma paid_add {a b : Meter} {c : Chamber} (h : (add a b).Paid c) :
    a.Paid c ∧ b.Paid c := by
  have hd : Size 0 (listen c.m a.val + listen c.m b.val) :=
    h.congr (.of_forall (Receiver.add ..))
  have ha := a.listen_nn c.spot.fine
  have hb := b.listen_nn c.spot.fine
  exact ⟨Size.real.mpr (.trans (.of_le ha (filter_all _ => le_add_of_nonneg_right ¡hb)) (Size.real.mp hd)),
    Size.real.mpr (.trans (.of_le hb (filter_all _ => le_add_of_nonneg_left ¡ha)) (Size.real.mp hd))⟩

end Meter

def chambers : Filter Chamber where
  sets := {s | ∃ (l : List Dial) (a : Width → Meter), ∀ (c : Chamber),
    (∀ f ∈ l, c.Flat f.val) → (a c.width).Paid c → c ∈ s}
  univ_sets := ⟨[],fun _ => .zero,fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨l,a,h⟩ e => ⟨l,a,fun c h₁ h₂ => e (h c h₁ h₂)⟩
  inter_sets := fun ⟨l,a,h⟩ ⟨l',a',h'⟩ => ⟨l++l',fun d => (a d).add (a' d),fun c h₁ h₂ =>
    ⟨h c (fun f hf => h₁ f (List.mem_append_left _ hf)) (Meter.paid_add h₂).1,
     h' c (fun f hf => h₁ f (List.mem_append_right _ hf)) (Meter.paid_add h₂).2⟩⟩

lemma chamber_paid (a : Width → Meter) :
    ∀ᶠ c in chambers, (a c.width).Paid c :=
  ⟨[],a,fun _ _ h => h⟩

lemma chamber_dial (f : Dial) :
    ∀ᶠ c in chambers, c.Flat f.val :=
  ⟨[f],fun _ => .zero,fun _ h _ => h f List.mem_cons_self⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma chamber_flat {f : HF E} (h : Spot slab 0.001 0 f) :
    ∀ᶠ c in chambers, c.Flat f := by
  let e := (Module.finBasis ℝ E).equivFun
  let v i := (LinearMap.proj i).comp e.toLinearMap
  filter_upwards [eventually_all.mpr fun i => chamber_dial ⟨_,h.map (v i).isLinear⟩] with c hc
  intro x y hx hy
  have hh : Size c.d (e (f x) - e (f y)) := .pi fun i => hc i x y hx hy
  exact (hh.map e.symm.toLinearMap.isLinear).congr (.of_forall (by
    intro; rw [← map_sub]; exact e.symm_apply_apply _))

/-- Modulated cutoff. -/
def damp {E : Type} [SMul ℝ E] (m : Fld ℝ) (f : Fld E) : Fld E :=
  fun x => m x • f x

lemma listen_solid [UIdx] (m : Fld ℝ) (f : Fld E) :
    listen m (fun x => solid (f x) (f x)) =
      mean (fun x => solid (damp m f x) (damp m f x)) := by
  exact mean.across fun x _ => by
    beta_reduce
    rw [damp, solid_bi.smul_left,solid_bi.smul_right, sq, mul_smul]

omit [Setup] [FiniteDimensional ℝ E] in
lemma damp_fine {m : Fld ℝ} {f : Fld E} (hm : Fine m) (hf : Fine f) :
    Fine (damp m f) :=
  hm.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

lemma chamber_mass {f : Width → HF E} (h : ∀ d, Sea 0 (f d)) :
    ∀ᶠ c in chambers, Sea 0 (damp c.m (f c.width)) := by
  let a : Width → Meter := fun d => ⟨_,(Net.pair solid_bi (h d) (h d)).mono (by rarith),
    .of_forall fun _ _ => solid_nonneg _⟩
  filter_upwards [chamber_paid a] with c hc
  have hd := h c.width
  have hf := filter_all _ => damp_fine ¡c.spot.fine ¡hd.fine
  have hb : (mass 0 (damp c.m (f c.width)))^2 ≲[loss] 1 := by
    have hw := Size.real.mp hc
    simp only [Real.rpow_zero] at hw
    refine .trans (.of_le (.of_forall (sq_nonneg _)) ?_) hw
    exact filter_all _ => (mass_le_solid ¡hf).trans (listen_solid ..).symm.le
  refine ⟨hf, Size.real.mpr ?_⟩
  change mass 0 _ ≲[loss] _
  simp only [Real.rpow_zero]
  ugrow [hb]

lemma chamber_sea_width {f : Width → HF E} {v : Width → ℝ}
    (h : ∀ d, Sea (v d) (f d)) :
    ∀ᶠ c in chambers, Sea (v c.width) (damp c.m (f c.width)) := by
  let g : Width → HF E := fun d => w^(-v d) • f d
  have hg d : Sea 0 (g d) := by
    unfold g
    toll [peak_const slab (Size.wp (-v d)), h d]
  filter_upwards [chamber_mass hg] with c hc
  have hh : Sea (v c.width) (w^(v c.width) • damp c.m (g c.width)) := by
    toll [peak_const slab (Size.wp (v c.width)), hc]
  exact hh.congr (.of_forall (funext fun x => by
    simp only [damp, g, Pi.smul_apply]
    rw [smul_comm (c.m x), smul_smul, ← wp_add, add_neg_cancel,Real.rpow_zero,one_smul]))

lemma chamber_sea {f : HF E} {v : ℝ} (h : Sea v f) :
    ∀ᶠ c in chambers, Sea v (damp c.m f) :=
  chamber_sea_width (v := fun _ => v) (f := fun _ => @f) fun _ => h

/-! ## Converse by a partition of unity -/

namespace Partition

omit [Setup] in
section

def arc (x : ℝ) : ℝ := (Real.pi/2) * Real.smoothTransition x

lemma zero {x} (hx : x ≤ 0) : Real.sin (arc x) = 0 := by
  rw [arc,Real.smoothTransition.zero_of_nonpos hx,mul_zero, Real.sin_zero]

lemma right {x} (hx : 1 ≤ x) : arc x = Real.pi/2 := by
  rw [arc,Real.smoothTransition.one_of_one_le hx,mul_one]

def chime (x : ℝ) := Real.sin (arc x) * Real.cos (arc (x-1))

lemma diff (x : ℝ) : chime x ^ 2 =
    Real.sin (arc x) ^ 2 - Real.sin (arc (x-1)) ^ 2 := by
  rw [chime, mul_pow, Real.cos_sq']
  rcases le_total x 1 with h|h
  · rw [zero (sub_nonpos.mpr h)]
    simp
  · rw [right h, Real.sin_pi_div_two, one_pow, one_mul]

lemma lo {x} (hx : x ≤ -2) : chime x = 0 := by
  rw [chime, zero (by rarith [hx]),zero_mul]

lemma hi {x} (hx : 2 ≤ x) : chime x = 0 := by
  rw [chime,right (x:=x-1) (by rarith [hx]),Real.cos_pi_div_two,mul_zero]

lemma chime_latch : Latch chime := by
  have h : ContDiff ℝ ∞ arc := contDiff_const.mul Real.smoothTransition.contDiff
  exact ⟨h.sin.mul ((h.comp (contDiff_id.sub contDiff_const)).cos),
    fun _ hx => (lo hx).trans (lo le_rfl).symm,
    fun _ hx => (hi hx).trans (hi le_rfl).symm⟩

end

lemma choose [UIdx] {f m T : Fld ℝ} (ht : 1 ≤ listen m T)
    {L : ℝ} (hL : 5 ≤ L) (hf : ∀ x ∈ slab, |f x| ≤ L) :
    ∃ z : ℝ, 1 ≤ listen (fun x => L * chime (f x - z) * m x) T := by
  let n := ⌈2*L+1⌉₊
  have hn : (n:ℝ) < L^2 :=
    (Nat.ceil_lt_add_one (by rarith [hL])).trans (by rarith [hL, sq_nonneg (L-2)])
  let z (i : ℕ) : ℝ := i - L - 1
  let a (i : ℕ) := listen m (fun x => (L * Real.sin (arc (f x - z i)))^2 * T x)
  have h₀ : a 0 = L^2 * listen m T := by
    unfold a
    gather_into
    intro x hx
    have hl := (abs_le.mp (hf x hx)).1
    rw [right (by unfold z; rw [Nat.cast_zero]; rarith [hl]),Real.sin_pi_div_two,mul_one]
  have hb : a n = 0 := by
    unfold a
    gather_into
    intro x hx
    have hr := (abs_le.mp (hf x hx)).2
    have hi : 2*L+1 ≤ (n:ℝ) := Nat.le_ceil _
    rw [zero (by unfold z; rarith [hr,hi])]
    rarith
  by_contra! hm
  have hdiff (i) : a i - a (i+1) ≤ 1 := by
    refine le_trans (le_of_eq ?_) (hm (z i)).le
    unfold a
    rw [← Receiver.sub]
    refine mean.across fun x _ => ?_
    simp only [smul_eq_mul, Pi.sub_apply, mul_pow]
    rw [diff, show f x - z (i+1) = f x - z i - 1 by unfold z; rw [Nat.cast_add,Nat.cast_one]; rarith]
    rarith
  have hsum := Finset.sum_le_sum (s := Finset.range n) fun i _ => hdiff i
  rw [Finset.sum_range_sub',hb,h₀,sub_zero,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hsum
  exact hn.not_ge ((le_mul_of_one_le_right (sq_nonneg _) ht).trans hsum)

lemma narrow_mono {f m m' : HF ℝ} {d : ℝ} (h : Narrow d m f) (he : Ev (lit m' ⊆ lit m)) :
    Narrow d m' f :=
  fun x y hx hy => h x y (filter_all _ => (¡he) ¡hx) (filter_all _ => (¡he) ¡hy)

lemma step {f m T : HF ℝ} (ht : Ev (1 ≤ listen m T)) {d v : ℝ}
    (hd : 0 < d) (hs : d ≤ 0.001)
    (hf : Spot slab 0.001 0 f) (hm : Spot slab 0.01 v m) :
    ∃ m' : HF ℝ,
      Spot slab 0.01 (v - 2*d) m' ∧ Ev (1 ≤ listen m' T) ∧
      Ev (lit m' ⊆ lit m) ∧ Narrow d m' f := by
  let L : Hy ℝ := w^(-(2*d))
  let g : HF ℝ := fun x => w^(-d) * f x
  have hL : Ev (5 ≤ L) := (Size.const (5:ℝ) |>.test
    (show -(2*d)<0 by rarith [hd])).mono fun h => (le_abs_self _).trans h
  have hg : Peak slab (-d) g := by
    unfold g; toll [peak_const slab (Size.wp (-d)),hf.peak]
  have hi := hg.test (show -(2*d)< -d by rarith [hd])
  obtain ⟨z,hz⟩ := ev_exists.mp (filter_all _ => choose (m:=m) (T:=T) (f:=g) ¡ht ¡hL ¡hi)
  refine ⟨fun x => L * chime (g x - z) * m x, ?_, hz,
    .of_forall fun ⟨a,b⟩ => ⟨a,right_ne_zero_of_mul b⟩, ?_⟩
  · unfold L g
    toll [Spot.const (p:=0.01) (s:=slab) (Size.wp (-(2*d))), hm,
      (chime_latch.spot hf hd.le z).rate (show 0.001+d ≤ 0.01 by darith [hs])]
  · have h (x : Hy (V 4)) (hx : Ev (L * chime (g x - z) * m x ≠ 0)) :
        Size 0 (g x - z) :=
      size_shorter (Size.const 2) (hx.mono fun h => by
        have hn := right_ne_zero_of_mul (left_ne_zero_of_mul h)
        exact (abs_lt.mpr ⟨lt_of_not_ge fun e => hn (lo e), lt_of_not_ge fun e => hn (Partition.hi e)⟩).le)
    intro x y hx hy
    have hb : Size d (w^d * ((g x-z) - (g y-z))) := by
      toll [Size.wp d,h x (hx.mono fun h => h.2),h y (hy.mono fun h => h.2)]
    exact hb.congr (.of_forall (by
      intro; unfold g
      rw [sub_sub_sub_cancel_right, ← mul_sub, ← mul_assoc, ← wp_add, add_neg_cancel, Real.rpow_zero,one_mul]))

lemma apply_steps {T : HF ℝ} (ht : Ev (1 ≤ mean T)) (w' : Width) (l : List Dial) :
    ∃ m : HF ℝ,
      Spot slab 0.01 (-(2*w'.d*l.length)) m ∧ Ev (1 ≤ listen m T) ∧
      ∀ f ∈ l, Narrow w'.d m f.val := by
  induction l with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,mul_zero,neg_zero]
    refine ⟨_,Spot.const (Size.const 1), ht.mono fun h => h.trans (mean.across ?_).le, by simp⟩
    simp
    exact fun _ _ => rfl
  | cons f l ih =>
    obtain ⟨m,hm,h,lm⟩ := ih
    obtain ⟨m',hm',h',e,g⟩ := step h w'.pos w'.small f.property hm
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨m',hm'.mono (by rarith),h', List.forall_mem_cons.mpr
      ⟨g,fun f hf => narrow_mono (lm f hf) e⟩⟩

omit [Setup] in
lemma width (n : ℕ) : ∃ a : Width, -0.01 ≤ -(2*a.d*n) := by
  let x := (0.001:ℝ)/(n+1)
  have hx : 0 < x := by unfold x; positivity
  have he : x * (n+1) = 0.001 := div_mul_cancel₀ _ (by positivity)
  have hs : 0 ≤ x * n := by positivity
  exact ⟨⟨x,hx,by rarith [he,hs]⟩, show -0.01 ≤ -(2*x*n) by darith [he,hx]⟩

/-- Pay the meter. -/
lemma normalized (d : Width) (l : List Dial) (hd : -0.01 ≤ -(2*d.d*l.length)) (a : Meter)
    {f : HF ℝ} (h : Ev (1 ≤ mean f - mean a.val)) :
    ∃ c : Chamber, c.width = d ∧ (∀ g ∈ l, c.Flat g.val) ∧ a.Paid c ∧
      Ev (1 ≤ listen c.m f) := by
  obtain ⟨m,hm,ht,hn⟩ := apply_steps (T := f-a.val) (h.mono fun h => by rw [mean.sub]; exact h) d l
  let s : Hy ℝ := (Real.sqrt (1 + listen m a.val))⁻¹
  have hp := a.listen_nn hm.fine
  have hm' : Spot slab 0.01 (-0.01) (s • m) := by
    have hs : Size 0 s := size_shorter (Size.const 1) (hp.mono fun hp =>
      (Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))).le.trans
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right hp))))
    toll [Spot.const (p:=0.01) (s:=slab) hs, hm.mono hd]
  have e : Ev (lit (s • m) ⊆ lit m) := .of_forall
    fun ⟨hx,h⟩ => ⟨hx,right_ne_zero_of_mul h⟩
  have scale [UIdx] (u : Fld ℝ) :
      listen (s • m) u = s^2 * listen m u := by
    change mean (fun x => ((s • m) x)^2 * u x) = s^2 * mean (fun x => m x ^ 2 * u x)
    gather_into
    intro x _
    rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_assoc]
  have hs : Ev (s^2 * (1 + listen m a.val) = 1) := hp.mono fun h => by
    have hh : 0 < 1+listen m a.val := by positivity
    unfold s; rw [inv_pow,Real.sq_sqrt hh.le, inv_mul_cancel₀ hh.ne']
  refine ⟨⟨d,_,hm'⟩,rfl, fun g hg => narrow_mono (hn g hg) e, ?_, ?_⟩
  · change Size 0 (listen (s • m) a.val)
    refine size_shorter (Size.const 1) ?_
    filter_upwards [hp,hs] with _ hp hs
    rw [scale,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)).trans hs.le
  · filter_upwards [ht,hs] with _ ht hs
    rw [Receiver.sub] at ht
    exact hs.symm.le.trans ((mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp ht)
      (sq_nonneg _)).trans (scale f).symm.le)

end Partition

lemma favor_neg_one : ¬ Favor (-1) :=
  fun h => (val_not_gain.mpr (by simp only [Real.rpow_zero]; ugrow [])) (h.gain (.of_forall (by intro; rarith)))

/-- To show a sign modulo power gain. -/
lemma chamber_favor {f : HF ℝ} (h : ∀ᶠ c in chambers, Favor (listen c.m f)) :
    Favor (mean f) := by
  obtain ⟨l,a,h⟩ := h
  obtain ⟨d,hd⟩ := Partition.width l.length
  by_contra hn
  have hsize : Size 0 (mean f)⁻¹ :=
    inv_size (by rw [neg_zero]; exact val_not_gain.mp (hn ∘ Favor.of_gain))
  have hm : Ev (mean f < 0) :=
    (ev_not.mpr (hn ∘ Favor.of_nonneg)).mono fun h => lt_of_not_ge h
  let r : Hy ℝ := -(1 + |mean (a d).val|) * (mean f)⁻¹
  have hr : Size 0 r := by
    have ha : Size 0 (|mean (a d).val|) :=
      Size.real.mpr (a d).net.mean
    unfold r
    toll [Size.const (1:ℝ),ha,hsize]
  have hrp : Ev (0 ≤ r) :=
    hm.mono fun h => mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (by positivity)) (inv_nonpos.mpr h.le)
  have he : Ev (1 ≤ mean (-(r • f)) - mean (a d).val) := hm.mono fun h => by
    unfold r
    rw [mean.neg,mean.smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ h.ne,mul_one,neg_neg]
    exact le_sub_iff_add_le.mpr (add_le_add le_rfl (le_abs_self _))
  obtain ⟨c,e,hc,hp,hbad⟩ := Partition.normalized d l hd (a d) he
  have hh : Favor (listen c.m f) := h c hc (by rw [e]; exact hp)
  refine favor_neg_one ((hh.times hr hrp).mono (hbad.mono fun h => ?_))
  rw [Receiver.neg,Receiver.smul,smul_eq_mul] at h
  rarith [h]

lemma chamber_gain_real {f : HF ℝ} (h : ∀ᶠ c in chambers, Gain Size 0 (listen c.m f)) :
    Gain Size 0 (mean f) := by
  refine Favor.both (chamber_favor (h.mono fun _ => Favor.of_gain)) ?_
  refine (chamber_favor (f := -f) ?_).congr (.of_forall (mean.neg _))
  exact h.mono fun c hc => (Favor.of_gain (show Gain Size 0 (-listen c.m f) by toll [hc])).congr
    (.of_forall (Receiver.neg ..).symm)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma gainAt {ι : Type} [Finite ι] {x : Hy (ι → E)} {v : ℝ}
    (h : ∀ i : ι, Gain Size v (x i)) :
    ∃ b, v < b ∧ ∀ i : ι, Size b (x i) := by
  have hh (i : ι) : ∀ᶠ b in 𝓝[>] v, Size b (x i) := by
    obtain ⟨_,hb,hx⟩ := h i
    exact Eventually.mono (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb) :
      ∀ᶠ b in 𝓝[>] v, _) fun _ hb => hx.mono (le_of_lt hb)
  exact ((eventually_mem_nhdsWithin).and (eventually_all.mpr hh)).exists

lemma gain_of_dual {v : ℝ} {x : Hy E} (h : ∀ L : E →ₗ[ℝ] ℝ, Gain Size v (L x)) :
    Gain Size v @x := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨b,hb,he⟩ := gainAt (x := e x) fun i => h ((LinearMap.proj i).comp e.toLinearMap)
  exact ⟨b,hb,((Size.pi he).map e.symm.toLinearMap.isLinear).congr
    (.of_forall (e.symm_apply_apply _))⟩

/-- To show power gain, we can test the estimate in each chamber,
with the test multiplied by the squared chamber weight. -/
lemma chamber_gain {f : HF E}
    (h : ∀ᶠ c in chambers, Gain Size 0 (listen c.m f)) :
    Gain Size 0 (mean f) := by
  refine gain_of_dual fun L =>
    gain_congr (chamber_gain_real ?_) (.of_forall (mean.transport L.isLinear f).symm)
  filter_upwards [h] with c hc
  obtain ⟨a,ha,hc⟩ := hc
  exact ⟨_,ha,(hc.map L.isLinear).congr (.of_forall (Receiver.transport _ L.isLinear f))⟩

/-! ## Estimates supported in a zone -/

section
variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {S : Zone} {f : HF E} {g : HF F}

omit [Setup] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma bi_zero_right {L : E → F → G} (h : IsBilinearMap ℝ L) (x : E) :
    L x 0 = 0 := by
  simpa using h.smul_right 0 x 0

def Pinned (S : Zone) (f : HF E) : Prop :=
  Ev (∀ x ∈ slab, x ∉ S → f x = 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma Pin_map {L : E → F → G} (h : IsBilinearMap ℝ L) (hg : Pinned S g) (f : HF E) :
    Pinned S (fun x => L (f x) (g x)) :=
  hg.mono fun hg x hx he => by beta_reduce at *; rw [hg x hx he,bi_zero_right h]

def Held (S : Zone) (a : ℝ) (f : HF E) := Sea a f ∧ Pinned S f
def HeldNet (S : Zone) (a : ℝ) (f : HF E) := Net a f ∧ Pinned S f

omit [FiniteDimensional ℝ E] in
lemma toHeld {a : ℝ} (hf : Surf S a f) (h : Pinned S f) : Held S a f :=
  ⟨(hf.union (t := slab \ S) (Surf.zero.eqOn hf.fine
    (h.mono fun hh x hx => (hh x hx.1 hx.2).symm))).shrink
    (.of_forall fun [_] {x} hx => (em (x ∈ S)).elim Or.inl fun hn => Or.inr ⟨hx,hn⟩), h⟩

omit [FiniteDimensional ℝ G] in
lemma HeldNet.bi {a b : ℝ} {L : E → F → G} (h : IsBilinearMap ℝ L)
    (hf : Peak S a f) (hg : HeldNet S b g) :
    HeldNet S (a+b) (fun x => L (f x) (g x)) := by
  obtain ⟨d,hd,hn,he⟩ := uniform_ceiling (p := fun x => x ∈ S) (u := fun x => ‖f x‖)
    (B := loss) (A := w^a) fun _ hx => hf.val hx
  let M := h.toContinuousBilinearMap
  have hi := filter_all _ => (¡hf.fine).bilin M ¡hg.1.fine
  refine ⟨⟨hi,.trans (.of_le (.of_forall tax_nn)
    (show Ev (_ ≤ ‖M‖ * d * tax g) from ?_)) ?_⟩, Pin_map h hg.2 _⟩
  · filter_upwards [hi,hg.1.fine,he,hg.2] with _ hu hg he hp
    refine tax_le_mul hg.cont hu.cont fun x hx => ?_
    by_cases hs : x ∈ S
    · exact (M.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (he _ hs) (norm_nonneg _)) (norm_nonneg _))
    · rw [hp x hx hs,map_zero,norm_zero,norm_zero,mul_zero]
  · simp only [wp_add]
    ugrow [hd,hg.1.est]

open Toll

def pinned (S : Zone) (P : Basket Site) : Basket Site where
  test a x := P.test a x ∧ Pinned S (fun t => x (inferInstance,t))
  mono h hx := ⟨P.mono h hx.1,hx.2⟩
  zero a := ⟨P.zero a,.of_forall fun _ _ _ => rfl⟩
  add hx hy := ⟨P.add hx.1 hy.1,
    filter_all _ => fun x hs he => (congrArg₂ (· + ·) ((¡hx.2) x hs he) ((¡hy.2) x hs he)).trans (zero_add _)⟩
  map h hx := ⟨P.map h hx.1,
    filter_all _ => fun x hs he => (congrArg _ ((¡hx.2) x hs he)).trans h.map_zero⟩

@[toll_rule]
lemma heldRule :
    SyntaxFor (Held (E := E) S) (pinned S (surfs slab)) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma heldNetRule :
    SyntaxFor (HeldNet (E := E) S) (pinned S rake) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma pinnedWeaker (P : Basket Site) : Weaker (pinned S P) P :=
  fun hx => hx.1

@[toll_rule]
lemma heldPair : Times (surfs slab) (pinned S (surfs slab)) (pinned S rake) :=
  fun h hf hg => ⟨rakePair h hf hg.1,Pin_map h hg.2 _⟩

@[toll_rule]
lemma heldHeld : Times (pinned S (surfs slab)) (pinned S (surfs slab)) (pinned S rake) :=
  fun h hf hg => heldPair h hf.1 hg

@[toll_rule]
lemma heldPeak : Times (summit slab) (pinned S (surfs slab)) (pinned S (surfs slab)) :=
  fun h hf hg => ⟨Surf.bi h hf hg.1,Pin_map h hg.2 _⟩

@[toll_rule]
lemma heldNetPeak : Times (summit slab) (pinned S rake) (pinned S rake) :=
  fun h hf hg => ⟨Net.bi h hf hg.1,Pin_map h hg.2 _⟩

@[toll_rule]
lemma heldLocal : Times (summit S) (pinned S (surfs slab)) (pinned S (surfs slab)) :=
  fun h hf hg => toHeld (Surf.bi h hf (Surf.anywhere hg.1)) (Pin_map h hg.2 _)

@[toll_rule]
lemma heldNetLocal : Times (summit S) (pinned S rake) (pinned S rake) :=
  fun h hf hg => HeldNet.bi h hf hg

end

/-! ## Integration by parts at both ends -/

variable {F G : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
open CEFE.FormCalc

section
variable [UIdx]

lemma mean_pd_zero (hs : Span) {f : Fld E} (hf : Fine f)
    (h₁ : ∀ x, f (tx firstTime x) = 0)
    (h₂ : ∀ x, f (tx topTime x) = 0) (i : Fin 4) :
    mean (pd i f) = 0 := by
  rw [mean_eq (hf.pd i).cont, hf.integral_pd hs]
  simp only [h₁,h₂,sub_self,ite_self]

lemma mean_ext_zero (hs : Span) {f : Fld E} (hf : Fine f)
    (h₁ : ∀ x, f (tx firstTime x) = 0)
    (h₂ : ∀ x, f (tx topTime x) = 0) (d : Frm E →ₗ[ℝ] F) :
    mean (extD d f) = 0 := by
  have h : mean (parts f) = 0 := funext fun i => (mean.apply _ i).trans (mean_pd_zero hs hf h₁ h₂ i)
  exact (mean.transport d.isLinear (parts f)).symm.trans ((congrArg d h).trans d.map_zero)

structure Hush (f : Fld E) : Prop extends Quiet f where
  endcap (x : V 4) : topTime - w < x 0 → f x = 0

namespace Hush
open Size.Extensions SmoothBranching.Extensions

variable {f : Fld E}

omit [FiniteDimensional ℝ E] in
lemma top (hf : Hush f) (x : V 3) : f (tx topTime x) = 0 :=
  hf.endcap _ (by rw [tx_zero]; exact sub_lt_self _ wpos)

omit [FiniteDimensional ℝ E] in
lemma diffuse (hf : Hush f) (i : Fin 4) : Hush (pd i f) := by
  refine ⟨hf.toQuiet.pd i, fun x hx => ?_⟩
  have e : f =ᶠ[𝓝 x] 0 :=
    ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy => hf.endcap y hy
  exact e.pd_eq.trans pd_zero

omit [FiniteDimensional ℝ F] in
lemma map {L : E → F} (h : IsLinearMap ℝ L) (hf : Hush f) :
    Hush (fun x => L (f x)) :=
  ⟨hf.toQuiet.lin h.tubeCL,fun _ hx => by rw [hf.endcap _ hx,h.map_zero]⟩

omit [FiniteDimensional ℝ G] in
lemma bi {L : F → E → G} (h : IsBilinearMap ℝ L)
    {g : Fld F} (hg : Fine g) (hf : Hush f) :
    Hush (fun x => L (g x) (f x)) :=
  ⟨hf.toQuiet.bilin h.toContinuousBilinearMap hg,
    fun _ hx => by rw [hf.endcap _ hx,bi_zero_right h]⟩

lemma apply {m : Fld ℝ} (hf : Hush f) (hm : Fine m) :
    Hush (damp m f) :=
  hf.bi (L := (· • ·)) (by poly_fam) hm

lemma smul {m : Fld ℝ} (hm : Hush m) (hf : Fine f) :
    Hush (damp m f) :=
  hm.bi (L := fun x s => s • x) (by poly_fam) hf

end Hush

lemma push_mean (hs : Span) {f : Fld E} (hf : Fine f)
    {a : Fld ℝ} (ha : Fine a)
    (h₁ : ∀ x, a (tx firstTime x) • f (tx firstTime x) = 0)
    (h₂ : ∀ x, a (tx topTime x) • f (tx topTime x) = 0)
    (d : Frm E →ₗ[ℝ] F) :
    mean (damp a (extD d f)) = -mean (fun x => d (long4 (parts a x) (f x))) := by
  rw [eq_neg_iff_add_eq_zero, ← mean.add]
  refine Eq.trans (mean.across ?_)
    (mean_ext_zero hs (damp_fine ha hf) h₁ h₂ d)
  intro x _
  exact (add_comm ..).trans (congrFun (extD_latch d ha hf) x).symm

lemma Hush.push (hs : Span) {f : Fld E} (hf : Hush f)
    {a : Fld ℝ} (ha : Fine a) (d : Frm E →ₗ[ℝ] F) :
    mean (damp a (extD d f)) = -mean (fun x => d (long4 (parts a x) (f x))) :=
  push_mean hs hf.toFine ha (fun _ => by rw [hf.toQuiet.first,smul_zero])
    (fun _ => by rw [hf.top,smul_zero]) _

lemma hat_pd (hs : Span) {f : Fld E} (hf : Hush f) (i : Fin 4) (k : Axis) (t : Bool) :
    hat k t (pd i f) = (twist t * Micro.freq k i) • hat k (!t) f := by
  change mean (damp (tone k t) (extD (LinearMap.proj i) f)) = _
  rw [hf.push hs (fine_tone ..),hat_def]
  gather_into
  intro x _
  change -(pd i (tone k t) x • f x) = _
  rw [pd_tone,neg_mul,neg_mul,neg_smul,neg_neg,mul_smul]

namespace Sample
variable (s : Sample Axis)

def ray := dir s.idx
def rate := pitch s.idx

lemma hit_pd (hs : Span) {f : Fld E} (hf : Hush f) (i : Fin 4) (t : Bool) :
    s.coeff t (pd i f) =
      (twist t * s.rate) • s.ray i • s.coeff (!t) f := by
  have h : Micro.freq s.idx i = s.rate * s.ray i := congrFun (pitch_dir s.idx).symm i
  simp only [coeff_eq,hat_pd hs hf,h]
  rw [smul_comm,mul_smul, mul_smul,← mul_smul (twist t)]

lemma hit (hs : Span) {f : Fld E} (hf : Hush f) (d : Frm E →ₗ[ℝ] F) (t : Bool) :
    s.coeff t (extD d f) =
      (twist t * s.rate) • d (long4 s.ray (s.coeff (!t) f)) := by
  rw [← map_smul]
  exact ((s.coeff t).transport d.isLinear (parts f)).symm.trans (congrArg d
    (funext fun i => ((s.coeff t).apply (parts f) i).trans (s.hit_pd hs hf i t)))

end Sample

end

namespace Sample
variable (s : Sample Axis)

lemma ray_size : Size 0 s.ray := dir_size _

def backspin [UIdx] (t : Bool) := twist (!t) * s.rate⁻¹

lemma hit' [UIdx] (hs : Span) {f : Fld E} (hf : Hush f) (d : Frm E →ₗ[ℝ] F) (t : Bool) :
    d (long4 s.ray (s.coeff t f)) = s.backspin t • s.coeff (!t) (extD d f) := by
  rw [s.hit hs hf, Bool.not_not,smul_smul,backspin]
  by_cases h : s.rate = 0
  · have hr : s.ray = 0 := by unfold rate at h; unfold ray dir; rw [h,inv_zero,zero_smul]
    rw [hr, show long4 0 (s.coeff t f) = 0 from funext fun _ => zero_smul ℝ _,
      map_zero,smul_zero]
  · rw [mul_mul_mul_comm, inv_mul_cancel₀ h, mul_one]
    cases t <;> simp [twist]

lemma high_back (h : High s.idx) (t : Bool) :
    Size 1 (s.backspin t) := by
  unfold backspin rate
  toll [h.inv]

lemma fast_back (h : Fast s.idx) (t : Bool) :
    Size 2 (s.backspin t) := by
  unfold backspin rate
  toll [h.inv]

end Sample

/-! ## Reading negative norms in frequency -/

/-- Size estimates for coefficients, allowing the cost of one derivative
on a more strongly controlled part. -/
def Echo (s : Sample Axis) (a b : ℝ) (x : Hy E) : Prop :=
  ∃ u v : Hy E, Size a u ∧ Size b v ∧ Ev (x = s.rate • u + v)

namespace Echo
variable {s : Sample Axis} {a b : ℝ} {x y : Hy E}
section
omit [FiniteDimensional ℝ E]

lemma zero : Echo (E := E) s a b 0 :=
  ⟨0,0,.zero,.zero,.of_forall (by intro; rw [smul_zero,zero_add])⟩

lemma congr (hx : Echo s a b x) (e : Ev (x = y)) : Echo s a b y :=
  let ⟨_,_,h,g,hx⟩ := hx
  ⟨_,_,h,g,filter_all _ => (¡e).symm.trans ¡hx⟩

lemma add (hx : Echo s a b x) (hy : Echo s a b y) :
    Echo s a b (x+y) :=
  let ⟨_,_,hu,hv,hx⟩ := hx
  let ⟨_,_,hu',hv',hy⟩ := hy
  ⟨_,_,hu.add hu',hv.add hv',filter_all _ =>
    (congrArg₂ (· + ·) ¡hx ¡hy).trans (by rw [smul_add,add_add_add_comm])⟩

lemma sum {ι : Type} {t : Finset ι} {f : Hy (ι → E)}
    (h : ∀ i : ι, Echo s a b (f i)) :
    Echo s a b (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (zero (s:=s))
  | insert i t hi ih =>
      simp only [Finset.sum_insert hi]; exact (h i).add ih

end

lemma soft (hx : Echo s a b x) (hp : 0 < b) (hl : Gain Size (-a) s.rate) :
    Gain Size 0 x := by
  obtain ⟨_,_,hu,hv,e⟩ := hx
  refine gain_congr ?_ (e.mono fun h => h.symm)
  toll [hu,hv,hl,hp]

lemma discount {r : ℝ} (hx : Echo s a b x) (h : High s.idx) (ha : r ≤ a) (hb : r ≤ 1+b) (t : Bool) :
    Size r (s.backspin t • x) := by
  obtain ⟨u,v,hu,hv,e⟩ := hx
  have hd : Size r (twist (!t) • u + s.backspin t • v) := by toll [s.high_back h t, hu,hv,ha,hb]
  refine hd.congr ?_
  filter_upwards [e,h.ne] with _ e hne
  rw [e, smul_add, smul_smul]
  rw [Sample.backspin, mul_assoc, inv_mul_cancel₀ (show s.rate ≠ 0 from hne),mul_one]

end Echo

variable [Ready]

def root (i : Fin 4) [UIdx] (f : Fld E) := (brick i).send f

variable {f : HF E} {g : HF F} {L : E → F → G} {a b r : ℝ}

lemma echo (hL : IsBilinearMap ℝ L) (hf : Ev (Quiet f)) (hg : Ev (Hush g))
    (ha : ∀ i : Fin 4, Sea a (fun x => L (root i f x) (g x)))
    (hb : ∀ i : Fin 4, Sea b (fun x => L (root i f x) (pd i g x))) :
    ∀ᶠ s in ear, ∀ t, Echo s a b (s.coeff t (fun x => L (f x) (g x))) := by
  filter_upwards [eventually_all.mpr fun i => coeff_size (ha i),
    eventually_all.mpr fun i => coeff_size (hb i)] with s ha hb
  intro t
  let u : Hy (Fin 4 → Fld G) := fun i x => L (pd i (root i f) x) (g x)
  have he : Ev ((∑ i, s.coeff t (u i)) = s.coeff t (fun x => L (f x) (g x))) := by
    filter_upwards [span,hf] with _ hs hf
    rw [← Receiver.sum]
    refine Receiver.across _ ?_
    intro x hx
    beta_reduce
    rw [Finset.sum_apply,← brick_div hs hf hx]
    exact (map_sum (hL.toContinuousBilinearMap.flip (g x)) ..).symm
  refine (Echo.sum (fun i => ?_)).congr he
  refine ⟨twist t • s.ray i • s.coeff (!t) (fun x => L (root i f x) (g x)), _,
    by toll [s.ray_size, ha i (!t)], (hb i t).neg, ?_⟩
  filter_upwards [span,hf,hg] with _ hs hf hg
  have hr : Fine (root i f) := ((brick i).quiet_send hf).toFine
  rw [smul_smul,mul_comm s.rate,← s.hit_pd hs (hg.bi hL hr) i t,
    hr.pdBi hg.toFine hL i, Receiver.add, add_neg_cancel_right]

lemma echo_global (hL : IsBilinearMap ℝ L) (hf : Cash 1 r f)
    (hg : Ev (Hush g)) (ha : Peak slab a g) (hb : ∀ i, Peak slab b (pd i g)) :
    ∀ᶠ s in ear, ∀ t, Echo s (r+a) (r+b) (s.coeff t (fun x => L (f x) (g x))) := by
  have hs i : Sea r (root i f) := (hf.take i).sea
  exact echo hL hf.quiet hg (fun i => by toll [hL, hs i, ha])
    fun i => by toll [hL, hs i, hb i]

/-- Chamber norms. -/
structure Boxed (c : Chamber) (v : ℝ) (f : HF E) : Prop where
  sea : Sea v f
  localSea : Sea v (damp c.m f)

structure Rooted (c : Chamber) (v : ℝ) (f : HF E) : Prop where
  quiet : Ev (Quiet f)
  box (i : Fin 4) : Boxed c v (root i f)

omit [Ready] in
lemma boxed (h : Sea r f) :
    ∀ᶠ c in chambers, Boxed c r f :=
  (chamber_sea h).mono fun _ hc => ⟨h,hc⟩

omit [Ready] in
lemma boxed_width {f : Width → HF E} {a : Width → ℝ}
    (h : ∀ d, Sea (a d) (f d)) :
    ∀ᶠ c in chambers, Boxed c (a c.width) (f c.width) :=
  (chamber_sea_width h).mono fun _ hc => ⟨h _,hc⟩

omit [Ready] in
lemma rooted (h : Cash 1 r f) :
    ∀ᶠ c in chambers, Rooted c r f :=
  (eventually_all.mpr fun i => boxed (h.take i).sea).mono fun _ hc => ⟨h.quiet,hc⟩

def Chamber.region (c : Chamber) : Zone := lit c.m

omit [Ready] in
lemma dark {E : Type} [AddCommGroup E] [Module ℝ E] [UIdx]
    {x : V 4} (hx : x ∈ slab)
    {m : Fld ℝ} (he : x ∉ lit m) (f : Fld E) : damp m f x = 0 := by
  have h : m x = 0 := not_not.mp fun h => he ⟨hx,h⟩
  rw [damp,h,zero_smul]

variable {c : Chamber}

omit [Ready] [FiniteDimensional ℝ E] in
lemma Boxed.held (hf : Boxed c r f) : Held c.region r (damp c.m f) :=
  ⟨hf.localSea,.of_forall fun _ hx he => dark hx he _⟩

omit [Ready] in
lemma Boxed.bi (hf : Boxed c r f) (hL : IsBilinearMap ℝ L) (hg : Peak c.region a g) :
    Sea (r+a) (fun x => L (f x) (damp c.m g x)) := by
  have h : Sea (r+a) (fun x => L (damp c.m f x) (g x)) := by toll [hL,hf.held,hg]
  exact h.congr (.of_forall (funext fun _ => (hL.smul_left ..).trans (hL.smul_right ..).symm))

omit [Setup] [FiniteDimensional ℝ E] [Ready] in
lemma damp_pd {m : Fld ℝ} {f : Fld E} (hm : Fine m) (hf : Fine f) (i : Fin 4) :
    pd i (damp m f) = damp (pd i m) f + damp m (pd i f) :=
  funext fun _ => pd_fun_smul (hm.diff _) (hf.diff _)

omit [Ready] in
lemma Boxed.bi_pd (hf : Boxed c r f) (hL : IsBilinearMap ℝ L)
    (hg : Peak slab 0 g) (i : Fin 4) (h : Peak slab b (pd i g))
    (hb : b ≤ -0.02) :
    Sea (r+b) (fun x => L (f x) (pd i (damp c.m g) x)) := by
  have h₁ : Sea (r+b) (fun x => L (f x) (damp (pd i c.m) g x)) := by
    simp only [damp]
    toll [hL,hf.sea,hg,(c.spot.pd i).peak,hb]
  refine (h₁.add (hf.bi hL (h.shrink (t := c.region) (.of_forall fun hx => hx.1)))).congr ?_
  exact filter_all _ => funext fun x => by
    simp only [Pi.add_apply,damp_pd ¡c.spot.fine ¡hg.fine]
    exact (hL.add_right ..).symm

lemma Rooted.echo (hf : Rooted c r f) (hL : IsBilinearMap ℝ L)
    (hh : Ev (Hush g)) (hg : Peak slab 0 g)
    (ha : Peak c.region a g) (hp : ∀ i, Peak slab b (pd i g)) (hb : b ≤ -0.02) :
    ∀ᶠ s in ear, ∀ t, Echo s (r+a) (r+b)
      (s.coeff t (fun x => L (f x) (damp c.m g x))) :=
  Stability.echo hL hf.quiet (filter_all _ => (¡hh).apply ¡c.spot.fine)
    (fun i => (hf.box i).bi hL ha) fun i => (hf.box i).bi_pd hL hg i (hp i) hb

/-! ## Masked packets -/

section
omit [Ready]

/-- Rate to allow on amplitudes when using the chamber. -/
def Chamber.tilt (c : Chamber) : ℝ := 2 - c.d / 2

lemma Chamber.tilt_lo (c : Chamber) : 1 ≤ c.tilt := by
  unfold tilt; darith [c.width.small]

lemma Chamber.tilt_hi (c : Chamber) : c.tilt < 2 := by
  unfold tilt; rarith [c.width.pos]

structure Amp (p : ℝ) (f : HF E) : Prop where
  peak : Peak slab 0 f
  grad (i : Fin 4) : Peak slab (-p) (pd i f)

namespace Amp
variable {p q : ℝ}

omit [FiniteDimensional ℝ E] in
lemma mono (hf : Amp p f) (h : p ≤ q) :
    Amp q f :=
  ⟨hf.peak,fun i => (hf.grad i).mono (neg_le_neg h)⟩

omit [FiniteDimensional ℝ E] in
lemma spot (hf : Spot slab p 0 f) : Amp p f :=
  ⟨hf.peak,fun i => (hf.pd i).peak.mono (by rarith)⟩

omit [FiniteDimensional ℝ E] in
lemma const {x : Hy E} (hx : Size 0 x) : Amp p (fun _ => x) :=
  spot (.const hx)

lemma bi (hL : IsBilinearMap ℝ L) (hf : Amp p f) (hg : Amp p g) :
    Amp p (fun x => L (f x) (g x)) := by
  refine ⟨by toll [hL,hf.peak,hg.peak],fun i =>
    peak_congr ?_ (filter_all _ => ((¡hf.peak.fine).pdBi ¡hg.peak.fine hL i).symm)⟩
  toll [hL,hf.peak,hg.peak,hf.grad i,hg.grad i]

end Amp

/-- Scalar amplitude and cutoff. -/
structure Mask (c : Chamber) (p : ℝ) (m : HF ℝ) : Prop extends Amp p m where
  hush : Ev (Hush m)
  lo : 0.02 ≤ p
  hi : p ≤ c.tilt

variable {p q : ℝ} {m n : HF ℝ}

lemma Mask.relax (hm : Mask c p m) (h : p ≤ q) (h' : q ≤ c.tilt) :
    Mask c q m :=
  ⟨hm.toAmp.mono h,hm.hush,hm.lo.trans h,h'⟩

lemma Mask.final (hm : Mask c p m) : Mask c c.tilt m :=
  hm.relax hm.hi le_rfl

lemma Mask.mul (hm : Mask c p m) (hn : Amp p n) :
    Mask c p (m*n) :=
  ⟨hm.toAmp.bi (L := (· * ·)) (by poly_fam) hn,
    filter_all _ => (¡hm.hush).smul ¡hn.peak.fine, hm.lo, hm.hi⟩

lemma Mask.total (hm : Mask c p m) :
    Ev (Hush (damp c.m m)) :=
  filter_all _ => (¡hm.hush).apply ¡c.spot.fine

lemma spot_mask (hm : Ev (Hush m)) (h : Spot slab p 0 m) (lo : 0.02 ≤ p) (hi : p ≤ 1) :
    Mask c p m :=
  ⟨.spot h,hm,lo,hi.trans c.tilt_lo⟩

def Chamber.patch (c : Chamber) [UIdx] (m : Fld ℝ) (f : Fld E) :=
  damp (damp c.m m) f

omit [FiniteDimensional ℝ E] in
lemma patcher [UIdx] (m : Fld ℝ) (f : Fld E) :
    c.patch m f = damp m (damp c.m f) :=
  funext fun _ => (smul_assoc ..).trans (smul_comm ..)

omit [FiniteDimensional ℝ E] in
lemma patch_mul (c : Chamber) (m n : HF ℝ) (f : HF E) :
    (c.patch (m*n) f : HF E) = (damp n (c.patch m f) : HF E) := by
  funext _ x
  rw [patcher,patcher]
  exact (mul_smul ..).trans (smul_comm ..)

lemma Mask.patch (hm : Mask c p m) (hf : Ev (Fine f)) :
    Ev (Hush (c.patch m f)) :=
  filter_all _ => (¡hm.total).smul ¡hf

lemma Boxed.patch (hf : Boxed c r f) (hm : Peak slab 0 m) :
    Held c.region r (c.patch m f) := by
  simp only [patcher]
  change Held c.region r (fun x => m x • damp c.m f x)
  toll [hm,hf.held]

lemma Boxed.patch_grad (hf : Boxed c r f) (hm : Mask c p m) (i : Fin 4) :
    Sea (r-p) (damp (pd i (damp c.m m)) f) :=
  hf.bi_pd (L := fun x (z : ℝ) => z • x) (by poly_fam) hm.peak i (hm.grad _) (neg_le_neg hm.lo)

end

variable {p : ℝ} {m : HF ℝ}

lemma Rooted.patch (hf : Rooted c r f) (hm : Mask c p m) :
    ∀ᶠ s in ear, ∀ t, Echo s r (r-p) (s.coeff t (c.patch m f)) := by
  have h := hf.echo
    (L := fun x (z : ℝ) => z • x) (by poly_fam)
    hm.hush hm.peak (hm.peak.shrink (t := c.region) (.of_forall fun hx => hx.1))
    hm.grad (neg_le_neg hm.lo)
  rw [add_zero] at h
  exact h

lemma Rooted.fast (hf : Rooted c 2 f) (hm : Mask c p m) :
    ∀ᶠ s in ear, ∀ t, ¬Gain Size 0 (s.coeff t (c.patch m f)) → Fast s.idx :=
  (hf.patch hm).mono fun _ h t hh => by
    by_contra hn
    exact hh ((h t).soft (sub_pos.mpr (hm.hi.trans_lt c.tilt_hi)) (not_fast hn))

/-! ## Gauge exclusion -/

section

omit [Ready] [FiniteDimensional ℝ F] in
lemma run_ext [UIdx] {f : Fld E} (hf : Fine f)
    (d : Frm E →ₗ[ℝ] F) (W : Wavelet F G) (R : ℝ) :
    W.run R (extD d f) =
      ∑ i, (W.pre (d.comp (LinearMap.single ℝ _ i)).toContinuousLinearMap).run R (pd i f) := by
  let L i := (d.comp (LinearMap.single ℝ _ i)).toContinuousLinearMap
  have e : extD d f = ∑ i : Fin 4, fun x => L i (pd i f x) := by
    funext x
    rw [Finset.sum_apply]
    exact ((congrArg d (Finset.univ_sum_single (parts f x))).symm.trans (map_sum d ..))
  rw [e]
  exact (W.act_sum (.range R) _ (fun i _ => (hf.pd i).lin (L i))).trans
    (Finset.sum_congr rfl fun i _ => (W.pre_act (L i) _ (hf.pd i)).symm)

omit [Ready] [FiniteDimensional ℝ E] in
lemma damp_quiet [UIdx] {f : Fld E} {m : Fld ℝ} (hm : Fine m) (hf : Quiet f) :
    Quiet (damp m f) :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hm

variable [SlabAPI]

lemma commute_short_pd (W : Wavelet E F)
    (hq : Ev (Quiet f)) (hf : Sea 0 f)
    (hm : Ev (Fine m)) (h : ∀ i, Peak slab (-p) (pd i m)) (r : ℝ) (i : Fin 4) :
    Sea (r-p) (W.run (w^r) (pd i (damp m f)) - damp m (W.run (w^r) (pd i f))) := by
  have hd : Sea (-p) (damp (pd i m) f) := by unfold damp; toll [hf,h i]
  have hR : Ev (0 ≤ w^r) := .of_forall (wppos _).le
  have hd' : Sea (r-p) (W.run (w^r) (damp (pd i m) f)) :=
    hd.run W hR (Size.wp r) (filter_all _ => damp_quiet ((¡hm).pd _) ¡hq)
  have he : Sea (r-p) (W.run (w^r) (damp m (pd i f)) - damp m (W.run (w^r) (pd i f))) := by
    have hc : Peak slab (-p) (parts m) :=
      ⟨filter_all _ => (¡hm).parts, fun hx => Size.pi fun i => (h i).val hx⟩
    obtain ⟨a,ha,_,he⟩ := ceiling (even_zero hc)
    refine Fathom.surf ⟨filter_all _ =>
      (W.fine_act (.range _) (damp_fine ¡hm ((¡hf.fine).pd _))).sub
        (damp_fine ¡hm (W.fine_act (.range _) ((¡hf.fine).pd _))),
      (loss.of_bound (SlabAPI.scalar (A := a) W span (.of_forall le_rfl) hR hm hq ?_ i)).trans ?_⟩
    · exact fun j x hx => .of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
        (norm_le_pi_norm (parts m x) j).trans ((¡he) [] le_rfl x ¡hx))
    · have hi : mass 0 f ≲[loss] 1 := by
        simpa only [Real.rpow_zero] using hf.bound
      simp only [sub_eq_add_neg,wp_add]
      ugrow [hi,ha]
  apply (hd'.add he).congr
  filter_upwards [hm,hf.fine] with _ hm hf
  rw [damp_pd hm hf, ← add_sub_assoc]
  exact congrArg (· - _) (W.act_add (.range _) (damp_fine (hm.pd i) hf)
    (damp_fine hm (hf.pd i))).symm

omit [FiniteDimensional ℝ F] in
lemma commute_short (d : Frm E →ₗ[ℝ] F) (W : Wavelet F G)
    (hq : Ev (Quiet f)) (hf : Sea 0 f)
    (hm : Ev (Fine m)) (h : ∀ i, Peak slab (-p) (pd i m)) (r : ℝ) :
    Sea (r-p) (W.run (w^r) (extD d (damp m f)) - damp m (W.run (w^r) (extD d f))) := by
  let V i := W.pre (d.comp (LinearMap.single ℝ _ i)).toContinuousLinearMap
  refine (Surf.sum Finset.univ (fun i _ => commute_short_pd (V i) hq hf hm h r i)).congr ?_
  filter_upwards [hm,hf.fine] with _ hm hf
  rw [run_ext (damp_fine hm hf),run_ext hf]
  funext x
  simp only [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply,damp, Finset.smul_sum,V]

end

variable {y : HF (Frm E)}

def Width.rate (d : Width) : ℝ := 2 - d.d/4

omit [Setup] [Ready] in
lemma Width.rate_pos (d : Width) : 0 < d.rate := by unfold Width.rate; darith [d.small]

/-- Error in the short gauge projector. -/
def cut [UIdx] (d : Width) (y : Fld (Frm E)) :=
  y - H₂.run (w^d.rate) (edge₁ y)

structure Circuit (c : Chamber) (y : HF (Frm E)) : Prop where
  boxed : Boxed c 0 y
  root : Rooted c 2 y
  gap : Boxed c (2-c.width.rate) (cut c.width y)

lemma Cable.circuit [SlabAPI] (hy : Cable y) :
    ∀ᶠ c in chambers, Circuit c y := by
  filter_upwards [boxed hy.sea,rooted hy.cash,boxed_width
    (a := fun d => 2-d.rate) (f := fun d => cut d y) (fun d => hy.short d.rate_pos)] with _ h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma through_cut [SlabAPI] (hq : Ev (Quiet y)) (hy : Sea 0 y)
    (hm : Ev (Fine m)) (h : ∀ i, Peak slab (-p) (pd i m))
    (hd : Sea a (damp m (cut c.width y))) (ha : a ≤ c.width.rate-p) :
    Sea a (cut c.width (damp m y)) := by
  refine (hd.sub ((commute_short alt₁ H₂ hq hy hm h _).mono ha)).congr (.of_forall ?_)
  intro
  funext x
  simp only [damp,cut,Pi.sub_apply,smul_sub]
  exact sub_sub_sub_cancel_right ..

lemma Circuit.cut_gain [SlabAPI] (hy : Circuit c y) (hm : Mask c p m) :
    Gain Sea 0 (cut c.width (c.patch m y)) := by
  have hi : Sea (2-c.width.rate) (cut c.width (damp c.m y)) := by
    refine through_cut hy.root.quiet hy.boxed.sea c.spot.fine
      (p := 0.02) (fun i => (c.spot.pd i).peak.mono (by darith))
      hy.gap.localSea ?_
    unfold Width.rate; darith [c.width.small]
  simp only [patcher]
  refine ⟨2-c.width.rate,by unfold Width.rate; rarith [c.width.pos],
    through_cut (filter_all _ => damp_quiet ¡c.spot.fine ¡hy.root.quiet) hy.boxed.localSea
      hm.peak.fine hm.grad ?_ ?_⟩
  · change Sea _ (fun x => m x • cut c.width (damp c.m y) x)
    toll [hm.peak,hi]
  · have h := hm.hi
    unfold Chamber.tilt Chamber.d at h
    unfold Width.rate; rarith [h]

variable [SlabAPI]

section
omit [Ready]

variable (E) in
def fence := (SlabAPI.exclusion E).choose

lemma fence_pos : 0 < fence E :=
  (SlabAPI.exclusion E).choose_spec.1

lemma fence_scaled [UIdx] (s : Sample Axis) (hs : Span)
    {y : Fld (Frm E)} (hy : Hush y) {R : ℝ} (hR : 0 ≤ R) (h : 2*R ≤ w) :
    ∑ t, ‖s.coeff t (H₂.run R (edge₁ y))‖ ≤
      fence E * ∑ t, ‖wedgeK s.ray (s.coeff t y)‖ := by
  have g := (SlabAPI.exclusion E).choose_spec.2 hs hR hy.toQuiet
    (fun x _ hx => hy.endcap x ((sub_le_sub_left h _).trans_lt hx)) s.idx
  simp only [Sample.coeff_eq,Rules.bi.wedgeK.smul_right,norm_smul,
    Fintype.sum_bool, ←mul_add]
  rw [mul_left_comm]
  have hy' : Fine (H₂.run R (edge₁ y)) := H₂.fine_act (.range R) (hy.toFine.extD alt₁)
  rw [add_comm, add_comm ‖wedgeK _ _‖]
  simp only [hat_eq hy.toFine.cont, hat_eq hy'.cont]
  exact mul_le_mul_of_nonneg_left g (norm_nonneg _)

def Fenced (s : Sample Axis) (y : HF (Frm E)) : Prop :=
  Favor (fence E * (∑ t, ‖wedgeK s.ray (s.coeff t y)‖) - (∑ t, ‖s.coeff t y‖))

end

lemma fenced (d : Width) (hy : Ev (Hush y)) (h : Gain Sea 0 (cut d y)) :
    ∀ᶠ s in ear, Fenced s y := by
  have hw : Ev (2*w^d.rate ≤ w) := by
    have hi : Size d.rate (2*w^d.rate) := by toll [Size.wp d.rate]
    exact (hi.test (by unfold Width.rate; darith [d.small] : 1 < d.rate)).mono fun h =>
      (le_abs_self _).trans (h.trans (Real.rpow_one w).le)
  filter_upwards [coeff_gain h] with s hs
  have he (t : Bool) : Gain Size 0 (‖s.coeff t (cut d y)‖) :=
    let ⟨_,ha,h⟩ := hs t
    ⟨_,ha,Size.norm_iff.mpr h⟩
  have he' : Gain Size 0 (-(∑ t, ‖s.coeff t (cut d y)‖)) := by
    simp only [Fintype.sum_bool]
    toll [he true,he false]
  refine (Favor.of_gain he').mono ?_
  filter_upwards [span,hw,hy] with _ hs hw hy
  rw [neg_le_sub_iff_le_add]
  refine le_trans ?_ (add_le_add (fence_scaled s hs hy (wppos _).le hw) le_rfl)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [cut,Receiver.sub]
  exact le_trans (le_of_eq (congrArg norm (add_sub_cancel ..).symm)) (norm_add_le ..)

lemma Circuit.fence (hy : Circuit c y) (hm : Mask c p m) :
    ∀ᶠ s in ear, Fenced s (c.patch m y) :=
  fenced c.width (hm.patch hy.boxed.sea.fine) (hy.cut_gain hm)

omit [Ready] in
lemma Fenced.collapse {s : Sample Axis} (hf : Fenced s y)
    (h : ∀ t, Gain Size 0 (wedgeK s.ray (s.coeff t y))) (t : Bool) :
    Gain Size 0 (s.coeff t y) := by
  obtain ⟨x,hx,he⟩ := hf
  have hn (t) : Gain Size 0 (‖wedgeK s.ray (s.coeff t y)‖) :=
    let ⟨_,ha,h⟩ := h t
    ⟨_,ha,Size.norm_iff.mpr h⟩
  have hw : Gain Size 0 (fence E * (∑ t, ‖wedgeK s.ray (s.coeff t y)‖) - x) := by
    simp only [Fintype.sum_bool]
    toll [hn false,hn true,hx,Size.const (fence E)]
  exact gain_shorter hw (he.mono fun h =>
    (Finset.single_le_sum (f := fun t => ‖s.coeff t y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ t)).trans (le_sub_comm.mp h))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
