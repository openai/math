module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Through kernel calculations

One-dimensional part of the through-kernel formula of the reflecting
proof (ADS). We compare regularizations of both
`Through.green` and the zero-time kernel; the comparison with a primitive
works on each side of the crossing. The point is that, even though a log
singularity is not liftable at the singularity in zoom calculus, on the
punctured interval the log still has price 0, and the mean value theorem
lets us handle all the endpoints.

Then delocalize via sphere convolution, pass to the limit, and compute
the coefficients via the Funk-Hecke identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Set
open Through (atanh)

variable [Zoom]

abbrev seg := Icc (-1 : K) 1
abbrev ins := Ioo (-1 : K) 1

variable {x y a b w : K} {p q : ℝ}

lemma seg_price (h : x ∈ seg) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_one]; exact abs_le.mpr h)

/-- Positive cutoff, at a positive price. -/
structure Cut (q : ℝ) (ε : K) : Prop where
  qpos : 0 < q
  pos : 0 < ε
  price : Price q ε

variable {ε : K}

lemma Cut.lt_one (c : Cut q ε) : ε < 1 := by
  zprice +sign [c.price, c.qpos]

/-- Away from the endpoints by at least ε. -/
def Away (ε x : K) := ε ≤ 1+x ∧ ε ≤ 1-x

lemma Away.ins (h : Away ε x) (p : 0 < ε) : x ∈ ins :=
  ⟨by linarith only [h.1,p], by linarith only [h.2,p]⟩

lemma Away.mono (h : Away ε x) (p : y ≤ ε) : Away y x :=
  ⟨p.trans h.1,p.trans h.2⟩

/-! ## Mean value with endpoint zones -/

section
variable [IntegrationTheory]

/-- MVT error lemma. -/
private lemma change_sub {f : K → K} (hf : LiftsOn f seg)
    (ha : a ∈ seg) (hb : b ∈ seg) (o : a ≤ b) (hp : Price p (b-a))
    (h : ∀ x ∈ Ioo a b, ∃ y, HasDifZ f x 1 y ∧ Price q y) :
    Price (q+p) (f b - f a) := by
  rcases o.eq_or_lt with rfl|o
  · rw [sub_self]; exact .zero
  classical
  choose! g hg using h

  obtain ⟨x,hx,e⟩ := mean_valueZ o (hf.mono (Icc_subset_Icc ha.1 hb.2))
    (f' := g) (fun x hx => (hg x hx).1)
  rw [e]
  exact (hg x hx).2.mul hp

lemma cut_change {f : K → K} (hf : LiftsOn f seg)
    (ha : a ∈ seg) (hb : b ∈ seg) (o : a ≤ b) (c : Cut q ε)
    (h : ∀ x ∈ Ioo a b, ∃ y, HasDifZ f x 1 y ∧ Price 0 y ∧
      (Away ε x → Price q y)) :
    Price q (f b - f a) := by
  have short {s t} (u : a ≤ s) (v : t ≤ b) (ord : s ≤ t) (len : t-s ≤ ε+ε) :
      Price q (f t - f s) := by
    rw [← zero_add q]
    refine change_sub hf ⟨ha.1.trans u,ord.trans (v.trans hb.2)⟩
      ⟨ha.1.trans (u.trans ord),v.trans hb.2⟩ ord
      ((c.price.add c.price).of_le (sub_nonneg.mpr ord) len) ?_
    intro x hx
    obtain ⟨y,d,p,_⟩ := h x ⟨u.trans_lt hx.1,hx.2.trans_le v⟩
    exact ⟨y,d,p⟩
  rcases le_total (b-a) (ε+ε) with len|len
  · exact short le_rfl le_rfl o len
  have s : a ≤ a+ε := le_add_of_nonneg_right c.pos.le
  have t : b-ε ≤ b := sub_le_self _ c.pos.le
  have mid : a+ε ≤ b-ε := by linarith only [len]
  have hs : a+ε ∈ seg := ⟨ha.1.trans s,mid.trans (t.trans hb.2)⟩
  have ht : b-ε ∈ seg := ⟨ha.1.trans (s.trans mid),t.trans hb.2⟩
  have left := short le_rfl (mid.trans t) s (by linarith only [c.pos])
  have right := short (s.trans mid) le_rfl t (by linarith only [c.pos])
  have core : Price q (f (b-ε) - f (a+ε)) := by
    rw [← add_zero q]
    refine change_sub hf hs ht mid ((seg_price ht).sub (seg_price hs)) ?_
    intro x hx
    obtain ⟨y,d,p,r⟩ := h x ⟨s.trans_lt hx.1,hx.2.trans_le t⟩
    exact ⟨y,d,r ⟨by linarith only [ha.1,hx.1], by linarith only [hb.2,hx.2]⟩⟩
  simpa only [sub_add_sub_cancel] using (right.add core).add left

end

lemma seg_l : (-1 : K) ∈ seg := ⟨le_rfl, by norm_num⟩
lemma seg_r : (1 : K) ∈ seg := ⟨by norm_num, le_rfl⟩

def prim (f : K → K) (x : K) := ∫ᶻ u in -1..x, f u

section
variable [IntegrationTheory]

omit [IntegrationTheory] in
lemma near {a b x : K} (ha : a < x) (hb : x < b) : NearZ x (Icc a b) := by
  have pos := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  obtain ⟨p,hp⟩ := exists_low pos.ne'
  refine ⟨p,fun y hy => ?_⟩
  have e := High.abs_lt hy hp
  rw [abs_of_pos pos, lt_min_iff, abs_lt, abs_lt] at e
  exact ⟨by linarith only [e.1.1], by linarith only [e.2.2]⟩

variable {f : K → K}

lemma lifts_prim (hf : LiftsOn f seg) : LiftsOn (prim f) seg :=
  liftsOn_boxZ (.const _) .id (hf.comp (.snd .id) fun q h => by
    obtain ⟨e,h⟩ := h
    rw [boxZ_set_k,uIcc_of_le e.1] at h
    exact ⟨h.1,h.2.trans e.2⟩)

lemma deriv_prim (hf : LiftsOn f seg) (hx : x ∈ ins) :
    HasDifZ (prim f) x 1 (f x) :=
  hasDifZ_primitive hf (by
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc le_rfl hx.2.le) (near hx.1 hx.2)

lemma prim_left (hf : LiftsOn f seg) : prim f (-1) = 0 := by
  rw [prim, integralZ_eq_sub (f := fun _ => 0)]
  · exact sub_self _
  · exact .const _
  · exact hf.mono (by simp [seg])
  · simp

end

/-! ## Common kernel specification -/

/-- Signed kernel, before the switch at `w`. -/
def raw (w a x : K) : K :=
  (1 - w*x) * (a - atanh x) - (w-x)

lemma price_atanh (x : K) : Price 0 (atanh x) := by
  unfold atanh
  zprice [Price.log ((1+x)/(1-x))]

lemma price_raw (hw : w ∈ seg) (ha : Price 0 a) (hx : x ∈ seg) :
    Price 0 (raw w a x) := by
  unfold raw
  zprice [seg_price hw, seg_price hx, ha, price_atanh x]

structure Clip (w a : K) (g : K → K → K) : Prop where
  point : w ∈ seg
  value : Price 0 a
  lifts {q : ℝ} {ε : K} (c : Cut q ε) : LiftsOn (g ε) seg
  price {q : ℝ} {ε : K} (c : Cut q ε) {x} (hx : x ∈ seg) : Price 0 (g ε x)
  left {q : ℝ} {ε : K} (c : Cut q ε) {x} (hx : Away ε x) (side : x < w) :
    Price q (g ε x - raw w a x)
  right {q : ℝ} {ε : K} (c : Cut q ε) {x} (hx : Away ε x) (side : w ≤ x) :
    Price q (g ε x + raw w a x)

lemma Cut.max {δ : K} (c : Cut q ε) (d : Cut q δ) : Cut q (max ε δ) :=
  (max_choice ε δ).elim (fun h => h.symm ▸ c) fun h => h.symm ▸ d

namespace Clip

variable [IntegrationTheory] {g : K → K → K}

lemma l1 (h : Clip w a g) {δ : K} (c : Cut q ε) (d : Cut q δ) :
    Price q (∫ᶻ x in -1..1, |g ε x - g δ x|) := by
  let f (x : K) := |g ε x - g δ x|
  have hf : LiftsOn f seg := ((h.lifts c).sub (h.lifts d)).abs
  have e : Price q (prim f 1 - prim f (-1)) := by
    refine cut_change (lifts_prim hf) seg_l seg_r seg_l.2 (c.max d) ?_
    intro x hx
    have hs : x ∈ seg := Ioo_subset_Icc_self hx
    refine ⟨_,deriv_prim hf hx, ((h.price c hs).sub (h.price d hs)).abs,fun away => Price.abs ?_⟩
    have u := away.mono (le_max_left ..)
    have v := away.mono (le_max_right ..)
    rcases lt_or_ge x w with l|r
    · simpa using (h.left c u l).sub (h.left d v l)
    · simpa using (h.right c u r).sub (h.right d v r)
  rw [prim_left hf, sub_zero] at e
  exact e

/-- Test against P using primitive H for raw times P. -/
lemma coeff (h : Clip w a g) (c : Cut q ε) {P H : K → K}
    (hp : LiftsOn P seg) (pr : ∀ x ∈ seg, Price 0 (P x))
    (hh : LiftsOn H seg)
    (d : ∀ x ∈ ins, HasDifZ H x 1 (raw w a x * P x)) :
    Price q ((∫ᶻ x in -1..1, g ε x * P x) / 2 -
      (H w - (H (-1) + H 1)/2)) := by
  let f x := g ε x * P x
  have hf : LiftsOn f seg := (h.lifts c).mul hp

  have left : Price q (prim f w - H w - (prim f (-1) - H (-1))) := by
    refine cut_change (f := fun x => prim f x - H x) ((lifts_prim hf).sub hh) seg_l h.point h.point.1 c ?_
    intro x hx
    have hi : x ∈ ins := ⟨hx.1,hx.2.trans_le h.point.2⟩
    have hs := Ioo_subset_Icc_self hi
    refine ⟨_,(deriv_prim hf hi).sub (d x hi),?_⟩
    dsimp only [f]
    rw [← sub_mul]
    refine ⟨?_,fun away => ?_⟩
    · simpa using ((h.price c hs).sub (price_raw h.point h.value hs)).mul (pr x hs)
    · simpa using (h.left c away hx.2).mul (pr x hs)
  have right : Price q (prim f 1 + H 1 - (prim f w + H w)) := by
    refine cut_change (f := fun x => prim f x + H x) ((lifts_prim hf).add hh) h.point seg_r h.point.2 c ?_
    intro x hx
    have hi : x ∈ ins := ⟨h.point.1.trans_lt hx.1,hx.2⟩
    have hs := Ioo_subset_Icc_self hi
    refine ⟨_,(deriv_prim hf hi).add (d x hi),?_⟩
    dsimp only [f]
    rw [← add_mul]
    refine ⟨?_,fun away => ?_⟩
    · simpa using ((h.price c hs).add (price_raw h.point h.value hs)).mul (pr x hs)
    · simpa using (h.right c away hx.1.le).mul (pr x hs)
  rw [prim_left hf] at left
  change Price q (prim f 1 / 2 - _)
  rw [show prim f 1 / 2 - (H w - (H (-1)+H 1)/2) =
    (prim f w - H w - (0 - H (-1)) +
      (prim f 1 + H 1 - (prim f w + H w)))/2 by ring]
  simpa only [sub_zero] using (left.add right).div (show Low 0 (2 : K) by zprice [])

end Clip

/-! ## The two kernels -/

lemma plus_pos (h : x ∈ ins) : 0 < 1+x := by linarith only [h.1]

lemma minus_pos (h : x ∈ ins) : 0 < 1-x := sub_pos.mpr h.2

lemma atanh_mono (hx : x ∈ ins) (hy : y ∈ ins) (le : x ≤ y) : atanh x ≤ atanh y :=
  div_le_div_of_nonneg_right (K.log_le_log (div_pos (plus_pos hx) (minus_pos hx))
    (div_le_div₀ (plus_pos hy).le (add_le_add_right le _) (minus_pos hy)
      (sub_le_sub_left le _))) (by norm_num)

lemma lifts_atanh : LiftsOn atanh ins := by
  unfold atanh
  simp only [div_eq_mul_inv]
  exact .mul (.log (.mul (.add (.const _) .id) (.inv (.sub (.const _) .id)
    (fun _ h => (minus_pos h).ne'))) (fun _ h =>
      mul_ne_zero (plus_pos h).ne' (inv_ne_zero (minus_pos h).ne'))) (.const _)

lemma lifts_green (w : K) : LiftsOn (Through.green w) ins :=
  .sub (.mul (.sub (.const 1) (.mul (.const w) .id))
    (.abs (.sub (.const (atanh w)) lifts_atanh))) (.abs (.sub (.const w) .id))

def clamp (ε x : K) : K := max (-1+ε) (min (1-ε) x)

lemma clamp_away (c : Cut q ε) (x : K) : Away ε (clamp ε x) := by
  have lo : -1+ε ≤ clamp ε x := le_max_left ..
  have hi : clamp ε x ≤ 1-ε := max_le (by linarith only [c.lt_one]) (min_le_left ..)
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

lemma clamp_eq (h : Away ε x) : clamp ε x = x := by
  rw [clamp, min_eq_right (by linarith only [h.2]), max_eq_right (by linarith only [h.1])]

lemma clip_green (hw : w ∈ ins) :
    Clip w (atanh w) (fun ε => Through.greenc ε w) where
  point := Ioo_subset_Icc_self hw
  value := price_atanh _
  lifts c :=
    (lifts_green _).comp (.max (.const _) (.min (.const _) .id))
      (fun x _ => (clamp_away c x).ins c.pos)
  price {q ε} c {x} _ := by
    change Price 0 (Through.green w (clamp ε x))
    have hi := (clamp_away c x).ins c.pos
    unfold Through.green
    zprice [seg_price (Ioo_subset_Icc_self hw), seg_price (Ioo_subset_Icc_self hi),
      price_atanh w, price_atanh (clamp ε x)]
  left {q ε} c {x} away side := by
    change Price q (Through.green w (clamp ε x) - _)
    rw [clamp_eq away, Through.green, abs_of_nonneg
      (sub_nonneg.mpr (atanh_mono (away.ins c.pos) hw side.le)),
      abs_of_nonneg (sub_nonneg.mpr side.le), raw, sub_self]
    exact .zero
  right {q ε} c {x} away side := by
    change Price q (Through.green w (clamp ε x) + _)
    rw [clamp_eq away, Through.green, abs_of_nonpos
      (sub_nonpos.mpr (atanh_mono hw (away.ins c.pos) side)),
      abs_of_nonpos (sub_nonpos.mpr side), raw]
    ring_nf
    exact .zero

lemma safe_l (he : 0 < ε) (hx : x ∈ seg) :
    0 < ε^2 + (1-x)/2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos he) (by linarith only [hx.2])

lemma safe_r (he : 0 < ε) (hx : x ∈ seg) :
    0 < ε^2 + (1+x)/2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos he) (by linarith only [hx.1])

lemma lifts_kernel (he : 0 < ε) : LiftsOn (Through.kernel ε) seg :=
  .mul (.sub (.const _) .id) (.sub
    (.div (.sub
      (.log (.add (.const _) (.div (.sub (.const _) .id) (.const _)
        (by intros; norm_num))) (fun _ h => (safe_l he h).ne'))
      (.log (.add (.const _) (.div (.add (.const _) .id) (.const _)
        (by intros; norm_num))) (fun _ h => (safe_r he h).ne')))
      (.const _) (by intros; norm_num))
    (.const _))

section
variable [IntegrationTheory] [ElemTheory]

lemma log_step (c : Cut q ε) (hx : ε ≤ x) :
    Price q (K.log (ε^2 + x/2) - K.log (x/2)) := by
  have xp : 0 < x/2 := half_pos (c.pos.trans_le hx)
  obtain ⟨t,ht,d⟩ := mean_valueZ (lt_add_of_pos_left (x/2) (sq_pos_of_pos c.pos))
    (LiftsOn.id.log (fun _ h => (xp.trans_le h.1).ne')) (f' := fun t => 1/t)
    (fun t h => HasDifZ.id.log (xp.trans h.1).ne')
  rw [d, add_sub_cancel_right, one_div, ← div_eq_inv_mul]
  refine (c.price.add c.price).of_le (div_nonneg (sq_nonneg _) (xp.trans ht.1).le) ?_

  rw [div_le_iff₀ (xp.trans ht.1), sq, add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,ht.1]) c.pos.le

lemma clip_oval : Clip 1 (1/2) Through.kernel where
  point := seg_r
  value := by zprice []
  lifts c := lifts_kernel c.pos
  price {q ε} _ {x} hx := by
    unfold Through.kernel
    zprice [seg_price hx, Price.log (ε^2 + (1+x)/2), Price.log (ε^2 + (1-x)/2)]
  left {q ε} c {x} away _ := by
    have hi := away.ins c.pos
    have p := ((log_step c away.2).sub (log_step c away.1)).div
      (show Low 0 (2 : K) by zprice [])
    rw [sub_zero] at p
    have f := (Price.one.sub (seg_price (Ioo_subset_Icc_self hi))).mul p
    rw [zero_add] at f
    convert f using 1
    rw [Through.kernel, raw, atanh,
      K.log_div (plus_pos hi).ne' (minus_pos hi).ne',
      K.log_div (minus_pos hi).ne' two_ne_zero, K.log_div (plus_pos hi).ne' two_ne_zero]
    ring
  right {_ _} c {_} away side := False.elim ((away.ins c.pos).2.not_ge side)

end

/-! ## Explicit primitives

Write t=1−x² and T=t(a−atanh x), continuously extended to zero
at either endpoint.
-/

def t (x : K) := 1-x^2

def T (a x : K) :=
  t x * a - 2⁻¹ * ((1-x)*(1+x).rlog - (1+x)*(1-x).rlog)

lemma T_inside (a : K) (hx : x ∈ ins) :
    T a x = t x * (a-atanh x) := by
  rw [atanh, K.log_div (plus_pos hx).ne' (minus_pos hx).ne']
  unfold T t K.rlog
  ring

@[simp] lemma T_l (a : K) : T a (-1) = 0 := by norm_num [T,t,K.rlog]
@[simp] lemma T_r (a : K) : T a 1 = 0 := by norm_num [T,t,K.rlog]

lemma T_mid (hw : w ∈ ins) : T (atanh w) w = 0 := by rw [T_inside _ hw]; simp

lemma lifts_t : LiftsOn t seg := .sub (.const 1) (.pow .id 2)

lemma lifts_T (a : K) : LiftsOn (T a) seg := by
  have p : LiftsOn (fun x => 1 + x) seg := .add (.const _) .id
  have m : LiftsOn (fun x => 1 - x) seg := .sub (.const _) .id
  exact .sub (lifts_t.mul (.const a)) (.mul (.const _)
    (.sub (m.mul p.rlog) (p.mul m.rlog)))

section

-- A few specializations so as not to have to simplify
-- derivatives of constants in nested expressions.

private abbrev D (x : K) (f : K → K) (a : K) := HasDifZ f x 1 a

private lemma ofD {f : K → K} (d : D x f a) (e : a = b) : D x f b := e ▸ d

lemma deriv_t (x : K) : HasDifZ t x 1 (-2*x) :=
  ofD ((HasDifZ.const (1:K)).sub
    ((HasDifZ.id (x:=x) (v:=(1:K))).pow 2)) (by simp)

private lemma cmul (c : K) {f : K → K} (d : D x f a) :
    D x (fun y => c * f y) (c*a) := by
  simpa only [zero_mul,zero_add] using (HasDifZ.const c).mul d

private lemma cadd (c : K) {f : K → K} (d : D x f a) :
    D x (fun y => c + f y) a := by
  simpa only [zero_add] using (HasDifZ.const c).add d

private lemma csub (c x : K) :
    D x (fun y => c - y) (-1) := by
  simpa only [zero_sub] using (HasDifZ.const c).sub (HasDifZ.id (x := x) (v := (1:K)))

lemma deriv_T [ElemTheory] (a : K) (hx : x ∈ ins) :
    HasDifZ (T a) x 1 (-2*x*(a-atanh x)-1) := by
  have p := cadd 1 (HasDifZ.id (x := x))
  have m := csub 1 x
  refine ofD (((deriv_t x).mul (HasDifZ.const a)).sub (cmul (2:K)⁻¹
    ((m.mul (p.rlog (plus_pos hx).ne')).sub (p.mul (m.rlog (minus_pos hx).ne'))))) ?_
  rw [atanh, K.log_div (plus_pos hx).ne' (minus_pos hx).ne']
  unfold K.rlog
  ring

/-- Primitive of raw. -/
def meanH (w a x : K) :=
  (a-w/2)*x + 2⁻¹*(w*T a x - ((1+x).rlog + (1-x).rlog) - t x)

lemma lifts_meanH (w a : K) : LiftsOn (meanH w a) seg :=
  .add (.mul (.const _) .id) (.mul (.const _)
    (.sub (.sub (.mul (.const _) (lifts_T _)) (.add
      (.rlog (.add (.const _) .id)) (.rlog (.sub (.const _) .id)))) lifts_t))

lemma deriv_meanH [ElemTheory] (w a : K) (hx : x ∈ ins) :
    HasDifZ (meanH w a) x 1 (raw w a x) := by
  refine ofD ((cmul (a-w/2) HasDifZ.id).add (cmul (2:K)⁻¹
    (((cmul w (deriv_T a hx)).sub (((cadd 1 HasDifZ.id).rlog (plus_pos hx).ne').add
      ((csub 1 x).rlog (minus_pos hx).ne'))).sub (deriv_t x)))) ?_
  rw [raw, atanh, K.log_div (plus_pos hx).ne' (minus_pos hx).ne']
  ring

lemma meanH_l (w a : K) : meanH w a (-1) = -(a-w/2) - K.log 2 := by
  norm_num [meanH,t,K.rlog]; ring

lemma meanH_r (w a : K) : meanH w a 1 = (a-w/2) - K.log 2 := by
  norm_num [meanH,t,K.rlog]; ring

lemma meanH_mid (hw : w ∈ ins) :
    meanH w (atanh w) w = -(1 + K.log (1-w^2))/2 := by
  rw [meanH,T_mid hw,t,atanh, K.log_div (plus_pos hw).ne' (minus_pos hw).ne']

  rw [show 1-w^2=(1+w)*(1-w) by ring, K.log_mul (plus_pos hw).ne' (minus_pos hw).ne']
  unfold K.rlog
  ring

/-- Primitive for raw times a Legendre polynomial. This is double
integration by parts, using the second derivative of the kernel, as
in ADS. With n the unsigned Laplace eigenvalue, write F=t(2xP'−nP).
Then F''=n(n−2)P. To integrate g P where g=raw and g''=2(w−x)/t²,
one can use as numerator

      g F' − g' F + 2 ((w−x)P'+P).

The expanded form here is good all the way to the endpoints. -/
def legH (n w a : K) (P D : K → K) (x : K) :=
  (n*(n-2))⁻¹ * (
    T a x * ((2-n+n*w*x)*D x - n*w*P x)
      + n*(w-x)*(t x * D x + x*P x)
      + 2*P x)

lemma lifts_legH (n w a : K) {P J : K → K} (hp : LiftsOn P seg) (hj : LiftsOn J seg) :
    LiftsOn (legH n w a P J) seg :=
  .mul (.const _) (.add (.add (.mul (lifts_T _)
    (.sub (.mul (.add (.const _) (.mul (.const _) .id)) hj) (.mul (.const _) hp)))
    (.mul (.mul (.const _) (.sub (.const _) .id)) (.add (lifts_t.mul hj) (.mul .id hp))))
    (.mul (.const _) hp))

lemma deriv_legH [ElemTheory] (w a : K) {n : K} (hn : n*(n-2) ≠ 0)
    (hx : x ∈ ins) {P J : K → K} {b}
    (dp : HasDifZ P x 1 (J x))
    (dj : HasDifZ J x 1 b)
    (ode : (1-x^2)*b = 2*x*J x - n*P x) :
    HasDifZ (legH n w a P J) x 1 (raw w a x * P x) := by
  refine ofD (cmul _ ((((deriv_T a hx).mul
    (((cadd (2-n) (cmul (n*w) HasDifZ.id)).mul dj).sub (cmul (n*w) dp))).add
      ((cmul n (csub w x)).mul
        (((deriv_t x).mul dj).add ((HasDifZ.id (x:=x) (v:=(1:K))).mul dp)))).add (cmul 2 dp))) ?_
  rw [T_inside a hx,t,raw, inv_mul_eq_iff_eq_mul₀ hn]
  linear_combination ((a-atanh x)*(2-n+n*w*x)+n*(w-x))*ode

end

lemma cos_inside {τ : K} (ht : τ.sin ≠ 0) : τ.cos ∈ ins := by
  have e : τ.cos^2 < (1:K)^2 := by linarith only [τ.sin_sq_add_cos_sq, sq_pos_of_ne_zero ht]
  exact abs_lt.mp ((sq_lt_sq.mp e).trans_eq abs_one)

lemma scalar_value {τ : K} (ht : τ.sin ≠ 0) :
    -(1 + K.log (1-τ.cos^2))/2 + K.log 2 = Through.scalar τ := by
  rw [show 1-τ.cos^2=τ.sin^2 by linarith only [τ.sin_sq_add_cos_sq],
    Through.scalar, K.log_pow, K.log_mul two_ne_zero ht]
  have e := K.log_real 2
  simp only [map_sub,map_mul,map_div₀,map_one,map_ofNat] at e ⊢
  rw [← e]; ring

variable [IntegrationTheory] [ElemTheory] {g : K → K → K}

lemma Clip.constant (h : Clip w a g) (c : Cut q ε) :
    Price q ((∫ᶻ x in -1..1, g ε x) / 2 - (meanH w a w + K.log 2)) := by
  have e := h.coeff c (.const (1:K)) (fun _ _ => .one)
    (lifts_meanH w a) (fun x hx => by simpa using deriv_meanH w a hx)
  simpa only [mul_one, meanH_l, meanH_r,
    show (-(a-w/2)-K.log 2 + ((a-w/2)-K.log 2))/2 = -K.log 2 by ring,
    sub_neg_eq_add] using e

lemma green_constant {τ : K} (ht : τ.sin ≠ 0) (c : Cut q ε) :
    Price q ((∫ᶻ x in -1..1, Through.greenc ε τ.cos x)/2 - Through.scalar τ) := by
  have hw := cos_inside ht
  have e := (clip_green hw).constant c
  rw [meanH_mid hw, scalar_value ht] at e
  exact e

lemma oval_constant (c : Cut q ε) :
    Price q ((∫ᶻ x in -1..1, Through.kernel ε x)/2) := by
  simpa [meanH_r] using clip_oval.constant c

lemma Clip.legendre (h : Clip w a g) (c : Cut q ε) (ht : T a w = 0)
    {n : K} (hn : n*(n-2) ≠ 0) {P J : K → K}
    (hp : LiftsOn P seg) (hj : LiftsOn J seg)
    (pr : ∀ x ∈ seg, Price 0 (P x)) (one : P 1 = 1)
    (d : ∀ x ∈ ins, HasDifZ P x 1 (J x) ∧
      ∃ b, HasDifZ J x 1 b ∧ (1-x^2)*b = 2*x*J x - n*P x) :
    Price q ((∫ᶻ x in -1..1, g ε x * P x)/2 -
      (2*P w - ((2-n-n*w)*P (-1)+(2-n+n*w))/2) / (n*(n-2))) := by
  have e : legH n w a P J w - (legH n w a P J (-1)+legH n w a P J 1)/2 =
      (2*P w - ((2-n-n*w)*P (-1)+(2-n+n*w))/2) / (n*(n-2)) := by
    simp only [legH,t,ht,T_l,T_r,one]; ring
  rw [← e]
  exact h.coeff c hp pr (lifts_legH n w a hp hj) fun x hx =>
    let ⟨dp,_,dj,ode⟩ := d x hx
    deriv_legH w a hn hx dp dj ode

section Dot

omit [IntegrationTheory] [ElemTheory]

lemma lifts_dot : Lifts (fun p : KS2 × KS2 => p.1.1 ⬝ᵥ p.2.1) :=
  let v : Lifts (fun x : KS2 => x.1) := ⟨fun x => x.1, fun _ _ _ h => h.ksph_val⟩
  .sum fun i _ => ((LiftsOn.id.fst.post v).apply i).mul ((LiftsOn.id.snd.post v).apply i)

lemma dot_bound (u v : KS2) :
    -1 ≤ u.1 ⬝ᵥ v.1 ∧ u.1 ⬝ᵥ v.1 ≤ 1 := by
  have h (w : Fin 3 → K) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have plus := h (u.1 + v.1)
  have minus := h (u.1 - v.1)
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    u.2, v.2, dotProduct_comm v.val u.val] at plus minus
  constructor <;> linarith

lemma lifts_zonal {g : K → K} (hg : LiftsOn g seg) :
    Lifts (fun p : KS2 × KS2 => g (p.1.1 ⬝ᵥ p.2.1)) :=
  hg.comp lifts_dot (fun _ _ => dot_bound ..)

end Dot

end

/-!
## Convolution with the through kernel

Through operators acting on angular densities. The singular kernel is
taken in the sense of integrability, which in the zoom calculus means
introducing an endpoint regularization and then passing to a limit after
pairing the kernel with something. In particular this works pointwise
for the potential as defined by angular integration.

This file treats properties of the limit, including the preservation of
liftability and of superpositions and arcs. It also sets up the use of
the Funk-Hecke identity.
-/

open ZoomCalc Set Filter

variable [Zoom] {p q : ℝ} {ε δ : K}

lemma Cut.lower (c : Cut q ε) (hp : 0 < p) (le : p ≤ q) : Cut p ε :=
  ⟨hp,c.pos,c.price.mono le⟩

lemma Cut.coin (hp : 0 < p) : Cut p (mon p) :=
  ⟨hp,mon_pos _,Price.mon p⟩

lemma eventual_cut (p : ℝ) (hp : 0 < p) :
    ∀ᶠ q in atTop, Cut p (mon q) :=
  (eventually_ge_atTop _).mono fun _ h => (Cut.coin (hp.trans_le h)).lower hp h

lemma limitPos_error {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] [PriceComplete A]
    {f : K → A} (p : ℝ) (h : ∀ ⦃r u v⦄, Cut r u → Cut r v → Price (p+r) (f u - f v))
    (c : Cut q ε) : Price (p+q) (f ε - Through.limitPos f) := by
  have seq {r : ℝ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, Cut r (mon n) :=
    tendsto_natCast_atTop_atTop.eventually (eventual_cut r hr)
  have step (t : ℝ) : ∃ r : ℝ, 0 < r ∧ t ≤ p+r :=
    ⟨max 1 (t-p),zero_lt_one.trans_le (le_max_left ..),
      sub_le_iff_le_add'.mp (le_max_right ..)⟩
  have hc : PriceCauchy (fun n => f (mon n)) := by
    intro t
    obtain ⟨r,pos,le⟩ := step t
    obtain ⟨n,hn⟩ := eventually_atTop.mp (seq pos)
    exact ⟨n,fun _ i _ j => (h (hn _ i) (hn _ j)).mono le⟩
  obtain ⟨x,hx⟩ := hc.complete
  have spec : ∃ y, ∀ t, ∃ r : ℝ, ∀ u : K, 0 < u → Price r u → Price t (f u-y) := by
    refine ⟨x,fun t => ?_⟩
    obtain ⟨r,pos,le⟩ := step t
    obtain ⟨n,a,b⟩ := ((seq pos).and (hx t)).exists
    refine ⟨r,fun u up pu => ?_⟩
    rw [← sub_add_sub_cancel _ (f (mon n)) x]
    exact ((h ⟨pos,up,pu⟩ a).mono le).add b

  obtain ⟨r,hr⟩ := Classical.epsilon_spec spec (p+q)
  have d := Cut.coin (c.qpos.trans_le (le_max_left q r))
  rw [← sub_add_sub_cancel _ (f (mon (max q r))) (Through.limitPos f)]
  exact (h c (d.lower c.qpos (le_max_left ..))).add
    (hr _ d.pos (d.price.mono (le_max_right ..)))

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Zonal operator. -/
def zon (f : K → K) (ρ : KS2 → A) (x : KS2) : A :=
  ∫ᶻ y, f (x.1 ⬝ᵥ y.1) • ρ y ∂kProb2

/-- Regularized operator. -/
def result (g : K → K → K) (ρ : KS2 → A) (x : KS2) : A :=
  Through.limitPos fun ε => zon (g ε) ρ x

variable [KAreaRender]

lemma prob_price : Price 0 kProb2.mass := by rw [kProb_mass]; exact .one
lemma compact2 : CompactZ (univ : Set KS2) := MeasureZ.Finite.compact_set (μ := kProb2)

variable [GenericTheory]

lemma priced {ρ : KS2 → A} (h : Lifts ρ) : ∃ p, Price p ρ :=
  (compact2.exists_price_image h).imp fun _ hp x => hp x trivial

lemma price_smul_prob {w : KS2 → K} (lw : Lifts w) (pw : Price q (∫ᶻ x, |w x| ∂kProb2))
    {ρ : KS2 → A} (l : Lifts ρ) (pr : Price p ρ) :
    Price (p+q) (∫ᶻ x, w x • ρ x ∂kProb2) := by
  obtain ⟨x,_,m⟩ := compact2.exists_isMaxOn ⟨KS2.longitude 0 0,trivial⟩ (l.post Cart.lifts_size)
  have px := Cart.price_size.mpr (pr x)
  apply Cart.price_size.mp
  refine (px.mul pw).of_le (Cart.size_nonneg _) ?_
  refine (size_integralZ_le_integralZ_size (lw.smul l).integrableZ).trans ?_
  rw [← integralZ_const_mul]
  refine integralZ_mono_finite (by rw [kProb_mass]; exact zero_le_one)
    ((lw.smul l).post Cart.lifts_size) (.mul (.const _) lw.abs) ?_
  intro y _
  rw [Cart.size_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (m (mem_univ y)) (abs_nonneg _)

variable {X S : Type} [Reps X S]

lemma lifts_zon {U : Set X} {f : K → K} (hf : LiftsOn f seg)
    {ρ : X → KS2 → A} (l : LiftsOn (Function.uncurry ρ) (U ×ˢ univ)) :
    LiftsOn (fun z => zon f (ρ z.1) z.2) (U ×ˢ univ) :=
  .integralZ_finite (((LiftsOn.pair (.snd (.fst .id)) (.snd .id)).post (lifts_zonal hf)).smul
    (l.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ h => ⟨h.1.1,trivial⟩)))

lemma lifts_zon_simple {f : K → K} (hf : LiftsOn f seg)
    {ρ : KS2 → A} (l : Lifts ρ) : Lifts (zon f ρ) :=
  .integralZ_finite (((lifts_zonal hf).smul (.post (.snd .id) l)).mono (subset_univ _))

lemma zon_integral (μ : MeasureZ X) [μ.Finite]
    {f : K → K} (hf : LiftsOn f seg)
    {ρ : X → KS2 → A} (l : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)) (x : KS2) :
    zon f (fun y => ∫ᶻ t, ρ t y ∂μ) x = ∫ᶻ t, zon f (ρ t) x ∂μ := by
  unfold zon
  simp only [← integralZ_smul]
  exact integralZ_swap_finite
    (((LiftsOn.pair (.const x) (.fst .id)).post (lifts_zonal hf)).smul
      (l.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2,trivial⟩)))

variable [KS2.Peter]

omit [GenericTheory] [KAreaRender] in
lemma prob_dot (x : KS2) {f : K → K} (hf : LiftsOn f seg) :
    (∫ᶻ y, f (x.1 ⬝ᵥ y.1) ∂kProb2) = (∫ᶻ t in -1..1, f t)/2 := by
  have Z := KS2.Peter.forTarget K
  have e : KS2.HasDegree 0 (fun _ => (1:K)) := Z.deg_zero.mpr ⟨_,rfl⟩
  have f0 := Z.funk e f hf x
  simp only [smul_eq_mul, mul_one] at f0
  rw [f0]
  congr 1
  refine integralZ_congr' fun t ht => ?_
  rw [boxZ_set_k,uIcc_of_le seg_l.2] at ht
  rw [KS2.Peter.legendre_zero _ (abs_le.mpr ht),mul_one]

namespace Clip

variable [IntegrationTheory] {w a : K} {g : K → K → K}
variable {ρ σ : KS2 → A}

lemma error (h : Clip w a g) (c : Cut q ε) (l : Lifts ρ) (pr : Price p ρ) (x : KS2) :
    Price (p+q) (zon (g ε) ρ x - result g ρ x) := by
  refine limitPos_error (f := fun u => zon (g u) ρ x) p ?_ c
  intro r u v d e
  dsimp only [zon]
  simp only [← integralZ_sub, ← sub_smul]
  have lf := (h.lifts d).sub (h.lifts e)
  refine price_smul_prob ((LiftsOn.pair (.const x) .id).post (lifts_zonal lf)) ?_ l pr
  rw [prob_dot x lf.abs]
  simpa using (h.l1 d e).div (show Low 0 (2 : K) by zprice [])

lemma limit (h : Clip w a g) (l : Lifts ρ) (x : KS2) :
    LimZ atTop (fun r => zon (g (mon r)) ρ x) (result g ρ x) := by
  obtain ⟨p,hp⟩ := priced l
  intro t
  obtain ⟨q,hq⟩ := exists_gt (max 0 (t-p))
  obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
  exact (eventual_cut q pos).mono fun _ c => (h.error c l hp x).mono
    (sub_le_iff_le_add'.mp hi.le)

lemma result_price (h : Clip w a g) (l : Lifts ρ) (pr : Price p ρ) : Price p (result g ρ) :=
  fun x => (h.limit l x).price ((eventual_cut 1 one_pos).mono fun r c => by
    have f := price_integralZ_finite (q := 0+p) prob_price
      (((LiftsOn.pair (.const x) .id).post (lifts_zonal (h.lifts c))).smul l)
      (fun y _ => (h.price c (dot_bound ..)).smul (pr y))
    simpa only [zero_add, zon] using f)

lemma result_liftsOn (h : Clip w a g) {U : Set X} {r : X → KS2 → A}
    (l : LiftsOn (Function.uncurry r) (U ×ˢ univ))
    (pr : ∀ t ∈ U, Price p (r t)) :
    LiftsOn (fun z => result g (r z.1) z.2) (U ×ˢ univ) := by
  refine LiftsOn.limit fun s => ?_
  obtain ⟨q,hq⟩ := exists_gt (max 0 (s-p))
  obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
  have c := Cut.coin pos
  exact ⟨_, lifts_zon (h.lifts c) l, fun z hz =>
    (h.error c (l.comp (.pair (.const z.1) .id) (fun _ _ => ⟨hz.1,trivial⟩))
      (pr _ hz.1) z.2).mono (sub_le_iff_le_add'.mp hi.le)⟩

lemma result_lifts (h : Clip w a g) (l : Lifts ρ) : Lifts (result g ρ) := by
  obtain ⟨p,hp⟩ := priced l
  apply LiftsOn.limit
  intro s
  obtain ⟨q,hq⟩ := exists_gt (max 0 (s-p))
  obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
  have c := Cut.coin pos
  refine ⟨zon (g (mon q)) ρ, ?_, fun x _ =>
    (h.error c l hp x).mono (sub_le_iff_le_add'.mp hi.le)⟩
  exact lifts_zon_simple (h.lifts c) l

lemma result_arc [ArcTheory] (h : Clip w a g) {r : K → KS2 → A}
    (ha : Arc r) (l : ∀ t ∈ delta, Lifts (r t)) :
    Arc (fun t => result g (r t)) := by
  intro x
  refine arc_of_limZ ?_ (fun t ht => h.limit (l t ht) x)
  exact (eventual_cut 1 one_pos).mono fun _ c =>
    arc_integralZ_finite (fun y _ => .smul (.const _) (ha.apply y)) (fun t ht =>
      ((LiftsOn.pair (.const x) .id).post (lifts_zonal (h.lifts c))).smul (l t ht))

lemma result_add (h : Clip w a g) (l : Lifts ρ) (m : Lifts σ) :
    result g (ρ + σ) = result g ρ + result g σ := funext fun x =>
  (h.limit (l.add m) x).uniq (((h.limit l x).add (h.limit m x)).congr
    (.of_forall fun _ => by simp [zon,smul_add,integralZ_add]))

lemma result_smul (h : Clip w a g) (l : Lifts ρ) (b : K) :
    result g (b • ρ) = b • result g ρ := funext fun x =>
  (h.limit ((LiftsOn.const b).smul l) x).uniq (((h.limit l x).const_smul b).congr

    (.of_forall fun _ => by simp only [zon, smul_comm _ b, integralZ_smul]))

end Clip

omit [KS2.Peter] [KAreaRender] in
lemma integral_limit (μ : MeasureZ X) [μ.Finite] {f : ℝ → X → A} {g : X → A}
    (hg : LiftsOn g μ.set)
    (h : ∀ s, ∀ᶠ r in atTop, LiftsOn (f r) μ.set ∧
      ∀ x ∈ μ.set, Price s (f r x - g x)) :
    LimZ atTop (fun r => integralZ μ (f r)) (integralZ μ g) := by
  intro s
  obtain ⟨p,hp⟩ := exists_price μ.mass
  refine (h (s-p)).mono fun r hr => ?_
  simpa only [integralZ_sub, show p+(s-p)=s by abel] using
    price_integralZ_finite hp (hr.1.sub hg) hr.2

namespace Clip
variable [IntegrationTheory] {w a : K} {g : K → K → K}

lemma result_linear {B T : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    (h : Clip w a g) (L : A →ₗ[K] B) {ρ : KS2 → A} (l : Lifts ρ) (x : KS2) :
    result g (fun y => L (ρ y)) x = L (result g ρ x) :=
  (h.limit (l.linear L) x).uniq (((h.limit l x).linear L).congr (.of_forall fun _ => by
    simp only [zon, map_integralZ, map_smul]))

lemma result_integral (h : Clip w a g) (μ : MeasureZ X) [μ.Finite]
    {ρ : X → KS2 → A} (l : LiftsOn (Function.uncurry ρ) (μ.set ×ˢ univ)) (x : KS2) :
    result g (fun y => ∫ᶻ t, ρ t y ∂μ) x = ∫ᶻ t, result g (ρ t) x ∂μ := by
  obtain ⟨p,hp⟩ := (CompactZ.prod (MeasureZ.Finite.compact_set (μ := μ))
    compact2).exists_price_image l
  have pr (t) (ht : t ∈ μ.set) : Price p (ρ t) := fun y => hp (t,y) ⟨ht,trivial⟩
  have lf : Lifts (fun y => ∫ᶻ t, ρ t y ∂μ) :=
    .integralZ_finite (l.comp (.pair (.snd .id) (.fst .id)) (fun _ e => ⟨e.2,e.1⟩))

  have hl : LimZ atTop (fun r => ∫ᶻ t, zon (g (mon r)) (ρ t) x ∂μ)
      (result g (fun y => ∫ᶻ t, ρ t y ∂μ) x) :=
    (h.limit lf x).congr ((eventual_cut 1 one_pos).mono fun _ c =>
      zon_integral μ (h.lifts c) l x)
  have lift_result : LiftsOn (fun t => result g (ρ t) x) μ.set :=
    (h.result_liftsOn l pr).comp (f := fun t => (t,x)) (.pair .id (.const x)) (fun _ e => ⟨e,trivial⟩)
  refine hl.uniq (integral_limit μ lift_result fun s => ?_)
  obtain ⟨q,hq⟩ := exists_gt (max 0 (s-p))
  obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
  exact (eventual_cut q pos).mono fun _ c =>
    ⟨(lifts_zon (h.lifts c) l).comp (f := fun t => (t,x)) (.pair .id (.const x)) (fun _ e => ⟨e,trivial⟩),
      fun t ht => (h.error c (l.comp (.pair (.const t) .id)
        (fun _ _ => ⟨ht,trivial⟩)) (pr t ht) x).mono (sub_le_iff_le_add'.mp hi.le)⟩

end Clip

/-! ## Funk-Hecke formula -/

def coef (f : K → K) (n : K) : K :=
  (∫ᶻ t in -1..1, f t * KS2.legendre n t)/2

variable {ρ : KS2 → A}

lemma zon_project {f : K → K} (hf : LiftsOn f seg) (l : Lifts ρ) (n : K) (x : KS2) :
    KS2.project n (zon f ρ) x = coef f n • KS2.project n ρ x := by
  have deg := KS2.Peter.kernel_deg n x
  unfold KS2.project zon
  simp only [← integralZ_smul]
  rw [integralZ_swap_finite]
  · refine integralZ_congr' fun y _ => ?_
    have e := (KS2.Peter.forTarget K).funk deg _ hf y
    change _ = coef f n * KS2.kernel n x y at e
    rw [smul_smul, ← e, ← integralZ_smul_const]
    exact integralZ_congr' fun z _ => by
      rw [smul_smul, smul_eq_mul, dotProduct_comm, mul_comm]
  · exact ((LiftsOn.id.fst.post deg.1).smul
      ((lifts_zonal hf).smul (.post (.snd .id) l))).mono (subset_univ _)

namespace Clip
variable [IntegrationTheory] {w a : K} {g : K → K → K}

lemma project_limit (h : Clip w a g) (l : Lifts ρ) (n : K) (x : KS2) :
    LimZ atTop (fun r => coef (g (mon r)) n • KS2.project n ρ x)
      (KS2.project n (result g ρ) x) := by
  have lk := (KS2.Peter.kernel_deg n x).1
  obtain ⟨p,hp⟩ := priced lk

  obtain ⟨m,hm⟩ := priced l
  refine (integral_limit kProb2 (f := fun r y => KS2.kernel n x y • zon (g (mon r)) ρ y)
    (lk.smul (h.result_lifts l)) ?_).congr
      ((eventual_cut 1 one_pos).mono fun _ c => zon_project (h.lifts c) l n x)
  · intro s
    obtain ⟨q,hq⟩ := exists_gt (max 0 (s-p-m))
    obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
    refine (eventual_cut q pos).mono fun r c =>
      ⟨lk.smul (lifts_zon_simple (h.lifts c) l),fun y _ => ?_⟩
    rw [← smul_sub]
    exact ((hp y).smul (h.error c l hm y)).mono
      (sub_le_iff_le_add'.mp (sub_le_iff_le_add'.mp hi.le))

lemma project_zero (h : Clip w a g) (l : Lifts ρ) (n : K)
    (e : KS2.project n ρ = 0) :
    KS2.project n (result g ρ) = 0 := funext fun x =>
  (h.project_limit l n x).uniq (by simp only [e,Pi.zero_apply,smul_zero]; exact .const _)

lemma regular (h : Clip w a g) (hp : 0 ≤ p) (l : RegularZ p ρ univ) :
    RegularZ p (result g ρ) univ := by
  have e := (KS2.Peter.forTarget A).regular_iff (f := ρ) hp
  exact ((KS2.Peter.forTarget A).regular_iff hp).mpr
    ⟨h.result_lifts l.liftsOn,fun n hn hi => h.project_zero l.liftsOn n ((e.mp l).2 n hn hi)⟩

lemma mode_limit (h : Clip w a g) {n : K} (d : KS2.HasDegree n ρ) (x : KS2) :
    LimZ atTop (fun r => coef (g (mon r)) n • ρ x) (result g ρ x) :=
  (h.limit d.1 x).congr ((eventual_cut 1 one_pos).mono fun _ c =>
    (KS2.Peter.forTarget A).funk d _ (h.lifts c) x)

end Clip
end

/-! ## Explicit coefficients -/

variable [KS2.Peter]

def eig (l : K) := l*(l+1)

lemma legHol (l : K) {x} (hx : x ∈ seg) : HolAt (KS2.legendre l) x := by
  obtain ⟨s,hs⟩ := exists_price l
  let r := max (-s) 0
  have h : Price (-r) l := hs.mono (neg_le.mpr (le_max_left ..))
  exact ⟨2*r,kBall_eq_disc (2*r) x ▸
    (KS2.Peter.regular_legendre (le_max_right ..) h).hol x hx⟩

/-- Full Green Legendre coefficient for l≥2. -/
def coeff (w l : K) : K :=
  (2*KS2.legendre l w - ((2-eig l-eig l*w)*K.cos (K.pi*l)+(2-eig l+eig l*w))/2)
   / (eig l*(eig l-2))

variable [IntegrationTheory] [ElemTheory] {w a τ l : K} {g : K → K → K}

lemma Clip.limit_coef [ArcTheory] (h : Clip w a g) (ht : T a w = 0)
    (hl : l ∈ KS2.labels) (hi : 1 < l) :
    LimZ atTop (fun r => coef (g (mon r)) l) (Beam.coeff w l) := by
  intro p
  obtain ⟨q,hq⟩ := exists_gt (max 0 p)
  obtain ⟨pos,le⟩ := max_lt_iff.mp hq
  refine (eventual_cut q pos).mono fun r c => Price.mono ?_ le.le
  have he : 2 < eig l := by
    unfold eig
    calc 2 = (1:K)*2 := by ring
         _ < _ := by gcongr; linarith only [hi]

  have left : KS2.legendre l (-1) = K.cos (K.pi*l) := by
    rw [KS2.Peter.legendre_neg l 1 (by simp), KS2.Peter.legendre_one hl, mul_one]
  rw [Beam.coeff, ← left]
  refine h.legendre c ht (mul_ne_zero (lt_trans (by norm_num) he).ne' (sub_pos.mpr he).ne')
    (n := eig l) (P := KS2.legendre l) (J := KS2.legendreD l)
    (KS2.Peter.liftsOn_legendre.comp (f:=fun x => (l,x)) (.pair (.const l) .id) (fun _ h => ⟨hl.2,h⟩))
    (KS2.Peter.liftsOn_legendreD.comp (f:=fun x => (l,x)) (.pair (.const l) .id) (fun _ h => ⟨hl.2,h⟩))
    (fun x hx => Price.one.of_abs_le ((KS2.Peter.legendre_bound l x
      (abs_le.mpr hx)).trans_eq abs_one.symm)) (KS2.Peter.legendre_one hl) ?_
  intro x hx
  have ha := legHol l (Ioo_subset_Icc_self hx)
  have hb : HolAt (KS2.legendreD l) x := ha.holAt_difZ_const 1
  refine ⟨ha.hasDifZ 1,_,hb.hasDifZ 1,?_⟩
  unfold eig
  linear_combination KS2.Peter.legendre_ode l x (abs_le.mpr (Ioo_subset_Icc_self hx))

omit [IntegrationTheory] [ElemTheory] in
lemma coef_zero (f : K → K) :
    coef f 0 = (∫ᶻ t in -1..1, f t)/2 := by
  unfold coef
  congr 1
  exact integralZ_congr' fun t ht => by
    rw [boxZ_set_k,uIcc_of_le seg_l.2] at ht
    rw [KS2.Peter.legendre_zero _ (abs_le.mpr ht),mul_one]

lemma coef_green_zero (ht : τ.sin ≠ 0) :
    LimZ atTop (fun r => coef (Through.greenc (mon r) τ.cos) 0) (Through.scalar τ) :=
  fun p =>
    let q := max 1 p
    (eventual_cut q (zero_lt_one.trans_le (le_max_left ..))).mono fun _ c => by
      simpa only [coef_zero] using (green_constant ht c).mono (le_max_right ..)

lemma coef_oval_zero :
    LimZ atTop (fun r => coef (Through.kernel (mon r)) 0) 0 :=
  fun p =>
    let q := max 1 p
    (eventual_cut q (zero_lt_one.trans_le (le_max_left ..))).mono fun _ c => by
      simpa only [coef_zero, sub_zero] using (oval_constant c).mono (le_max_right ..)

/-! ## Complex symmetries of the limit -/

namespace Clip

open scoped ComplexConjugate

variable [KAreaRender] [GenericTheory] {ρ σ : KS2 → KC}

omit [ElemTheory]

private lemma pair_limit (h : Clip w a g) (l : Lifts ρ) (m : Lifts σ) :
    LimZ atTop (fun q => ∫ᶻ x, zon (g (mon q)) ρ x * σ x ∂kProb2)
      (∫ᶻ x, result g ρ x * σ x ∂kProb2) := by
  obtain ⟨p,hp⟩ := priced l
  obtain ⟨t,ht⟩ := priced m
  refine integral_limit kProb2 ((h.result_lifts l).mul m) fun s => ?_
  obtain ⟨q,hq⟩ := exists_gt (max 0 (s-t-p))
  obtain ⟨pos,hi⟩ := max_lt_iff.mp hq
  refine (eventual_cut q pos).mono fun r c =>
    ⟨(lifts_zon_simple (h.lifts c) l).mul m,fun y _ => ?_⟩
  rw [← sub_mul]
  exact ((h.error c l hp y).mul (ht y)).mono
    (sub_le_iff_le_add.mp (sub_le_iff_le_add'.mp hi.le))

lemma result_pair (h : Clip w a g) (l : Lifts ρ) (m : Lifts σ) :
    (∫ᶻ x, result g ρ x * σ x ∂kProb2) = ∫ᶻ x, ρ x * result g σ x ∂kProb2 := by
  simp only [mul_comm (ρ _)]
  refine (h.pair_limit l m).uniq ((h.pair_limit m l).congr ?_)
  refine (eventual_cut 1 one_pos).mono fun r c => ?_
  simp only [zon, ← integralZ_mul_const_c]
  rw [integralZ_swap_finite]
  · exact integralZ_congr' fun y _ => integralZ_congr' fun x _ => by
      rw [dotProduct_comm, smul_mul_assoc, smul_mul_assoc, mul_comm]
  · exact (((lifts_zonal (h.lifts c)).smul (.post (.snd .id) m)).mul
      (.post (.fst .id) l)).mono (subset_univ _)

lemma result_csmul (h : Clip w a g) (l : Lifts ρ) (z : KC) :
    result g (z • ρ) = z • result g ρ :=
  funext (h.result_linear ((LinearMap.mul K KC) z) l)

lemma result_conj (h : Clip w a g) (l : Lifts ρ) (x : KS2) :
    result g (fun y => conj (ρ y)) x = conj (result g ρ x) := by
  let L : KC →ₗ[K] KC :=
    { toFun := conj
      map_add' := map_add conj
      map_smul' := by intros; simp [KC.smul_def] }
  exact h.result_linear L l x

lemma result_ofK (h : Clip w a g) {f : KS2 → K} (l : Lifts f) (x : KS2) :
    result g (fun y => (f y : KC)) x = KC.ofK (result g f x) :=
  h.result_linear (Algebra.linearMap K KC) l x

private lemma result_symm (h : Clip w a g) (l : Lifts ρ) {R : KS2 → KS2} (lr : Lifts R)
    (dot : ∀ x y, (R x).1 ⬝ᵥ (R y).1 = x.1 ⬝ᵥ y.1)
    (changeVar : ∀ {f : KS2 → KC}, Lifts f →
      (∫ᶻ y, f (R y) ∂kArea2) = integralZ kArea2 f) (x : KS2) :
    result g (ρ ∘ R) x = result g ρ (R x) := by
  refine (h.limit (lr.post l) x).uniq ((h.limit l (R x)).congr ?_)
  refine (eventual_cut 1 one_pos).mono fun r c => ?_
  let f y := g (mon r) ((R x).1 ⬝ᵥ y.1) • ρ y
  have lf : Lifts f :=
    ((LiftsOn.pair (.const (R x)) .id).post (lifts_zonal (h.lifts c))).smul l
  calc
    integralZ kProb2 f = ∫ᶻ y, f (R y) ∂kProb2 := by
      rw [kProb_integral lf,kProb_integral (lr.post lf),changeVar lf]

    _ = _ := by simp only [f, zon, dot]

variable [KAreaSym]

lemma result_rotate (h : Clip w a g) (l : Lifts ρ) (r : KS3) :
    result g (ρ ∘ KS2.rotate r) = result g ρ ∘ KS2.rotate r := by
  have lr : Lifts (KS2.rotate r) :=
    ⟨S2.rotate (rep r),fun _ _ _ e => (Reads.rep r).ks2_rotate e⟩
  exact funext (h.result_symm l lr (fun x y => KS3.rotate_dot ..) (kArea2_rotate r))

lemma result_neg (h : Clip w a g) (l : Lifts ρ) (x : KS2) :
    result g (fun y => ρ (-y)) x = result g ρ (-x) :=
  h.result_symm l (R := fun y => -y) ⟨fun y => -y, fun _ _ _ e => e.ksph_neg⟩
    (fun x y => by change -x.1 ⬝ᵥ -y.1 = _; simp) kArea_neg x

end Clip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam
