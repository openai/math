module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.RankCircuits.Cash

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Set

variable {L : Type*} [RankLat L] (D : Degree L)
  {x y a b c : L} {s t : ℝ}

lemma le_putBetween (hx : D.reg x) (ha : a ≤ x) (hb : x ≤ b) (s : ℝ) :
    D.d x - D.d b + s * (len b - len x) ≤ D.putBetween a b s := by
  unfold putBetween
  cash only [D.le_callBetween hx ha hb s]

lemma putBetween_le (ha : D.reg a) (hab : a ≤ b)
    (h : ∀ x, D.reg x → a ≤ x → x ≤ b →
      D.d x - D.d b + s * (len b - len x) ≤ t) :
    D.putBetween a b s ≤ t := by
  rw [putBetween, sub_add, sub_le_iff_le_add]
  refine D.callBetween_le ha hab (fun x hx hxa hxb => ?_)
  cash only [h x hx hxa hxb]

lemma le_putOn (hx : D.reg x) (hb : x ≤ b) (s : ℝ) :
    D.d x - D.d b + s * (len b - len x) ≤ D.putOn b s :=
  D.le_putBetween hx bot_le hb s

lemma le_put (hx : D.reg x) (s : ℝ) :
    D.d x - D.d ⊤ + s * (total L - len x) ≤ D.put s :=
  D.le_putOn hx le_top s

lemma putOn_le
    (h : ∀ x, D.reg x → x ≤ b → D.d x - D.d b + s * (len b - len x) ≤ t) :
    D.putOn b s ≤ t :=
  D.putBetween_le D.reg_bot bot_le fun _ hx _ => h _ hx

lemma put_le
    (h : ∀ x, D.reg x → D.d x - D.d ⊤ + s * (total L - len x) ≤ t) :
    D.put s ≤ t :=
  D.putOn_le fun _ hx _ => h _ hx

@[simp] lemma callBetween_self (ha : D.reg a) (s : ℝ) :
    D.callBetween a a s = 0 := by
  refine le_antisymm (D.callBetween_le ha le_rfl fun x _ hx hy => ?_) (D.callBetween_nonneg ha le_rfl s)
  simp [hy.antisymm hx]

@[simp] lemma putBetween_self (ha : D.reg a) (s : ℝ) : D.putBetween a a s = 0 := by
  simp [putBetween, callBetween_self D ha]

@[simp] lemma callOn_bot (s : ℝ) : D.callOn ⊥ s = 0 := D.callBetween_self D.reg_bot s

@[simp] lemma putOn_bot (s : ℝ) : D.putOn ⊥ s = 0 := D.putBetween_self D.reg_bot s

/-! ## Lipschitz and convex -/

lemma antitone_callBetween (ha : D.reg a) (hab : a ≤ b) :
    Antitone (D.callBetween a b) := by
  intro s t h
  refine D.callBetween_le ha hab fun x hx ha' hb' => ?_
  cash only [D.le_callBetween hx ha' hb' s, h, len_mono ha']

lemma antitone_callOn (b : L) : Antitone (D.callOn b) :=
  D.antitone_callBetween D.reg_bot bot_le

lemma antitone_call : Antitone D.call :=
  D.antitone_callOn _

lemma convexOn_callBetween (ha : D.reg a) (hab : a ≤ b) :
    ConvexOn ℝ univ (D.callBetween a b) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ u v hu hv huv
  simp only [smul_eq_mul]
  refine D.callBetween_le ha hab fun x hx ha' hb' => ?_
  cash only [D.le_callBetween hx ha' hb' s, D.le_callBetween hx ha' hb' t, hu, hv, huv]

lemma convexOn_callOn (b : L) : ConvexOn ℝ univ (D.callOn b) :=
  D.convexOn_callBetween D.reg_bot bot_le

lemma convexOn_call : ConvexOn ℝ univ D.call :=
  D.convexOn_callOn _

lemma monotone_putBetween (ha : D.reg a) (hab : a ≤ b) :
    Monotone (D.putBetween a b) := by
  intro s t h
  refine D.putBetween_le ha hab fun x hx ha' hb' => ?_
  cash only [D.le_putBetween hx ha' hb' t, h, len_mono hb']

lemma monotone_putOn (b : L) : Monotone (D.putOn b) :=
  D.monotone_putBetween D.reg_bot bot_le

lemma monotone_put : Monotone D.put :=
  D.monotone_putOn _

lemma convexOn_putBetween (ha : D.reg a) (hab : a ≤ b) :
    ConvexOn ℝ univ (D.putBetween a b) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ u v hu hv huv
  simp only [smul_eq_mul]
  refine D.putBetween_le ha hab fun x hx ha' hb' => ?_
  cash only [D.le_putBetween hx ha' hb' s, D.le_putBetween hx ha' hb' t, hu, hv, huv]

lemma convexOn_putOn (b : L) : ConvexOn ℝ univ (D.putOn b) :=
  D.convexOn_putBetween D.reg_bot bot_le

lemma convexOn_put : ConvexOn ℝ univ D.put :=
  D.convexOn_putOn _

lemma lipschitzWith_callBetween (ha : D.reg a) (hab : a ≤ b) :
    LipschitzWith ⟨len b - len a, sub_nonneg.mpr (len_mono hab)⟩ (D.callBetween a b) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  change _ ≤ (len b - len a) * _
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this _ _ (le_of_not_ge h)
  have h₁ := D.antitone_callBetween ha hab h
  have h₂ := D.monotone_putBetween ha hab h
  unfold putBetween at *
  cash only [h, h₁, h₂]

lemma lipschitzWith_callOn (b : L) :
    LipschitzWith ⟨len b, len_nonneg _⟩ (D.callOn b) := by
  simpa using D.lipschitzWith_callBetween D.reg_bot (bot_le (a := b))

lemma lipschitzWith_call :
    LipschitzWith ⟨total L, total_nonneg L⟩ D.call :=
  D.lipschitzWith_callOn _

lemma continuous_callBetween (ha : D.reg a) (hab : a ≤ b) :
    Continuous (D.callBetween a b) :=
  (D.lipschitzWith_callBetween ha hab).continuous

lemma continuous_callOn (b : L) : Continuous (D.callOn b) :=
  D.continuous_callBetween D.reg_bot bot_le

lemma continuous_call : Continuous D.call := D.continuous_callOn _

lemma lipschitzWith_putBetween (ha : D.reg a) (hab : a ≤ b) :
    LipschitzWith ⟨len b - len a, sub_nonneg.mpr (len_mono hab)⟩ (D.putBetween a b) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  change _ ≤ (len b - len a) * _
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this _ _ (le_of_not_ge h)
  have h₁ := D.antitone_callBetween ha hab h
  have h₂ := D.monotone_putBetween ha hab h
  unfold putBetween at *
  cash only [h, h₁, h₂]

lemma lipschitzWith_putOn (b : L) :
    LipschitzWith ⟨len b, len_nonneg _⟩ (D.putOn b) := by
  simpa using D.lipschitzWith_putBetween D.reg_bot (bot_le (a := b))

lemma lipschitzWith_put :
    LipschitzWith ⟨total L, total_nonneg L⟩ D.put :=
  D.lipschitzWith_putOn _

lemma continuous_putBetween (ha : D.reg a) (hab : a ≤ b) :
    Continuous (D.putBetween a b) :=
  (D.lipschitzWith_putBetween ha hab).continuous

lemma continuous_putOn (b : L) : Continuous (D.putOn b) :=
  D.continuous_putBetween D.reg_bot bot_le

lemma continuous_put : Continuous D.put := D.continuous_putOn _

/-! ## Splitting bounds -/

lemma callBetween_mono (ha : D.reg a) (hab : a ≤ b) (hbc : b ≤ c) (s : ℝ) :
    D.callBetween a b s ≤ D.callBetween a c s :=
  D.callBetween_le ha hab fun _ hx hxa hxb =>
    D.le_callBetween hx hxa (hxb.trans hbc) s

lemma callOn_mono (hbc : b ≤ c) (s : ℝ) :
    D.callOn b s ≤ D.callOn c s :=
  D.callBetween_mono D.reg_bot bot_le hbc s

lemma callOn_le_call (b : L) (s : ℝ) : D.callOn b s ≤ D.call s :=
  D.callOn_mono le_top s

lemma putBetween_anti (ha : D.reg a) (hab : a ≤ b) (hca : c ≤ a) (s : ℝ) :
    D.putBetween a b s ≤ D.putBetween c b s :=
  D.putBetween_le ha hab fun _ hx hxa hxb =>
    D.le_putBetween hx (hca.trans hxa) hxb s

lemma putBetween_le_putOn (ha : D.reg a) (hab : a ≤ b) (s : ℝ) :
    D.putBetween a b s ≤ D.putOn b s :=
  D.putBetween_anti ha hab bot_le s

lemma putBetween_le_put (ha : D.reg a) (s : ℝ) : D.putBetween a ⊤ s ≤ D.put s :=
  D.putBetween_le_putOn ha le_top s

lemma callBetween_le_add (ha : D.reg a) (hc : D.reg c) (hac : a ≤ c) (hcb : c ≤ b) (s : ℝ) :
    D.callBetween a b s ≤ D.callBetween a c s + D.callBetween c b s := by
  refine D.callBetween_le ha (hac.trans hcb) fun x hx hxa hxb => ?_
  cash only [D.supermod hx hc, len_val x c,
    D.le_callBetween (D.reg_inf hx hc) (le_inf hxa hac) inf_le_right s,
    D.le_callBetween (D.reg_sup hx hc) le_sup_right (sup_le hxb hcb) s]

lemma putBetween_le_add (ha : D.reg a) (hc : D.reg c) (hac : a ≤ c) (hcb : c ≤ b) (s : ℝ) :
    D.putBetween a b s ≤ D.putBetween a c s + D.putBetween c b s := by
  unfold putBetween
  cash only [D.callBetween_le_add ha hc hac hcb s]

lemma callOn_le_add (hc : D.reg c) (hcb : c ≤ b) (s : ℝ) :
    D.callOn b s ≤ D.callOn c s + D.callBetween c b s :=
  D.callBetween_le_add D.reg_bot hc bot_le hcb s

lemma call_le_add (hc : D.reg c) (s : ℝ) :
    D.call s ≤ D.callOn c s + D.callBetween c ⊤ s :=
  D.callOn_le_add hc le_top s

lemma putOn_le_add (hc : D.reg c) (hcb : c ≤ b) (s : ℝ) :
    D.putOn b s ≤ D.putOn c s + D.putBetween c b s :=
  D.putBetween_le_add D.reg_bot hc bot_le hcb s

lemma put_le_add (hc : D.reg c) (s : ℝ) :
    D.put s ≤ D.putOn c s + D.putBetween c ⊤ s :=
  D.putOn_le_add hc le_top s

/-! ## Supermodularity and diamonds -/

lemma callBetween_supermod (ha : D.reg a) (hab : a ≤ b) (hac : a ≤ c) (s : ℝ) :
    D.callBetween a b s + D.callBetween a c s ≤
      D.callBetween a (b ⊓ c) s + D.callBetween a (b ⊔ c) s := by
  rw [← le_sub_iff_add_le]
  refine D.callBetween_le ha hab fun x hx hxa hxb => ?_
  rw [le_sub_comm]
  refine D.callBetween_le ha hac fun y hy hya hyc => ?_
  cash only [D.supermod hx hy, len_val x y,
    D.le_callBetween (D.reg_inf hx hy) (le_inf hxa hya) (inf_le_inf hxb hyc) s,
    D.le_callBetween (D.reg_sup hx hy) (hxa.trans le_sup_left) (sup_le_sup hxb hyc) s]

lemma callOn_supermod (x y : L) (s : ℝ) :
    D.callOn x s + D.callOn y s ≤ D.callOn (x ⊓ y) s + D.callOn (x ⊔ y) s :=
  D.callBetween_supermod D.reg_bot bot_le bot_le s

lemma putBetween_supermod (ha : D.reg a) (hc : D.reg c) (hab : a ≤ b) (hcb : c ≤ b) (s : ℝ) :
    D.putBetween a b s + D.putBetween c b s ≤
      D.putBetween (a ⊓ c) b s + D.putBetween (a ⊔ c) b s := by
  rw [← le_sub_iff_add_le]
  refine D.putBetween_le ha hab fun x hx hxa hxb => ?_
  rw [le_sub_comm]
  refine D.putBetween_le hc hcb fun y hy hyc hyb => ?_
  cash only [D.supermod hx hy, len_val x y,
    D.le_putBetween (D.reg_inf hx hy) (inf_le_inf hxa hyc) (inf_le_left.trans hxb) s,
    D.le_putBetween (D.reg_sup hx hy) (sup_le_sup hxa hyc) (sup_le hxb hyb) s]

lemma callBetween_diamond (hx : D.reg x) (hy : D.reg y) (s : ℝ) :
    D.callBetween (x ⊓ y) x s ≤ D.callBetween y (x ⊔ y) s := by
  refine D.callBetween_le (D.reg_inf hx hy) inf_le_left fun z hz ha hb => ?_
  have e : z ⊓ y = x ⊓ y :=
    (inf_le_inf hb le_rfl).antisymm (le_inf ha inf_le_right)
  have h := D.supermod hz hy
  have m := len_val z y
  rw [e] at h m
  cash only [h, m, D.le_callBetween (D.reg_sup hz hy) le_sup_right (sup_le_sup hb le_rfl) s]

lemma putBetween_diamond (hx : D.reg x) (hy : D.reg y) (s : ℝ) :
    D.putBetween y (x ⊔ y) s ≤ D.putBetween (x ⊓ y) x s := by
  refine D.putBetween_le hy le_sup_right fun z hz ha hb => ?_
  have e : x ⊔ z = x ⊔ y :=
    (sup_le le_sup_left hb).antisymm (sup_le_sup le_rfl ha)
  have h := D.supermod hx hz
  have m := len_val x z
  rw [e] at h m
  cash only [h, m, D.le_putBetween (D.reg_inf hx hz) (inf_le_inf le_rfl ha) inf_le_left s]

lemma callBetween_diamond_eq (hx : D.reg x) (hy : D.reg y)
    (e : D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y)) :
    D.callBetween (x ⊓ y) x = D.callBetween y (x ⊔ y) := by
  funext s
  have h := D.putBetween_diamond hx hy s
  unfold putBetween at *
  cash only [h, e, len_val x y, D.callBetween_diamond hx hy s]

lemma putBetween_diamond_eq (hx : D.reg x) (hy : D.reg y)
    (e : D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y)) :
    D.putBetween (x ⊓ y) x = D.putBetween y (x ⊔ y) := by
  funext s
  have h := D.putBetween_diamond hx hy s
  unfold putBetween at *
  cash only [h, e, len_val x y, D.callBetween_diamond hx hy s]

/-! ## Optimizers -/

variable {D}

lemma OptBetween.of_ge (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b)
    (h : D.callBetween a b s ≤ D.d x - D.d a - s * (len x - len a)) :
    D.OptBetween a b s x :=
  ⟨hx, hxa, hxb, le_antisymm (D.le_callBetween hx hxa hxb s) h⟩

lemma OptOn.of_ge (hx : D.reg x) (hxb : x ≤ b)
    (h : D.callOn b s ≤ D.d x - s * len x) :
    D.OptOn b s x :=
  D.optOn_iff.mpr ⟨hx, hxb, le_antisymm (D.le_callOn hx hxb s) h⟩

lemma Opt.of_ge (hx : D.reg x) (h : D.call s ≤ D.d x - s * len x) : D.Opt s x :=
  OptOn.of_ge hx le_top h

namespace OptBetween

lemma of_max (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b)
    (h : ∀ y, D.reg y → a ≤ y → y ≤ b → D.d y - s * len y ≤ D.d x - s * len x) :
    D.OptBetween a b s x := by
  refine of_ge hx hxa hxb (csSup_le ⟨_,mem_image_of_mem _ ⟨hx,hxa,hxb⟩⟩ ?_)
  rintro _ ⟨y,⟨hy,hya,hyb⟩,rfl⟩
  cash only [h y hy hya hyb]

variable (hx : D.OptBetween a b s x)
include hx

lemma max (hy : D.reg y) (hya : a ≤ y) (hyb : y ≤ b) :
    D.d y - s * len y ≤ D.d x - s * len x := by
  cash only [hx.eqBetween, D.le_callBetween hy hya hyb s]

lemma eq_putBetween :
    D.d x - D.d b + s * (len b - len x) = D.putBetween a b s := by
  unfold putBetween
  cash only [hx.eqBetween]

lemma supporting (t : ℝ) :
    D.callBetween a b s - (t-s) * (len x - len a) ≤ D.callBetween a b t := by
  cash only [hx.eqBetween, D.le_callBetween hx.reg hx.lo hx.hi t]

lemma restrict {a' b' : L} (ha : a ≤ a') (hxa : a' ≤ x) (hxb : x ≤ b') (hb : b' ≤ b) :
    D.OptBetween a' b' s x :=
  of_max hx.reg hxa hxb fun _ hy hya hyb => hx.max hy (ha.trans hya) (hyb.trans hb)

lemma trans {a' b' : L} (hy : D.OptBetween a' b' s y)
    (ha : a ≤ a') (hxa : a' ≤ x) (hxb : x ≤ b') (hb : b' ≤ b) :
    D.OptBetween a b s y :=
  of_max hy.reg (ha.trans hy.lo) (hy.hi.trans hb) fun _ hz hza hzb =>
    (hx.max hz hza hzb).trans (hy.max hx.reg hxa hxb)

lemma le_weakBetween : x ≤ D.weakBetween a b s := le_sSup hx

lemma strictBetween_le : D.strictBetween a b s ≤ x := sInf_le hx

lemma left : D.OptBetween a x s x := hx.restrict le_rfl hx.lo le_rfl hx.hi

lemma right : D.OptBetween x b s x := hx.restrict hx.lo le_rfl hx.hi le_rfl

lemma left_of_le (h : t ≤ s) : D.OptBetween a x t x := by
  refine of_max hx.reg hx.lo le_rfl fun y hy hya hyx => ?_
  cash only [hx.left.max hy hya hyx, len_mono hyx, h]

lemma right_of_le (h : s ≤ t) : D.OptBetween x b t x := by
  refine of_max hx.reg le_rfl hx.hi fun y hy hxy hyb => ?_
  cash only [hx.right.max hy hxy hyb, len_mono hxy, h]

lemma callBetween_right_zero (h : s ≤ t) : D.callBetween x b t = 0 := by
  rw [← (hx.right_of_le h).eqBetween]
  simp

lemma putBetween_left_zero (h : t ≤ s) : D.putBetween a x t = 0 := by
  rw [← (hx.left_of_le h).eq_putBetween]
  simp

lemma callBetween_left_eq (ha : D.reg a) (h : s ≤ t) :
    D.callBetween a x t = D.callBetween a b t := by
  refine le_antisymm (D.callBetween_mono ha hx.lo hx.hi t) ?_
  simpa only [hx.callBetween_right_zero h, add_zero] using
    D.callBetween_le_add ha hx.reg hx.lo hx.hi t

lemma putBetween_right_eq (ha : D.reg a) (h : t ≤ s) :
    D.putBetween x b t = D.putBetween a b t := by
  refine le_antisymm (D.putBetween_anti hx.reg hx.hi hx.lo t) ?_
  simpa only [hx.putBetween_left_zero h, zero_add] using
    D.putBetween_le_add ha hx.reg hx.lo hx.hi t

lemma callBetween_eq_add (ha : D.reg a) (t : ℝ) :
    D.callBetween a b t = D.callBetween a x t + D.callBetween x b t := by
  rcases le_total s t with h|h
  · rw [hx.callBetween_right_zero h, add_zero, hx.callBetween_left_eq ha h]
  · cash only [hx.putBetween_left_zero h, hx.putBetween_right_eq ha h] unfold [putBetween]

lemma putBetween_eq_add (ha : D.reg a) (t : ℝ) :
    D.putBetween a b t = D.putBetween a x t + D.putBetween x b t := by
  cash only [hx.callBetween_eq_add ha t] unfold [putBetween]

end OptBetween

lemma OptOn.le_weakOn (hx : D.OptOn b s x) : x ≤ D.weakOn b s := hx.le_weakBetween

lemma OptOn.strictOn_le (hx : D.OptOn b s x) : D.strictOn b s ≤ x := hx.strictBetween_le

lemma OptOn.callOn_eq_add (hx : D.OptOn b s x) (t : ℝ) :
    D.callOn b t = D.callOn x t + D.callBetween x b t :=
  hx.callBetween_eq_add D.reg_bot t

lemma OptOn.putOn_eq_add (hx : D.OptOn b s x) (t : ℝ) :
    D.putOn b t = D.putOn x t + D.putBetween x b t :=
  hx.putBetween_eq_add D.reg_bot t

lemma Opt.le_weak (hx : D.Opt s x) : x ≤ D.weak s := hx.le_weakBetween

lemma Opt.strict_le (hx : D.Opt s x) : D.strict s ≤ x := hx.strictBetween_le

lemma Opt.call_eq_add (hx : D.Opt s x) (t : ℝ) :
    D.call t = D.callOn x t + D.callBetween x ⊤ t :=
  hx.callBetween_eq_add D.reg_bot t

lemma Opt.put_eq_add (hx : D.Opt s x) (t : ℝ) :
    D.put t = D.putOn x t + D.putBetween x ⊤ t :=
  hx.putBetween_eq_add D.reg_bot t

/-! ## Uncrossing -/

/-- Deficit from optimum at given strike. -/
@[expose] noncomputable def lossBetween (D : Degree L) (a b : L) (s : ℝ) (x : L) : ℝ :=
  D.callBetween a b s - (D.d x - D.d a - s * (len x - len a))

lemma lossBetween_nonneg (D : Degree L) (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b) (s : ℝ) :
    0 ≤ D.lossBetween a b s x := sub_nonneg.mpr (D.le_callBetween hx hxa hxb s)

lemma OptBetween.loss_eq_zero (hx : D.OptBetween a b s x) :
    D.lossBetween a b s x = 0 := sub_eq_zero.mpr hx.eqBetween.symm

lemma OptBetween.of_loss_le (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b)
    (h : D.lossBetween a b s x ≤ 0) : D.OptBetween a b s x :=
  of_ge hx hxa hxb (sub_nonpos.mp h)

lemma lossBetween_uncross (D : Degree L) (hx : D.reg x) (hy : D.reg y)
    (a b a' b' : L) (s t : ℝ) :
    D.lossBetween a b s (x ⊓ y) + D.lossBetween a' b' t (x ⊔ y) + (s-t) * gap x y ≤
      D.lossBetween a b s x + D.lossBetween a' b' t y := by
  cash only [D.supermod hx hy, len_val x y] unfold [lossBetween, gap]

variable {a' b' : L}

lemma gap_le_lossBetween (D : Degree L) (hx : D.reg x) (hxa : a ≤ x) (hxb : x ≤ b)
    (hy : D.reg y) (hya : a' ≤ y) (hyb : y ≤ b')
    (ha : a ≤ a') (hb : b ≤ b') (s t : ℝ) :
    (s-t) * gap x y ≤ D.lossBetween a b s x + D.lossBetween a' b' t y :=
  (le_add_of_nonneg_left (add_nonneg
    (D.lossBetween_nonneg (D.reg_inf hx hy) (le_inf hxa (ha.trans hya))
      (inf_le_left.trans hxb) s)
    (D.lossBetween_nonneg (D.reg_sup hx hy) (hya.trans le_sup_right)
      (sup_le (hxb.trans hb) hyb) t))).trans (D.lossBetween_uncross hx hy ..)

namespace OptBetween

lemma le_of_lt (hx : D.OptBetween a b s x) (hy : D.OptBetween a' b' t y)
    (ha : a ≤ a') (hb : b ≤ b') (h : t < s) : x ≤ y := by
  have hg := D.gap_le_lossBetween hx.reg hx.lo hx.hi hy.reg hy.lo hy.hi ha hb s t
  rw [hx.loss_eq_zero, hy.loss_eq_zero, add_zero] at hg
  exact gap_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hg (sub_pos.mpr h))
    (gap_nonneg ..))

lemma le (hx : D.OptBetween a b s x) (hy : D.OptBetween a b t y) (h : t < s) : x ≤ y :=
  hx.le_of_lt hy le_rfl le_rfl h

lemma uncross (hx : D.OptBetween a b s x) (hy : D.OptBetween a' b' s y)
    (ha : a ≤ a') (hb : b ≤ b') :
    D.OptBetween a b s (x ⊓ y) ∧ D.OptBetween a' b' s (x ⊔ y) := by
  have ri := D.reg_inf hx.reg hy.reg
  have rs := D.reg_sup hx.reg hy.reg
  have ai := le_inf hx.lo (ha.trans hy.lo)
  have bi : x ⊓ y ≤ b := inf_le_left.trans hx.hi
  have as' : a' ≤ x ⊔ y := hy.lo.trans le_sup_right
  have bs := sup_le (hx.hi.trans hb) hy.hi
  have h := D.lossBetween_uncross hx.reg hy.reg a b a' b' s s
  rw [hx.loss_eq_zero, hy.loss_eq_zero, sub_self, zero_mul, add_zero, add_zero] at h
  exact ⟨of_loss_le ri ai bi ((le_add_of_nonneg_right (D.lossBetween_nonneg rs as' bs s)).trans h),
    of_loss_le rs as' bs ((le_add_of_nonneg_left (D.lossBetween_nonneg ri ai bi s)).trans h)⟩

lemma inf (hx : D.OptBetween a b s x) (hy : D.OptBetween a b s y) :
    D.OptBetween a b s (x ⊓ y) :=
  (hx.uncross hy le_rfl le_rfl).1

lemma sup (hx : D.OptBetween a b s x) (hy : D.OptBetween a b s y) :
    D.OptBetween a b s (x ⊔ y) :=
  (hx.uncross hy le_rfl le_rfl).2

lemma modular (hx : D.OptBetween a b s x) (hy : D.OptBetween a b s y) :
    D.d x + D.d y = D.d (x ⊓ y) + D.d (x ⊔ y) := by
  cash only [hx.eqBetween, hy.eqBetween, (hx.inf hy).eqBetween, (hx.sup hy).eqBetween,
    len_val x y]

/-- An optimizer iff both subintervals are optimized at the dividing point. -/
lemma of_left_right (hl : D.OptBetween a x s x) (hr : D.OptBetween x b s x) :
    D.OptBetween a b s x := by
  refine of_max hl.reg hl.lo hr.hi fun y hy hya hyb => ?_
  cash only [hl.max (D.reg_inf hl.reg hy) (le_inf hl.lo hya) inf_le_left,
    hr.max (D.reg_sup hl.reg hy) le_sup_left (sup_le hr.hi hyb),
    D.supermod hl.reg hy, len_val x y]

end OptBetween

/-! ## Passing to an interval as subtype -/

section Interval
variable (D) [Fact (a ≤ b)] (ha : D.reg a) (hb : D.reg b)
  {u v w : Icc a b}

lemma callBetween_interval (hu : D.reg u.val) (huv : u ≤ v) :
    (D.interval ha hb).callBetween u v = D.callBetween u.val v.val := by
  ext s
  apply le_antisymm
  · refine (D.interval ha hb).callBetween_le hu huv fun x hx hx1 hx2 => ?_
    rw [d_interval _ hx, d_interval _ hu, ShaFiniteness.len_Icc, ShaFiniteness.len_Icc, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]
    exact D.le_callBetween hx hx1 hx2 s
  · refine D.callBetween_le hu huv fun x hx hx1 hx2 => ?_
    let y : Icc a b := ⟨x,u.2.1.trans hx1,hx2.trans v.2.2⟩
    have hy : D.reg y.val := hx
    have k := (D.interval ha hb).le_callBetween (a := u) (b := v) (x := y) hy hx1 hx2 s
    rwa [d_interval _ hy, d_interval _ hu, ShaFiniteness.len_Icc, ShaFiniteness.len_Icc,
      sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at k

lemma callOn_interval (v : Icc a b) :
    (D.interval ha hb).callOn v = D.callBetween a v.val :=
  D.callBetween_interval ha hb (u := ⊥) ha bot_le

lemma call_interval : (D.interval ha hb).call = D.callBetween a b :=
  D.callOn_interval ha hb ⊤

lemma putBetween_interval (hu : D.reg u.val) (huv : u ≤ v) (hv : D.reg v.val) :
    (D.interval ha hb).putBetween u v = D.putBetween u.val v.val := by
  ext s
  rw [putBetween, callBetween_interval D ha hb hu huv, d_interval _ hv, d_interval _ hu,
    ShaFiniteness.len_Icc, ShaFiniteness.len_Icc, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  rfl

lemma putOn_interval (hv : D.reg v.val) :
    (D.interval ha hb).putOn v = D.putBetween a v.val :=
  D.putBetween_interval ha hb (u := ⊥) ha bot_le hv

lemma put_interval : (D.interval ha hb).put = D.putBetween a b :=
  D.putOn_interval ha hb (v := ⊤) hb

lemma optBetween_interval (hu : D.reg u.val) (huv : u ≤ v) :
    (D.interval ha hb).OptBetween u v s w ↔ D.OptBetween u.val v.val s w.val := by
  constructor
  · rintro ⟨hw,l,h,e⟩
    rw [callBetween_interval D ha hb hu huv, d_interval _ hw, d_interval _ hu,
      ShaFiniteness.len_Icc, ShaFiniteness.len_Icc, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at e
    exact ⟨hw,l,h,e⟩
  · rintro ⟨hw,l,h,e⟩
    refine ⟨hw,l,h,?_⟩
    rwa [callBetween_interval D ha hb hu huv, d_interval _ hw, d_interval _ hu,
      ShaFiniteness.len_Icc, ShaFiniteness.len_Icc, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

lemma optOn_interval :
    (D.interval ha hb).OptOn v s w ↔ D.OptBetween a v.val s w.val :=
  D.optBetween_interval ha hb (u := ⊥) ha bot_le

lemma opt_interval :
    (D.interval ha hb).Opt s w ↔ D.OptBetween a b s w.val :=
  D.optOn_interval ha hb

end Interval

end OAI.NumberTheory.BSD.Degree
