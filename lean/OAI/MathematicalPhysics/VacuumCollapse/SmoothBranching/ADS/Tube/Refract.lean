module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Algebra modulo power gains

We detail a coefficient-field trick for clean leading-order vector
algebra. For example, suppose some polynomial equations imply others
over ℝ (possibly requiring some of the variables to be nonzero).
At times we need this implication on quantities in the ultrapower of
at most subpower growth (`Size 0`), replacing zero by "zero to leading
order" (`Gain Size 0`, positive valuation). We don't want to work
out quantitative estimates each time.

The trick is to change all inputs by errors of positive valuation,
making all leading-order equations exact. This can be done
systematically, compatibly with the algebra. We pick clean representatives
of residue classes, closed under the field operations and including
the standard scalars. We provide full details as well as some helpers
to use it in practice. As usual we work on the level of families,
modulo eventual equality in our ultrafilter; no quotient types needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Refract

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Toll.Tactic FilterAll Ultra.Grow

open Ultra
open scoped FastInstances FastInstances.Normed Fleet

variable [Setup]

/-! ## Gain arithmetic -/

section
variable {E : Type} [NormedAddCommGroup E] {x y : Hy E}

lemma adjust (h : Gain Size 0 x) (e : Ev (x = y)) : Gain Size 0 y :=
  let ⟨a,ha,hx⟩ := h
  ⟨a,ha,hx.congr e⟩

lemma null (e : Ev (x = 0)) : Gain Size 0 x :=
  ⟨1, one_pos, Size.zero.congr (e.mono fun h => h.symm)⟩

lemma survive (h : ¬ Gain Size 0 x) : Ev (x ≠ 0) :=
  ev_not.mpr fun e => h (null e)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma move (h : Gain Size 0 (x - y)) : Gain Size 0 x ↔ Gain Size 0 y :=
  ⟨fun hx => adjust (x := x - (x - y)) (by toll [hx,h]) (.of_forall (sub_sub_cancel _ _)),
   fun hy => adjust (x := (x - y) + y) (by toll [h,hy]) (.of_forall (sub_add_cancel _ _))⟩

lemma near (hy : Size 0 y) (h : Gain Size 0 (x - y)) : Size 0 x :=
  Size.congr (x := (x - y) + y) (by toll [h,hy]) (.of_forall (sub_add_cancel _ _))

end

lemma real_gain {x : Hy ℝ} : Gain Size 0 x ↔ x ≺[loss] 1 := by
  rw [gain_iff_strict]; simp only [Real.rpow_zero]
  constructor <;> intro h <;> ugrow [h]

lemma small {x : Hy ℝ} (h : Gain Size 0 x) (δ : ℝ) (hδ : 0 < δ) : Ev (|x| < δ) := by
  by_contra he
  have e : Ev (δ ≤ |x|) := (ev_not.mpr he).mono fun h => le_of_not_gt h
  have h' := real_gain.mp h
  apply h'
  ugrow [e, hδ]

lemma nonflat_inv {x : Hy ℝ} (h : ¬ Gain Size 0 x) : Size 0 x⁻¹ := by
  rw [real_gain] at h
  apply Size.unit.mpr
  ugrow [h]

lemma join_mul {a b x y : Hy ℝ} (ha : Size 0 a) (hy : Size 0 y)
    (h : Gain Size 0 (a - b)) (h' : Gain Size 0 (x - y)) :
    Gain Size 0 (a * x - b * y) :=
  adjust (x := a * (x - y) + (a - b) * y) (by toll [ha,hy,h,h']) (.of_forall (by intro; ring))

lemma join_add {a b x y : Hy ℝ}
    (h : Gain Size 0 (a - b)) (h' : Gain Size 0 (x - y)) :
    Gain Size 0 ((a + x) - (b + y)) :=
  adjust (x := (a - b) + (x - y)) (by toll [h,h']) (.of_forall (by intro; ring))

/-! ## Choosing representatives -/

structure Palette (R : Set (Hy ℝ)) : Prop where
  size {a : Hy ℝ} : @a ∈ R → Size 0 a
  clear {a : Hy ℝ} : @a ∈ R → Gain Size 0 a → Ev (a = 0)
  const (r : ℝ) : (r : Hy ℝ) ∈ R
  add {a b : Hy ℝ} : @a ∈ R → @b ∈ R → (a + b : Hy ℝ) ∈ R
  mul {a b : Hy ℝ} : @a ∈ R → @b ∈ R → (a * b : Hy ℝ) ∈ R
  congr {a b : Hy ℝ} : @a ∈ R → Ev (a = b) → @b ∈ R

lemma std_palette : Palette {x : Hy ℝ | ∃ a : ℝ, Ev (x = a)} where
  size := by
    rintro x ⟨a,e⟩
    exact (Size.const a).congr (e.mono fun h => h.symm)
  clear := by
    rintro x ⟨a,e⟩ h
    by_cases ha : a = 0
    · exact ha ▸ e
    · exact (lt_irrefl _ (ev_const.mp (small (adjust h e) _ (abs_pos.mpr ha)))).elim
  const r := ⟨r,.of_forall rfl⟩
  add := by rintro x y ⟨a,e⟩ ⟨b,f⟩; exact ⟨a+b,filter_all _ => congrArg₂ _ ¡e ¡f⟩
  mul := by rintro x y ⟨a,e⟩ ⟨b,f⟩; exact ⟨a*b,filter_all _ => congrArg₂ _ ¡e ¡f⟩
  congr := by rintro x y ⟨a,e⟩ f; exact ⟨a,filter_all _ => (¡f).symm.trans ¡e⟩

lemma exists_palette : ∃ R, Maximal Palette R := by
  suffices h : ∀ c ⊆ {R | Palette R}, IsChain (· ⊆ ·) c → c.Nonempty → Palette (⋃₀ c) by
    obtain ⟨R,_,m⟩ := zorn_subset_nonempty {R | Palette R} (fun c hc hch hne =>
      ⟨⋃₀ c, h c hc hch hne, fun _ h => Set.subset_sUnion_of_mem h⟩) _ std_palette
    exact ⟨R,m⟩
  rintro c hc hch ⟨R,hR⟩
  change ∀ ⦃R⦄, R ∈ c → Palette R at hc
  have common {x y : Hy ℝ} (hx : @x ∈ ⋃₀ c) (hy : @y ∈ ⋃₀ c) :
      ∃ S ∈ c, @x ∈ S ∧ @y ∈ S := by
    obtain ⟨S,hS,hx⟩ := hx
    obtain ⟨T,hT,hy⟩ := hy
    rcases hch.total hS hT with h|h
    · exact ⟨T,hT,h hx,hy⟩
    · exact ⟨S,hS,hx,h hy⟩
  constructor
  · rintro _ ⟨_,h,hx⟩; exact (hc h).size hx
  · rintro _ ⟨_,h,hx⟩; exact (hc h).clear hx
  · exact fun _ => ⟨_,hR,(hc hR).const _⟩
  · intro _ _ hx hy; obtain ⟨_,h,hx,hy⟩ := common hx hy; exact ⟨_,h,(hc h).add hx hy⟩
  · intro _ _ hx hy; obtain ⟨_,h,hx,hy⟩ := common hx hy; exact ⟨_,h,(hc h).mul hx hy⟩
  · rintro _ _ ⟨_,h,hx⟩ e; exact ⟨_,h,(hc h).congr hx e⟩

def Clean (a : Hy ℝ) : Prop := @a ∈ exists_palette.choose

namespace Clean

variable {a b x y : Hy ℝ}

lemma laws : Palette {a : Hy ℝ | Clean a} := exists_palette.choose_spec.1

lemma size (h : Clean a) : Size 0 a := laws.size h

lemma clear (h : Clean a) : Gain Size 0 a → Ev (a = 0) := laws.clear h

lemma const (r : ℝ) : Clean r := laws.const r

lemma add (ha : Clean a) (hb : Clean b) : Clean (a+b) := laws.add ha hb

lemma mul (ha : Clean a) (hb : Clean b) : Clean (a*b) := laws.mul ha hb

lemma congr (ha : Clean a) (e : Ev (a = b)) : Clean b := laws.congr ha e

lemma neg (ha : Clean a) : Clean (-a) :=
  ((const (-1)).mul ha).congr (.of_forall (neg_one_mul _))

/-!
## Adjoining a representative

We have a maximal unblurred subalgebra. To show every residue has a
representative, consider an input x that isn't already clean.

* Some polynomial at x gains but is not zero; otherwise could extend
  the algebra by x. (Polynomials with clean coefficients.)
* Take a nonzero polynomial of least possible degree n gaining at x.
  By minimality its derivative does not gain there.
* So, after an adjustment of x by a gain, we are at an exact root.
* Any polynomial at that root which gains but is not zero could be
  reduced to one of degree less than n with this property; it would
  also gain at x, a contradiction.

Thus the adjusted x is clean.

### Polynomial functions
-/

/-- Degree bound n and leading (nth) coefficient. -/
inductive Form : ℕ → Hy ℝ → Hy (ℝ → ℝ) → Prop
| low {a : Hy ℝ} (ha : Clean a) : Form 0 @a (fun _ => a)
| raise {a b : Hy ℝ} {p : Hy (ℝ → ℝ)} {n : ℕ}
    (hp : Form n @a @p) (hb : Clean b) : Form (n+1) @b (fun t => p t + b*t^(n+1))

variable {n m : ℕ} {p q : Hy (ℝ → ℝ)}

namespace Form

lemma lead (hp : Form n @a @p) : Clean a := by cases hp <;> assumption

lemma equiv (hp : Form n @a @p) (e : ∀ [UIdx] t, p t = q t) : Form n a q :=
  (show @p = @q from by funext i t; exact e t) ▸ hp

lemma lower (hp : Form n a p) : Form (n+1) 0 p :=
  (hp.raise (const 0)).equiv (by intros; simp)

lemma add (hp : Form n @a @p) (hq : Form n @b @q) :
    Form n (a+b) (fun t => p t + q t) := by
  induction hp generalizing b q with
  | low ha => cases hq with | low hb => exact low (ha.add hb)
  | raise _ ha ih =>
    cases hq with
    | raise h hb => exact ((ih h).raise (ha.add hb)).equiv (by intros; ring)

lemma scale (hp : Form n @a @p) (hb : Clean b) :
    Form n (b*a) (fun t => b * p t) := by
  induction hp with
  | low ha => exact low (hb.mul ha)
  | raise _ ha ih => exact (ih.raise (hb.mul ha)).equiv (by intros; ring)

lemma shift_one (hp : Form n @a @p) : Form (n+1) a (fun t => p t * t) := by
  induction hp with
  | low ha => exact ((low (const 0)).raise ha).equiv (by intros; ring)
  | raise _ ha ih => exact (ih.raise ha).equiv (by intros; ring)

lemma shift (hp : Form n a p) (m : ℕ) : Form (n+m) a (fun t => p t * t^m) := by
  induction m with
  | zero => exact hp.equiv (by intros; ring)
  | succ _ ih => exact ih.shift_one.equiv (by intros; ring)

lemma smooth (hp : Form n @a @p) [UIdx] : Differentiable ℝ p := by
  induction hp with
  | low => exact differentiable_const _
  | raise _ _ ih => exact ih.add ((differentiable_const _).mul (differentiable_id.pow _))

lemma diff_step (hp : Form n a p) [UIdx] (b t : ℝ) :
    deriv (fun u => p u + b*u^(n+1)) t = deriv p t + ((n+1:ℝ)*b)*t^n := by
  rw [deriv_fun_add (hp.smooth t), deriv_const_mul, deriv_pow_field, Nat.add_sub_cancel]
  · push_cast
    ring
  · fun_prop
  · fun_prop

lemma diff (hp : Form (n+1) @a @p) : Form n ((n+1:ℝ)*a) (deriv p) := by
  induction n generalizing a p with
  | zero =>
    cases hp with
    | raise h ha =>
      refine (low ((const _).mul ha)).equiv ?_
      intro i t
      rw [h.diff_step]
      cases h; simp
  | succ n ih =>
    cases hp with
    | raise h ha => exact ((ih h).raise ((const _).mul ha)).equiv (by intros; rw [h.diff_step])

lemma pow_size (hx : Size 0 x) (m : ℕ) : Size 0 (x^m) := by
  induction m with
  | zero => simpa only [pow_zero] using (Size.const (1 : ℝ))
  | succ _ ih => simp only [pow_succ]; toll [ih,hx]

lemma size (hp : Form n @a @p) (hx : Size 0 x) : Size 0 (p x) := by
  induction hp with
  | low ha => exact ha.size
  | @raise _ _ _ n _ ha ih => toll [ih, ha.size, pow_size hx (n+1)]

lemma move_eval (hp : Form n @a @p) (hy : Size 0 y) (e : Gain Size 0 (x - y)) :
    Gain Size 0 (p x - p y) := by
  have ep (k : ℕ) : Gain Size 0 (x^k - y^k) := by
    induction k with
    | zero => exact null (.of_forall (by intro; simp))
    | succ _ ih =>
      simp only [pow_succ]
      exact join_mul (pow_size (near hy e) _) hy ih e
  induction hp with
  | low => exact null (.of_forall (sub_self _))
  | raise _ ha ih =>
    exact join_add ih (join_mul ha.size (pow_size hy _) (null (.of_forall (sub_self _))) (ep _))

end Form

def Generated (x y : Hy ℝ) : Prop :=
  ∃ (n : ℕ) (a : Hy ℝ) (p : Hy (ℝ → ℝ)), Form n a p ∧ Ev (p x = y)

namespace Generated

lemma of_clean (x : Hy ℝ) (h : Clean a) : Generated x a :=
  ⟨_,_,_,.low h,.of_forall rfl⟩

lemma congr (h : Generated x a) (e : Ev (a = b)) : Generated x b :=
  let ⟨_,_,_,hp,h⟩ := h
  ⟨_,_,_,hp,filter_all _ => (¡h).trans ¡e⟩

lemma add (ha : Generated x a) (hb : Generated x b) : Generated x (a+b) := by
  have up {n : ℕ} {a : Hy ℝ} {p : Hy (ℝ → ℝ)} (h : Form n a p) (m : ℕ) : ∃ c : Hy ℝ, Form (n+m) c p := by
    induction m with
    | zero => exact ⟨_,h⟩
    | succ _ ih => exact ⟨_,ih.choose_spec.lower⟩
  obtain ⟨n,_,_,hp,e⟩ := ha
  obtain ⟨m,_,_,hq,f⟩ := hb
  obtain ⟨_,hp⟩ := up hp m
  obtain ⟨_,hq⟩ := up hq n
  rw [add_comm] at hp
  exact ⟨_,_,_,hp.add hq,filter_all _ => congrArg₂ _ ¡e ¡f⟩

lemma scale (ha : Generated x a) (hb : Clean b) : Generated x (b*a) :=
  let ⟨_,_,_,hp,e⟩ := ha
  ⟨_,_,_,hp.scale hb,filter_all _ => by rw [¡e]⟩

lemma shift (ha : Generated x a) (m : ℕ) : Generated x (a*x^m) :=
  let ⟨_,_,_,hp,e⟩ := ha
  ⟨_,_,_,hp.shift m,filter_all _ => by rw [¡e]⟩

lemma self (x : Hy ℝ) : Generated x x :=
  ((of_clean x (Clean.const 1)).shift 1).congr (.of_forall (by intro; simp))

lemma mul_left (hb : Generated x b) (hp : Form n @a @p) : Generated x (p x * b) := by
  induction hp with
  | low ha => exact hb.scale ha
  | @raise _ _ _ n _ ha ih =>
    exact (ih.add ((hb.scale ha).shift (n+1))).congr (.of_forall (by intro; ring))

lemma mul (ha : Generated x a) (hb : Generated x b) : Generated x (a*b) :=
  let ⟨_,_,_,hp,e⟩ := ha
  (hb.mul_left hp).congr (filter_all _ => by rw [¡e])

end Generated

/-! ### Minimal blurry polynomial -/

def Blurry (x : Hy ℝ) (p : Hy (ℝ → ℝ)) : Prop :=
  Gain Size 0 (p x) ∧ Ev (p x ≠ 0)

def Failure (x : Hy ℝ) (n : ℕ) : Prop :=
  ∃ (a : Hy ℝ) (p : Hy (ℝ → ℝ)), Form n a p ∧ Blurry x p

lemma failure (hx : Size 0 x) (h : ¬ Clean x) : ∃ n, Failure x n := by
  by_contra hn
  have good : Palette {y : Hy ℝ | Generated x y} := {
    size := by
      rintro y ⟨_,_,_,hp,e⟩
      exact (hp.size hx).congr e
    clear := by
      rintro y ⟨_,_,_,hp,e⟩ hy
      by_contra hz
      exact hn ⟨_,_,_,hp,adjust hy (e.mono fun h => h.symm),
        filter_all _ => (¡e).trans_ne ¡(ev_not.mpr hz)⟩
    const := fun _ => Generated.of_clean x (const _)
    add := Generated.add
    mul := Generated.mul
    congr := Generated.congr
  }
  exact h (exists_palette.choose_spec.2 good (fun _ => Generated.of_clean x) (.self x))

lemma lead_ne (hmin : ∀ m < n, ¬ Failure x m) (hp : Form n @a @p) (h : Blurry x p) :
    Ev (a ≠ 0) := by
  cases hp with
  | low => exact h.2
  | @raise _ a p n hp _ =>
    apply ev_not.mpr
    intro e
    refine hmin _ (Nat.lt_succ_self n) ⟨_,_,hp,adjust h.1 ?_,?_⟩
    · exact e.mono fun h => by simp [h]
    · exact filter_all _ => by simpa [¡e] using ¡h.2

/-- A nonzero relation gaining at x. -/
def Trace (x : Hy ℝ) (m : ℕ) : Prop :=
  ∃ (a : Hy ℝ) (p : Hy (ℝ → ℝ)), Form m a p ∧ Ev (a ≠ 0) ∧ Gain Size 0 (p x)

lemma no_initial (x : Hy ℝ) : ¬ Trace x 0 := by
  rintro ⟨a,p,hp,hne,h⟩
  change Form 0 @a @p at hp
  cases hp with | low ha => exact ev_not.mp hne (ha.clear h)

lemma trace (hx : Size 0 x) (h : ¬ Clean x) : ∃ m, Trace x m := by
  classical
  have H := failure hx h
  obtain ⟨_,_,hp,h⟩ := Nat.find_spec H
  exact ⟨_,_,_,hp,lead_ne (fun _ => Nat.find_min H) hp h,h.1⟩

lemma Trace.move (h : Trace x n) (hy : Size 0 y) (e : Gain Size 0 (x - y)) :
    Trace y n :=
  let ⟨_,_,hp,hne,hx⟩ := h
  ⟨_,_,hp,hne,(Refract.move (hp.move_eval hy e)).mp hx⟩

lemma exact_root (hx : Size 0 x) (hp : Form n a p)
    (ha : Ev (a ≠ 0)) (ep : Ev (p x = 0))
    (hmin : ∀ m < n, ¬ Trace x m) : Clean x := by
  classical
  by_contra h
  have H := failure hx h
  let m := Nat.find H
  have min : ∀ k < m, ¬ Failure x k := fun _ => Nat.find_min H
  obtain ⟨b,q,hq,h⟩ : Failure x m := Nat.find_spec H
  have hm : n ≤ m :=
    le_of_not_gt fun ht => hmin _ ht ⟨_,_,hq,lead_ne min hq h,h.1⟩
  have shift := hp.shift (m-n)
  rw [Nat.add_sub_of_le hm] at shift
  -- Pseudo-division step
  have h' := (hq.scale hp.lead).add (shift.scale hq.lead.neg)
  apply ev_not.mp (lead_ne min h' ?_) (.of_forall (by intro; ring))
  have hq' : Gain Size 0 (q x) := h.1
  have ha' : Size 0 a := hp.lead.size
  exact ⟨adjust (x := a * q x) (by toll [ha',hq']) (filter_all _ => by simp [¡ep]),
    filter_all _ => by simpa [¡ep] using mul_ne_zero ¡ha ¡h.2⟩

/-! ### Adjusting an approximate root -/

omit [Setup] in
private lemma slide {f : ℝ → ℝ} (df : Differentiable ℝ f) (x : ℝ) (h : |f x| < 1) :
    ∃ y, (y - x)^2 ≤ |f x| ∧ (f y = 0 ∨ |deriv f y| = |2 * (y-x)|) := by
  -- Minimize the error plus a quadratic penalty.
  have c := df.continuous
  let F (t : ℝ) := |f t| + (t - x)^2
  obtain ⟨y,-,hy⟩ := (isCompact_closedBall x 1).exists_isMinOn
    ⟨x,Metric.mem_closedBall_self zero_le_one⟩
    (show Continuous F by unfold F; fun_prop).continuousOn
  have e : (y - x)^2 ≤ |f x| :=
    calc
      _ ≤ F y := le_add_of_nonneg_left (abs_nonneg _)
      _ ≤ F x := hy (Metric.mem_closedBall_self zero_le_one)
      _ = _ := by simp [F]
  have interior : dist y x < 1 := by
    simpa [Real.dist_eq] using sq_lt_sq.mp (show (y-x)^2 < 1^2 by simpa using e.trans_lt h)
  have hy' := hy.isLocalMin (Metric.closedBall_mem_nhds_of_mem interior)
  refine ⟨y,e,or_iff_not_imp_left.mpr fun hn => ?_⟩
  have df' := (df y).hasDerivAt
  obtain ⟨r,hr,hr'⟩ : ∃ r, |deriv f y| = |r| ∧ HasDerivAt (fun t => |f t|) r y := by
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact ⟨_,(abs_neg _).symm,df'.neg.congr_of_eventuallyEq
        ((c.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ h => abs_of_neg h)⟩
    · exact ⟨_,rfl,df'.congr_of_eventuallyEq
        ((c.continuousAt.eventually (lt_mem_nhds hn)).mono fun _ h => abs_of_pos h)⟩
  have dz : HasDerivAt (fun t => (t - x)^2) (2 * (y-x)) y := by
    simpa using (((hasDerivAt_id' y).sub_const x).fun_pow 2)
  rw [hr, eq_neg_of_add_eq_zero_left (hy'.hasDerivAt_eq_zero (hr'.add dz)), abs_neg]

lemma pick (hx : Size 0 x) : ∃ y : Hy ℝ, Clean y ∧ Gain Size 0 (y - x) := by
  classical
  by_cases h : Clean x
  · exact ⟨x,h,null (.of_forall (sub_self _))⟩
  obtain ⟨n,⟨a,p,hp,ha,hp'⟩,hmin⟩ :
      ∃ n, Trace x (n+1) ∧ ∀ m < n+1, ¬Trace x m := by
    have H := trace hx h
    have hm : Trace x (Nat.find H) ∧ ∀ m < Nat.find H, ¬Trace x m :=
      ⟨Nat.find_spec H, fun _ => Nat.find_min H⟩
    revert hm
    cases Nat.find H with
    | zero => exact fun h => (no_initial x h.1).elim
    | succ _ => exact fun h => ⟨_,h⟩
  obtain ⟨y,hy⟩ := ev_exists.mp ((small hp' 1 one_pos).mono fun h => slide hp.smooth x h)
  have e : Gain Size 0 (y - x) := by
    apply real_gain.mpr
    ugrow [real_gain.mp hp', (hy.mono fun h => h.1)]
  have hmin' : ∀ m < n+1, ¬Trace y m := fun m h ht => hmin m h (ht.move hx e)
  refine ⟨y,exact_root (near hx e) hp ha ?_ hmin',e⟩
  by_contra hn
  have d : Ev (|deriv p y| = |2 * (y-x)|) :=
    filter_all _ => (¡hy).2.resolve_left ¡(ev_not.mpr hn)
  refine hmin' _ (Nat.lt_succ_self _) ⟨_,_,hp.diff,
    filter_all _ => mul_ne_zero (by positivity) ¡ha,real_gain.mpr ?_⟩
  ugrow [real_gain.mp e, d]

lemma inv (ha : Clean a) : Clean a⁻¹ := by
  by_cases h : Gain Size 0 a
  · exact (const 0).congr (filter_all _ => by simp [¡(ha.clear h)])
  exact exact_root (nonflat_inv h) ((Form.low (const (-1))).raise ha)
    (survive h) (filter_all _ => by simp [¡(survive h)])
    (fun m hm => (show m = 0 by omega) ▸ no_initial _)

end Clean

/-! ## Using the clean representatives in polynomial calculations

We can evaluate each expression in two views, raw (`false`) or clean
(`true`); `Seen` asserts size, clean second view, agreement up to gain.
This is a test for the polynomial-family tactic.
-/

abbrev Eye := Bool × UIdx
abbrev raw {E : Type} (x : Eye → E) : Hy E := x (false,inferInstance)
abbrev dry {E : Type} (x : Eye → E) : Hy E := x (true,inferInstance)

structure Clear (x : Eye → ℝ) : Prop where
  clean : Clean (dry x)
  close : Gain Size 0 (raw x - dry x)

namespace Clear
variable {x y : Eye → ℝ}

lemma size (hx : Clear x) : Size 0 (raw x) :=
  near hx.clean.size hx.close

lemma gain (hx : Clear x) : Gain Size 0 (raw x) ↔ Ev (dry x = 0) :=
  (move hx.close).trans ⟨hx.clean.clear, null⟩

lemma const (r : ℝ) : Clear (fun _ => r) :=
  ⟨Clean.const _, null (.of_forall (sub_self _))⟩

lemma add (hx : Clear x) (hy : Clear y) : Clear (x+y) :=
  ⟨hx.clean.add hy.clean, join_add hx.close hy.close⟩

lemma mul (hx : Clear x) (hy : Clear y) : Clear (x*y) :=
  ⟨hx.clean.mul hy.clean, join_mul hx.size hy.clean.size hx.close hy.close⟩

def Guard (x : Eye → ℝ) : Prop :=
  Ev (dry x ≠ 0) ∨ Ev (raw x = 0)

lemma inv (hx : Clear x) (h : Guard x) : Clear x⁻¹ := by
  refine ⟨hx.clean.inv,?_⟩
  change Gain Size 0 ((raw x)⁻¹ - (dry x)⁻¹)
  rcases h with h|h
  · have hn : ¬ Gain Size 0 (raw x) := fun g => ev_not.mp h (hx.gain.mp g)
    apply real_gain.mpr
    have e : Ev ((raw x)⁻¹ - (dry x)⁻¹ =
        -(raw x)⁻¹ * (dry x)⁻¹ * (raw x - dry x)) :=
      filter_all _ => by field_simp [¡h, ¡(survive hn)]; ring
    ugrow [Size.unit.mp (nonflat_inv hn), Size.unit.mp hx.clean.inv.size, real_gain.mp hx.close, e]
  · have h' := hx.gain.mp (null h)
    exact null (filter_all _ => by simp [¡h,¡h'])

def lens : PolyFamily.Test Eye where
  coeff := {
    carrier := {x | Clear x}
    zero_mem' := const _
    add_mem' := add
    smul_mem' := fun c => mul (const c)
  }
  high := ⊤
  allows := Guard
  const := const
  mul := mul
  act := fun _ _ => Submodule.mem_top
  allows_const := fun c => if h : c = 0 then .inr (.of_forall h) else .inl (.of_forall h)
  inv := inv

end Clear

open PolyFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Seen (x : Eye → E) : Prop :=
  Good Clear.lens Grade.k x

lemma real_seen {x : Eye → ℝ} : Seen x ↔ Clear x := scalar

omit [Setup] in
lemma linear_detect [FiniteDimensional ℝ E] (P : Hy E → Prop) {x : Hy E}
    (zero : P 0) (add : ∀ {a b : Hy E}, P a → P b → P (a+b))
    (atom : ∀ (L : E →ₗ[ℝ] ℝ) (v : E), P (L x • v)) : P x := by
  let b := Module.finBasis ℝ E
  suffices h : ∀ s, P (∑ i ∈ s, b.coord i x • b i) by
    have eq : (∑ i, b.coord i x • b i : Hy E) = @x := by
      funext j
      exact b.sum_repr x
    exact eq ▸ h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (atom _ _) ih

namespace Seen

variable {x : Eye → E}

lemma clear (h : Seen x) (L : E →ₗ[ℝ] ℝ) : Clear (fun t => L (x t)) := h L

variable [FiniteDimensional ℝ E]

lemma size (h : Seen x) : Size 0 (raw x) := by
  refine linear_detect (Size 0) Size.zero Size.add (fun L v => ?_)
  have e : Size 0 (L (raw x)) := (h.clear L).size
  toll [e]

lemma close (h : Seen x) : Gain Size 0 (raw x - dry x) := by
  refine linear_detect (Gain Size 0) (null (.of_forall rfl))
    (fun a b => by toll [a,b]) (fun L v => ?_)
  simp only [map_sub]
  have e : Gain Size 0 (L (raw x) - L (dry x)) := (h.clear L).close
  toll [e]

lemma gain (h : Seen x) : Gain Size 0 (raw x) ↔ Ev (dry x = 0) := by
  refine ⟨fun hx => ?_, fun hy => (move h.close).mpr (null hy)⟩
  refine linear_detect (fun y => Ev (y = 0)) (.of_forall rfl)
    (fun a b => filter_all _ => by simp [¡a,¡b]) (fun L v => ?_)
  have hy : Ev (L (dry x) = 0) := by
    apply (h.clear L).gain.mp
    obtain ⟨a,ha,hx⟩ := hx
    exact ⟨a,ha,hx.map (f := ⇑L) L.isLinear⟩
  exact hy.mono fun h => by simp [h]

lemma ne (h : Seen x) : ¬ Gain Size 0 (raw x) ↔ Ev (dry x ≠ 0) := by
  rw [h.gain]; exact ev_not.symm

lemma zero (h : Seen x) (hx : Ev (raw x = 0)) : Ev (dry x = 0) :=
  h.gain.mp (null hx)

end Seen

lemma fill_real {x : Hy ℝ} (h : Size 0 x) :
    ∃ f : Eye → ℝ, Seen f ∧ @raw _ f = @x := by
  obtain ⟨y,hy,e⟩ := Clean.pick h
  refine ⟨(fun | (false,i) => @x i | (true,i) => @y i),real_seen.mpr ⟨hy,?_⟩,rfl⟩
  change Gain Size 0 (x - y)
  exact adjust (x := -(y-x)) (by toll [e]) (.of_forall (neg_sub ..))

variable [FiniteDimensional ℝ E]

lemma fill {x : Hy E} (h : Size 0 x) :
    ∃ f : Eye → E, Seen f ∧ @raw _ f = @x := by
  refine linear_detect (fun y => ∃ f : Eye → E, Seen f ∧ @raw _ f = @y)
    ⟨_, Good.const 0,rfl⟩ ?_ ?_
  · rintro a b ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    exact ⟨_, Good.add hf hg,funext fun i => congrArg₂ _ (congrFun ef i) (congrFun eg i)⟩
  · intro L v
    obtain ⟨f,hf,eq⟩ := fill_real (h.map L.isLinear)
    exact ⟨_, Good.smul hf (Good.const v), funext fun i => congrArg (· • v) (congrFun eq i)⟩

/-- Put a tensor in the two views. Raw evaluation is definitionally the input. -/
def place (x : Hy E) : Eye → E
  | (false,i) => @x i
  | (true,i) => open Classical in if h : Size 0 x then (fill h).choose (true,i) else 0

lemma display {x : Hy E} (h : Size 0 x) : Seen (place x) := by
  have eq : place x = (fill h).choose := by
    funext ⟨t,i⟩
    cases t
    · exact congrFun (fill h).choose_spec.2.symm i
    · simp [place,h]
  exact eq ▸ (fill h).choose_spec.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Refract
