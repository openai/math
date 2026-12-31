module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Transfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Storing scalar fields

A simple storage format: filter once at a fixed scale (charged to
storage), with a value bound before filtering. This gives free
tameness and width control on retrieval. Also options for one-periodicity
and blank ends.

This is used to store payloads of the optical normal form through
arbitrarily many years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.ZRead RealArith
section
open ZoomCalc
open Ultra Set

variable {ι : Type} [Fintype ι]

namespace Wax

def Ready (e : ℝ) (r : (ι → ℝ) → ℝ) : Prop :=
  ∃ g, Continuous g ∧ (∀ x, |g x| ≤ e) ∧ r = filterRaw e (fun _ => e⁻¹) g

section
variable [Zoom]

structure Soft (w : ℝ) (f : (ι → K) → K) (r : Hy ((ι → ℝ) → ℝ)) : Prop where
  draws (x) : DrawsAt f r x
  fair (x) : FairZ w x f

structure Fuel (w : ℝ) (e : Hy ℝ) : Prop where
  nonneg : 0 ≤ w
  pos : Ev (8 ≤ e)
  bound : e ≲[thin] stepR (-w)

structure Fresh (w : ℝ) (e : Hy ℝ) : Prop where
  pos : 0 < w
  high : Ev (0 < e)
  exact : e ≐[thin] stepR (-w)

variable {w : ℝ} {e : Hy ℝ}

theorem recall [TransferTheory] [FilterTheory] {r : Hy ((ι → ℝ) → ℝ)}
    (b : Fuel w e) (h : Ev (Ready e r)) : ∃ f, Soft w f r := by
  obtain ⟨g,m⟩ := ev_exists.mp h
  have a := Moderate.of_thin b.bound
  have t : 8 ≤ K.of e := Reads.le (by zread) a.reads b.pos
  have n : K.of e ≠ 0 := by linarith
  have rate : RateZ (filterRaw e (fun _ => e⁻¹) g) (univ : Set (ι → K)) (-w) w := by
    refine boxRateZ_const_iff.mp (filterRaw_boxRate a
      (b.pos.mono (fun i => by intro _; exact inv_pos.mpr (lt_of_lt_of_le (by norm_num) i)))
      (m.mono fun i => i.1) (fun _ => (a.reads.inv n).low_iff.mp ?_) ?_)
    · simpa using (a.reads.price_iff.mpr b.bound).inv n
    intro _ _ _ _ u _
    refine Budget.Bound.trans ?_ b.bound
    exact .of_le (.of_forall (norm_nonneg _)) (m.mono fun i => i.2.1 _)
  exact ⟨_,fun x => (rate.tame.models_shadowZ.drawsAt rate.tame .univ).congr_raw
    (fun _ _ => m.mono fun i => congrFun i.2.2 _),
    fun x => ⟨b.nonneg,(rate.mono (subset_univ _)).hol_shadowZ,
      fun _ _ => rate.price_shadowZ trivial⟩⟩

namespace Fresh
variable (b : Fresh w e) {p : ℝ}
include b

theorem reads : Reads (K.of e) e := (Moderate.of_thin b.exact.1).reads

theorem value : ExactPrice (-w) (K.of e) := b.reads.exactPrice_iff.mpr b.exact

theorem clear {x : K} {y : Hy ℝ} (m : Reads x y) (l : Price p x) (u : -w < p) :
    Ev (|y| < e) := by
  have v := (l.high u).abs_lt b.value.low
  rw [abs_of_nonneg (Reads.zero.le b.reads (b.high.mono fun i => i.le))] at v
  exact m.abs.ev_lt b.reads v

theorem large (c : ℝ) : Ev (c < e) :=
  (b.clear (Reads.real c) (Price.real c) (neg_neg_of_pos b.pos)).mono
    (fun i => (le_abs_self _).trans_lt i)

theorem fuel : Fuel w e := ⟨b.pos.le,(b.large 8).mono fun i => i.le,b.exact.1⟩

theorem small (u : p < w) : e⁻¹ ≺[thin] stepR p :=
  (b.reads.inv b.value.low.ne_zero).high_iff.mp (b.value.low.inv.high (by simpa))

end Fresh

variable [FilterTheory] [TransferTheory] {p : ℝ}
  {f : (ι → K) → K} {g : Hy ((ι → ℝ) → ℝ)}

def Clean (e : ℝ) (g : (ι → ℝ) → ℝ) : Prop :=
  Continuous g ∧ ∀ x, |g x| ≤ e

def press (e : ℝ) (g : (ι → ℝ) → ℝ) := filterRaw e (fun _ => e⁻¹) g

theorem store (b : Fresh w e) (l : p < w) (h : Written f univ p)
    (m : Models f g) (c : Ev (Clean e g)) :
    Ev (Ready e (press e g)) ∧ Soft w f (press e g) := by
  have t : Ev (Ready e (press e g)) := c.mono fun i => ⟨_,i.1,i.2,rfl⟩
  obtain ⟨a,k⟩ := recall b.fuel t
  suffices f = a from ⟨t,this.symm ▸ k⟩
  funext x
  have hol : Hol f (box (fun _ => p) x) := by rw [box_const]; exact h.hol _ trivial
  have z := ModelsOn.filtered (fun _ _ => m trivial) hol (c.mono fun i => i.1)
    b.large (fun _ => b.small l)
  exact (z mem_box_self (.rep x)).eq ((k.draws x).reads (.rep x)) (.of_forall rfl)

omit [TransferTheory] in
theorem start (b : Fresh w e) (l : p < w) (h : Written f univ p) :
    ∃ g : Hy ((ι → ℝ) → ℝ), Models f g ∧ Ev (Clean e g) := by
  obtain ⟨g,m,c⟩ := h.lifts.exists_continuous
  refine ⟨fun x => max (-e) (min e (g x)),?_,(b.high.and c).mono ?_⟩
  · intro x _ y r
    have a := m trivial r
    refine a.congr ((b.clear a (h.paid _ trivial) (neg_lt_neg l)).mono (fun i => ?_))
    beta_reduce at *
    rw [min_eq_right (abs_le.mp i.le).2,max_eq_right (abs_le.mp i.le).1]
  · intro _ i
    refine ⟨continuous_const.max (continuous_const.min i.2.1),fun x =>
      abs_le.mpr ⟨le_max_left ..,max_le (by linarith [i.1]) (min_le_left ..)⟩⟩

theorem write (b : Fresh w e) (l : p < w) (h : Written f univ p) :
    ∃ r : Hy ((ι → ℝ) → ℝ), Ev (Ready e r) ∧ Soft w f r :=
  let ⟨_,m,c⟩ := start b l h
  ⟨_,store b l h m c⟩

end

variable [DecidableEq ι]

def Square (d : Set ι) (blank : Bool) (a : ℝ) (g : (ι → ℝ) → ℝ) : Prop :=
  (∀ i ∈ d, ∀ x (n : ℤ), g (x + Pi.single i (n : ℝ)) = g x) ∧
  (blank = true → ∀ i, i ∉ d → ∀ x, a < |x i| → g x = 0)

def File (d : Set ι) (blank : Bool) (e : ℝ) (g : (ι → ℝ) → ℝ) : Prop :=
  Ready e g ∧ Square d blank (7/4) g

def Pattern [Zoom] (d : Set ι) (blank : Bool) (a : K) (f : (ι → K) → K) : Prop :=
  (∀ i ∈ d, ∀ x n, IntK n → f (x + Pi.single i n) = f x) ∧
  (blank = true → ∀ i, i ∉ d → ∀ x, a < |x i| → f x = 0)

/-! ### Folding -/

def mend (g : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) (t : ℝ) :=
  (1-t) * g (x + Pi.single i (t - x i)) + t * g (x + Pi.single i (t-1-x i))

def fold (g : (ι → ℝ) → ℝ) (i : ι) (x : ι → ℝ) :=
  mend g i x (Int.fract (x i))

section
omit [Fintype ι]
variable {g : (ι → ℝ) → ℝ} {i j : ι}

theorem period (x) (n : ℤ) :
    fold g i (x + Pi.single i (n : ℝ)) = fold g i x := by
  have h (t) : x + Pi.single i (n : ℝ) + Pi.single i (t-(x i + n)) =
      x + Pi.single i (t-x i) := by
    ext k; simp [Pi.single_apply]; split <;> ring
  simp only [fold,mend,Pi.add_apply,Pi.single_eq_same,Int.fract_add_intCast,h]

theorem other (l : i ≠ j) (n : ℝ) (p : ∀ x, g (x + Pi.single j n) = g x) (x) :
    fold g i (x + Pi.single j n) = fold g i x := by
  have h (t) : g (x + Pi.single j n + Pi.single i t) = g (x + Pi.single i t) := by
    rw [add_right_comm,p]
  simp only [fold,mend,Pi.add_apply,Pi.single_eq_of_ne l,add_zero,h]

theorem fold_cont (c : Continuous g) : Continuous (fold g i) := by
  refine ContinuousOn.comp_fract (f := mend g i) ?_ (continuous_apply _) (by simp [mend])
  apply Continuous.continuousOn
  unfold Function.uncurry mend
  have c1 (a : ((ι → ℝ) × ℝ) → ℝ) (k : Continuous a) :
      Continuous (fun p => (Pi.single i (a p) : ι → ℝ)) := by
    refine continuous_pi (fun j => ?_)
    by_cases m : j = i
    · subst j; simpa
    · simp only [Pi.single_eq_of_ne m]; exact continuous_const
  exact Continuous.add (Continuous.mul (by fun_prop)
    (c.comp (continuous_fst.add (c1 _ (by fun_prop)))))
    (continuous_snd.mul (c.comp (continuous_fst.add (c1 _ (by fun_prop)))))

theorem fold_clean {e} (c : Clean e g) : Clean e (fold g i) := by
  refine ⟨fold_cont c.1,fun x => ?_⟩
  have a := Int.fract_nonneg (x i)
  have b := sub_nonneg.mpr (Int.fract_lt_one (x i)).le
  unfold fold mend
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg b]
  exact (add_le_add (mul_le_mul_of_nonneg_left (c.2 _) b)
    (mul_le_mul_of_nonneg_left (c.2 _) a)).trans (by linarith)

end

section
variable [Zoom] {f : (ι → K) → K} {g : Hy ((ι → ℝ) → ℝ)}

omit [Fintype ι]
theorem singleRead (i : ι) {t : K} {u : Hy ℝ} (m : Reads t u) :
    Reads (Pi.single i t : ι → K) (Pi.single i u) := by
  intro j
  by_cases a : j = i
  · subst j; simpa
  · simpa only [Pi.single_eq_of_ne a] using (Reads.zero (A := K))

theorem fold_models (m : Models f g) {i : ι}
    (p : ∀ x n, IntK n → f (x + Pi.single i n) = f x) :
    Models f (fold g i) := by
  intro x _ y r
  let t := K.of (Int.fract (y i))
  have h : Moderate (Int.fract (y i)) :=
    Budget.Bound.of_le (.of_forall (Int.fract_nonneg _)) (.of_forall (Int.fract_lt_one _).le)
  have a : Reads t (Int.fract (y i)) := h.reads
  have v : IntK (t - x i) := ⟨-⌊y i⌋,(a.sub (r i)).congr (.of_forall (by
    beta_reduce
    intro
    rw [Int.cast_neg]; unfold Int.fract
    ring))⟩
  have w : IntK (t-1-x i) := by rw [sub_right_comm]; exact v.sub .one
  rw [show f x = (1-t) * f x + t * f x by ring]
  refine Reads.add ((Reads.one.sub a).mul ?_) (a.mul ?_)
  · rw [← p x _ v]
    exact m trivial (r.add (singleRead i (a.sub (r i))))
  · rw [← p x _ w]
    exact m trivial (r.add (singleRead i ((a.sub .one).sub (r i))))

theorem periodic {e : Hy ℝ} (m : Models f g) (c : Ev (Clean e g))
    (s : Finset ι) (p : ∀ i ∈ s, ∀ x n, IntK n → f (x + Pi.single i n) = f x) :
    ∃ h : Hy ((ι → ℝ) → ℝ), Models f h ∧
      Ev (Clean e h ∧ ∀ i ∈ s, ∀ x (n : ℤ), h (x + Pi.single i (n : ℝ)) = h x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,m,c.mono fun v => ⟨v,by simp⟩⟩
  | @insert i s l ih =>
    obtain ⟨h,v,j⟩ := ih (fun k hk => p k (Finset.mem_insert_of_mem hk))
    refine ⟨_,fold_models v (p i (by simp)),j.mono fun b => ⟨fold_clean b.1,?_⟩⟩

    intro k hk x n
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact period x n
    · exact other (by rintro rfl; contradiction) _ (fun y => b.2 k hk y n) x

end

/-! ### Blanks -/

def factor {F : Type} [Field F] [LinearOrder F] (x : F) := max 0 (min 1 (3-2*|x|))

def wipe (s : Finset ι) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  (∏ i ∈ s, factor (x i)) * g x

section
omit [Fintype ι] [DecidableEq ι]

theorem wipe_models [Zoom] {f : (ι → K) → K} {g : Hy ((ι → ℝ) → ℝ)}
    (m : Models f g) (s : Finset ι) (p : ∀ i ∈ s, ∀ x, 1 < |x i| → f x = 0) :
    Models f (wipe s g) := by
  intro x _ y r
  have v : Reads (∏ i ∈ s, factor (x i)) (∏ i ∈ s, factor (y i)) := by
    classical
    clear p
    induction s using Finset.induction_on with
    | empty => simpa using (Reads.one (A := K))
    | @insert i s l ih =>
      simp only [Finset.prod_insert l]
      refine Reads.mul ?_ ih
      unfold factor
      zread [r]
  have k : (∏ i ∈ s, factor (x i)) * f x = f x := by
    by_cases t : f x = 0
    · simp [t]
    rw [Finset.prod_eq_one,one_mul]
    intro i hi
    have j : |x i| ≤ 1 := le_of_not_gt (fun b => t (p i hi x b))
    rw [factor,min_eq_left (by linarith),max_eq_right (by norm_num)]
  exact k ▸ (v.mul (m trivial r))

theorem wipe_clean {e} {g : (ι → ℝ) → ℝ} (c : Clean e g) (s : Finset ι) :
    Clean e (wipe s g) := by
  constructor
  · unfold wipe factor
    exact Continuous.mul (by fun_prop) c.1
  · intro x
    rw [wipe,abs_mul,Finset.abs_prod]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => ?_))).trans (c.2 x)
    rw [factor,abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (min_le_left ..)

end

omit [Fintype ι] in
theorem wipe_square {g : (ι → ℝ) → ℝ} {d : Set ι} {blank} {s : Finset ι}
    (j : ∀ i, i ∈ s ↔ blank = true ∧ i ∉ d)
    (p : ∀ i ∈ d, ∀ x (n : ℤ), g (x + Pi.single i (n : ℝ)) = g x) :
    Square d blank (3/2) (wipe s g) := by
  constructor
  · intro i l x n
    rw [wipe,wipe,p i l]
    refine congrArg (· * g x) (Finset.prod_congr rfl (fun k hk => ?_))
    have v : k ≠ i := fun e => ((j k).mp hk).2 (e ▸ l)
    rw [Pi.add_apply,Pi.single_eq_of_ne v,add_zero]
  · intro b i l x h
    rw [wipe,Finset.prod_eq_zero ((j i).mpr ⟨b,l⟩),zero_mul]
    rw [factor,max_eq_left]
    exact (min_le_right ..).trans (by linarith)

/-! ### Storage -/

variable {d : Set ι} {blank : Bool}

theorem square_press [FilterTheory] {e} {g : (ι → ℝ) → ℝ}
    (h : Square d blank (3/2) g) (c : Continuous g) (v : 8 ≤ e) :
    Square d blank (7/4) (press e g) := by
  constructor
  · intro i l x n
    exact filterRaw_covariant e (.refl ..) (.id) (fun _ => rfl) c c (by
      intro u _
      rw [add_right_comm,h.1 i l]
      rfl)
  · intro b i l x m
    refine (filterRaw_local (h := fun _ => 0) _ ?_).trans (by rw [filterRaw_const])
    intro u w
    apply h.2 b i l
    simp only [Pi.add_apply,Pi.mul_apply]
    have t : |u i| ≤ 1 := (norm_le_pi_norm u i).trans w
    have q : |e⁻¹*u i| ≤ 1/8 := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact (mul_le_of_le_one_right (inv_nonneg.mpr (by linarith)) t).trans
        (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) v)
    have a := abs_sub_le (x i + e⁻¹*u i) 0 (e⁻¹*u i)
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg] at a
    linarith

variable [Zoom] {w : ℝ} {e : Hy ℝ} {f : (ι → K) → K} {r : Hy ((ι → ℝ) → ℝ)}

theorem Soft.pattern (h : Soft w f r) (j : Ev (File d blank e r)) :
    Pattern d blank (7/4) f := by
  constructor
  · rintro i l x n ⟨z,a⟩
    exact ((h.draws _).reads ((Reads.rep x).add (singleRead i a))).eq
      ((h.draws x).reads (.rep x)) (j.mono fun b => b.2.1 i l _ z)
  · intro b i l x m
    refine ((h.draws _).reads (.rep x)).eq .zero ?_
    have v : Ev (7/4 < |rep x i|) := Reads.ev_lt (by zread; norm_num) (Reads.rep x i).abs m
    exact (j.and v).mono fun k => k.1.2.2 b i l _ k.2

variable [TransferTheory] [FilterTheory]

theorem file_store {p : ℝ} (b : Fresh w e) (l : p < w) (h : Written f univ p)
    (g : Pattern d blank 1 f) :
    ∃ r : Hy ((ι → ℝ) → ℝ), Ev (File d blank e r) ∧ Soft w f r := by
  classical
  obtain ⟨_,m,c⟩ := start b l h
  obtain ⟨u,k,v⟩ := periodic m c d.toFinset (by simpa using g.1)
  let s := ({i | blank = true ∧ i ∉ d} : Set ι).toFinset
  have j : ∀ i, i ∈ s ↔ blank = true ∧ i ∉ d := by simp [s]
  obtain ⟨r,t⟩ := store b l h
    (wipe_models k s (fun i a => g.2 ((j i).mp a).1 i ((j i).mp a).2))
    (v.mono fun y => wipe_clean y.1 s)
  refine ⟨_,((r.and v).and b.fuel.pos).mono (fun y => ⟨y.1.1,?_⟩),t⟩
  exact square_press (wipe_square j (by simpa using y.1.2.2))
    (wipe_clean y.1.2.1 s).1 y.2

end Wax

/-! ## The oscillator channels: center, density, and tempo

Here we can use unstructured storage plus a simple clip.
-/

abbrev Rack (F : Type) := Triple F → F

def writeFee (w : ℝ) := 10^10*w

section
variable {F : Type} [Field F]

def shutter (st : F → F) (t x : F) : F :=
  st ((t^300)⁻¹ * x)

def clip (st : F → F) (t l h x : F) : F :=
  1 + shutter st t (x-l) * shutter st t (h-x) * (x-1)

def above (st : F → F) (t l x : F) : F :=
  clip st t l (x+1) x
end

structure Amp where
  center : Rack ℝ
  density : Rack ℝ
  ζ : Rack ℝ
  φ : Rack ℝ
  rad : Rack ℝ

structure Amp.Ready (e : ℝ) (a : Amp) : Prop where
  center : Wax.Ready e a.center
  density : Wax.Ready e a.density
  ζ : Wax.Ready e a.ζ
  φ : Wax.Ready e a.φ
  rad : Wax.Ready e a.rad

namespace Amp
variable (a : Amp)
local notation "st" => Real.smoothTransition

def tape (t scale : ℝ) : Tape where
  center j :=
    clip st t (-((t^20)⁻¹)) ((t^20)⁻¹) (a.center (triple j 0 0))
  density x :=
    clip st t (t^20) ((t^20)⁻¹) (a.density (triple x.1 x.2 0))
  e := (t^20)⁻¹
  scale := scale

def tempo (t : ℝ) (x : ℝ × ℝ × ℝ) : Triple ℝ :=
  let v := triple x.1 x.2.1 x.2.2
  triple (a.ζ v) (clip st t (t^2) ((t^2)⁻¹) (a.φ v)) (above st t (t^221) (a.rad v))

end Amp

variable [Zoom]
open Rotor Wax

def Fine (w : ℝ) (scale : Hy ℝ) : Prop :=
  ∃ (t : K) (d : ℝ), Reads t scale ∧ ExactPrice d t ∧ 0 < d ∧ w ≤ d

structure Temper {s : Rig K} {w} (h : s.Clean w) (r : Hy (Rig ℝ)) (a : Hy Amp)
    (g : Rotor) (m : K × D → C) : Prop where
  engine ⦃scale : Hy ℝ⦄ : Fine (writeFee w) scale →
    Engine g ((s.t^20)⁻¹) (writeFee w) (a.tape r.t scale) s r.q
  tempo : Models m (a.tempo r.t)
  fair (x) : FairZ (writeFee w) x m
  play (x) : Cipher.Play h.bd (m x)

structure Knobs where
  center : Rack K
  density : Rack K
  ζ : Rack K
  φ : Rack K
  rad : Rack K

structure Knobs.Play (w : ℝ) (a : Hy Amp) (k : Knobs) : Prop where
  center : Soft w k.center a.center
  density : Soft w k.density a.density
  ζ : Soft w k.ζ a.ζ
  φ : Soft w k.φ a.φ
  rad : Soft w k.rad a.rad

namespace Knobs
local notation "st" => K.smoothTransition

def rotor (a : Knobs) (t : K) : Rotor where
  center j :=
    clip st t (-((t^20)⁻¹)) ((t^20)⁻¹) (a.center (triple j 0 0))
  density x :=
    clip st t (t^20) ((t^20)⁻¹) (a.density (triple x.1 x.2 0))

def tempo (a : Knobs) (t : K) (x : K × D) : C :=
  let v := triple x.1 x.2.1 x.2.2
  triple (a.ζ v) (clip st t (t^2) ((t^2)⁻¹) (a.φ v)) (above st t (t^221) (a.rad v))

variable {s : Rig K}

section
open ZoomCalc.K.smoothTransition
variable (b : s.Bounds)
include b

theorem shut {x : K} (p : x ≤ 0) : shutter st s.t x = 0 :=
  zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
    (inv_pos.mpr (pow_pos b.t_pos _)).le p)

theorem open_shutter {x : K} (p : s.t^300 ≤ x) : shutter st s.t x = 1 :=
  one_of_one_le ((le_inv_mul_iff₀ (pow_pos b.t_pos _)).mpr (by simpa))

theorem clear {x l h} (m : s.t^300 ≤ x-l) (n : s.t^300 ≤ h-x) :
    clip st s.t l h x = x := by
  rw [clip,open_shutter b m,open_shutter b n]; ring

theorem clip_low {x l h} (m : l ≤ 1) : l ≤ clip st s.t l h x := by
  unfold clip
  rcases le_total x l with n|n
  · simpa [shut b (sub_nonpos.mpr n)]
  let q := shutter st s.t (x-l) * shutter st s.t (h-x)
  have p : 0 ≤ q := mul_nonneg (nonneg _) (nonneg _)
  have t : q ≤ 1 := (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)
  change l ≤ 1 + q * (x-1)
  linear_combination q * n + (1-q) * m

theorem clip_high {x l h} (m : 1 ≤ h) : clip st s.t l h x ≤ h := by
  unfold clip
  rcases le_total h x with n|n
  · simpa [shut b (sub_nonpos.mpr n)]
  let q := shutter st s.t (x-l) * shutter st s.t (h-x)
  have p : 0 ≤ q := mul_nonneg (nonneg _) (nonneg _)
  have t : q ≤ 1 := (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)
  change 1 + q * (x-1) ≤ h
  linear_combination q * n + (1-q) * m

theorem tpow (n : ℕ) : s.t^n ≤ 1 := pow_le_one₀ b.t_pos.le (by linarith [b.small])
theorem ipow (n : ℕ) : 1 ≤ (s.t^n)⁻¹ := (one_le_inv₀ (pow_pos b.t_pos _)).mpr (tpow b n)

theorem play (k : Knobs) (x) : Cipher.Play b (k.tempo s.t x) := by
  have lo : s.t^2 ≤ k.tempo s.t x 1 := clip_low b (tpow b 2)
  constructor
  · rw [zpow_ofNat]; exact lo
  · change |_| ≤ _
    rw [abs_of_nonneg ((sq_nonneg _).trans lo),zpow_neg,zpow_ofNat]
    exact clip_high b (ipow b 2)
  · rw [zpow_ofNat]
    exact clip_low b (tpow b _)

end

end Knobs

section
variable {A : Type} [Sub A] [Prices A] [Arcs A] {x : A} {w : ℝ}

omit [Fintype ι] in
theorem Moves.pi {B : Type} [AddCommGroup B] [Prices B] [Arcs B] {f : A → ι → B}
    (p : 0 ≤ w) (h : ∀ i, Moves w x (fun y => f y i)) :
    Moves w x f :=
  FairZ.pi p h

theorem Moves.trio {a b c : A → K} (h : Moves w x a) (j : Moves w x b) (k : Moves w x c) :
    Moves w x (fun y => triple (a y) (b y) (c y)) := by
  refine .pi h.nonneg (fun i => ?_)
  fin_cases i
  · exact h
  · exact j
  · exact k

end

omit [Zoom] in
theorem write_le {w} (l : 0 ≤ w) : w ≤ writeFee w := by unfold writeFee; rarith [l]

namespace Rig.Clean
variable {s : Rig K} {w} (h : s.Clean w)
include h

theorem mono {v} (l : w ≤ v) : s.Clean v :=
  ⟨h.bd,h.nonneg.trans l,h.low.mono l,h.edge.mono (neg_le_neg l)⟩

theorem price_q : Price (-w) s.q :=
  h.low.inv.of_abs_le (by rw [abs_of_pos h.bd.q_pos]; exact h.bd.q.2.trans (le_abs_self _))

theorem low_q : Low w s.q :=
  h.low.of_abs_le (by rw [abs_of_pos h.bd.t_pos]; exact h.bd.q.1.trans (le_abs_self _))

end Rig.Clean

theorem Wax.Soft.models {w} {f : (ι → K) → K} {a : Hy ((ι → ℝ) → ℝ)}
    (h : Wax.Soft w f a) : Models f a :=
  fun x _ _ l => (h.draws x).reads l

namespace Knobs
local notation "st" => K.smoothTransition

variable {s : Rig K} {w} (h : s.Clean w)

section
variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A]
    {x : A} {l u f : A → K}

include h

theorem inverseFair (n : ℕ) (j : (n:ℝ) ≤ 300) :
    FairZ (300*w) x (fun _ => (s.t^n)⁻¹) :=
  .const (by rarith [h.nonneg])
    ((h.low.pow n).inv.mono (neg_le_neg (mul_le_mul_of_nonneg_right j h.nonneg)))

theorem tFair (n : ℕ) : FairZ (300*w) x (fun _ => s.t^n) :=
  .const (by rarith [h.nonneg]) ((h.price_t.pow n).mono (by rarith [h.nonneg]))

variable [Module K A] [Cart A] [ArcTheory] [ElemTheory]

theorem clipFair (a : FairZ (300*w) x l) (b : FairZ (300*w) x u)
    (c : FairZ w x f) :
    FairZ (writeFee w) x (fun y => clip st s.t (l y) (u y) (f y)) := by
  have z := inverseFair (x := x) h 300 (by norm_num)
  exact (FairZ.one.plus (((z.mul (c.minus a)).smoothTransition.mul
    (z.mul (b.minus c)).smoothTransition).mul (c.minus .one))).mono
      (by unfold writeFee; rarith [h.nonneg])

end

variable {r : Hy (Rig ℝ)} {a : Hy Amp} {k : Knobs}
variable [ArcTheory] [ElemTheory]

theorem temper (j : s.Link r) (m : Play w a k) : Temper h r a (k.rotor s.t) (k.tempo s.t) where
  engine := by
    intro scale v
    let g := k.rotor s.t
    have z := h.bd.t_pos
    have cm : Models g.center (a.tape r.t scale).center := by
      unfold g rotor Amp.tape
      dsimp only
      unfold clip shutter
      zread [j.t,m.center.models,@tripleRead] <;> positivity
    have dm : Models g.density (a.tape r.t scale).density := by
      unfold g rotor Amp.tape
      dsimp only
      unfold clip shutter
      zread [j.t,m.density.models,@tripleRead] <;> positivity
    have cf x : FairZ (writeFee w) x g.center := by
      refine clipFair h (inverseFair h 20 (by norm_num)).neg
        (inverseFair h 20 (by norm_num)) ?_
      simpa using ((Moves.id (x := x) le_rfl).trio (.const 0 le_rfl)
        (.const 0 le_rfl)).thenFair (m.center.fair _)
    have df x : FairZ (writeFee w) x g.density := by
      refine clipFair h (tFair h _) (inverseFair h 20 (by norm_num)) ?_
      have i := Moves.id (x := x) le_rfl
      simpa using (i.fst.trio i.snd (.const 0 le_rfl)).thenFair (m.density.fair _)
    have ip := ipow h.bd 20
    have u := h.mono (write_le h.nonneg)
    have o : Rotor.Ok g ((s.t^20)⁻¹) (writeFee w) :=
      ⟨⟨⟨_,cm⟩, fun x _ => (cf x).hol,fun x _ => (cf x).price⟩,
       ⟨⟨_,dm⟩, fun x _ => (df x).hol,fun x _ => (df x).price⟩,
       fun _ => abs_le.mpr ⟨clip_low h.bd (by linarith),clip_high h.bd ip⟩,
       fun _ => by rw [inv_inv]; exact ⟨clip_low h.bd (tpow h.bd _),clip_high h.bd ip⟩⟩
    exact ⟨⟨o,ip,u.nonneg,
      (h.low.pow 20).inv.mono (by unfold writeFee; push_cast; rarith [h.nonneg]),
      cm,dm,
      (j.t.pow 20).inv (by positivity),v⟩,h.bd.q_pos,u.price_q,u.low_q,j.q⟩
  tempo := by
    have z := h.bd.t_pos
    unfold tempo Amp.tempo above clip shutter
    zread [@tripleRead,j.t,m.ζ.models,m.φ.models,m.rad.models] <;> positivity
  fair x := by
    have i := Moves.id (x := x) le_rfl
    have u := i.fst.trio i.snd.fst i.snd.snd
    refine FairZ.pi' (fun l => ?_)
    fin_cases l
    · exact (u.thenFair (m.ζ.fair _)).mono (by simpa using write_le h.nonneg)
    · exact clipFair h (tFair h _) (inverseFair h _ (by norm_num))
        ((u.thenFair (m.φ.fair _)).mono (by rarith))
    · have v := u.thenFair (m.rad.fair _)
      exact clipFair h (tFair h _) ((v.plus .one).mono (by rarith [h.nonneg]))
        (v.mono (by rarith))
  play := play h.bd _

variable [TransferTheory] [FilterTheory]

theorem recall (j : s.Link r) {e : Hy ℝ} (b : Fuel w e) (v : Ev (a.Ready e)) :
    ∃ g m, Temper h r a g m := by
  obtain ⟨_,c⟩ := Wax.recall b (v.mono fun l => l.center)
  obtain ⟨_,d⟩ := Wax.recall b (v.mono fun l => l.density)
  obtain ⟨_,z⟩ := Wax.recall b (v.mono fun l => l.ζ)
  obtain ⟨_,p⟩ := Wax.recall b (v.mono fun l => l.φ)
  obtain ⟨_,t⟩ := Wax.recall b (v.mono fun l => l.rad)
  exact ⟨_,_,temper (k := ⟨_,_,_,_,_⟩) h j ⟨c,d,z,p,t⟩⟩

end Knobs

namespace Knobs

def tune (g : Sheet) : Knobs where
  center x := g.rotor.center (x 0)
  density x := g.rotor.density (x 0, x 1)
  ζ x := g.tempo (x 0,x 1,x 2) 0
  φ x := g.tempo (x 0,x 1,x 2) 1
  rad x := g.tempo (x 0,x 1,x 2) 2

variable {s : Rig K} {g : Sheet} {p w : ℝ}

section
variable (b : s.Bounds) (o : g.Stored s p)
include b

theorem margin (m n : ℤ) (l : m < n) (u : m < 300) :
    s.t^300 ≤ s.t^m - s.t^n := by
  have h (i : ℤ) (j : m < i) : 2 * s.t^i ≤ s.t^m := calc
    _ ≤ 2 * s.t^(m+1) := by
      exact mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right_of_le_one₀ b.t_pos b.tiny.le (by omega)) (by norm_num)
    _ = (2*s.t)*s.t^m := by rw [zpow_add₀ b.t_pos.ne',zpow_one]; ring
    _ ≤ _ := mul_le_of_le_one_left (zpow_nonneg b.t_pos.le _) (by linarith [b.small])
  have a := h 300 u
  rw [zpow_ofNat] at a
  linarith [h n l]

include o

theorem tuned_rotor : (tune g).rotor s.t = g.rotor := by
  have u := margin b (-20) (-18) (by decide) (by decide)
  have l := margin b 18 20 (by decide) (by decide)
  rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat] at u
  rw [zpow_ofNat,zpow_ofNat] at l
  unfold tune rotor
  simp only [triple_0,triple_1]
  conv_rhs => change Rotor.mk g.rotor.center g.rotor.density
  congr 1
  · funext x; apply clear b <;> linarith [(abs_le.mp (o.rotor.center_le x))]
  · funext x
    have k := o.rotor.density_le x
    rw [inv_inv] at k
    apply clear b <;> linarith

theorem tuned_tempo : (tune g).tempo s.t = g.tempo := by
  funext x i
  fin_cases i
  · rfl
  · have u := margin b (-2) (-1) (by decide) (by decide)
    have l := margin b 1 2 (by decide) (by decide)
    rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_one] at u
    rw [zpow_one,zpow_ofNat] at l
    exact clear b (l.trans (sub_le_sub_right (o.φ_bounds x).1 _))
      (u.trans (sub_le_sub_left (o.φ_bounds x).2 _))
  · have l := margin b 220 221 (by decide) (by decide)
    rw [zpow_ofNat,zpow_ofNat] at l
    exact clear b (l.trans (sub_le_sub_right (o.turn_lower x) _))
      (by rw [add_sub_cancel_left]; exact tpow b _)

end

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem store {e : Hy ℝ} {r : Hy (Rig ℝ)} (h : s.Clean w) (j : s.Link r)
    (o : g.Stored s p) (l : p < w) (b : Fresh w e) :
    ∃ a : Hy Amp, Ev (a.Ready e) ∧ Temper h r a g.rotor g.tempo := by
  have c : Written (tune g).center univ p :=
    ⟨o.rotor.center.lifts.comp (by zread) (mapsTo_univ ..),
     fun x _ => (o.rotor.center.hol (x 0) trivial).comp (Hol.id.apply 0)
       (fun _ u => mem_disc.mpr ((mem_disc.mp u).apply 0)),
     fun _ _ => o.rotor.center.paid _ trivial⟩
  have d : Written (tune g).density univ p :=
    ⟨o.rotor.density.lifts.comp (by zread) (mapsTo_univ ..),
     fun x _ => (o.rotor.density.hol (x 0,x 1) trivial).comp
       ((Hol.id.apply 0).pair (Hol.id.apply 1))
       (fun _ u => mem_disc.mpr (((mem_disc.mp u).apply 0).pair ((mem_disc.mp u).apply 1))),
     fun _ _ => o.rotor.density.paid _ trivial⟩
  have t i : Written (fun x : C => g.tempo (x 0,x 1,x 2) i) univ p :=
    ⟨(o.tempo.lifts.comp (by zread) (mapsTo_univ ..)).apply i,
     fun x _ => ((o.tempo.hol (x 0,x 1,x 2) trivial).comp
       ((Hol.id.apply 0).pair ((Hol.id.apply 1).pair (Hol.id.apply 2)))
       (fun _ u =>
         let m := (mem_disc.mp u).apply
         mem_disc.mpr ((m 0).pair ((m 1).pair (m 2))))).apply i,
     fun _ _ => o.tempo.paid _ trivial i⟩
  obtain ⟨x,u,c⟩ := write b l c
  obtain ⟨y,v,d⟩ := write b l d
  obtain ⟨z,k,t₀⟩ := write b l (t 0)
  obtain ⟨q,m,t₁⟩ := write b l (t 1)
  obtain ⟨a,n,t₂⟩ := write b l (t 2)
  refine ⟨⟨x,y,z,q,a⟩,(u.and (v.and (k.and (m.and n)))).mono
    (fun ⟨u,v,k,m,n⟩ => ⟨u,v,k,m,n⟩),?_⟩
  rw [← tuned_rotor h.bd o,← tuned_tempo h.bd o]
  exact temper h j ⟨c,d,t₀,t₁,t₂⟩

end Knobs
end

/-!
# Cylinder payload: addressing

Address format makes conic symmetry, periodicity and bounded mix support
robust across renewals.
-/

set_option linter.unusedSectionVars false

open ZoomCalc Ultra Set
open Wax

abbrev Cells := Bool × Fin 3
abbrev Address (F : Type) := Cells → F

/-- Cells for phases. -/
def day : Set Cells := {i | i.1}

namespace Rig
section
variable {F : Type} [Field F]
variable (s : Rig F)

/-- Address, mix=true keeps all phases, mix=false disables the last. -/
def addr (circ : F) (mix : Bool) (z : DeckPt F) : Address F
| (true,i) => if mix || i != 2 then s.angles z i / circ else 0
| (false,i) => triple (s.t^60 * pos z) (j z / s.edge) (s.τ * s.k z / s.edge) i

def unpack (circ : F) (x : Address F) : DeckPt F :=
  let φ := s.L * (circ * x (true,1))
  let ζ := circ * x (true,0) - φ
  let t := (circ * x (true,2) - s.r * ζ - s.v * φ) / s.u
  (basept t ζ φ (x (false,0) / s.t^60),
   triple 1 (s.edge * x (false,1)) (s.q * ((s.edge * x (false,2)) / s.τ)))
end

variable [Zoom] {s : Rig K}

theorem addr_zoom {r} (l : r ≠ 0) (mix) (z) :
    s.addr circle mix (Plate.zoom r z) = s.addr circle mix z := by
  apply funext
  rintro ⟨_|_,i⟩
  · rw [addr,addr,pos_zoom,j_zoom l,k_zoom _ l]
  · rfl

theorem addr_time (t z) :
    s.addr circle false (move t 0 0 z) = s.addr circle false z := by
  apply funext
  rintro ⟨_|_,i⟩
  · simp [addr,pos,move]; rfl
  · fin_cases i <;> simp [addr,angles,move]

def shift (a : C) : Address K
| (true,i) => a i
| (false,_) => 0

def phase (mix : Bool) (a : C) : C :=
  fun i => if mix || i != 2 then a i else 0

theorem unpack_shift (x) (a : C) :
    s.unpack circle (x + shift a) = s.act a (s.unpack circle x) := by
  simp [unpack,act,translate,move,shift]
  funext i
  fin_cases i <;> simp <;> ring

namespace Bounds
variable (h : s.Bounds)
include h

theorem angles_translate (a z) :
    s.angles (s.translate a z) = s.angles z + a := by
  have := h.L_ne
  have := h.u_pos
  funext i
  fin_cases i <;> simp [translate,angles,move] <;> field_simp <;> ring

theorem addr_act (mix a z) :
    s.addr circle mix (s.act a z) = s.addr circle mix z + shift (phase mix a) := by
  apply funext
  rintro ⟨_|_,i⟩
  · simp [addr,act,translate,shift,pos,move]; rfl
  · simp only [addr,act,h.angles_translate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,phase,shift]
    rw [add_div, mul_div_cancel_left₀ _ circle_ne]
    split <;> simp

theorem table_addr (a mix z) :
    s.Table a z ↔ ∀ i, |s.addr circle mix z (false,i)| ≤ a := by
  simp [Fin.forall_fin_succ, Table,addr,abs_div,abs_of_pos h.edge_pos,
    div_le_iff₀ h.edge_pos]

theorem addr_unpack (x) : s.addr circle true (s.unpack circle x) = x := by
  have := h.L_ne
  have := h.u_pos
  have := h.edge_pos
  have := h.q_pos
  have := h.t_pos
  have := circle_ne
  apply funext
  rintro ⟨_|_,i⟩ <;> fin_cases i <;>
    simp [addr,pos,j,J,P,b,k,τ,unpack,angles] <;> field_simp
  ring

theorem unpack_addr (z) (l : 0 < P z) :
    Plate.zoom (P z) (s.unpack circle (s.addr circle true z)) = z := by
  have := h.L_ne
  have := h.u_pos
  have := h.edge_pos
  have := h.q_pos
  have := h.t_pos
  have := circle_ne
  unfold P at l
  ext i <;> fin_cases i <;>
    simp [addr,pos,j,J,P,b,k,τ,unpack,angles,Plate.zoom] <;> field_simp <;> ring

end Bounds
end Rig

abbrev Leaf (F : Type) := Address F → F

def Rig.view (s : Rig ℝ) (mix : Bool) (a : Leaf ℝ) (z : DeckPt ℝ) :=
  P z * a (s.addr Score.circle mix z)

variable [Zoom]

def leaf (s : Rig K) (F : E → K) : Leaf K :=
  fun x => F (s.unpack circle x)

def View (s : Rig K) (mix : Bool) (f : Leaf K) (F : E → K) : Prop :=
  ∀ z, 0 < P z → F z = P z * f (s.addr circle mix z)

structure Glyph (s : Rig K) (mix : Bool) (w : ℝ) (F : E → K) (a : Hy (Leaf ℝ)) : Prop where
  spec : ∃ f, Soft w f a ∧ Pattern day mix (7/4) f ∧ View s mix f F

namespace Rig.Bounds
variable {s : Rig K} (h : s.Bounds) {F : E → K}
include h

theorem view {mix} (u : Conic F) (m : mix = false → Autonomous F) :
    View s mix (leaf s F) F := by
  intro z k
  have e : F z = P z * leaf s F (s.addr circle true z) :=
    (congrArg F (h.unpack_addr z k)).symm.trans (u (show (0:K) < 1 from zero_lt_one) k)
  cases mix
  · rw [e]
    let x := s.unpack circle (s.addr circle true z)
    let y := s.unpack circle (s.addr circle false z)
    have j : move (y.1 0 - x.1 0) 0 0 x = y := by
      ext i <;> fin_cases i <;> simp [move] <;> rfl
    congr 1
    exact ((congrArg F j).symm.trans (m rfl (z := x) zero_lt_one _)).symm
  · exact e

theorem pattern {mix} (d : Deck s F)
    (m : mix = true → ∀ z, 0 < P z → F z ≠ 0 → s.Table 1 z) :
    Pattern day mix 1 (leaf s F) := by
  constructor
  · rintro ⟨_|_,i⟩ k x n hn
    · cases k
    have j : shift (Pi.single i n) = Pi.single (true,i) n := by
      apply funext
      rintro ⟨_|_,j⟩ <;> simp [shift, Pi.single_apply]
    rw [← j,leaf,leaf,unpack_shift]
    refine d zero_lt_one ?_
    rw [cartInt_pi]
    intro j
    rw [cartInt_k]
    rw [Pi.single_apply]
    split
    · exact hn
    · exact .zero
  · rintro hm ⟨_|_,i⟩ k x t
    · by_contra j
      have v := (h.table_addr 1 true _).mp (m hm _ zero_lt_one j) i
      rw [h.addr_unpack] at v
      exact t.not_ge v
    · exact (k rfl).elim

end Rig.Bounds

namespace Glyph
variable {s : Rig K} {w : ℝ} {mix : Bool} {F : E → K} {a : Hy (Leaf ℝ)}

theorem conic (g : Glyph s mix w F a) : Conic F := by
  obtain ⟨_,_,_,v⟩ := g.spec
  intro z r k l
  rw [v z k,v (Plate.zoom r z) (mul_pos l k),Rig.addr_zoom l.ne',P_zoom,mul_assoc]

theorem deck (g : Glyph s mix w F a) (h : s.Bounds) : Deck s F := by
  obtain ⟨f,_,m,v⟩ := g.spec
  intro z k n l
  rw [v _ k,v (s.act n z) k,h.addr_act]
  let b := Rig.phase mix n
  have j (i) : IntK (b i) := by
    unfold b Rig.phase
    split
    · exact cartInt_k.mp (cartInt_pi.mp l i)
    · exact .zero
  let d (i : Fin 3) : Address K := Pi.single (true,i) (b i)
  have e : Rig.shift b = d 0 + d 1 + d 2 := by
    apply funext
    rintro ⟨_|_,i⟩ <;> fin_cases i <;> simp [Rig.shift,d]
  have t (i x) : f (x + d i) = f x := m.1 _ rfl x _ (j i)
  rw [e,← add_assoc,← add_assoc,t,t,t]
  rfl

theorem autonomous (g : Glyph s false w F a) : Autonomous F := by
  obtain ⟨_,_,_,v⟩ := g.spec
  intro z k t
  rw [v z k,v (move ..) k,Rig.addr_time]
  rfl

theorem blank (g : Glyph s true w F a) {z} (k : 0 < P z)
    {i} (j : 7/4 < |s.addr circle true z (false,i)|) : F z = 0 := by
  obtain ⟨_,_,m,v⟩ := g.spec
  rw [v _ k,m.2 rfl _ (by simp [day]) _ j,mul_zero]

end Glyph

/-! ### Address transformation calculus -/

namespace Moves
variable {A : Type} [Sub A] [Prices A] [Arcs A] {x : A}
variable {p q : ℝ} {f : A → K} {c : K}

theorem times (m : Moves p x f) (h : Price (-q) c) (n : 0 ≤ q) :
    Moves (q+p) x (fun y => c * f y) := by
  unfold Moves
  simpa only [mul_sub] using (FairZ.const n h).mul m.fairDelta

theorem divide (m : Moves p x f) (h : Low q c) (n : 0 ≤ q) :
    Moves (q+p) x (fun y => f y / c) := by
  simpa only [div_eq_inv_mul] using m.times h.inv n

end Moves

theorem low_circle : Low 0 circle := by
  refine (ExactPrice.one (A := K)).low.of_abs_le ?_
  rw [abs_one]
  apply Reads.le .one (.abs Cipher.circleRead)
  exact .of_forall (by unfold Score.circle; exact le_trans (by linarith [Real.two_le_pi]) (le_abs_self _))

namespace Rig.Clean
variable {s : Rig K} {w : ℝ} (h : s.Clean w)
include h

theorem price_u : Price (-w) s.u :=
  h.low.inv.of_abs_le (by rw [abs_of_pos h.bd.u_pos]; exact h.bd.u.2.trans (le_abs_self _))

theorem low_u : Low w s.u :=
  h.low.of_abs_le (by rw [abs_of_pos h.bd.t_pos]; exact h.bd.u.1.trans (le_abs_self _))

theorem price_r : Price (-w) s.r :=
  h.low.inv.of_abs_le (h.bd.r.trans (le_abs_self _))

theorem price_v : Price (-w) s.v :=
  h.low.inv.of_abs_le (h.bd.v.trans (le_abs_self _))

theorem low_edge : Low 0 s.edge :=
  ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact ((one_le_inv₀ h.bd.t_pos).mpr h.bd.tiny.le).trans
      (h.bd.edge.trans (le_abs_self _)))

theorem angles_moves (z) : Moves w z s.angles := by
  have a := (Moves.id (x := z) le_rfl).fst
  apply Moves.trio
  · exact ((a.eval 1).add (a.eval 2)).mono h.nonneg
  · exact ((a.eval 2).divide h.low_L le_rfl).mono (by rarith [h.nonneg])
  · exact ((((a.eval 0).times h.price_u h.nonneg).add ((a.eval 1).times h.price_r h.nonneg)).add
      ((a.eval 2).times h.price_v h.nonneg)).mono (by rarith)

theorem addr_moves [ArcTheory] (mix) {z} (u : Zone w z) :
    Moves (10^4*w) z (s.addr circle mix) := by
  apply Moves.pi (by rarith [h.nonneg])
  rintro ⟨_|_,i⟩
  · have t (n : ℕ) : FairZ 0 z (fun _ => s.t^n) :=
      .const le_rfl ((h.price_t.pow n).mono (by simp))
    have q : FairZ w z (fun _ => s.q) := .const h.nonneg h.price_q
    have e : FairZ w z (fun _ => s.edge) := .const h.nonneg h.edge
    have p := u.momFair
    have j := (p.apply 1).div (p.apply 0) u.low
    have k := (p.apply 2).div (q.mul (p.apply 0)) (h.low_q.mul u.low)
    fin_cases i
    · exact ((t 60).mul u.posFair).moves.mono (by rarith [h.nonneg])
    · exact (j.div e h.low_edge).moves.mono (by rarith [h.nonneg])
    · exact (((t 100).mul k).div e h.low_edge).moves.mono (by rarith [h.nonneg])
  · simp only [addr]
    split
    · exact (((h.angles_moves z).eval i).divide low_circle le_rfl).mono (by rarith [h.nonneg])
    · exact .const _ (by rarith [h.nonneg])

theorem unpack_moves (x) : Moves (10^4*w) x (s.unpack circle) := by
  have a := Moves.id (x := x) le_rfl
  have b (i) := a.eval (false,i)
  have d (i) := (a.eval (true,i)).times (circle_price.mono (neg_le_self le_rfl)) le_rfl
  have n := h.nonneg
  have φ := (d 1).times h.price_L (by rarith [n])
  have ζ := ((d 0).mono (by rarith [n])).sub φ
  have st := ((((d 2).mono (by rarith [n])).sub (ζ.times h.price_r n)).sub
    (φ.times h.price_v n)).divide h.low_u n
  apply Moves.pair
  · apply Moves.pi (by rarith [n])
    intro i
    fin_cases i
    · exact st.mono (by rarith [n])
    · exact ζ.mono (by rarith [n])
    · exact φ.mono (by rarith [n])
    · exact ((b 0).divide (h.low_t_pow 60) (by positivity)).mono (by push_cast; rarith [n])
  · exact Moves.trio (.const 1 (by rarith [n]))
      (((b 1).times h.edge n).mono (by rarith [n]))
      (((((b 2).times h.edge n).divide (h.low_t_pow 100) (by positivity)).times h.price_q n).mono
        (by push_cast; rarith [n]))

end Rig.Clean

namespace Rig.Link
variable {s : Rig K} {r : Hy (Rig ℝ)} (j : s.Link r)
include j

theorem unpack_read (h : s.Bounds) {x} {y : Hy (Address ℝ)} (m : Reads x y) :
    Reads (s.unpack circle x) (r.unpack Score.circle y) := by
  unfold unpack τ basept triple
  zread [m,j.t,j.L,j.u,j.slope,j.v,j.edge,j.q,Cipher.circleRead]
  · exact h.u_pos.ne'
  · exact pow_ne_zero _ h.t_pos.ne'
  · exact pow_ne_zero _ h.t_pos.ne'

theorem addr_draws (h : s.Bounds) (mix) {z} (k : 0 < P z) :
    DrawsAt (s.addr circle mix) (r.addr Score.circle mix) z := by
  have a := DrawsAt.id (a := z)
  apply DrawsAt.pi
  rintro ⟨_|_,i⟩
  · have p := a.snd.apply 0
    have e := DrawsAt.const (a := z) j.edge
    fin_cases i
    · exact (DrawsAt.const (j.t.pow 60)).mul (a.fst.apply 3)
    · exact ((a.snd.apply 1).div p k.ne').div e h.edge_pos.ne'
    · have v := (a.snd.apply 2).div ((DrawsAt.const j.q).mul p) (mul_pos h.q_pos k).ne'
      exact ((DrawsAt.const (j.t.pow 100)).mul v).div e h.edge_pos.ne'
  · simp only [addr]
    split
    · refine DrawsAt.div ?_ (.const Cipher.circleRead) circle_ne
      fin_cases i
      · exact (a.fst.apply 1).add (a.fst.apply 2)
      · exact (a.fst.apply 2).div (.const j.L) h.L_ne
      · exact (((DrawsAt.const j.u).mul (a.fst.apply 0)).add
          ((DrawsAt.const j.slope).mul (a.fst.apply 1))).add
          ((DrawsAt.const j.v).mul (a.fst.apply 2))
    · exact .zero

end Rig.Link

variable [ArcTheory]

namespace Glyph
variable {s : Rig K} {w : ℝ} {mix : Bool} {F : E → K} {a : Hy (Leaf ℝ)}
variable {r : Hy (Rig ℝ)}

theorem draws (g : Glyph s mix w F a) (h : s.Bounds) (j : s.Link r)
    {z} (k : 0 < P z) : DrawsAt F (r.view mix a) z := by
  obtain ⟨_,d,_,v⟩ := g.spec
  exact ((DrawsAt.id.snd.apply 0).mul ((d.draws _).comp (j.addr_draws h mix k))).congr
    ((Cipher.near_P k).mono v)

theorem song (g : Glyph s mix w F a) (h : s.Clean w) (j : s.Link r) :
    Song s (writeFee w) (10^20) F (r.view mix a) where
  conic := g.conic
  deck := g.deck h.bd
  read := by intro z y m k; exact (g.draws h.bd j k).reads m
  fair := by
    obtain ⟨_,d,_,v⟩ := g.spec
    intro z p m u k
    have l := (write_le h.nonneg).trans m
    have q := (u.momFair.apply 0).mul (((h.mono l).addr_moves mix u).thenFair (d.fair _))
    apply (q.mono (by rarith [l,h.nonneg])).congr
    intro y n
    exact (v y (u.discPos k (disc_anti (by rarith [l,h.nonneg]) n))).symm

variable {p : ℝ}

theorem leaf_write (h : s.Clean p) (j : s.Link r) (m : Save s F p) :
    Written (leaf s F) univ (writeFee p) := by
  have g (x) : s.unpack circle x ∈ strip := ⟨zero_lt_one,.one⟩
  constructor
  · refine m.data.lifts.comp ?_ (fun x _ => g x)
    exact ⟨r.unpack Score.circle, fun _ _ _ l => j.unpack_read h.bd l⟩
  · intro x _
    have d := h.unpack_moves x
    refine (m.data.hol _ (g x)).comp
      (d.hol.mono (disc_anti (by unfold writeFee; rarith [h.nonneg]))) ?_
    exact (d.mapsTo (by rarith [h.nonneg])).mono_left
      (disc_anti (by unfold writeFee; rarith [h.nonneg]))
  · exact fun _ _ => (m.data.paid _ (g _)).mono (neg_le_neg (write_le h.nonneg))

variable [FilterTheory] [TransferTheory] {e : Hy ℝ}

theorem recall (s : Rig K) (b : Fuel w e) (j : Ev (File day mix e a)) :
    ∃ F, Glyph s mix w F a := by
  obtain ⟨f,m⟩ := Wax.recall b (j.mono fun h => h.1)
  exact ⟨_,⟨f,m,m.pattern j, fun _ _ => rfl⟩⟩

theorem store (h : s.Clean p) (j : s.Link r) (m : Save s F p)
    (t : mix = true → ∀ z, 0 < P z → F z ≠ 0 → s.Table 1 z)
    (u : mix = false → Autonomous F)
    (b : Fresh w e) (l : writeFee p < w) :
    ∃ a : Hy (Leaf ℝ), Ev (File day mix e a) ∧ Glyph s mix w F a := by
  obtain ⟨a,v,n⟩ := file_store b l (leaf_write h j m) (h.bd.pattern m.deck t)
  exact ⟨a,v,⟨_,n,n.pattern v,h.bd.view m.conic u⟩⟩

end Glyph

/-! ### Checking the two mix columns

The raw test is on the compact unit address patch (with a margin).
An open test there ensures it gets written successfully; on recall,
deck periodicity extends it to the entire cylinder. -/

def east (F : E → K) (i : Fin 3) (z : E) := Plate.dx F z i

def strand (F : DeckPt ℝ → ℝ) : Strand where
  dx z i := fderiv ℝ F z (Pi.single i.succ 1,0)
  dp z i := fderiv ℝ F z (0,Pi.single i 1)
  dt z := fderiv ℝ F z (Pi.single 0 1,0)

def strandX (F : DeckPt ℝ → ℝ) (i : Fin 3) (z) := (strand F).dx z i

def Light (s : Rig ℝ) (a : Leaf ℝ) : Prop :=
  ∀ i x v, (∀ j, |x j| ≤ 4) → (∀ j, |v j| ≤ 1) →
    let z := s.unpack Score.circle x
    let G := strandX (s.view true a) i
    |G z| ≤ 1/100 ∧ |fderiv ℝ G z (0,v)| ≤ 1/100

namespace Glyph
variable [GenericTheory] [TransferTheory]
variable {s : Rig K} {w : ℝ} {F : E → K} {r : Hy (Rig ℝ)} {a : Hy (Leaf ℝ)}
variable (g : Glyph s true w F a) (h : s.Clean w) (l : s.Link r)

theorem draws_east (g : Glyph s true w F a) (h : s.Bounds) (l : s.Link r)
    {z} (k : 0 < P z) (i) :
    DrawsAt (east F i) (strandX (r.view true a) i) z :=
  (g.draws h l k).difZ ((singleRead _ .one).pair .zero)

theorem checkBirth (m : Small (1/10^9) F) {z} (k : P z = 1) {v : C}
    (u : ∀ j, |v j| ≤ 1) (i : Fin 3) :
    |east F i z| < 1/100 ∧ |difZ (east F i) z (0,v)| < 1/100 := by
  let d : E := (Pi.single i.succ 1,0)
  have hd : Cart.size d ≤ 1 := by
    apply Cart.size_le_iff.mpr
    refine ⟨zero_le_one,?_⟩
    rintro (⟨j,_⟩|⟨j,_⟩)
    · change |(Pi.single i.succ 1 : Fin 4 → K) j| ≤ (1 : K)
      rw [Pi.single_apply]
      split <;> simp
    · exact (by simp : |(0:K)| ≤ 1)
  have hv : Cart.size ((0,v) : E) ≤ 1 := by
    refine Cart.size_le_iff.mpr ⟨zero_le_one,?_⟩
    rintro (⟨j,_⟩|⟨j,_⟩)
    · exact (by simp : |(0:K)| ≤ 1)
    · exact u j
  constructor
  · exact (m z k 1 (by decide) (fun _ => d) (fun _ => hd)).trans_lt (by norm_num)
  · exact (m z k 2 le_rfl ![(0,v),d] (by intro i; fin_cases i; exact hv; exact hd)).trans_lt
      (by norm_num)

theorem cent : Reads (1/100 : K) (1/100) := by zread; norm_num

theorem allEv {ι : Type} [Finite ι] {P : Hy (ι → Prop)} (h : ∀ i, Ev (P i)) :
    Ev (∀ i, P i) :=
  (Filter.eventually_all (p := fun i j => @P j i)).mpr h

theorem reads_box {ι : Type} {x : Hy (ι → ℝ)} {c : ℝ}
    (h : Ev (∀ i, |x i| ≤ c)) : ∃ y : ι → K, Reads y x :=
  ⟨fun i => K.of (x i), fun i => ((Moderate.const c).of_bound
    (.of_abs_le (h.mono fun j => (j i).trans (le_abs_self _)))).reads⟩

theorem light (g : Glyph s true w F a) (h : s.Bounds) (l : s.Link r)
    (m : Small (1/10^9) F) : Ev (Light r a) := by
  refine allEv (fun i => ev_forall.mpr (fun x => ev_forall.mpr
    (fun u => ev_imp.mpr (fun hx => ev_imp.mpr (fun hu => ?_)))))
  obtain ⟨y,d⟩ := reads_box hx
  obtain ⟨v,e⟩ := reads_box hu
  have z := l.unpack_read h d
  have j := checkBirth m (z := s.unpack circle y) rfl
    (fun t => (e t).abs.le .one (hu.mono fun q => q t)) i
  have b := g.draws_east h l (z := s.unpack circle y) zero_lt_one i
  exact ev_and.mpr ⟨((b.reads z).abs.ev_lt cent j.1).mono le_of_lt,
    ((((b.difZ (.pair .zero e)).reads z).abs.ev_lt cent j.2)).mono le_of_lt⟩

def Tip (F : E → K) (z : E) : Prop :=
  ∀ i (v : C), (∀ j, |v j| < 1) →
    |east F i z| ≤ P z / 100 ∧ |difZ (east F i) z (0,v)| ≤ 1/100

include g h l

theorem tip_unpack (m : Ev (Light r a)) {x} (c : ∀ j, |x j| < 4) :
    Tip F (s.unpack circle x) := by
  intro i v b
  have t : Ev (∀ j, |rep x j| ≤ 4) := allEv fun j =>
    ((Reads.rep x j).abs.ev_lt (.ofNat 4) (c j)).mono le_of_lt
  have u : Ev (∀ j, |rep v j| ≤ 1) := allEv fun j =>
    ((Reads.rep v j).abs.ev_lt .one (b j)).mono le_of_lt
  have d := g.draws_east h.bd l (z := s.unpack circle x) zero_lt_one i
  have z := l.unpack_read h.bd (.rep x)
  constructor
  · exact (d.reads z).abs.le cent (((m.and t).and u).mono fun q => (q.1.1 i _ _ q.1.2 q.2).1)
  · exact ((d.difZ (.pair .zero (.rep v))).reads z).abs.le cent
      (((m.and t).and u).mono fun q => (q.1.1 i _ _ q.1.2 q.2).2)

theorem eastHol (i) (z) (k : 0 < P z) : HolAt (east F i) z :=
  ((g.song h l).hol k).holAt_difZ_const _

theorem tip_zoom {z} (k : 0 < P z) (t : Tip F z) {x} (p : 0 < x) : Tip F (Plate.zoom x z) := by
  intro i v b
  have m : Conic (east F i) := fun _ _ u q =>
    congrFun (g.conic.derive (fun _ => (g.song h l).hol) u q).1 i
  have j : difZ (east F i) (Plate.zoom x z) (0,v) = difZ (east F i) z (0,v) := by
    apply mul_left_cancel₀ p.ne'
    rw [← m.dzoom (g.eastHol h l i) k p, ← smul_eq_mul,
      ← (g.eastHol h l i (Plate.zoom x z) (mul_pos p k)).difZ_dir_smul]
    simp [Plate.zoom]
  rw [j,m k p,P_zoom,abs_mul,abs_of_pos p,mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (t i v b).1 p.le,(t i v b).2⟩

theorem tip_act {z} (k : 0 < P z) (t : Tip F z) {n} (m : CartInt n) : Tip F (s.act n z) := by
  intro i v b
  have d x (q : 0 < P x) : east F i (s.act n x) = east F i x :=
    congrFun ((g.deck h.bd).derive (fun _ => (g.song h l).hol) m q).1 i
  have j : difZ (east F i) (s.act n z) (0,v) = difZ (east F i) z (0,v) :=
    move_derive (g.eastHol h l i) _ _ _ d k _
  rw [d z k,j]
  exact t i v b

omit l in
theorem outer {z} (k : 0 < P z) (t : ¬ s.Table 2 z) :
    (∀ v, difZ F z v = 0) ∧ Tip F z := by
  rw [h.bd.table_addr _ true] at t
  push Not at t
  obtain ⟨j,d⟩ := t
  obtain ⟨p,b,u⟩ := Zone.exists_ge k.ne' w
  have a : HolAt _ _ := ⟨_,(((h.mono b).addr_moves true u).eval (false,j)).hol⟩
  have m : ∀ᶠ y in nhdsZ z, F y = 0 := by
    rcases lt_abs.mp d with d|d
    · filter_upwards [Cipher.near_lt (.const _) a d,Cipher.near_P k] with y v q
      exact g.blank q ((by norm_num : (7/4:K) < 2).trans (lt_abs.mpr (.inl v)))
    · filter_upwards [Cipher.near_lt (.const _) a.neg d,Cipher.near_P k] with y v q
      exact g.blank q ((by norm_num : (7/4:K) < 2).trans (lt_abs.mpr (.inr v)))
  have zero' (G : E → K) {x} (b : ∀ᶠ y in nhdsZ x, G y = 0) (v) : difZ G x v = 0 :=
    ((HasDifZ.const 0).congr (Filter.EventuallyEq.symm b)).difZ
  have e := zero' F m
  refine ⟨e,fun i v _ => ?_⟩
  have j' : ∀ᶠ y in nhdsZ z, east F i y = 0 :=
    (eventually_eventually_nhdsZ m).mono fun _ n => zero' F n _
  rw [show east F i z = 0 from e _,zero' _ j',abs_zero]
  exact ⟨by positivity, by norm_num⟩

theorem tip (m : Ev (Light r a)) {z} (k : 0 < P z) : Tip F z := by
  by_cases t : s.Table 2 z
  swap
  · exact (g.outer h k t).2
  let x := s.addr circle true z
  let n : C := fun i => (x (true,i)).floor
  have i : CartInt n := cartInt_pi.mpr (fun _ => cartInt_k.mpr (.floor _))
  have c : ∀ j, |(x - Rig.shift n) j| < 4 := by
    rintro ⟨_|_,j⟩
    · simp only [Pi.sub_apply,Rig.shift,sub_zero]
      exact ((h.bd.table_addr _ true _).mp t j).trans_lt (by norm_num)
    · simp only [Pi.sub_apply,Rig.shift,n]
      exact abs_lt.mpr ⟨by linarith [(x (true,j)).floor_le],
        by linarith [(x (true,j)).lt_floor_add_one]⟩
  have d := g.tip_act h l zero_lt_one (g.tip_unpack h l m c) i
  rw [← Rig.unpack_shift, sub_add_cancel] at d
  rw [← h.bd.unpack_addr z k]
  exact g.tip_zoom h l zero_lt_one d k

theorem speed (m : Ev (Light r a)) {z} (k : 0 < P z) (i) (v : C) (d : v ≠ 0) :
    |difZ (east F i) z (0,v)| ≤ 1/2 * Cart.size v := by
  let c := Cart.size v
  have p : 0 < c := (Cart.size_nonneg _).lt_of_ne (Ne.symm (mt Cart.size_eq_zero.mp d))
  have q : 0 < (2*c)⁻¹ := by positivity
  have j := (g.tip h l m k i ((2*c)⁻¹ • v) (fun t => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos q,
      inv_mul_lt_iff₀ (by positivity : 0 < 2*c)]
    exact (Woven.coord v t).trans_lt (by change c < _; linarith))).2
  rw [← show (2*c)⁻¹ • ((0,v):E) = (0,(2*c)⁻¹ • v) by ext <;> simp,
    (g.eastHol h l i z k).difZ_dir_smul,smul_eq_mul,abs_mul,abs_of_pos q,
    inv_mul_le_iff₀ (by positivity)] at j
  exact j.trans (by change _ ≤ 1/2*c; linarith)

variable [IntegrationTheory]

theorem lip (m : Ev (Light r a)) (z) :
    SizeLip (1/2) (fun p => Plate.dx F (inject z p)) front := by
  intro x b y c
  by_cases e : x = y
  · subst y
    rw [sub_self, sub_self, Cart.size_zero, mul_zero]
  let v := x - y
  let f (t : K) := inject z (y + t • v)
  have k t (u : t ∈ Icc (0:K) 1) : 0 < P (f t) := by
    change 0 < y 0 + t * (x 0 - y 0)
    change 0 < x 0 at b
    change 0 < y 0 at c
    rcases u.1.eq_or_lt with d|d
    · rw [← d,zero_mul,add_zero]; exact c
    · linarith [mul_pos d b,mul_nonneg (sub_nonneg.mpr u.2) c.le]
  have df t : HasDifZ f t 1 (0,v) :=
    (.pair (.const z.1)
      (((HasDifZ.const y).add (HasDifZ.id.smul' (.const v))).congr_value (by simp)))
  have lifts (i) : LiftsOn (fun t => east F i (f t)) (Icc 0 1) :=
    ⟨fun t => strandX (r.view true a) i ((rep z).1,rep y + t • rep v), by
      intro t u _ n
      exact (g.draws_east h.bd l (k t u) i).reads
        ((Reads.rep z).fst.pair ((Reads.rep y).add (n.smul (.rep v))))⟩
  refine Cart.size_le_iff.mpr ⟨mul_nonneg (by norm_num) (Cart.size_nonneg _),?_⟩
  rintro ⟨i,_⟩
  obtain ⟨t,u,d⟩ := mean_valueZ zero_lt_one (lifts i) fun t u =>
    (df t).comp (g.eastHol h l i _ (k t (Ioo_subset_Icc_self u)))
  rw [show f 1 = inject z x by simp [f,v],show f 0 = inject z y by simp [f],
    sub_zero,mul_one] at d
  change |east F i (inject z x) - east F i (inject z y)| ≤ _
  rw [d]
  exact g.speed h l m (k t (Ioo_subset_Icc_self u)) i v (sub_ne_zero.mpr e)

theorem woven (m : Ev (Light r a)) :
    Woven s (writeFee w) F (strand (r.view true a)) where
  conic := g.conic
  deck := g.deck h.bd
  fair := (g.song h l).fair
  dx := by intro z _ n k i; exact (g.draws_east h.bd l k i).reads n
  dp := by
    intro z _ n k i
    exact ((g.draws h.bd l k).difZ (.pair .zero (singleRead i .one))).reads n
  dt := by
    intro z _ n k
    exact ((g.draws h.bd l k).difZ (.pair (singleRead _ .one) .zero)).reads n
  outer _ k t := by
    have d := (g.outer h k t).1
    exact ⟨funext (fun _ => d _),funext (fun _ => d _),d _⟩
  near _ k := by
    refine Cart.size_le_iff.mpr ⟨by positivity,?_⟩
    rintro ⟨i,_⟩
    exact (g.tip h l m k i 0 (by simp)).1
  lip := g.lip h l m

end Glyph

/-! ## One cylinder's worth -/

structure Spool where
  amp : Amp
  first : Leaf ℝ
  second : Leaf ℝ
  target : Leaf ℝ

namespace Spool

structure Ready (r : Rig ℝ) (e : ℝ) (a : Spool) : Prop where
  amp : a.amp.Ready e
  first : File day true e a.first
  second : File day true e a.second
  target : File day false e a.target
  lowFirst : Light r a.first
  lowSecond : Light r a.second

def reel (r : Rig ℝ) (a : Spool) (sc : ℝ) : Reel where
  score := {
    rig := r
    tape := a.amp.tape r.t sc
    tempo := a.amp.tempo r.t
    target := r.view false a.target
  }
  first := strand (r.view true a.first)
  second := strand (r.view true a.second)

def graph (r : Rig ℝ) (a : Spool) (sc : ℝ) := (reel r a sc).graph
def pull (r : Rig ℝ) (a : Spool) (sc : ℝ) := (reel r a sc).Y

def Plays (s : Rig K) (w : ℝ) (r : Hy (Rig ℝ)) (a : Hy Spool) (H Y : E → K) : Prop :=
  ∀ ⦃sc : Hy ℝ⦄, Fine (writeFee w) sc →
    Pairing s (writeFee w) (10^100*10^40) (s.t^4002) H Y (graph r a sc) (pull r a sc)

variable [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [IntegrationTheory] [RenderIntegrationTheory] [FourierTheory]
variable {s : Rig K} {w p : ℝ} {r : Hy (Rig ℝ)} {a : Hy Spool} {e : Hy ℝ}

theorem fine_exists (v : ℝ) : ∃ sc : Hy ℝ, Fine v sc :=
  ⟨_,_,_,.rep _,.mon (max v 1),zero_lt_one.trans_le (le_max_right ..),le_max_left ..⟩

theorem play (h : s.Clean w) (j : s.Link r) (m : Ev (Ready r e a)) (g : Sheet)
    (d : Temper h r a.amp g.rotor g.tempo)
    (x : Glyph s true w g.first a.first) (y : Glyph s true w g.second a.second)
    (z : Glyph s false w g.target a.target) :
    ∃ H Y, Plays s w r a H Y ∧
      (g.Normal s → ∀ F, g.Matches s F → ∀ z, 0 < P z → s.Table 5 z → H z = F z) := by
  have o (sc : Hy ℝ) (t : Fine (writeFee w) sc) :
      Octave s (writeFee w) g (reel r a sc) :=
    ⟨⟨h.mono (write_le h.nonneg),j,d.engine t,d.tempo,d.fair,d.play,z.song h j,z.autonomous⟩,
      x.woven h j (m.mono fun u => u.lowFirst),y.woven h j (m.mono fun u => u.lowSecond)⟩
  obtain ⟨sc,t⟩ := fine_exists (writeFee w)
  let q := Score.bin (reel r a sc).score
  exact ⟨g.graph s q,g.Y s q,fun _ f => (o _ f).decode.1,(o _ t).decode.2⟩

theorem recall (h : s.Clean w) (j : s.Link r) (b : Fuel w e) (m : Ev (Ready r e a)) :
    ∃ H Y, Plays s w r a H Y := by
  obtain ⟨_,_,d⟩ := Knobs.recall h j b (m.mono fun u => u.amp)
  obtain ⟨_,x⟩ := Glyph.recall s b (m.mono fun u => u.first)
  obtain ⟨_,y⟩ := Glyph.recall s b (m.mono fun u => u.second)
  obtain ⟨_,z⟩ := Glyph.recall s b (m.mono fun u => u.target)
  obtain ⟨_,_,n,_⟩ := play h j m ⟨_,_,_,_,_⟩ d x y z
  exact ⟨_,_,n⟩

theorem store (h : s.Clean p) (j : s.Link r) (b : Fresh w e) (l : writeFee p < w)
    {g : Sheet} (o : g.Stored s p) (n : g.Normal s) {F : E → K} (f : g.Matches s F) :
    ∃ (a : Hy Spool) (H Y : E → K), Ev (Ready r e a) ∧ Plays s w r a H Y ∧
      ∀ z, 0 < P z → s.Table 5 z → H z = F z := by
  have v := (write_le h.nonneg).trans_lt l
  obtain ⟨a,ca,d⟩ := Knobs.store (h.mono v.le) j o v b
  obtain ⟨i,ci,x⟩ := Glyph.store (mix := true) h j o.first.toSave
    (fun _ _ k => o.first.support k) (by simp) b l
  obtain ⟨k,ck,y⟩ := Glyph.store (mix := true) h j o.second.toSave
    (fun _ _ k => o.second.support k) (by simp) b l
  obtain ⟨t,ct,z⟩ := Glyph.store (mix := false) h j o.target
    (by simp) (fun _ => o.autonomous) b l
  have m : Ev (Ready r e ⟨a,i,k,t⟩) :=
    (((ca.and ci).and (ck.and ct)).and
      ((x.light h.bd j o.first.small).and (y.light h.bd j o.second.small))).mono fun
        | ⟨⟨⟨m₁,m₂⟩,m₃,m₄⟩,m₅,m₆⟩ => ⟨m₁,m₂,m₃,m₄,m₅,m₆⟩
  obtain ⟨_,_,u,c⟩ := play (h.mono v.le) j m g d x y z
  exact ⟨_,_,_,m,u,c n F f⟩

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
