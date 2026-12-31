module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Lattice
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Checks.Interval
import Mathlib.Data.Rat.Cast.OfScientific

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace Cert
open Checks

/-- Interval along with some particular (possibly non-computable)
member. Thus arithmetic on balls is also arithmetic on the underlying
real values, for use in correctness proofs, while we can still compute
on the `box` projection inside the kernel. -/
structure Ball where
  val : ℝ
  box : Iv
  mem : box.Mem val

namespace Ball

instance : Zero Ball := ⟨⟨_, _, Iv.mem_zero⟩⟩
instance : One Ball := ⟨⟨_, _, Iv.mem_one⟩⟩
instance : NatCast Ball := ⟨fun n => ⟨_, _, Iv.mem_natCast n⟩⟩
instance : Add Ball := ⟨fun x y => ⟨_, _, x.mem.add y.mem⟩⟩
instance : Neg Ball := ⟨fun x => ⟨_, _, x.mem.neg⟩⟩
instance : Sub Ball := ⟨fun x y => ⟨_, _, x.mem.sub y.mem⟩⟩
instance : Mul Ball := ⟨fun x y => ⟨_, _, x.mem.mul y.mem⟩⟩
instance : Inv Ball := ⟨fun x => ⟨_, _, x.mem.inv⟩⟩
instance : Div Ball := ⟨fun x y => ⟨_, _, x.mem.div y.mem⟩⟩

def decimalBox (m : ℕ) (s : Bool) (e : ℕ) : Iv :=
  if s then (m : Iv).divNat (10^e) else ((m * 10^e : ℕ) : Iv)

lemma decimal_mem (m : ℕ) (s : Bool) (e : ℕ) :
    (decimalBox m s e).Mem (OfScientific.ofScientific m s e) := by
  rw [Lean.Grind.LawfulOfScientific.ofScientific_def, decimalBox]
  split
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using ((Iv.mem_natCast m).divNat (10^e))
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using Iv.mem_natCast (m*10^e)

instance : OfScientific Ball := ⟨fun m s e => ⟨_, _, decimal_mem m s e⟩⟩

def abs (x : Ball) : Ball := ⟨_, _, x.mem.abs⟩
def sq (x : Ball) : Ball := ⟨_, _, x.mem.sq⟩

def less (x y : Ball) := x.box.lt y.box

lemma lt {x y : Ball} (h : x.less y = true) : x.val < y.val :=
  x.mem.lt y.mem h

end Ball

/-! ## Sums and tests over finite ranges -/

def tree {α : Type} (op : α → α → α) (f : ℤ → α) : ℕ → ℤ → α
  | 0, i => f i
  | n+1, i => op (tree op f n i) (tree op f n (i + 2^n))

abbrev Vec := ℤ → Ball

/-- Sum over |i| ≤ 66, using a balanced tree for kernel evaluation. -/
def total (f : Vec) : Ball :=
  tree (·+·) (fun i => if |i| ≤ 66 then f i else 0) 8 (-128)

def allPass (f : ℤ → Bool) : Bool :=
  tree (· && ·) (fun i => if |i| ≤ 66 then f i else true) 8 (-128)

lemma tree_sum (f : Vec) (n : ℕ) (i : ℤ) :
    (tree (·+·) f n i).val = ∑ j ∈ Finset.Ico i (i+2^n), (f j).val := by
  induction n generalizing i with
  | zero =>
    have : Finset.Ico i (i+1) = {i} := by
      ext j; rw [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [tree, pow_zero, this, Finset.sum_singleton]
  | succ n ih =>
    have hp : (0:ℤ) ≤ 2^n := pow_nonneg (by decide) n
    rw [tree]
    change (tree _ f n i).val + (tree _ f n _).val = _
    rw [ih, ih, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), pow_succ, mul_two, add_assoc]

lemma tree_pass {f : ℤ → Bool} {n : ℕ} {i j : ℤ}
    (h : tree (· && ·) f n i = true) (lo : i ≤ j) (hi : j < i+2^n) :
    f j = true := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero] at hi
    obtain rfl : i=j := by omega
    exact h
  | succ n ih =>
    rw [tree, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases e : j < i+2^n
    · exact ih h.1 lo e
    · exact ih h.2 (by omega) (by omega)

lemma pass {f : ℤ → Bool} (h : allPass f = true) {i : ℤ} (hi : |i| ≤ 66) :
    f i = true := by
  unfold allPass at h
  have bd := abs_le.mp hi
  simpa only [ite_eq_left hi] using tree_pass h (show -128 ≤ i by omega) (by omega)

lemma val_total {f : Vec} {v : ℝ} {a : ℤ → ℝ} (hs : HasSum a v)
    (h : ∀ i, (f i).val = a i) (hz : ∀ i, ¬ |i| ≤ 66 → a i = 0) :
    (total f).val = v := by
  rw [total, tree_sum, ← hs.tsum_eq]
  refine Eq.trans (Finset.sum_congr rfl (g := a) (fun i _ => ?_)) (tsum_eq_sum ?_).symm
  · split
    · exact h i
    · exact (hz i ‹_›).symm
  · intro i hi
    rw [Finset.mem_Ico] at hi
    apply hz
    rw [abs_le]
    omega

/-! ## Vectors and sums -/

structure Models (n : ℤ) (u : Vec) (x : L) : Prop where
  val (i : ℤ) : (u i).val = ev i x
  zero (i : ℤ) : ¬ (-n ≤ i ∧ i ≤ n) → ev i x = 0

def hVec (b : Ball) (u : Vec) (i : ℤ) : Ball :=
  hSite 8⁻¹ b (u (i-2)) (u (i-1)) (u i) (u (i+1)) (u (i+2))

def aVec (b : Ball) (u v : Vec) (i : ℤ) : Ball :=
  aSite 8⁻¹ b (u (i-1)) (u i) (u (i+1))
    (v (i-2)) (v (i-1)) (v i) (v (i+1)) (v (i+2))

def onPast (u : Vec) (i : ℤ) : Ball := if i < 0 then u i else 0

/-- Check the norm by comparing squares, summing over |i| ≤ 66. For
the residual threshold the square itself would be below the interval
arithmetic resolution, so first scale. -/
def normLess (u : Vec) (cap : Ball) : Bool :=
  Ball.less 0 cap && (total (fun i => (1e10 * u i).sq)).less (1e10 * cap).sq

def pair (v : Vec) (j : ℤ) (u : Vec) : Ball :=
  total (fun i => v i * (u (i-j) + u (i+j)))

def cube (v : Vec) : Ball :=
  total (fun i => (v (i-1) + v (i+1) - (v i + v i)) * (v i * v i))

variable {n : ℤ} {u v : Vec} {x y : L}

namespace Models

lemma widen (h : Models 64 u x) : Models 66 u x :=
  ⟨h.val, fun i hi => h.zero i (by omega)⟩

lemma h_models (h : Models 64 u x) (b : Ball) :
    Models 66 (hVec b u) (H 8⁻¹ b.val x) := by
  constructor
  · intro i
    rw [ev_H]
    simp only [← h.val]
    rfl
  · intro i hi
    rw [ev_H, h.zero (i-2) (by omega), h.zero (i-1) (by omega), h.zero i (by omega),
      h.zero (i+1) (by omega), h.zero (i+2) (by omega)]
    unfold hSite; est

lemma a_models (h : Models 64 u x) (k : Models 64 v y) (b : Ball) :
    Models 66 (aVec b u v) (A 8⁻¹ b.val x y) := by
  constructor
  · intro i
    rw [ev_A]
    simp only [← h.val, ← k.val]
    rfl
  · intro i hi
    rw [ev_A, k.zero (i-2) (by omega), k.zero (i-1) (by omega), k.zero i (by omega),
      k.zero (i+1) (by omega), k.zero (i+2) (by omega)]
    unfold aSite; est

lemma past_models (h : Models n u x) :
    Models n (onPast u) (mask past x) := by
  constructor
  · intro i; unfold onPast; split
    · exact (h.val i).trans (ev_mask_mem (show i ∈ past from ‹i < 0›) x).symm
    · exact (mask_support past x ‹¬ i < 0›).symm
  · intro i hi
    by_cases hp : i ∈ past
    · rw [ev_mask_mem hp, h.zero i hi]
    · exact mask_support past x hp

lemma norm_lt (h : Models 66 u x) {c : Ball} (hc : normLess u c = true) :
    ‖x‖ < c.val := by
  rw [normLess, Bool.and_eq_true] at hc
  have pos : 0 < c.val := Ball.lt hc.1
  have val : (total (fun i => (1e10 * u i).sq)).val = 1e10 ^ 2 * ‖x‖^2 := by
    refine val_total ((sq_sum x).mul_left _) (fun i => ?_) (fun i hi => ?_)
    · rw [← h.val, ← mul_pow]
      rfl
    · rw [h.zero i (mt abs_le.mpr hi)]
      est
  have lt := Ball.lt hc.2
  rw [val] at lt
  change _ < (1e10 * c.val)^2 at lt
  est [lt, pos]

lemma val_pair (k : Models 64 v y) (h : Models 64 u x) (j : ℤ) :
    (pair v j u).val = ⟪y, T j x⟫ := by
  refine val_total (inner_sum ..) (fun i => ?_) (fun i hi => ?_)
  · rw [ev_T]; simp only [← h.val, ← k.val]; rfl
  · rw [k.widen.zero i (mt abs_le.mpr hi), zero_mul]

lemma val_cube (k : Models 64 v y) :
    (cube v).val = ⟪y, B y y⟫ := by
  refine val_total (cube_sum y) (fun i => ?_) (fun i hi => ?_)
  · simp only [← k.val]; rfl
  · rw [k.widen.zero i (mt abs_le.mpr hi), zero_mul, mul_zero]

end Models

/-! ## Finite sign-splitting test -/

def weightB (special : Bool) (i : ℤ) : Ball :=
  if special = true ∧ (i = 2 ∨ i = -2) then 1.5 else 1.98

lemma weight_bound (s : Bool) (i : ℤ) : |(weightB s i).val| ≤ 2 := by
  unfold weightB
  split
  · exact show |(1.5:ℝ)| ≤ 2 by est
  · exact show |(1.98:ℝ)| ≤ 2 by est

lemma weight_far (s : Bool) (i : ℤ) (h : i ≠ 2 ∧ i ≠ -2) :
    (weightB s i).val = 1.98 := by
  rw [weightB, ite_eq_right (by omega)]
  rfl

/-- The three entry tests defining `Test`, on the finite range. -/
def signs (special : Bool) (pos neg : ℤ → Bool) (b : Ball) (u : Vec) : Bool :=
  let w := weightB special
  let d i := diagSite (u (i-1)) (u i) (u (i+1))
  allPass fun i =>
    (!(pos i) || Ball.less 0.24 (d i - (2 + (w i).sq)/8)) &&
    (!(pos i && pos (i+1)) ||
      (edgeSite b (u i) (u (i+1)) + (w i + w (i+1))/8).abs.less 0.09) &&
    (!(neg i) || (d i).less (-0.5))

lemma test {w : Bool} {p q : ℤ → Bool} {s t : Set ℤ} {b : Ball}
    (h : Models 64 u x)
    (hb : |b.val + 0.55| ≤ 0.01)
    (ok : signs w p q b u = true)
    (hp : ∀ i ∈ s ∩ tᶜ, p i = true)
    (hq : ∀ i ∈ s ∩ t, q i = true ∧ |i| ≤ 66)
    (sparse : ∀ i ∈ t, i+1 ∉ t) :
    ∃ d, Test s t b.val x d := by
  refine ⟨fun i => (weightB w i).val, weight_bound w, ?_, ?_, ?_, sparse⟩
  · intro i hi
    by_cases hr : |i| ≤ 66
    · have ok' := pass ok hr
      rw [Bool.and_eq_true, Bool.and_eq_true, hp i hi, Bool.not_true, Bool.false_or] at ok'
      simp only [← h.val]
      exact (Ball.lt ok'.1.1).le
    · rw [abs_le] at hr
      rw [h.zero (i-1) (by omega), h.zero i (by omega), h.zero (i+1) (by omega),
        diagSite, weight_far w i (by omega)]
      est
  · intro i hi hj
    by_cases hr : |i| ≤ 66
    · have ok' := pass ok hr
      simp only [Bool.and_eq_true, hp i hi, hp _ hj, Bool.and_self,
        Bool.not_true, Bool.false_or] at ok'
      simp only [← h.val]
      exact (Ball.lt ok'.1.2).le
    · rw [abs_le] at hr
      rw [h.zero i (by omega), h.zero (i+1) (by omega), edgeSite,
        weight_far w i (by omega), weight_far w _ (by omega)]
      est [hb]
  · intro i hi
    obtain ⟨neg, hr⟩ := hq i hi
    have ok' := pass ok hr
    rw [Bool.and_eq_true, neg, Bool.not_true, Bool.false_or] at ok'
    simp only [← h.val]
    exact (Ball.lt ok'.2).le

/-! ## Testing the homoclinic seed -/

structure Input where
  vec : Vec
  zero (i : ℤ) : ¬ (-64 ≤ i ∧ i ≤ 64) → (vec i).val = 0

namespace Input

def real (u : Input) : L :=
  ⟨fun i => (u.vec i).val, memℓp_gen (summable_of_ne_finset_zero
    (s := Finset.Icc (-64) 64) (by
      intro i hi
      rw [u.zero i (mt Finset.mem_Icc.mpr hi), norm_zero, Real.zero_rpow (by norm_num)]))⟩

lemma models (u : Input) : Models 64 u.vec u.real := ⟨fun _ => rfl, u.zero⟩

lemma support (u : Input) : Supported (Icc (-64) 64) u.real := fun i => u.zero i

end Input

def Ball.between (x a b : Ball) : Bool := a.less x && x.less b

lemma Ball.mem_open {x a b : Ball} (h : x.between a b = true) : x.val ∈ Ioo a.val b.val :=
  let hh := Bool.and_eq_true _ _ |>.mp h
  ⟨lt hh.1, lt hh.2⟩

lemma Ball.mem_closed {x a b : Ball} (h : x.between a b = true) : x.val ∈ Icc a.val b.val :=
  ⟨(mem_open h).1.le, (mem_open h).2.le⟩

def center : Ball := -0.54766673311259

def even (t : List Ball) : Input where
  vec i := if |i| ≤ 64 then t[i.natAbs]?.getD 0 else 0
  zero i hi := by rw [ite_eq_right (mt abs_le.mp hi)]; rfl

lemma even_reflect (t : List Ball) : reflect (even t).real = (even t).real := by
  ext i
  rw [ev_reflect, ← (even t).models.val, ← (even t).models.val]
  simp only [even, abs_neg, Int.natAbs_neg]

def pos (i : ℤ) := decide (2 ≤ |i|)
def neg (i : ℤ) := decide (|i| = 1)

def foldCheck (u e : Vec) (b : Ball) : Bool :=
  (b - center).abs.less 4e-15 &&
  ((u 0).between 0.81 0.89 &&
    allPass (fun i => decide (|i| < 18) || ((u i).abs.less 1e-5 && (e i).abs.less 1e-5))) &&
  (normLess u 2 && normLess e 1.1) &&
  (normLess (hVec b u) 1e-21 && normLess (aVec b u e) 1e-21) &&
  ((pair e 1 u).between 1.9281 1.9299 && (pair e 2 u).between 0.2341 0.2349) &&
  (cube e).less (-1.65) &&
  signs true pos neg b u

private lemma fold_sound (u e : Input) (b : Ball) (hu : reflect u.real = u.real)
    (he : reflect e.real = e.real) (he0 : (e.vec 0).val = 1)
    (ok : foldCheck u.vec e.vec b = true) :
    FoldSeed u.real e.real b.val := by
  simp only [foldCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨err, c, tails⟩, nu, ne⟩, res, res'⟩, p1, p2⟩, cb⟩, s⟩ := ok
  have hb : |b.val - b0| < 4e-15 := Ball.lt err
  refine ⟨⟨u.support, e.support⟩, ⟨hu, he⟩, he0, Ball.mem_closed c, ?_,
    (u.models.widen.norm_lt nu).le, (e.models.widen.norm_lt ne).le, hb.le,
    ((u.models.h_models b).norm_lt res).le, ((u.models.a_models e.models b).norm_lt res').le,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hr : |i| ≤ 66
    · have ok := pass tails hr
      rw [decide_eq_false (not_lt.mpr hi), Bool.false_or, Bool.and_eq_true] at ok
      exact ⟨Ball.lt ok.1, Ball.lt ok.2⟩
    · rw [abs_le] at hr
      rw [u.models.widen.zero i hr, e.models.widen.zero i hr]
      exact ⟨by est, by est⟩
  · rw [← e.models.val_pair u.models]; exact Ball.mem_closed p1
  · rw [← e.models.val_pair u.models]; exact Ball.mem_closed p2
  · rw [← e.models.val_cube]; exact (Ball.lt cb).le
  · refine test u.models ?_ s ?_ ?_ ?_
    · unfold b0 at hb
      est [hb]
    · intro i hi
      change i ≠ 0 ∧ ¬ (i=1 ∨ i=(-1)) at hi
      unfold pos
      rw [decide_eq_true_eq, le_abs]
      omega
    · intro i hi
      rcases hi.2 with h | h <;> rw [h] <;> decide
    · intro i
      change (i = 1 ∨ i = -1) → ¬ (i+1 = 1 ∨ i+1 = -1)
      omega

theorem fold_checked (u e : List Ball) (b : Ball)
    (he0 : ((even e).vec 0).val = 1)
    (ok : foldCheck (even u).vec (even e).vec b = true) :
    FoldSeed (even u).real (even e).real b.val :=
  fold_sound _ _ _ (even_reflect u) (even_reflect e) he0 ok

/-! ## The escape check

Here the check itself (`forward`) iterates over intervals: we want
to allow tolerances on the inputs. To prove it sound, just package
each actual input with the interval as a ball, and use that
projecting to values or to intervals preserves all the iterations.
-/

abbrev Win (R : Type) := Window R × Window R

def escapeTest (z : Win Iv) : Bool :=
  let good (i : Fin 4) :=
    (z.1 i).abs.lt 1300 && (z.2 i).abs.lt 400000
  ((Iv.lt (-1642227) (z.1 3) && Iv.lt (z.1 3) (-1642225)) &&
   (Iv.lt (-693396232) (z.2 3) && Iv.lt (z.2 3) (-693391779))) &&
   (good 0 && good 1 && good 2)

def start {R : Type} (x y z w dx dy dz dw : R) : Win R :=
  (Soft.four x y z w, Soft.four dx dy dz dw)

def project {R : Type} (f : Ball → R) (z : Win Ball) : Win R :=
  (f ∘ z.1, f ∘ z.2)

lemma project_start {R : Type} (f : Ball → R) (x y z w dx dy dz dw : Ball) :
    project f (start x y z w dx dy dz dw) =
      start (f x) (f y) (f z) (f w) (f dx) (f dy) (f dz) (f dw) :=
  Prod.ext (funext (Soft.all_four rfl rfl rfl rfl)) (funext (Soft.all_four rfl rfl rfl rfl))

lemma val_advance (b : Ball) :
    Function.Semiconj (project Ball.val) (advanceD b) (advanceD b.val) := by
  intro z
  apply Prod.ext <;> apply funext <;> apply Soft.all_four <;> rfl

lemma box_advance (b : Ball) :
    Function.Semiconj (project Ball.box) (advanceD b) (advanceD b.box) := by
  intro z
  apply Prod.ext <;> apply funext <;> apply Soft.all_four <;> rfl

lemma escape_sound (z : Win Ball)
    (h : escapeTest (project Ball.box z) = true) : Escape (project Ball.val z) := by
  unfold escapeTest at h
  extract_lets good at h
  simp only [Bool.and_eq_true] at h
  constructor
  · exact Ball.mem_open (x := z.1 3) (a := -1642227) (b := -1642225)
      ((Bool.and_eq_true _ _).mpr h.1.1)
  · exact Ball.mem_open (x := z.2 3) (a := -693396232) (b := -693391779)
      ((Bool.and_eq_true _ _).mpr h.1.2)
  · have all : ∀ i, i ≠ 3 → good i = true :=
      Soft.all_four (fun _ => h.2.1.1) (fun _ => h.2.1.2) (fun _ => h.2.2) (fun hi => (hi rfl).elim)
    intro i hi
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (all i hi)
    exact ⟨Ball.lt (x := (z.1 i).abs) (y := 1300) h1,
      Ball.lt (x := (z.2 i).abs) (y := 400000) h2⟩

def band (x r : Ball) : Iv :=
  (x.box - r.box).hull (x.box + r.box)

def nearby (x r : Ball) (y : ℝ) (h : |y - x.val| ≤ r.val) : Ball where
  val := y
  box := band x r
  mem := Iv.mem_of_between ((x.mem.sub r.mem).hull_left _)
    ((x.mem.add r.mem).hull_right _) (by est [h]) (by est [h])

def forward (u d : Vec) : Bool :=
  let z := start (band (u (-2)) 4e-11) (band (u (-1)) 4e-11) 0 (-0.05:Ball).box
    (band (d (-2)) 2e-7) (band (d (-1)) 2e-7) 0 (-1)
  escapeTest ((advanceD (band center 3e-13))^[7] z)

lemma escape_iter (n : ℕ) (b : Ball) (z : Win Ball)
    (h : escapeTest ((advanceD b.box)^[n] (project Ball.box z)) = true) :
    Escape ((advanceD b.val)^[n] (project Ball.val z)) := by
  rw [← (box_advance b).iterate_right] at h
  rw [← (val_advance b).iterate_right]
  exact escape_sound _ h

lemma escape_start (n : ℕ) (b x y dx dy : Ball)
    (h : escapeTest ((advanceD b.box)^[n]
      (start x.box y.box 0 (-0.05:Ball).box dx.box dy.box 0 (-1))) = true) :
    Escape ((advanceD b.val)^[n] (start x.val y.val 0 (-0.05) dx.val dy.val 0 (-1))) := by
  have h' := escape_iter n b (start x y 0 (-0.05) dx dy 0 (-1))
  rw [project_start, project_start] at h'
  exact h' h

lemma forward_sound (u d : Input) (h : forward u.vec d.vec = true)
    (b x y dx dy : ℝ)
    (hb : |b - b0| ≤ 3e-13)
    (hx : |x - ev (-2) u.real| ≤ 4e-11) (hy : |y - ev (-1) u.real| ≤ 4e-11)
    (hdx : |dx - ev (-2) d.real| ≤ 2e-7) (hdy : |dy - ev (-1) d.real| ≤ 2e-7) :
    Escape ((advanceD b)^[7] (Soft.four x y 0 (-0.05), Soft.four dx dy 0 (-1))) :=
  escape_start 7 (nearby center 3e-13 b hb)
    (nearby (u.vec (-2)) 4e-11 x hx) (nearby (u.vec (-1)) 4e-11 y hy)
    (nearby (d.vec (-2)) 2e-7 dx hdx) (nearby (d.vec (-1)) 2e-7 dy hdy) h

/-! ## Testing the past seed -/

def leftVec (t : List Ball) (z : Ball) (i : ℤ) : Ball :=
  if -64 ≤ i ∧ i < 0 then t[(i+64).toNat]?.getD 0
  else if i = 1 then z else 0

lemma leftVec_zero (t : List Ball) (z : Ball) (i : ℤ) (hi : ¬ (-64 ≤ i ∧ i ≤ 1)) :
    (leftVec t z i).val = 0 := by
  rw [leftVec, ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

def left (t : List Ball) (z : Ball) : Input :=
  ⟨leftVec t z, fun i hi => leftVec_zero t z i (by omega)⟩

lemma left_support (t : List Ball) (z : Ball) :
    Supported (Icc (-64) 1) (left t z).real := fun i => leftVec_zero t z i

lemma left_mask (t : List Ball) (z : Ball) :
    mask pastᶜ (left t z).real = z.val • pt 1 := by
  ext i
  rw [map_smul, ev_pt, smul_eq_mul]
  by_cases hi : i < 0
  · rw [mask_support pastᶜ _ (not_not.mpr hi), ite_eq_right (by omega), mul_zero]
  · rw [ev_mask_mem (show i ∈ pastᶜ from hi)]
    change (leftVec t z i).val = _
    rw [leftVec, ite_eq_right (by omega)]
    split
    · rw [mul_one]
    · exact (mul_zero _).symm

def pastCheck (u d : Vec) : Bool :=
  (allPass fun i => decide (0 ≤ i) || (u i).abs.less 0.010) &&
  (normLess (onPast u) 0.02 && normLess (onPast d) 1) &&
  (normLess (onPast (hVec center u)) 1e-19 && normLess (onPast (aVec center u d)) 1e-19) &&
  signs false (fun i => decide (i < 0)) (fun _ => false) center u &&
  forward u d

private lemma past_sound (u d : Input)
    (su : Supported (Icc (-64) 1) u.real) (sd : Supported (Icc (-64) 1) d.real)
    (bu : mask pastᶜ u.real = (-0.05 : ℝ) • pt 1) (bd : mask pastᶜ d.real = -pt 1)
    (ok : pastCheck u.vec d.vec = true) :
    PastSeed u.real d.real := by
  simp only [pastCheck, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨sm, nu, nd⟩, ru, rd⟩, s⟩, fw⟩ := ok
  refine ⟨⟨su, sd⟩, bu, bd, ?_,
    u.models.widen.past_models.norm_lt nu, d.models.widen.past_models.norm_lt nd,
    (u.models.h_models center).past_models.norm_lt ru,
    (u.models.a_models d.models center).past_models.norm_lt rd,
    ?_, forward_sound _ _ fw⟩
  · intro i hi
    by_cases hr : |i| ≤ 66
    · have t := pass sm hr
      rw [decide_eq_false (not_le.mpr hi), Bool.false_or] at t
      exact Ball.lt t
    · rw [u.models.widen.zero i (mt abs_le.mpr hr)]
      est
  · refine test u.models ?_ s ?_ (fun _ hi => hi.2.elim) (fun _ hi => hi.elim)
    · change |b0 + 0.55| ≤ 0.01
      unfold b0; est
    · exact fun _ hi => decide_eq_true hi.1

theorem past_checked (u d : List Ball)
    (ok : pastCheck (leftVec u (-0.05)) (leftVec d (-1)) = true) :
    PastSeed (left u (-0.05)).real (left d (-1)).real :=
  past_sound (left u (-0.05)) (left d (-1)) (left_support ..) (left_support ..)
    (left_mask u (-0.05)) ((left_mask d (-1)).trans (neg_one_smul ℝ _)) ok

/-! ## The seeds

These literals specify **exact** numbers. In `foldU`, `foldE` we list
entries 0 through 64 (the sequences are even); in `pastU`, `pastD`,
entries −64 through −1.
-/

namespace Data

def foldU : List Ball :=
  [0.82768228586785568543238636, 1.02651744147186851871623785, 0.25635346774861079513309177,
   -0.02768099839482580463340053, -0.06535684704046243812855265, -0.04133914198507937366356634,
   -0.01705621665401469091244531, -0.00418188553834300871497292, 0.00031874924188781667906279,
   0.00102702620835713473237018, 0.00066250119748184183838799, 0.00026989184910316357368956,
   0.00006318872080277305597701, -0.00000720127555522989958637, -0.00001718537102103781244025,
   -0.0000107300296111994102465, -0.0000042674689117592514443, -0.00000095065248606136622273,
   0.00000014801232600919123168, 0.00000028650733142057825001, 0.00000017352776941179901664,
   0.00000006736868535745103187, 0.00000001421445662444616989, -0.0000000028954793138581346,
   -0.00000000476478827988062339, -0.00000000280269907609838381, -0.00000000106177224599117735,
   -0.00000000021103503773086798, 0.00000000005479090503623306, 0.00000000007905792577871022,
   0.00000000004520921568911149, 0.00000000001670554695149278, 0.0000000000031071155403131,
   -0.0000000000010123231500707, -0.0000000000013088871214055, -0.0000000000007283226823425,
   -0.00000000000026236910141383, -0.00000000000004529349066489, 0.00000000000001836919548328,
   0.00000000000002162555677537, 0.00000000000001171841728521, 0.00000000000000411291319857,
   0.00000000000000065229636256, -0.00000000000000032863572595, -0.00000000000000035660514074,
   -0.00000000000000018830542722, -0.00000000000000006434701721, -0.00000000000000000925280142,
   0.00000000000000000581272099, 0.00000000000000000586954431, 0.0000000000000000030220703,
   0.00000000000000000100461726, 0.00000000000000000012871344, -0.00000000000000000010184686,
   -0.00000000000000000009643931, -0.00000000000000000004843862, -0.00000000000000000001564987,
   -0.00000000000000000000174425, 0.00000000000000000000177033, 0.00000000000000000000158173,
   0.00000000000000000000077518, 0.00000000000000000000024313, 0.00000000000000000000002355,
   -0.0000000000000000000000273, -0.00000000000000000000001789]

def foldE : List Ball :=
  [1, 0.13877627345398611275923992, -0.19408017951907185174792288,
   -0.12043802502679372000793225, -0.04742748053843995911099701, -0.01213224888503475025642466,
   0.00019887467325344108298306, 0.00246680895855028031850478, 0.00170929454574541619691096,
   0.00073202261374810799832387, 0.0001878009447429201048944, -0.00000804803253391255416322,
   -0.00004166460880718024155989, -0.0000278153928492926706603, -0.0000116153505455049546207,
   -0.00000285403257179096180628, 0.00000021503805181633015412, 0.00000069854887494200004558,
   0.00000045104000818307883393, 0.00000018395293932016408409, 0.00000004318011635589772613,
   -0.00000000482891121234949092, -0.00000001167891208873447654, -0.00000000730438456568573135,
   -0.00000000290883870836763025, -0.00000000064981802668625158, 0.00000000009960458467186538,
   0.00000000019473613996225928, 0.00000000011813634245874218, 0.00000000004592460505307271,
   0.00000000000971974795600202, -0.00000000000195276161845278, -0.00000000000323899937489183,
   -0.00000000000190818887882888, -0.00000000000072386612122457, -0.000000000000144364151044,
   0.00000000000003700824540093, 0.0000000000000537484154582, 0.00000000000003078236700176,
   0.00000000000001139013322073, 0.00000000000000212654782244, -0.00000000000000068453824761,
   -0.00000000000000088996378162, -0.00000000000000049593970504, -0.00000000000000017890560018,
   -0.00000000000000003101773169, 0.00000000000000001243212011, 0.00000000000000001470566276,
   0.00000000000000000798001928, 0.0000000000000000028048272, 0.00000000000000000044702827,
   -0.00000000000000000022257151, -0.00000000000000000024252118, -0.00000000000000000012824126,
   -0.00000000000000000004388668, -0.00000000000000000000634692, 0.00000000000000000000393894,
   0.00000000000000000000399217, 0.00000000000000000000205825, 0.00000000000000000000068524,
   0.00000000000000000000008838, -0.00000000000000000000006903, -0.00000000000000000000006543,
   -0.00000000000000000000003246, -0.0000000000000000000000096]

def foldB : Ball := -0.5476667331125936315435165

def pastU : List Ball :=
  [0.00000000000000000000000011, 0.00000000000000000000000068, 0.00000000000000000000000212,
   0.00000000000000000000000428, 0.00000000000000000000000471, -0.000000000000000000000005,
   -0.00000000000000000000004298, -0.00000000000000000000013194, -0.00000000000000000000026087,
   -0.00000000000000000000027073, 0.00000000000000000000036573, 0.00000000000000000000275719,
   0.00000000000000000000822902, 0.0000000000000000000158697, 0.00000000000000000001541275,
   -0.00000000000000000002613232, -0.00000000000000000017649498, -0.00000000000000000051256617,
   -0.00000000000000000096367083, -0.00000000000000000086878542, 0.00000000000000000183369912,
   0.00000000000000001127473396, 0.0000000000000000318860126, 0.00000000000000005840822863,
   0.00000000000000004838252387, -0.00000000000000012685730586, -0.00000000000000071884446364,
   -0.00000000000000198106738361, -0.00000000000000353314864137, -0.00000000000000265400500956,
   0.00000000000000867623395212, 0.00000000000004574668130216, 0.00000000000012292667899439,
   0.0000000000002132768538044, 0.00000000000014277892026138, -0.00000000000058781657162412,
   -0.00000000000290614159051956, -0.00000000000761795872902894, -0.00000000001284588740869591,
   -0.00000000000748341169139233, 0.00000000003950909523133591, 0.00000000018430566763906477,
   0.00000000047149046355818073, 0.00000000077189774217482584, 0.00000000037801357719081628,
   -0.00000000263752678040302466, -0.00000001166954277266213423, -0.0000000291436429551113075,
   -0.00000004626558766557059824, -0.00000001804647927844646977, 0.00000017503857320179289167,
   0.00000073771288469402947639, 0.00000179905497865825944008, 0.00000276550244691411770038,
   0.00000078127572916610716597, -0.00001155640512155902917969, -0.0000465653054700081611399,
   -0.00011091261589316270239903, -0.00016485094221890019114994, -0.00002743107594783926350401,
   0.00075938212616378604191701, 0.00293444522676245608900333, 0.00681363771342517878109178,
   0.00967875523632293827528719]

def pastD : List Ball :=
  [0.00000000000000000000000216, 0.00000000000000000000001366, 0.00000000000000000000004259,
   0.00000000000000000000008677, 0.00000000000000000000009711, -0.0000000000000000000000957,
   -0.00000000000000000000085862, -0.0000000000000000000026576, -0.0000000000000000000052913,
   -0.00000000000000000000558831, 0.0000000000000000000070609, 0.00000000000000000005511731,
   0.00000000000000000016580718, 0.00000000000000000032204257, 0.00000000000000000031894506,
   -0.0000000000000000005075965, -0.00000000000000000353034138, -0.00000000000000001033146998,
   -0.00000000000000001956578309, -0.00000000000000001803247594, 0.00000000000000003578468929,
   0.00000000000000022565172049, 0.00000000000000064293749591, 0.0000000000000011865272069,
   0.00000000000000100794270129, -0.00000000000000248481206078, -0.00000000000001439469850285,
   -0.00000000000003995987725519, -0.00000000000007181470936374, -0.00000000000005554836805662,
   0.00000000000017045886385089, 0.0000000000009165397963372, 0.00000000000248043470067145,
   0.00000000000433767974384731, 0.00000000000300655353580986, -0.00000000001157765037030156,
   -0.00000000005825359147372885, -0.00000000015377219503480972, -0.00000000026143069897848123,
   -0.00000000015888839718986416, 0.00000000077982874239390035, 0.00000000369615427561752286,
   0.00000000952074354007298738, 0.0000000157199003500272839, 0.00000000812244058008208774,
   -0.00000005215467690346108816, -0.00000023413318882729956536, -0.00000058871103850264214518,
   -0.00000094290363391365031413, -0.00000039514833831428163183, 0.00000346674624736480575698,
   0.00001480769349375348650229, 0.00003635507300333561992623, 0.00005640612809340730631353,
   0.00001770411799160127184392, -0.00022920385625549382801889, -0.00093507903813798603982905,
   -0.00224223110614949778579635, -0.00336583934425790632111695, -0.00067685951729829971920617,
   0.0150779233344167897000938, 0.05894187165597387715311277, 0.13750796889538089463575981,
   0.19552567085220831803823115]

end Data

end Cert

namespace Candidate
open Cert Cert.Data

/-- The approximate homoclinic. -/
def orbit : L := (even foldU).real

/-- The approximate kernel vector. -/
def tangent : L := (even foldE).real

def b : ℝ := foldB.val

/-- The approximate past and its derivative (with boundary values). -/
def pastLine : L := (left pastU (-0.05)).real

def pastTangent : L := (left pastD (-1)).real

theorem fold_seed : FoldSeed orbit tangent b :=
  fold_checked foldU foldE foldB rfl (by decide +kernel)

theorem past_seed : PastSeed pastLine pastTangent :=
  past_checked pastU pastD (by decide +kernel)

end Candidate

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
