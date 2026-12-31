module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Finite differences and regular paths

Instead of tracking all orders of analytic dependence of operators
on their inputs (Cb), we run the formal operations with a regular
curve test (`CPU.Cb.Defs`). We study curves in this file. We give
the basic API and fundamental sharpening result.

* `FDTest`, `FDTest.OK` : testing finite differences (at a valid scale
  as usual; often supplied by `[Fact Scale.Ok]`). Tests don't see anything
  beyond the limited parameter domain. Linearity lemmas, commutation
  with derivatives, etc. for `FDTest.onPath`.
* `Regular.sharpen` : if regular, just a value bound is enough to
  pay a cost (i.e., achieve `RegularAt` that cost).
* `regularAt_iff_boxes` : using this, use cube calculus to prove regularity.
  `RegularAt.test`, `RegularAt.of_test` for direct proofs.
* Operations: algebra, limits (`Regular.of_approx`), sums and integrals.
* Field paths: also a basic `Ch`, `ChPath` API. For paths of fields of
  uniform type p (nonnegative) with pointwise regularity, finite
  differences are of type p at the correct cost. See `PathLease.test`,
  `PathLease.jet` (sharpen even at the level of a single finite jet),
  `ChPath.test`, `ChPath.jet`, `ChPath.detect`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped FilterAll

section
open scoped Ultra.Grow

open Ultra Param
open scoped FastInstances FastInstances.Normed

section FD
variable {X E : Type} [AddCommMonoid X] [AddCommGroup E]
    (n : ℕ) (f : X → E) (x s : X)

lemma fd_zero : fd 0 f x s = f x := rfl

lemma fd_one : fd 1 f x s = f (x + s) - f x := rfl

lemma fd_succ : fd (n + 1) f x s = fd n f (x + s) s - fd n f x s := by
  rw [fd, Function.iterate_succ_apply']
  rfl

lemma fd_cdif (I : Finset ℕ) :
    cdif I (f (x + bits.card • s)) = fd I.card f x s := by
  suffices affDiff I f x (fun _ ↦ s) = _ by
    simpa only [affDiff, affCu, Finset.sum_const] using this
  induction I using Finset.induction_on generalizing x with
  | empty => rw [affDiff_empty, Finset.card_empty, fd_zero]
  | insert i I h ih =>
    rw [affDiff_insert h, affDiff_delta, ih, ih, Finset.card_insert_of_notMem h, fd_succ]

end FD

/-- Bundle a finite difference test; used also in the cube reformulation. -/
structure FDTest where
  t : ℝ
  n : ℕ
  d : ℝ
  s : ℝ

namespace FDTest

def cost (r : FDTest) : ℝ := r.n * r.d

def pt (r : FDTest) (j : ℕ) : ℝ := r.t + j • r.s

def readTime (r : FDTest) : Cu ℝ := r.pt bits.card

def onPath {E : Type} [AddCommGroup E] (r : FDTest) (f : ℝ → E) : E :=
  fd r.n f r.t r.s

def weight (r : FDTest) (j : ℕ) : ℝ := (-1) ^ (r.n - j) * r.n.choose j

section
variable {E F : Type} [AddCommGroup E] [AddCommGroup F] (r : FDTest)

lemma formula [Module ℝ E] (f : ℝ → E) :
    r.onPath f = ∑ j ∈ Finset.range (r.n + 1), r.weight j • f (r.pt j) := by
  rw [onPath, fd, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rfl

lemma relate {p : E → F → Prop} {f : ℝ → E} {g : ℝ → F}
    (sub : ∀ ⦃x y x' y'⦄, p x y → p x' y' → p (x - x') (y - y'))
    (h : ∀ j, j ≤ r.n → p (f (r.pt j)) (g (r.pt j))) : p (r.onPath f) (r.onPath g) := by
  rcases r with ⟨t, n, d, s⟩
  simp only [pt, onPath] at *
  induction n generalizing t
  case zero =>
    rw [fd_zero, fd_zero]
    simpa only [zero_smul, add_zero] using h 0 le_rfl
  case succ n ih =>
    rw [fd_succ, fd_succ]
    apply sub
    · refine ih _ fun j hj => ?_
      rw [add_right_comm, add_assoc, ← succ_nsmul]
      exact h _ (Nat.succ_le_succ hj)
    · exact ih _ fun j hj => h _ (Nat.le_succ_of_le hj)

lemma property {p : E → Prop} {f : ℝ → E}
    (sub : ∀ ⦃x x'⦄, p x → p x' → p (x - x'))
    (h : ∀ j, j ≤ r.n → p (f (r.pt j))) : p (r.onPath f) :=
  relate r (g := f) (p := fun x _ => p x) (fun _ _ _ _ h => sub h) h

lemma map_of {p : E → Prop} {f : ℝ → E} (m : E → F)
    (sub : ∀ ⦃x x'⦄, p x → p x' → p (x - x') ∧ m (x - x') = m x - m x')
    (h : ∀ j, j ≤ r.n → p (f (r.pt j))) :
    r.onPath (fun t => m (f t)) = m (r.onPath f) := by
  refine (r.relate (p := fun x y => p x ∧ m x = y) ?_
    (fun j e => ⟨h j e, rfl⟩)).2.symm
  rintro x y x' y' ⟨hx, rfl⟩ ⟨hx', rfl⟩
  exact sub hx hx'

lemma map_of_sub (m : E → F) (hm : ∀ x y, m (x - y) = m x - m y) (f : ℝ → E) :
    r.onPath (fun t => m (f t)) = m (r.onPath f) :=
  map_of r (p := fun _ => True) m (fun _ _ _ _ => ⟨trivial, hm ..⟩) (fun _ _ => trivial)

lemma map {M : Type} [FunLike M E F] [AddMonoidHomClass M E F]
    (m : M) (f : ℝ → E) :
    r.onPath (fun t => m (f t)) = m (r.onPath f) :=
  r.map_of_sub m (map_sub m) f

lemma congr {f g : ℝ → E} (h : ∀ j, j ≤ r.n → f (r.pt j) = g (r.pt j)) :
    r.onPath f = r.onPath g :=
  relate r (p := (· = ·)) (fun _ _ _ _ h h' => by rw [h, h']) h

lemma zero : r.onPath (fun _ => (0 : E)) = 0 :=
  r.property (p := (· = 0)) (fun _ _ h h' => by rw [h, h', sub_self]) (fun _ _ => rfl)

lemma add (f g : ℝ → E) : r.onPath (fun t => f t + g t) = r.onPath f + r.onPath g :=
  congrFun (fwdDiff_iter_add r.s f g r.n) _

lemma neg (f : ℝ → E) : r.onPath (fun t => -f t) = -r.onPath f :=
  r.map_of_sub (-·) (fun _ _ => by abel) f

protected lemma sub (f g : ℝ → E) : r.onPath (fun t => f t - g t) = r.onPath f - r.onPath g := by
  simp only [sub_eq_add_neg, add, neg]

lemma smul {R : Type} [Monoid R] [DistribMulAction R E] (c : R) (f : ℝ → E) :
    r.onPath (fun t => c • f t) = c • r.onPath f :=
  r.map_of_sub (c • ·) (smul_sub c) f

lemma fst (f : ℝ → E × F) : (r.onPath f).1 = r.onPath (fun t => (f t).1) :=
  (r.map_of_sub Prod.fst (fun _ _ => rfl) f).symm

lemma snd (f : ℝ → E × F) : (r.onPath f).2 = r.onPath (fun t => (f t).2) :=
  (r.map_of_sub Prod.snd (fun _ _ => rfl) f).symm

lemma prodMk (f : ℝ → E) (g : ℝ → F) :
    r.onPath (fun t => (f t, g t)) = (r.onPath f, r.onPath g) :=
  Prod.ext (r.fst _) (r.snd _)

lemma apply {I : Type} (f : ℝ → I → E) (i : I) :
    r.onPath f i = r.onPath (fun t => f t i) :=
  (r.map_of_sub (· i) (fun _ _ => rfl) f).symm

lemma sum {I : Type} (S : Finset I) (f : ℝ → I → E) :
    r.onPath (fun t => ∑ i ∈ S, f t i) = ∑ i ∈ S, r.onPath (fun t => f t i) := by
  rw [r.map_of_sub (fun x : I → E => ∑ i ∈ S, x i) (fun x y => Finset.sum_sub_distrib x y) f]
  simp only [r.apply]

lemma const (c : E) : r.onPath (fun _ => c) = if r.n = 0 then c else 0 := by
  rcases r with ⟨_, _|_, _, _⟩
  · rfl
  · simp only [onPath, fd, Function.iterate_succ_apply, fwdDiff_const]
    simp [fwdDiff_iter_eq_sum_shift]

end

lemma id : ∀ (r : FDTest),
    r.onPath (fun t => t) = (if r.n = 0 then r.t else 0) + if r.n = 1 then r.s else 0 := by
  rintro ⟨t, _|n, d, s⟩
  · simp [onPath, fd_zero]
  · have e : fwdDiff s (fun t => t) = fun _ => s := funext fun _ => add_sub_cancel_left ..
    simp only [onPath, fd, Function.iterate_succ_apply, e]
    simpa [onPath, fd] using (FDTest.mk t n d s).const s

open MeasureTheory in
lemma integral {I : Type} [MeasurableSpace I] {μ : Measure I}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : FDTest) {f : ℝ → I → F}
    (h : ∀ j, j ≤ r.n → Integrable (f (r.pt j)) μ) :
    r.onPath (fun t => ∫ i, f t i ∂μ) = ∫ i, r.onPath (fun t => f t i) ∂μ := by
  have e := r.map_of (p := (Integrable · μ)) (fun f : I → F => ∫ i, f i ∂μ)
    (fun _ _ hx hy => ⟨hx.sub hy, integral_sub hx hy⟩) h
  simpa only [r.apply] using e

variable [Scale]

structure OK (r : Hy FDTest) : Prop where
  lim : Lim r.t
  n : Std YY r.n
  d : Std YY r.d
  pos : Ev (0 < r.d)
  bound : r.s ≲[sub] hh ^ r.d

namespace OK

variable {r : Hy FDTest}

lemma cost (hr : OK r) : Std YY r.cost := hr.n.map₂ hr.d (fun n d => n * d)

lemma weight (hr : OK r) {j : Hy ℕ} (h : Std YY j) : Std YY (r.weight j) :=
  hr.n.map₂ h (fun n j => (-1 : ℝ) ^ (n - j) * n.choose j)

lemma order (hr : OK r) {j : Hy ℕ} (h : Std YY j) :
    OK (FDTest.mk r.t j r.d r.s) :=
  ⟨hr.lim, h, hr.d, hr.pos, hr.bound⟩

variable [Fact Scale.Ok]

lemma tiny (hr : OK r) : r.s ≺[sub] 1 := by
  ugrow [hr.bound, scaleOk.strict_rpow hr.d hr.pos]

lemma limb (hr : OK r) {j : Hy ℕ} (h : Std YY j) : Lim (r.pt j) := by
  have g : Lim r.s :=
    (show r.s ≺[Budget.level YY] 1 from fun e => hr.tiny (e.mono level_le_sub)).bound
  have e := hr.lim
  unfold Lim at *
  simp only [FDTest.pt, nsmul_eq_mul]
  ugrow [g, (h.map (fun j => (j : ℝ))).level_bound, e]

lemma pt (hr : OK r) {j : Hy ℕ} (h : Ev (j ≤ r.n)) : Lim (r.pt j) :=
  hr.limb (hr.n.of_le h)

lemma grid (hr : OK r) {p : Hy (ℝ → Prop)} (h : ∀ t : Hy ℝ, Lim t → Ev (p t)) :
    Ev (∀ j, j ≤ r.n → p (r.pt j)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun e => h _ (hr.pt e)

lemma congr {E : Type} [AddCommGroup E]
    (hr : OK r) {f g : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Lim t → Ev (f t = g t)) :
    Ev (r.onPath f = r.onPath g) :=
  (hr.grid (p := fun t => f t = g t) h).mono r.congr

end OK
end FDTest

section Amplification

open Finset

variable {X E : Type} [AddCommMonoid X] [NormedAddCommGroup E]
    {n : ℕ} {f : X → E} {t s : X} {A B : ℝ}

lemma fd_norm_le (h : ∀ j : ℕ, j ≤ n → ‖f (t + j • s)‖ ≤ A) :
    ‖fd n f t s‖ ≤ 2 ^ n * A := by
  have g : OnCube (range n) (‖f (t + bits.card • s)‖ ≤ A) :=
    fun _ e => h _ ((card_le_card e).trans_eq (card_range _))
  simpa only [fd_cdif, card_range] using norm_cdif_le_of_vertex g

private lemma fd_amplify [NormedSpace ℝ E] {N : ℕ} (hN : 0 < N)
    (h : ∀ j : ℕ, j ≤ n * N → ‖f (t + j • s)‖ ≤ A)
    (hd : ∀ j : ℕ, j ≤ n * N → ‖fd (n + 1) f (t + j • s) s‖ ≤ B) :
    ‖fd n f t s‖ ≤ 2 ^ n * A / (N : ℝ) ^ n + (n : ℝ) * N * B := by
  have hb := (norm_nonneg _).trans (hd 0 (Nat.zero_le _))
  have big : ‖fd n f t (N • s)‖ ≤ 2 ^ n * A :=
    fd_norm_le fun j e => by rw [smul_smul]; exact h _ (Nat.mul_le_mul_right _ e)
  refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right big (by positivity)) le_rfl)
  have id (t s : X) : affDiff (range n) f t (fun _ => s) = fd n f t s := by
    simp only [affDiff, affCu, Finset.sum_const, fd_cdif, card_range]
  rw [← id, ← id, show (N : ℝ)^n = ∏ _i ∈ range n, (N : ℝ) by simp]
  refine norm_aff_amplify (N := fun _ => N) (fun _ _ => hN) fun j e => ?_
  rw [id, id, ← Finset.sum_smul]
  set k := ∑ i ∈ range n, j i
  have hk : k ≤ n * N := by
    simpa using sum_le_sum (fun i h => (e i h).le)
  let g := fun i : ℕ => fd n f (t + i • s) s
  rw [show fd n f t s = g 0 by simp [g], ← sum_range_sub g k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ n * N by exact_mod_cast hk) hb)
  rw [show (k : ℝ) * B = ∑ _i ∈ range k, B by simp]
  refine norm_sum_le_of_le _ fun i hi => ?_
  simp only [g, succ_nsmul, ← add_assoc]
  rw [← fd_succ]
  exact hd _ ((mem_range.mp hi).le.trans hk)

end Amplification

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [Scale] {z w : Hy (ℝ → E)} {a b : Hy ℝ} {r : Hy FDTest}

namespace RegularAt

lemma test (hz : RegularAt a z) (hr : FDTest.OK r) :
    ‖r.onPath z‖ ≲[sub] hh ^ (a + r.cost) :=
  hz _ hr.lim _ hr.n _ hr.d hr.pos _ hr.bound

lemma of_test
    (h : ∀ r : Hy FDTest, FDTest.OK r → ‖r.onPath z‖ ≲[sub] hh ^ (a + r.cost)) :
    RegularAt a z :=
  fun t ht n hn d hd g s hs => h (FDTest.mk t n d s) ⟨ht, hn, hd, g, hs⟩

lemma val (hz : RegularAt a z) (t : Hy ℝ) (ht : Lim t) :
    ‖z t‖ ≲[sub] hh ^ a := by
  simpa only [fd_zero, Nat.cast_zero, zero_mul, add_zero] using
    hz t ht 0 (.const _) 1 (.const _) (.of_forall one_pos) _ (.refl _)

lemma regular (hz : RegularAt a z) (ha : Std YY a) : Regular z := ⟨a, ha, hz⟩

lemma mono [Fact Scale.Ok] (hz : RegularAt a z) (e : Ev (b ≤ a)) : RegularAt b z :=
  of_test fun _ hr => (hz.test hr).trans (scaleOk.rpow_le
    (e.mono fun e => add_le_add e le_rfl))

end RegularAt

/-! ### Sharpening

As with typed fields, if values are smaller the difference estimates
adjust accordingly. Importantly we can do this for one curve at a time;
for an array of curves all known to be regular this gives uniform bounds.

Use interpolation from high orders down. We may work with an arbitrarily
small slope loss: aiming at `b + n*d`, we target `b + n*p` for p just
less than d. At high enough n this is trivial by regularity. Descend
in n by grid amplification. For the order n difference, average over
a grid of side cardinality `N` paying `-p`. This telescopes, allowing
us to estimate the average by using the value bound. To control the
difference from the average we sum at most n*N errors from order n+1,
which already pays an additional p.
-/

namespace Regular
open scoped Ultra.LocalTactic

variable [Fact Scale.Ok]

private lemma side_card {p : Hy ℝ} (hp : Ev (0 ≤ p)) :
    ∃ N : Hy ℕ, Ev (0 < N) ∧ ↑N ≐[sub] hh ^ (-p) := by
  have lo := scaleOk.rpow_le (show Ev (-p ≤ (0 : ℝ)) from hp.mono neg_nonpos.mpr)
  simp only [Real.rpow_zero] at lo
  have pos := scaleOk.rpow_pos (-p)
  let N : Hy ℕ := ⌈hh ^ (-p)⌉₊
  have h : Ev (hh ^ (-p) ≤ N) := .of_forall (Nat.le_ceil _)
  have h' : Ev ((N : ℝ) ≤ hh ^ (-p) + 1) :=
    pos.mono fun h => (Nat.ceil_lt_add_one h.le).le
  exact ⟨N, filter_all _ => Nat.cast_pos.mp ((¡pos).trans_le ¡h),
    by ugrow [h, h', pos, lo], by ugrow [h, pos]⟩

variable [NormedSpace ℝ E] {p s : Hy ℝ} {n : Hy ℕ}

private lemma descend
    (sp : s ≺[sub] hh ^ p) (hp : Ev (0 ≤ p))
    (val : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≲[sub] hh ^ b)
    (hn : Std YY n)
    (hi : ∀ t : Hy ℝ, Lim t → ‖fd (n + 1) z t s‖ ≲[sub] hh ^ (b + ↑(n + 1 : ℕ) * p))
    (t : Hy ℝ) (ht : Lim t) :
    ‖fd n z t s‖ ≲[sub] hh ^ (b + n * p) := by
  obtain ⟨N, pos, hN⟩ := side_card hp
  push_cast at hi
  have hn' : ↑n ≲[sub] 1 := (hn.map _).level_bound.mono level_le_sub
  have ok (j : Hy ℕ) (e : Ev (j ≤ n * N)) : Lim (t + j • s) := by
    have e' : Ev ((j : ℝ) ≤ n * N) := e.mono fun e => by exact_mod_cast e
    have g : j * s ≺[sub] 1 := by
      ugrow [show Ev (0 ≤ (j : ℝ)) from .of_forall (Nat.cast_nonneg _), hn', e', hN,
        sp, scaleOk.pos]
    have g' : j * s ≺[Budget.level YY] 1 := fun h => g (h.mono level_le_sub)
    simp only [Lim, nsmul_eq_mul]
    unfold Lim at ht
    ugrow [g', ht]
  obtain ⟨C, hC, _, hc⟩ := sub.uniform (· ≤ n * N) (fun j => ‖z (t + j • s)‖)
    (fun _ => hh ^ b) fun j e => val _ (ok j e)
  obtain ⟨D, hD, _, hd⟩ := sub.uniform (· ≤ n * N)
    (fun j => ‖fd (n + 1) z (t + j • s) s‖) (fun _ => hh ^ (b + (n + 1) * p))
    fun j e => hi _ (ok j e)
  have h : Ev (‖fd n z t s‖ ≤ 2 ^ n * (C * |hh ^ b|) / (N : ℝ) ^ n +
      n * (N : ℝ) * (D * |hh ^ (b + (n + 1) * p)|)) :=
    filter_all _ => fd_amplify ¡pos
      (fun j e => (le_abs_self _).trans ((¡hc) j e))
      (fun j e => (le_abs_self _).trans ((¡hd) j e))
  have power : hh ^ (-(n * p)) ≲[sub] (N : ℝ) ^ n :=
    Budget.Bound.trans (.of_ev_eq (scaleOk.pos.mono fun hp => by
        rw [mul_comm, ← neg_mul, Real.rpow_mul_natCast hp.le]))
      (hN.2.pow_of_closed (sub_powers hn))
  simp only [add_mul, one_mul] at h
  ugrow [h, hC, hD, hn', (hn.map ((2 : ℝ) ^ ·)).level_bound.mono level_le_sub, hN, power,
    scaleOk.pos]

private lemma coarse (hz : Regular z) (hb : Std YY b)
    (val : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≲[sub] hh ^ b)
    {d : Hy ℝ} (sd : Std YY d) (bound : s ≲[sub] hh ^ d)
    (sp : Std YY p) (hp : Ev (0 ≤ p)) (lt : Ev (p < d)) (hn : Std YY n) :
    ∀ t : Hy ℝ, Lim t → ‖fd n z t s‖ ≲[sub] hh ^ (b + n * p) := by
  have strict : s ≺[sub] hh ^ p :=
    fun h => (scaleOk.rpow_lt_rpow sd sp).mpr lt (h.trans bound)
  let bad := fun i : Hy ℕ =>
    ¬ ∀ t : Hy ℝ, Lim t → ‖fd (n + i) z t s‖ ≲[sub] hh ^ (b + ↑(n + i : ℕ) * p)
  intro t ht
  by_contra fail
  have localBad : Local YY bad := by unfold bad; show_local
  have allBad : ∀ i : Hy ℕ, Std YY i → bad i := by
    refine localBad.induction (fun h => fail (h t ht)) ?_
    intro i hi ih h
    apply ih
    exact descend strict hp val (hn.map₂ hi _) h
  obtain ⟨a, sa, hz⟩ := hz
  let i : Hy ℕ := ⌈(b - a) / (d - p)⌉₊
  have hi : Std YY i := by unfold i; ustd [sa, hb, sd, sp]
  apply allBad i hi
  intro t ht
  have e : Ev (0 < d) := filter_all _ => (¡hp).trans_lt ¡lt
  refine (hz t ht _ (hn.map₂ hi _) _ sd e _ bound).trans (scaleOk.rpow_le ?_)
  filter_upwards [lt] with j h
  have e : (b - a) / (d - p) ≤ ↑(n + i : ℕ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp e]

lemma sharpen (hz : Regular z) (hb : Std YY b)
    (val : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≲[sub] hh ^ b) :
    RegularAt b z := by
  intro t ht n hn d sd hd s hs
  refine scaleOk.close_loss fun ε sε hε => ?_
  let p : Hy ℝ := max 0 (d - ε / (n + 1))
  have sp : Std YY p := by unfold p; ustd [hn, sd, sε]
  have lt : Ev (p < d) := filter_all _ =>
    max_lt ¡hd (sub_lt_self _ (div_pos ¡hε (by positivity)))
  refine (hz.coarse hb val sd hs sp (.of_forall (le_max_left ..)) lt hn t ht).trans
    (scaleOk.rpow_le ?_)
  filter_upwards [lt] with i lt
  have h : (d - p) * (n + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp
    (sub_le_comm.mp (le_max_right ..))
  linarith only [lt, h]

end Regular

/-! ### Cube reformulation

Sample a path on a cube, all axes having the same time step s and
the same nominal length. Testing box norms is equivalent to testing
finite differences.
-/

namespace FDTest

/-- Box of a test; cardinality n even on inadmissible tests. -/
def box (r : FDTest) (h : ℝ) : Box where
  axes := Finset.range r.n
  len _ := if 0 < h ^ r.d ∧ h ^ r.d ≤ 1 then h ^ r.d else 1
  pos _ := by split; exact ‹_ ∧ _›.1; exact one_pos
  le_one _ := by split; exact ‹_ ∧ _›.2; exact le_rfl

omit [Scale] in
lemma dim_box (r : FDTest) (h : ℝ) : (r.box h).dim = r.n :=
  Finset.card_range _

omit [Scale] in
lemma vertex_time (r : FDTest) (v : Finset ℕ) :
    vertex v r.readTime = r.pt v.card := rfl

omit [Scale] in
lemma vertex_time_empty (r : FDTest) : vertex ∅ r.readTime = r.t := by
  rw [vertex_time, pt, Finset.card_empty, zero_smul, add_zero]

omit [Scale] in
lemma cdif_time (r : FDTest) (v : Finset ℕ) (f : ℝ → E) :
    cdif v (f r.readTime) = fd v.card f r.t r.s :=
  fd_cdif ..

namespace OK

lemma dim (hr : OK r) : Std YY (r.box hh).dim :=
  hr.n.congr (.of_forall (r.dim_box hh).symm)

lemma card_le {v : Hy (Finset ℕ)} (e : Ev (v ⊆ (r.box hh).axes)) :
    Ev (v.card ≤ r.n) :=
  e.mono fun e => (Finset.card_le_card e).trans_eq (r.dim_box hh)

variable [Fact Scale.Ok]

lemma vertex_lim (hr : OK r) {v : Hy (Finset ℕ)} (e : Ev (v ⊆ (r.box hh).axes)) :
    Lim (vertex v r.readTime) :=
  hr.pt (card_le e)

lemma len (hr : OK r) : Ev (∀ i, (r.box hh).len i = hh ^ r.d) :=
  filter_all _ => fun _ => ite_eq_left ⟨¡(scaleOk.rpow_pos r.d),
    Real.rpow_le_one (¡scaleOk.pos).le (¡scaleOk.lt_one).le (¡hr.pos).le⟩

lemma step (hr : OK r) (v : Hy (Finset ℕ)) :
    Ev ((r.box hh).step v = hh ^ (v.card * r.d)) := by
  filter_upwards [hr.len, scaleOk.pos] with i h g
  simp only [Box.step, h, Finset.prod_const]
  rw [mul_comm, Real.rpow_mul_natCast g.le]

lemma mesh (hr : OK r) : (r.box hh).mesh ≺[sub] 1 := by
  have e : (r.box hh).mesh ≲[sub] hh ^ r.d :=
    .of_le (.of_forall (r.box hh).mesh_nonneg)
      (filter_all _ => (Box.mesh_le_iff _).mpr
        ⟨(¡(scaleOk.rpow_pos r.d)).le, fun i _ => ((¡hr.len) i).le⟩)
  ugrow [e, scaleOk.strict_rpow hr.d hr.pos]

lemma of_box (hr : OK r) (h : (r.box hh).N (z r.readTime) ≲[sub] hh ^ a) :
    ‖r.onPath z‖ ≲[sub] hh ^ (a + r.cost) := by
  have e : Ev (‖r.onPath z‖ ≤ (r.box hh).N (z r.readTime) * hh ^ r.cost) := by
    filter_upwards [hr.step (r.box hh).axes] with i hi
    have g := (r.box hh).cdif_le (Finset.Subset.refl _) (z r.readTime)
    rw [cdif_time, hi] at g
    rw [show (r.box hh).axes.card = _ from r.dim_box hh] at g
    exact g
  ugrow [e, h, scaleOk.pos]

end OK
end FDTest

variable [Fact Scale.Ok]

lemma RegularAt.box (hz : RegularAt a z) (hr : FDTest.OK r) :
    (r.box hh).N (z r.readTime) ≲[sub] hh ^ a := by
  obtain ⟨v, e, h⟩ := testN (r.box hh) (z r.readTime)
  have fdBound := hz _ hr.lim _ (hr.n.of_le (FDTest.OK.card_le e)) _ hr.d hr.pos _ hr.bound
  have g : Ev (0 ≤ (r.box hh).N (z r.readTime)) := .of_forall (Box.N_nonneg ..)
  simp only [FDTest.cdif_time] at h
  ugrow [h, g, fdBound, (hr.dim.map ((2 : ℝ)^·)).level_bound.mono level_le_sub,
    hr.step v, scaleOk.pos]

lemma regularAt_iff_boxes :
    RegularAt a z ↔ ∀ r : Hy FDTest, FDTest.OK r → (r.box hh).N (z r.readTime) ≲[sub] hh ^ a :=
  ⟨fun hz _ => hz.box, fun h => .of_test fun _ hr => hr.of_box (h _ hr)⟩

lemma RegularAt.of_boxes
    (h : ∀ r : Hy FDTest, FDTest.OK r → (r.box hh).N (z r.readTime) ≲[sub] hh ^ a) :
    RegularAt a z :=
  regularAt_iff_boxes.mpr h

/-! ### Operations on paths -/

namespace RegularAt

lemma congr (hz : RegularAt a z) (e : ∀ t : Hy ℝ, Lim t → Ev (z t = w t)) :
    RegularAt a w :=
  .of_test fun _ hr =>
    Budget.Bound.trans (.of_ev_eq ((hr.congr e).mono fun h => congrArg _ h.symm)) (hz.test hr)

lemma const {x : Hy E} (h : ‖x‖ ≲[sub] hh ^ a) :
    RegularAt a (fun _ => x) :=
  .of_boxes fun _ _ => by simpa only [Box.N_const] using h

lemma zero : RegularAt a (fun _ => (0 : E)) :=
  const (by simp only [norm_zero]; ugrow [])

section
omit [Fact Scale.Ok]

lemma add (hz : RegularAt a z) (hw : RegularAt a w) : RegularAt a (fun t => z t + w t) := by
  refine of_test fun r hr => ?_
  have g : Ev (‖r.onPath (fun t => z t + w t)‖ ≤ ‖r.onPath z‖ + ‖r.onPath w‖) :=
    .of_forall (by intro; rw [FDTest.add]; exact norm_add_le ..)
  ugrow [g, hz.test hr, hw.test hr]

lemma neg (hz : RegularAt a z) : RegularAt a (fun t => -z t) :=
  .of_test fun _ hr => by simpa only [FDTest.neg, norm_neg] using hz.test hr

protected lemma sub (hz : RegularAt a z) (hw : RegularAt a w) :
    RegularAt a (fun t => z t - w t) := by
  simpa only [sub_eq_add_neg] using hz.add hw.neg

lemma id : RegularAt 0 (fun t => t) := by
  refine of_test fun r hr => ?_
  simp only [Real.norm_eq_abs, zero_add]
  by_cases h : Ev (r.n = 0)
  · have e : Ev (r.onPath (fun t => t) = r.t ∧ hh ^ r.cost = 1) :=
      h.mono fun h => by simp [FDTest.id, FDTest.cost, h]
    ugrow [e.left, e.right, hr.lim.mono level_le_sub]
  by_cases g : Ev (r.n = 1)
  · have e : Ev (r.onPath (fun t => t) = r.s ∧ hh ^ r.cost = hh ^ r.d) :=
      g.mono fun g => by simp [FDTest.id, FDTest.cost, g]
    ugrow [e.left, e.right, hr.bound]
  have e : Ev (r.onPath (fun t => t) = 0) :=
    filter_all _ => by simp [FDTest.id, ¡(ev_not.mpr h), ¡(ev_not.mpr g)]
  ugrow [e]

end

lemma congr_cost (hz : RegularAt a z) (e : Ev (a = b)) : RegularAt b z :=
  hz.mono (e.mono fun e => e.ge)

lemma via (hz : RegularAt a z) {y : Hy (ℝ → F)}
    (h : ∀ r : Hy FDTest, FDTest.OK r →
      Ev ((r.box hh).N (y r.readTime) ≤ (r.box hh).N (z r.readTime))) :
    RegularAt a y :=
  .of_boxes fun r hr => Budget.Bound.trans
    (.of_le (.of_forall (Box.N_nonneg ..)) (h r hr)) (hz.box hr)

lemma via_mul (hz : RegularAt a z) {w : Hy (ℝ → F)} (hw : RegularAt b w) {y : Hy (ℝ → G)}
    (h : ∀ r : Hy FDTest, FDTest.OK r →
      Ev ((r.box hh).N (y r.readTime) ≤
        (r.box hh).N (z r.readTime) * (r.box hh).N (w r.readTime))) :
    RegularAt (a + b) y :=
  .of_boxes fun r hr => Budget.Bound.trans
    (.of_le (.of_forall (Box.N_nonneg ..)) (h r hr))
    (by ugrow [hz.box hr, hw.box hr, scaleOk.pos])

lemma prodMk (hz : RegularAt a z) {w : Hy (ℝ → F)} (hw : RegularAt a w) :
    RegularAt a (fun t => (z t, w t)) :=
  .of_boxes fun _ hr => Budget.Bound.trans
    (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (Box.N_prodMk_le ..)))
    (by ugrow [hz.box hr, hw.box hr])

lemma fst {z : Hy (ℝ → E × F)} (hz : RegularAt a z) : RegularAt a (fun t => (z t).1) :=
  hz.via fun _ _ => .of_forall (Box.N_fst_le ..)

lemma snd {z : Hy (ℝ → E × F)} (hz : RegularAt a z) : RegularAt a (fun t => (z t).2) :=
  hz.via fun _ _ => .of_forall (Box.N_snd_le ..)

variable {I R 𝕜 : Type} [Fintype I] [NormedRing R] [NontriviallyNormedField 𝕜]

lemma apply {z : Hy (ℝ → I → E)} (hz : RegularAt a z) (i : I) :
    RegularAt a (fun t => z t i) :=
  hz.via fun _ _ => .of_forall (Box.N_apply_le ..)

lemma pi {z : Hy (ℝ → I → E)} (hz : ∀ i : I, RegularAt a (fun t => z t i)) :
    RegularAt a z := by
  refine of_boxes fun r hr => Budget.Bound.trans
    (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (Box.N_pi_le_sum ..))) ?_
  suffices ∀ S : Finset I, (∑ i ∈ S, (r.box hh).N (z r.readTime i)) ≲[sub] hh ^ a
    from this Finset.univ
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i S e h => simpa only [Finset.sum_insert e] using ((hz i).box hr).add h

lemma smul [Module R E] [IsBoundedSMul R E] {z : Hy (ℝ → R)}
    (hz : RegularAt a z) (hw : RegularAt b w) :
    RegularAt (a + b) (fun t => z t • w t) :=
  hz.via_mul hw fun _ _ => .of_forall (Box.N_smul_le ..)

lemma mul {z w : Hy (ℝ → R)} (hz : RegularAt a z) (hw : RegularAt b w) :
    RegularAt (a + b) (fun t => z t * w t) :=
  hz.via_mul hw fun _ _ => .of_forall (Box.N_mul_le ..)

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

lemma clm_apply {z : Hy (ℝ → (E →L[𝕜] F))}
    (hz : RegularAt a z) (hw : RegularAt b w) :
    RegularAt (a + b) (fun t => z t (w t)) :=
  hz.via_mul hw fun _ _ => .of_forall (Box.N_clm_apply_le ..)

lemma clm (hz : RegularAt a z) {m : Hy (E →L[𝕜] F)} (hm : ‖m‖ ≲[sub] 1) :
    RegularAt a (fun t => m (z t)) := by
  have h : ‖m‖ ≲[sub] hh ^ (0 : ℝ) := by simpa only [Real.rpow_zero] using hm
  exact ((const h).clm_apply hz).congr_cost (.of_forall (zero_add _))

lemma map (m : E →L[𝕜] F) (hz : RegularAt a z) :
    RegularAt a (fun t => m (z t)) :=
  hz.clm (.const _)

lemma bilinear (m : E →L[𝕜] F →L[𝕜] G)
    (hz : RegularAt a z) {w : Hy (ℝ → F)} (hw : RegularAt b w) :
    RegularAt (a + b) (fun t => m (z t) (w t)) :=
  (hz.map m).clm_apply hw

end RegularAt

namespace Regular

lemma coarse_common (hz : Regular z) {w : Hy (ℝ → F)} (hw : Regular w) :
    ∃ a : Hy ℝ, Std YY a ∧ RegularAt a z ∧ RegularAt a w := by
  obtain ⟨a, sa, hz⟩ := hz
  obtain ⟨b, sb, hw⟩ := hw
  exact ⟨min a b, sa.map₂ sb _, hz.mono (.of_forall (min_le_left ..)),
    hw.mono (.of_forall (min_le_right ..))⟩

omit [Fact Scale.Ok] in
lemma of_each_cost (hz : Regular z)
    {y : Hy (ℝ → F)}
    (h : ∀ a : Hy ℝ, Std YY a → RegularAt a z → RegularAt a y) :
    Regular y :=
  let ⟨a, sa, hz⟩ := hz; ⟨a, sa, h a sa hz⟩

lemma const {x : Hy E} (h : ‖x‖ ≲[powb] 1) : Regular (fun _ => x) :=
  let ⟨_, sa, h⟩ := scaleOk.moderate_iff.mp h; (RegularAt.const h).regular sa

lemma zero : Regular (fun _ => (0 : E)) :=
  const (by simp only [norm_zero]; ugrow [])

lemma add (hz : Regular z) (hw : Regular w) : Regular (fun t => z t + w t) :=
  let ⟨a, sa, hz, hw⟩ := hz.coarse_common hw
  ⟨a, sa, hz.add hw⟩

omit [Fact Scale.Ok] in
lemma neg (hz : Regular z) : Regular (fun t => -z t) :=
  hz.of_each_cost fun _ _ => RegularAt.neg

protected lemma sub (hz : Regular z) (hw : Regular w) : Regular (fun t => z t - w t) := by
  simpa only [sub_eq_add_neg] using hz.add hw.neg

lemma prodMk (hz : Regular z) {w : Hy (ℝ → F)} (hw : Regular w) :
    Regular (fun t => (z t, w t)) :=
  let ⟨a, sa, hz, hw⟩ := hz.coarse_common hw
  ⟨a, sa, hz.prodMk hw⟩

lemma fst {z : Hy (ℝ → E × F)} (hz : Regular z) : Regular (fun t => (z t).1) :=
  hz.of_each_cost fun _ _ => RegularAt.fst

lemma snd {z : Hy (ℝ → E × F)} (hz : Regular z) : Regular (fun t => (z t).2) :=
  hz.of_each_cost fun _ _ => RegularAt.snd

lemma congr (hz : Regular z) (e : ∀ t : Hy ℝ, Lim t → Ev (z t = w t)) :
    Regular w :=
  hz.of_each_cost fun _ _ h => h.congr e

omit [Fact Scale.Ok] in
lemma id : Regular (fun t => t) := RegularAt.id.regular (.const _)

variable {I R 𝕜 : Type} [Fintype I] [NormedRing R] [NontriviallyNormedField 𝕜]

lemma apply {z : Hy (ℝ → I → E)} (hz : Regular z) (i : I) :
    Regular (fun t => z t i) :=
  hz.of_each_cost fun _ _ h => h.apply i

lemma pi {z : Hy (ℝ → I → E)} (hz : ∀ i : I, Regular (fun t => z t i)) : Regular z := by
  classical
  have h (S : Finset I) : ∃ a : Hy ℝ, Std YY a ∧
      ∀ i ∈ S, RegularAt a (fun t => z t i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, .const _, by simp⟩
    | insert i S _ ih =>
      obtain ⟨a, sa, ha⟩ := ih
      obtain ⟨b, sb, hb⟩ := hz i
      refine ⟨min a b, sa.map₂ sb _, fun j e => ?_⟩
      rcases Finset.mem_insert.mp e with rfl|e
      · exact hb.mono (.of_forall (min_le_right ..))
      exact (ha j e).mono (.of_forall (min_le_left ..))
  obtain ⟨a, sa, ha⟩ := h Finset.univ
  exact ⟨a, sa, .pi fun i => ha i (Finset.mem_univ _)⟩

lemma smul [Module R E] [IsBoundedSMul R E] {z : Hy (ℝ → R)}
    (hz : Regular z) (hw : Regular w) :
    Regular (fun t => z t • w t) := by
  obtain ⟨_, sa, hz⟩ := hz
  obtain ⟨_, sb, hw⟩ := hw
  exact (hz.smul hw).regular (sa.map₂ sb _)

lemma mul {z w : Hy (ℝ → R)} (hz : Regular z) (hw : Regular w) :
    Regular (fun t => z t * w t) := hz.smul hw

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]

lemma clm_apply {z : Hy (ℝ → (E →L[𝕜] F))}
    (hz : Regular z) (hw : Regular w) :
    Regular (fun t => z t (w t)) := by
  obtain ⟨_, sa, hz⟩ := hz
  obtain ⟨_, sb, hw⟩ := hw
  exact (hz.clm_apply hw).regular (sa.map₂ sb _)

lemma clm (hz : Regular z) {m : Hy (E →L[𝕜] F)} (hm : ‖m‖ ≲[powb] 1) :
    Regular (fun t => m (z t)) :=
  (const hm).clm_apply hz

lemma map (m : E →L[𝕜] F) (hz : Regular z) : Regular (fun t => m (z t)) :=
  hz.clm (.const _)

lemma bilinear (m : E →L[𝕜] F →L[𝕜] G)
    (hz : Regular z) {w : Hy (ℝ → F)} (hw : Regular w) :
    Regular (fun t => m (z t) (w t)) :=
  (hz.map m).clm_apply hw

end Regular

/-! ### Closure and separation -/

lemma FDTest.OK.crude (hr : FDTest.OK r)
    (h : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≲[sub] hh ^ a) :
    ‖r.onPath z‖ ≲[sub] hh ^ a := by
  obtain ⟨C, hC, _, g⟩ := sub.uniform (· ≤ r.n) (fun j => ‖z (r.pt j)‖)
    (fun _ => hh ^ a) fun _ e => h _ (hr.pt e)
  have e : Ev (‖r.onPath z‖ ≤ 2 ^ r.n * (C * |hh ^ a|)) :=
    filter_all _ => fd_norm_le fun j e => (le_abs_self _).trans ((¡g) j e)
  ugrow [e, hC, (hr.n.map ((2 : ℝ)^·)).level_bound.mono level_le_sub]

lemma RegularAt.negligible (sa : Std YY a) (h : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≺[powb] 1) :
    RegularAt a z :=
  .of_test fun _ hr => hr.crude fun t ht =>
    scaleOk.negl_iff.mp (h t ht) _ (sa.map₂ hr.cost _)

lemma Regular.negligible (h : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≺[powb] 1) :
    Regular z :=
  ⟨0, .const _, .negligible (.const _) h⟩

lemma Regular.close (hz : Regular z)
    (h : ∀ t : Hy ℝ, Lim t → ‖w t - z t‖ ≺[powb] 1) :
    Regular w := by
  have hw : Regular (fun t => w t - z t) := .negligible h
  simpa only [sub_add_cancel] using hw.add hz

lemma Regular.of_approx [NormedSpace ℝ E]
    (sa : Std YY a) (val : ∀ t : Hy ℝ, Lim t → ‖z t‖ ≲[sub] hh ^ a)
    (h : ∀ d : Hy ℝ, Std YY d → ∃ w : Hy (ℝ → E), Regular w ∧
      ∀ t : Hy ℝ, Lim t → ‖z t - w t‖ ≲[sub] hh ^ d) :
    Regular z := by
  refine ⟨a, sa, .of_test fun r hr => ?_⟩
  obtain ⟨w, hw, g⟩ := h (a + r.cost) (sa.map₂ hr.cost _)
  have ha : hh ^ (a + r.cost) ≲[sub] hh ^ a :=
    scaleOk.rpow_le (hr.pos.mono fun e => le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) e.le))
  have hw' : RegularAt a w := by
    refine hw.sharpen sa fun t ht => ?_
    have e : Ev (‖w t‖ ≤ ‖z t‖ + ‖z t - w t‖) := .of_forall (norm_le_norm_add_norm_sub ..)
    ugrow [e, val t ht, g t ht, ha]
  have k := hr.crude (z := fun t => z t - w t) g
  simp only [FDTest.sub] at k
  have e : Ev (‖r.onPath z‖ ≤ ‖r.onPath w‖ + ‖r.onPath z - r.onPath w‖) :=
    .of_forall (by intro; rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub ..)
  ugrow [k, hw'.test hr, e]

variable {t u d : Hy ℝ}

omit [Fact Scale.Ok] in
lemma RegularAt.lip (hz : RegularAt a z) (ht : Lim t)
    (sd : Std YY d) (hd : Ev (0 < d)) (h : u - t ≲[sub] hh ^ d) :
    ‖z u - z t‖ ≲[sub] hh ^ (a + d) := by
  simpa only [fd_one, add_sub_cancel, Nat.cast_one, one_mul] using
    hz t ht 1 (.const _) d sd hd _ h

lemma Regular.puncture_zero (hz : Regular z) (ht : Lim t)
    (h : ∀ u : Hy ℝ, Lim u → Ev (u ≠ t) → ‖z u‖ ≺[powb] 1) :
    ‖z t‖ ≺[powb] 1 := by
  obtain ⟨a, sa, hz⟩ := hz
  refine scaleOk.negl_iff.mpr fun b sb => ?_
  let d : Hy ℝ := max 1 (b - a)
  have sd : Std YY d := sb.map₂ sa (fun b a => max 1 (b - a))
  have hd : Ev (0 < d) := .of_forall (one_pos.trans_le (le_max_left ..))
  let u : Hy ℝ := t + hh ^ d
  have step : u - t ≲[sub] hh ^ d := .of_ev_eq (.of_forall (add_sub_cancel_left ..))
  have hs : u - t ≺[Budget.level YY] 1 :=
    fun e => scaleOk.strict_rpow sd hd ((e.mono level_le_sub).trans step)
  have hu : Lim u := by unfold Lim at *; ugrow [ht, hs]
  have ne : Ev (u ≠ t) := (scaleOk.rpow_pos d).mono fun e => (lt_add_of_pos_right _ e).ne'
  have e : Ev (‖z t‖ ≤ ‖z u‖ + ‖z u - z t‖) := .of_forall (norm_le_norm_add_norm_sub ..)
  have e' : hh ^ (a + d) ≲[sub] hh ^ b :=
    scaleOk.rpow_le (.of_forall (sub_le_iff_le_add'.mp (le_max_right ..)))
  ugrow [e, e', hz.lip ht sd hd step, scaleOk.negl_iff.mp (h u hu ne) b sb]

lemma Regular.puncture (hz : Regular z) (hw : Regular w) (ht : Lim t)
    (h : ∀ u : Hy ℝ, Lim u → Ev (u ≠ t) → ‖z u - w u‖ ≺[powb] 1) :
    ‖z t - w t‖ ≺[powb] 1 :=
  (hz.sub hw).puncture_zero ht h

/-! ### Path sums and integrals -/

variable {I : Type} [Nonempty I] {z : Hy (ℝ → I → E)}

lemma RegularAt.sum {S : Hy (Finset I)}
    (hz : ∀ i : Hy I, Ev (i ∈ S) → RegularAt a (fun t => z t i))
    (hS : ↑S.card ≲[sub] hh ^ b) :
    RegularAt (a + b) (fun t => ∑ i ∈ S, z t i) := by
  refine of_test fun r hr => ?_
  obtain ⟨C, hC, _, g⟩ := sub.uniform (· ∈ S) (fun i => ‖r.onPath (fun t => z t i)‖)
    (fun _ => hh ^ (a + r.cost)) fun i e => (hz i e).test hr
  have e : Ev (‖r.onPath (fun t => ∑ i ∈ S, z t i)‖ ≤ S.card * (C * |hh ^ (a + r.cost)|)) := by
    filter_upwards [g] with _ g
    rw [FDTest.sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact norm_sum_le_of_le _ fun i h => (le_abs_self _).trans (g i h)
  ugrow [e, hC, hS, scaleOk.pos]

variable [NormedSpace ℝ E] [MeasurableSpace I]
open MeasureTheory
open scoped ENNReal
variable {μ : Hy (Measure I)}

lemma RegularAt.integral_weight (p : Hy (I → Prop)) (w : Hy (I → ℝ))
    (hint : ∀ t : Hy ℝ, Lim t → Ev (Integrable (z t) μ))
    (hp : Ev (∀ᵐ i ∂μ, p i ∧ 0 < w i))
    (hw : Ev (Integrable (fun i => (w i)⁻¹) μ)) (hw' : (∫ i, (w i)⁻¹ ∂μ) ≲[sub] hh ^ b)
    (hz : ∀ i : Hy I, Ev (p i) → RegularAt a (fun t => w i • z t i)) :
    RegularAt (a + b) (fun t => ∫ i, z t i ∂μ) := by
  refine of_test fun r hr => ?_
  obtain ⟨C, hC, _, g⟩ := sub.uniform p
    (fun i => ‖r.onPath (fun t => w i • z t i)‖) (fun _ => hh ^ (a + r.cost))
    fun i e => (hz i e).test hr
  have ev : Ev (∀ j, j ≤ r.n → Integrable (z (r.pt j)) μ) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun e => hint _ (hr.pt e)
  have e : Ev (‖r.onPath (fun t => ∫ i, z t i ∂μ)‖ ≤
      (∫ i, (w i)⁻¹ ∂μ) * (C * |hh ^ (a + r.cost)|)) := by
    filter_upwards [g, ev, hp, hw] with k g ev hp hw
    rw [r.integral ev, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (hw.mul_const _) ?_
    filter_upwards [hp] with i hi
    rw [le_inv_mul_iff₀ hi.2, ← norm_smul_of_nonneg hi.2.le, ← FDTest.smul]
    exact (le_abs_self _).trans (g i hi.1)
  ugrow [e, hC, hw', scaleOk.pos]

lemma RegularAt.integral (p : Hy (I → Prop))
    (hint : ∀ t : Hy ℝ, Lim t → Ev (Integrable (z t) μ))
    (hp : Ev (∀ᵐ i ∂μ, p i))
    (hm : Ev (IsFiniteMeasure μ)) (hm' : μ.real Set.univ ≲[sub] hh ^ b)
    (hz : ∀ i : Hy I, Ev (p i) → RegularAt a (fun t => z t i)) :
    RegularAt (a + b) (fun t => ∫ i, z t i ∂μ) := by
  refine integral_weight p (fun _ => 1) hint ?_ ?_ ?_ fun i e => ?_
  · exact hp.mono fun h => h.mono fun _ e => ⟨e, one_pos⟩
  · filter_upwards [hm] with i hi; exact integrable_const _
  · simpa only [inv_one, integral_const, smul_eq_mul, mul_one] using hm'
  · simpa only [one_smul] using hz i e

lemma RegularAt.setIntegral {s : Hy (Set I)}
    (hint : ∀ t : Hy ℝ, Lim t → Ev (Integrable (z t) (μ.restrict s)))
    (hs : Ev (MeasurableSet s)) (hm : Ev (μ s ≠ ∞)) (hm' : μ.real s ≲[sub] hh ^ b)
    (hz : ∀ i : Hy I, Ev (i ∈ s) → RegularAt a (fun t => z t i)) :
    RegularAt (a + b) (fun t => ∫ i in s, z t i ∂μ) := by
  refine integral (· ∈ s) hint (hs.mono ae_restrict_mem)
    (hm.mono isFiniteMeasure_restrict.mpr) ?_ hz
  simpa only [Measure.real, Measure.restrict_apply_univ] using hm'

end

open Ultra Param
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ### Field-valued paths

If a path has typed values and is regular pointwise then differences
as fields have full sharp derivative bounds. The proof first obtains
coarse derivative bounds, then interpolates. We give a local version
before specializing to the chamber.
-/

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {p q a b : Hy ℝ} {r : Hy FDTest} {k : Hy ℕ}

section Field

namespace FDTest

lemma fderiv_onPath (r : FDTest) {z : ℝ → E → F} {x : E}
    (h : ∀ j, j ≤ r.n → DifferentiableAt ℝ (z (r.pt j)) x) :
    fderiv ℝ (r.onPath z) x = r.onPath (fun t => fderiv ℝ (z t) x) :=
  (r.map_of (fun f => fderiv ℝ f x)
    (fun _ _ hf hg => ⟨hf.sub hg, fderiv_sub hf hg⟩) h).symm

lemma pds_onPath {I : Type} [Fintype I] [DecidableEq I]
    (r : FDTest) {z : ℝ → (I → ℝ) → F} {x : I → ℝ} (l : List I)
    (h : ∀ j, j ≤ r.n → ContDiffAt ℝ l.length (z (r.pt j)) x) :
    pds l (r.onPath z) x = r.onPath (fun t => pds l (z t) x) :=
  (r.map_of (fun f => pds l f x)
    (fun _ _ hf hg => ⟨hf.sub hg, pds_sub hf hg⟩) h).symm

variable [Scale] [Fact Scale.Ok] {z : Hy (ℝ → E → F)} {x : Hy E}

/-- A coarse estimate, without any time-step cost. -/
lemma jet (hn : Std YY r.n)
    (h : ∀ j : Hy ℕ, Ev (j ≤ r.n) → Jet k p a (z (r.pt j)) x) :
    Jet k p a (r.onPath z) x := by
  let f : Hy (ℕ → E → F) := fun j y => r.weight j • z (r.pt j) y
  have hj (j : Hy ℕ) (e : Ev (j ∈ Finset.range (r.n + 1))) : Jet k p a (f j) x := by
    have ej : Ev (j ≤ r.n) := e.mono fun e => Nat.le_of_lt_succ (Finset.mem_range.mp e)
    have sw : Std YY (r.weight j) := hn.map₂ (hn.of_le ej) (fun n j =>
      (-1 : ℝ) ^ (n - j) * n.choose j)
    exact (h j ej).const_smul (sw.level_bound.mono level_le_sub)
  have hs : ↑(Finset.range (r.n + 1)).card ≲[sub] hh ^ (0 : ℝ) := by
    simp only [Finset.card_range, Real.rpow_zero]
    exact (hn.map (fun n => (↑(n+1 : ℕ) : ℝ))).level_bound.mono level_le_sub
  refine ((Jet.sum hj hs).congr_cost (.of_forall (add_zero _))).congr ?_
  exact .of_forall (Filter.Eventually.of_forall fun y => by rw [apply, formula])

lemma typed (hn : Std YY r.n)
    (h : ∀ j : Hy ℕ, Ev (j ≤ r.n) → Typed p a (z (r.pt j)) x) :
    Typed p a (r.onPath z) x :=
  fun _ hk => jet hn (fun j e => h j e _ hk)

end FDTest

variable [Scale]

/-- Pointwise path tests and uniform type, locally. -/
structure PathLease (p a : Hy ℝ) (z : Hy (ℝ → E → F)) (x : Hy E) : Prop where
  sp : Std YY p
  sa : Std YY a
  nonneg : Ev (0 ≤ p)
  typed : ∀ y : Hy E, Mic p x y → ∀ t : Hy ℝ, Lim t → Typed p a (z t) y
  reg : ∀ y : Hy E, Mic p x y → Regular (fun t => z t y)

namespace PathLease

variable {z : Hy (ℝ → E → F)} {x : Hy E} [Fact Scale.Ok]

lemma test (h : PathLease p a z x) (hr : FDTest.OK r) :
    Typed p (a + r.cost) (r.onPath z) x := by
  refine typed_sharpen h.sa (h.sa.map₂ hr.cost _) h.nonneg
    (fun y hy => FDTest.typed hr.n fun _ e => h.typed y hy _ (hr.pt e)) ?_
  intro y hy
  have g := ((h.reg y hy).sharpen h.sa (fun _ ht => (h.typed y hy _ ht).val)).test hr
  simpa only [FDTest.apply] using g

lemma fderiv_reg (h : PathLease p a z x) :
    Regular (fun t => fderiv ℝ (z t) x) := by
  refine ⟨a - p, h.sa.map₂ h.sp _, .of_test fun r hr => ?_⟩
  have e : Ev (∀ j, j ≤ r.n → DifferentiableAt ℝ (z (r.pt j)) x) := by
    refine hr.grid (p := fun t => DifferentiableAt ℝ (z t) x) fun t ht => ?_
    exact (h.typed _ (.refl _) t ht 1 (.const _)).cd.mono fun h => h.differentiableAt (by simp)
  refine Budget.Bound.trans (.of_ev_eq
    (e.mono fun e => congrArg _ (r.fderiv_onPath e).symm)) ?_
  exact ((h.test hr).fderiv.congr_cost (.of_forall (add_sub_right_comm ..))).val

variable {I : Type} [Fintype I] [DecidableEq I]
    {z : Hy (ℝ → (I → ℝ) → F)} {x : Hy (I → ℝ)} {l : Hy (List I)}

lemma pds_test (h : PathLease p a z x) (hl : Std YY l.length) (hr : FDTest.OK r) :
    Ev (pds l (r.onPath z) x = r.onPath (fun t => pds l (z t) x)) := by
  have e : Ev (∀ j, j ≤ r.n → ContDiffAt ℝ l.length (z (r.pt j)) x) :=
    ev_forall.mpr fun j => ev_imp.mpr fun e => (h.typed _ (.refl _) _ (hr.pt e) _ hl).cd
  exact e.mono (r.pds_onPath l)

lemma pds_reg (h : PathLease p a z x) (hl : Std YY l.length) :
    Regular (fun t => pds l (z t) x) := by
  refine ⟨a - l.length * p, by ustd [h.sa, hl, h.sp], .of_test fun r hr => ?_⟩
  refine Budget.Bound.trans
    (.of_ev_eq ((h.pds_test hl hr).mono fun e => congrArg _ e.symm)) ?_
  exact (((h.test hr).pds hl).congr_cost (.of_forall (add_sub_right_comm ..))).val

/-- Even an individual finite jet bound at a point suffices, given
the underlying qualitative lease. -/
lemma jet (h : PathLease p a z x) (hk : Std YY k) (sq : Std YY q) (sb : Std YY b)
    (hj : ∀ t : Hy ℝ, Lim t → Jet k q b (z t) x)
    (hr : FDTest.OK r) : Jet k q (b + r.cost) (r.onPath z) x := by
  refine Jet.of_pds hk (h.test hr k hk).cd fun l e => ?_
  have hl := hk.of_le e
  have reg : RegularAt (b - l.length * q) (fun t => pds l (z t) x) :=
    (h.pds_reg hl).sharpen (by ustd [sb, hl, sq]) fun t ht => (hj t ht).val_pds e
  refine Budget.Bound.trans (.of_ev_eq ((h.pds_test hl hr).mono fun e => congrArg _ e)) ?_
  simpa only [add_sub_right_comm] using reg.test hr

end PathLease
end Field

/-! ### Chamber -/

variable [Clock] {x : Hy (V 4)} {f g : Hy (V 4 → E)}

namespace Ch
open SmoothBranching.Extensions

lemma cd (hf : Ch p a f) : Ev (ContDiff ℝ ∞ f) := hf.1

lemma typed [Scale] (hf : Ch p a f) (hx : InCh x) : Typed p a f x := hf.2.now x hx

lemma val [Scale] (hf : Ch p a f) (hx : InCh x) : ‖f x‖ ≲[sub] hh ^ a := (hf.typed hx).val

lemma mk (cd : Ev (ContDiff ℝ ∞ f))
    (typed : ∀ [Scale] (x : Hy (V 4)), InCh x → Typed p a f x) : Ch p a f :=
  ⟨cd, .mk typed⟩

lemma congr (hf : Ch p a f) (e : Ev (f = g)) : Ch p a g :=
  mk (filter_all _ => by rw [← ¡e]; exact ¡hf.cd) fun _ hx =>
    (hf.typed hx).congr (e.mono fun h => h.symm ▸ Filter.EventuallyEq.refl _ _)

lemma of_typed (cd : Ev (ContDiff ℝ ∞ f))
    (typed : ∀ [Scale] [Fact Scale.Ok] (x : Hy (V 4)), InCh x → Typed p a f x) :
    Ch p a f :=
  mk cd fun x hx => letI := hx.ok.fact; typed x hx

lemma mono (hf : Ch p a f) (ep : Ev (p ≤ q)) (ea : Ev (b ≤ a)) :
    Ch q b f :=
  of_typed hf.cd fun _ hx => (hf.typed hx).mono ep ea

lemma mono_p (hf : Ch p a f) (ep : Ev (p ≤ q)) : Ch q a f :=
  hf.mono ep (.of_forall le_rfl)

lemma mono_cost (hf : Ch p a f) (ea : Ev (b ≤ a)) : Ch p b f :=
  hf.mono (.of_forall le_rfl) ea

lemma sharpen [ClockOK] (hf : Ch p a f)
    (sa : Std YY a) (sb : Std YY b) (hp : Ev (0 ≤ p))
    (val : ∀ [Scale] (x : Hy (V 4)), InCh x → ‖f x‖ ≲[sub] hh ^ b) :
    Ch p b f :=
  of_typed hf.cd fun _ hx => typed_sharpen sa sb hp
    (fun _ e => hf.typed (hx.mic e)) (fun _ e => val _ (hx.mic e))

lemma zero : Ch p a (fun _ => (0 : E)) :=
  of_typed (.of_forall contDiff_const) fun _ _ => Typed.zero

lemma add (hf : Ch p a f) (hg : Ch p a g) : Ch p a (fun x => f x + g x) :=
  of_typed (filter_all _ => (¡hf.cd).add ¡hg.cd)
    fun _ hx => (hf.typed hx).add (hg.typed hx)

lemma neg (hf : Ch p a f) : Ch p a (fun x => -f x) :=
  of_typed (hf.cd.mono fun h => h.neg) fun _ hx => (hf.typed hx).neg

protected lemma sub (hf : Ch p a f) (hg : Ch p a g) : Ch p a (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma const_smul (hf : Ch p a f) {t : Hy ℝ} (ht : Lim t) :
    Ch p a (fun x => t • f x) :=
  of_typed (hf.cd.mono fun h => contDiff_const.smul h)
    fun _ hx => (hf.typed hx).const_smul (ht.mono level_le_sub)

lemma map (m : E →L[ℝ] F) (hf : Ch p a f) :
    Ch p a (fun x => m (f x)) :=
  of_typed (hf.cd.mono fun h => m.contDiff.comp h)
    fun _ hx => (hf.typed hx).map m

lemma clm_apply {f : Hy (V 4 → (E →L[ℝ] F))} (hf : Ch p a f) (hg : Ch p b g) :
    Ch p (a + b) (fun x => f x (g x)) :=
  of_typed (filter_all _ => (¡hf.cd).clm_apply ¡hg.cd)
    fun _ hx => (hf.typed hx).clm_apply (hg.typed hx)

lemma bilinear (m : E →L[ℝ] F →L[ℝ] G) (hf : Ch p a f) {g : Hy (V 4 → F)} (hg : Ch p b g) :
    Ch p (a + b) (fun x => m (f x) (g x)) :=
  (hf.map m).clm_apply hg

lemma smul {f : Hy (V 4 → ℝ)} (hf : Ch p a f) (hg : Ch p b g) :
    Ch p (a + b) (fun x => f x • g x) :=
  of_typed (filter_all _ => (¡hf.cd).smul ¡hg.cd)
    fun _ hx => (hf.typed hx).smul (hg.typed hx)

lemma mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (V 4 → R)}
    (hf : Ch p a f) (hg : Ch p b g) :
    Ch p (a + b) (fun x => f x * g x) :=
  of_typed (filter_all _ => (¡hf.cd).mul ¡hg.cd)
    fun _ hx => (hf.typed hx).mul (hg.typed hx)

lemma prodMk (hf : Ch p a f) {g : Hy (V 4 → F)} (hg : Ch p a g) :
    Ch p a (fun x => (f x, g x)) :=
  of_typed (filter_all _ => (¡hf.cd).prodMk ¡hg.cd)
    fun _ hx => (hf.typed hx).prodMk (hg.typed hx)

lemma fst {f : Hy (V 4 → E × F)} (hf : Ch p a f) : Ch p a (fun x => (f x).1) :=
  hf.map (ContinuousLinearMap.fst ..)

lemma snd {f : Hy (V 4 → E × F)} (hf : Ch p a f) : Ch p a (fun x => (f x).2) :=
  hf.map (ContinuousLinearMap.snd ..)

lemma apply {I : Type} [Fintype I] {f : Hy (V 4 → I → E)}
    (hf : Ch p a f) (i : I) : Ch p a (fun x => f x i) :=
  hf.map (ContinuousLinearMap.proj i)

lemma pi {I : Type} [Fintype I] {f : Hy (V 4 → I → E)}
    (hf : ∀ i : I, Ch p a (fun x => f x i)) : Ch p a f := by
  refine of_typed ?_ fun _ hx => .pi fun i => (hf i).typed hx
  have e : Ev (∀ i, ContDiff ℝ ∞ (fun x => f x i)) :=
    Filter.eventually_all.mpr fun i => (hf i).cd
  exact e.mono contDiff_pi.mpr

protected lemma fderiv (hf : Ch p a f) : Ch p (a - p) (fderiv ℝ f) :=
  mk (hf.cd.mono fun h => h.fderiv_right le_rfl) fun _ hx => (hf.typed hx).fderiv

protected lemma pds (hf : Ch p a f) {l : Hy (List (Fin 4))} (hl : Std YY l.length) :
    Ch p (a - l.length * p) (pds l f) :=
  mk (hf.cd.mono fun h => h.pds _ (WithTop.coe_le_coe.mpr le_top)) fun _ hx => (hf.typed hx).pds hl

protected lemma pd (hf : Ch p a f) (i : Hy (Fin 4)) :
    Ch p (a - p) (pd i f) :=
  mk (hf.cd.mono fun h => h.pd _ le_rfl) fun _ hx => (hf.typed hx).pd i

end Ch

variable {c : Hy ℝ} {z w : Hy (ℝ → V 4 → E)}

lemma FDTest.ch (hn : Std YY r.n)
    (hz : ∀ j : Hy ℕ, Ev (j ≤ r.n) → Ch p a (z (r.pt j))) :
    Ch p a (r.onPath z) := by
  refine Ch.of_typed ?_ fun _ hx => FDTest.typed hn fun j e => (hz j e).typed hx
  have e : Ev (∀ j, j ≤ r.n → ContDiff ℝ ∞ (z (r.pt j))) :=
    ev_forall.mpr fun j => ev_imp.mpr fun e => (hz j e).cd
  exact e.mono (r.property fun _ _ => ContDiff.sub)

variable [Scale]

lemma FDTest.OK.ch [Fact Scale.Ok] (hr : FDTest.OK r)
    (hz : ∀ t : Hy ℝ, Lim t → Ch p a (z t)) :
    Ch p a (r.onPath z) :=
  FDTest.ch hr.n fun _ e => hz _ (hr.pt e)

namespace ChPath

lemma const (sa : Std YY a) (hf : Ch p a f) : ChPath c (fun _ => f) := by
  intro x hx _
  let := hx.ok.fact
  exact (RegularAt.const (hf.val hx)).regular sa

section
omit [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma reg (hz : ChPath c z) (hx : InCh x) (g : Zone c (x 0)) :
    Regular (fun t => z t x) :=
  hz _ hx g

lemma zero : ChPath c (fun _ _ => (0 : E)) :=
  fun _ hx _ => letI := hx.ok.fact; Regular.zero

lemma congr (hz : ChPath c z) (e : ∀ t : Hy ℝ, Lim t → Ev (z t = w t)) :
    ChPath c w := by
  intro x hx g
  let := hx.ok.fact
  exact (hz x hx g).congr fun t ht => (e t ht).mono fun e => congrFun e x

lemma close (hz : ChPath c z)
    (e : ∀ x : Hy (V 4), InCh x → Zone c (x 0) →
      ∀ t : Hy ℝ, Lim t → ‖w t x - z t x‖ ≺[powb] 1) :
    ChPath c w :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).close (e x hx g)

lemma add (hz : ChPath c z) (hw : ChPath c w) :
    ChPath c (fun t x => z t x + w t x) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).add (hw x hx g)

lemma neg (hz : ChPath c z) : ChPath c (fun t x => -z t x) :=
  fun x hx g => (hz x hx g).neg

protected lemma sub (hz : ChPath c z) (hw : ChPath c w) :
    ChPath c (fun t x => z t x - w t x) := by
  simpa only [sub_eq_add_neg] using hz.add hw.neg

lemma prodMk (hz : ChPath c z) {w : Hy (ℝ → V 4 → F)} (hw : ChPath c w) :
    ChPath c (fun t x => (z t x, w t x)) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).prodMk (hw x hx g)

lemma fst {z : Hy (ℝ → V 4 → E × F)} (hz : ChPath c z) :
    ChPath c (fun t x => (z t x).1) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).fst

lemma snd {z : Hy (ℝ → V 4 → E × F)} (hz : ChPath c z) :
    ChPath c (fun t x => (z t x).2) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).snd

variable {I : Type} [Fintype I]

lemma apply {z : Hy (ℝ → V 4 → I → E)} (hz : ChPath c z) (i : I) :
    ChPath c (fun t x => z t x i) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).apply i

lemma pi {z : Hy (ℝ → V 4 → I → E)}
    (hz : ∀ i : I, ChPath c (fun t x => z t x i)) :
    ChPath c z :=
  fun x hx g => letI := hx.ok.fact; .pi fun i => hz i x hx g

end

lemma map (m : E →L[ℝ] F) (hz : ChPath c z) :
    ChPath c (fun t x => m (z t x)) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).map m

lemma clm_apply {z : Hy (ℝ → V 4 → (E →L[ℝ] F))}
    (hz : ChPath c z) (hw : ChPath c w) :
    ChPath c (fun t x => z t x (w t x)) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).clm_apply (hw x hx g)

lemma smul {z : Hy (ℝ → V 4 → ℝ)} (hz : ChPath c z) (hw : ChPath c w) :
    ChPath c (fun t x => z t x • w t x) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).smul (hw x hx g)

lemma mul {R : Type} [NormedRing R] {z w : Hy (ℝ → V 4 → R)}
    (hz : ChPath c z) (hw : ChPath c w) :
    ChPath c (fun t x => z t x * w t x) :=
  fun x hx g => letI := hx.ok.fact; (hz x hx g).mul (hw x hx g)

section

variable [ClockOK] (hz : ChPath c z)
    (field : ∀ t : Hy ℝ, Lim t → Ch p a (z t)) (sp : Std YY p) (sa : Std YY a)
    (nonneg : Ev (0 ≤ p))
include hz field sp sa nonneg

lemma lease (hx : InCh x) (g : Zone c (x 0)) : PathLease p a z x :=
  ⟨sp, sa, nonneg,
    fun _ e _ ht => (field _ ht).typed (hx.mic e),
    fun _ e => hz _ (hx.mic e) (g.mic hx.ok e.time)⟩

lemma test (hx : InCh x) (g : Zone c (x 0)) (hr : FDTest.OK r) :
    Typed p (a + r.cost) (r.onPath z) x :=
  letI := hx.ok.fact; (hz.lease field sp sa nonneg hx g).test hr

lemma jet (hx : InCh x) (g : Zone c (x 0))
    (hk : Std YY k) (sq : Std YY q) (sb : Std YY b)
    (hj : ∀ t : Hy ℝ, Lim t → Jet k q b (z t) x)
    (hr : FDTest.OK r) :
    Jet k q (b + r.cost) (r.onPath z) x :=
  letI := hx.ok.fact; (hz.lease field sp sa nonneg hx g).jet hk sq sb hj hr

protected lemma fderiv : ChPath c (fun t => fderiv ℝ (z t)) :=
  fun _ hx g =>
    letI := hx.ok.fact; (hz.lease field sp sa nonneg hx g).fderiv_reg

protected lemma pds {l : Hy (List (Fin 4))} (hl : Std YY l.length) :
    ChPath c (fun t => pds l (z t)) :=
  fun _ hx g =>
    letI := hx.ok.fact; (hz.lease field sp sa nonneg hx g).pds_reg hl

protected lemma pd (i : Hy (Fin 4)) : ChPath c (fun t => pd i (z t)) :=
  hz.pds field sp sa nonneg (l := [i]) (.const 1)

/-- Regularity of linear probes follows from rough size control on the zone. -/
lemma detect [Fact Scale.Ok] (m : Hy ((V 4 → E) →ₗ[ℝ] F)) (sb : Std YY b)
    (h : ∀ d : Hy ℝ, Std YY d → ∀ f : Hy (V 4 → E), Ch p a f →
      (∀ x : Hy (V 4), InCh x → Zone c (x 0) → Typed p d f x) →
      ‖m f‖ ≲[sub] hh ^ (d + b)) :
    Regular (fun t => m (z t)) := by
  refine ⟨a + b, sa.map₂ sb _, .of_test fun r hr => ?_⟩
  have k := h (a + r.cost) (sa.map₂ hr.cost _) (r.onPath z) (hr.ch field)
    (fun _ hx g => hz.test field sp sa nonneg hx g hr)
  refine Budget.Bound.trans (.of_ev_eq (.of_forall (congrArg _ (r.map m z)))) ?_
  exact k.trans (.of_ev_eq (.of_forall (congrArg _ (add_right_comm ..))))

end
end ChPath

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
