module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Small power accounting

The C¹ and beam estimates for warm private disks in ADS
(`tprivate`) have to be uniform, even if the small parameter
is *not* infinitesimal. We deliberately set up large margins in
exponents. This file collects elementary estimates for budgeted
quantities: in particular `Pair`, a convenient calculus for two-point
bounds (values and difference).

Alongside that ordinary accounting we need good *price* behavior
on very small displacements: later in this file we package
no-loss price continuity and analyticity at a declared width as
`Stable`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open ZoomCalc.BigZ
open scoped Matrix

variable [Zoom]

/-! ## Ordinary accounting -/

/-- The small scale to be used for budgeting. -/
structure Grade where
  ε : K
  pos : 0 < ε
  tiny : ε ≤ 1 / 10 ^ 30

namespace Grade
variable (g : Grade) {i j k : ℤ}

/-- The budget for an exponent (either sign). -/
@[no_expose] def pow (i : ℤ) : K := g.ε ^ i

theorem zero : g.pow 0 = 1 := zpow_zero _

theorem one : g.pow 1 = g.ε := zpow_one _

theorem nat (n : ℕ) : g.pow (n : ℤ) = g.ε ^ n := zpow_natCast _ _

theorem mul (i j : ℤ) : g.pow i * g.pow j = g.pow (i+j) :=
  (zpow_add₀ g.pos.ne' i j).symm

theorem inv (i : ℤ) : (g.pow i)⁻¹ = g.pow (-i) := (zpow_neg _ _).symm

theorem pp (i) : 0 < g.pow i := zpow_pos g.pos _

theorem nn (i) : 0 ≤ g.pow i := (g.pp i).le

theorem small : g.ε < 1 := by karith [g.tiny]

theorem strict : StrictAnti g.pow := zpow_right_strictAnti₀ g.pos g.small

theorem mono (h : i ≤ j) : g.pow j ≤ g.pow i := g.strict.antitone h

theorem unit (h : 0 ≤ i) : g.pow i ≤ 1 := (g.mono h).trans_eq g.zero

theorem drop (h : i < j) : 10^20 * g.pow j ≤ g.pow i := by
  have h' := g.mono (show i+1 ≤ j from h)
  rw [← g.mul, g.one] at h'
  karith [h', g.nn i, g.tiny * g.nn i]

theorem step (j) : 10^20 * g.pow j ≤ g.pow (j-1) :=
  g.drop (sub_lt_self _ Int.zero_lt_one)

theorem large : 10^20 ≤ g.pow (-1) := by
  have h := g.step 0
  rw [g.zero, mul_one] at h
  exact h

theorem twice (j) : g.pow j + g.pow j ≤ g.pow (j-1) := by
  karith [g.step j, g.nn j]

end Grade

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Bound a value at one budget. -/
structure Bound (g : Grade) (i : ℤ) (x : A) : Prop where
  val : size x ≤ g.pow i

/-- Bound two values at one budget. Think of `δ` as a scaled
displacement of the input; the output diff must also pay that factor.
-/
structure Pair (g : Grade) (δ : K) (i : ℤ) (x y : A) : Prop where
  left : Bound g i x
  right : Bound g i y
  diff : size (x - y) ≤ δ * g.pow i

variable {g : Grade} {i j : ℤ} {δ : K} {x y u v : A}

namespace Bound

theorem weaken (h : Bound g i x) (e : j ≤ i) : Bound g j x :=
  ⟨h.val.trans (g.mono e)⟩

theorem basic_of_size (g : Grade) {x : A} (h : size x ≤ 10^20) : Bound g (-1) x :=
  ⟨h.trans g.large⟩

variable [GenericTheory]
open ZoomCalc.Cart (size_nonneg size_zero size_neg size_add_le size_k size_smul)

theorem zero : Bound g i (0 : A) := ⟨size_zero.trans_le (g.nn _)⟩

theorem abs {c : K} (h : Bound g i c) : |c| ≤ g.pow i :=
  (size_k c).symm.trans_le h.val

theorem of_abs {c : K} (h : |c| ≤ g.pow i) : Bound g i c :=
  ⟨(size_k _).trans_le h⟩

theorem basic (g : Grade) {c : K} (h : |c| ≤ 10^20) : Bound g (-1) c :=
  of_abs (h.trans g.large)

theorem unit (g : Grade) {c : K} (h : |c| ≤ 1) : Bound g 0 c :=
  of_abs (h.trans_eq g.zero.symm)

theorem pow (g : Grade) (i) : Bound g i (g.pow i) :=
  of_abs (abs_of_pos (g.pp _)).le

theorem neg (h : Bound g i x) : Bound g i (-x) :=
  ⟨(size_neg _).trans_le h.val⟩

theorem add (hx : Bound g i x) (hy : Bound g i y) : Bound g (i-1) (x+y) :=
  ⟨(size_add_le x y).trans ((add_le_add hx.val hy.val).trans (g.twice i))⟩

theorem sub (hx : Bound g i x) (hy : Bound g i y) : Bound g (i-1) (x-y) := by
  rw [sub_eq_add_neg x]; exact hx.add hy.neg

theorem plus (hx : Bound g i x) (hy : Bound g j y) : Bound g (min i j - 1) (x+y) :=
  (hx.weaken (min_le_left ..)).add (hy.weaken (min_le_right ..))

theorem minus (hx : Bound g i x) (hy : Bound g j y) : Bound g (min i j - 1) (x-y) :=
  (hx.weaken (min_le_left ..)).sub (hy.weaken (min_le_right ..))

theorem smul {a : K} (ha : Bound g i a) (hx : Bound g j x) : Bound g (i+j) (a • x) :=
  ⟨(size_smul ..).trans_le
    ((mul_le_mul ha.abs hx.val (size_nonneg _) (g.nn _)).trans_eq (g.mul ..))⟩

theorem mul {a b : K} (ha : Bound g i a) (hb : Bound g j b) : Bound g (i+j) (a*b) :=
  ha.smul hb

theorem self (hx : Bound g i x) (d : 0 ≤ δ) : Pair g δ i x x :=
  ⟨hx, hx, by rw [sub_self, size_zero]; exact mul_nonneg d (g.nn i)⟩

end Bound

variable [GenericTheory]
open ZoomCalc.Cart (size_nonneg size_zero size_neg size_add_le size_k size_smul)

namespace Pair

theorem nn (h : Pair g δ i x y) : 0 ≤ δ :=
  nonneg_of_mul_nonneg_left ((size_nonneg _).trans h.diff) (g.pp _)

theorem abs {a b : K} (h : Pair g δ i a b) : |a - b| ≤ δ * g.pow i :=
  (size_k _).symm.trans_le h.diff

theorem weaken (h : Pair g δ i x y) (e : j ≤ i) : Pair g δ j x y :=
  ⟨h.left.weaken e, h.right.weaken e, h.diff.trans (mul_le_mul_of_nonneg_left (g.mono e) h.nn)⟩

theorem zero (d : 0 ≤ δ) : Pair g δ i (0 : A) 0 := Bound.zero.self d

theorem basic {c : K} (g : Grade) (d : 0 ≤ δ) (h : |c| ≤ 10^20) : Pair g δ (-1) c c :=
  (Bound.basic g h).self d

theorem neg (h : Pair g δ i x y) : Pair g δ i (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg, ← neg_sub x y, size_neg]; exact h.diff⟩

theorem add (hx : Pair g δ i x y) (hu : Pair g δ i u v) :
    Pair g δ (i-1) (x+u) (y+v) := by
  refine ⟨hx.left.add hu.left, hx.right.add hu.right, ?_⟩
  rw [add_sub_add_comm]
  apply (size_add_le ..).trans
  apply (add_le_add hx.diff hu.diff).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (g.twice i) hx.nn

theorem sub (hx : Pair g δ i x y) (hu : Pair g δ i u v) :
    Pair g δ (i-1) (x-u) (y-v) := by
  rw [sub_eq_add_neg x, sub_eq_add_neg y]
  exact hx.add hu.neg

theorem plus (hx : Pair g δ i x y) (hu : Pair g δ j u v) :
    Pair g δ (min i j - 1) (x+u) (y+v) :=
  (hx.weaken (min_le_left ..)).add (hu.weaken (min_le_right ..))

theorem minus (hx : Pair g δ i x y) (hu : Pair g δ j u v) :
    Pair g δ (min i j - 1) (x-u) (y-v) :=
  (hx.weaken (min_le_left ..)).sub (hu.weaken (min_le_right ..))

variable {a b c d : K}

theorem smul (ha : Pair g δ i a b) (hx : Pair g δ j x y) :
    Pair g δ (i+j-1) (a • x) (b • y) := by
  have hg : i+j-1 ≤ i+j := sub_le_self _ zero_le_one
  refine ⟨(ha.left.smul hx.left).weaken hg, (ha.right.smul hx.right).weaken hg, ?_⟩
  rw [← sub_add_sub_cancel (a • x) (b • x), ← sub_smul, ← smul_sub]
  apply (size_add_le ..).trans
  rw [size_smul, size_smul]
  apply (add_le_add
    (mul_le_mul ha.abs hx.left.val (size_nonneg _) (mul_nonneg ha.nn (g.nn _)))
    (mul_le_mul ha.right.abs hx.diff (size_nonneg _) (g.nn _))).trans
  rw [mul_assoc, mul_left_comm (g.pow _), ← mul_add, g.mul]
  exact mul_le_mul_of_nonneg_left (g.twice _) ha.nn

theorem mul (ha : Pair g δ i a b) (hc : Pair g δ j c d) :
    Pair g δ (i+j-1) (a*c) (b*d) := ha.smul hc

theorem sq (ha : Pair g δ i a b) : Pair g δ (i+i-1) (a^2) (b^2) := by
  rw [pow_two, pow_two]; exact ha.mul ha

/-- Simple operational bound for a Lipschitz rule. -/
theorem lip {z w : B} (h : Pair g δ i x y)
    (hz : size z ≤ 10^20 * size x)
    (hw : size w ≤ 10^20 * size y)
    (hd : size (z-w) ≤ 10^20 * size (x-y)) :
    Pair g δ (i-1) z w := by
  have hh : (0 : K) ≤ 10^20 := by karith
  refine ⟨⟨hz.trans ((mul_le_mul_of_nonneg_left h.left.val hh).trans (g.step i))⟩,
    ⟨hw.trans ((mul_le_mul_of_nonneg_left h.right.val hh).trans (g.step i))⟩, hd.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left h.diff hh).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (g.step i) h.nn

theorem inv (h : Pair g δ i a b) (ha : 0.01 ≤ a) (hb : 0.01 ≤ b) :
    Pair g δ (i-1) a⁻¹ b⁻¹ := by
  have val {x : K} (hx : 0.01 ≤ x) : size x⁻¹ ≤ 10^20 * size x := by
    have hx' : 0 < x := by karith [hx]
    rw [size_k, size_k, abs_of_pos (inv_pos.mpr hx'), abs_of_pos hx',
      inv_le_iff_one_le_mul₀ hx']
    karith [hx, hx * hx]
  apply h.lip (val ha) (val hb)
  have ha' : 0 < a := by karith [ha]
  have hb' : 0 < b := by karith [hb]
  have low : 1 ≤ 10^20 * (a*b) := by karith [ha * hb, ha, hb]
  rw [size_k, size_k, inv_sub_inv ha'.ne' hb'.ne', abs_div,
    abs_of_pos (mul_pos ha' hb'), abs_sub_comm b,
    div_le_iff₀ (mul_pos ha' hb')]
  karith [low * abs_nonneg (a-b)]

theorem sqrt (h : Pair g δ i a b) (ha : 0.01 ≤ a) (hb : 0.01 ≤ b) :
    Pair g δ (i-1) (K.sqrt a) (K.sqrt b) := by
  have val {x : K} (hx : 0.01 ≤ x) : size (K.sqrt x) ≤ 10^20 * size x := by
    have hx' : 0 ≤ x := by karith [hx]
    rw [size_k, size_k, abs_of_nonneg (K.sqrt_nonneg _), abs_of_nonneg hx']
    karith [K.sq_sqrt hx', hx, sq_nonneg (K.sqrt x - 1)]
  apply h.lip (val ha) (val hb)
  have ha' : 0 ≤ a := by karith [ha]
  have hb' : 0 ≤ b := by karith [hb]
  have low : (0.1 : K) ≤ K.sqrt a :=
    le_of_sq_le_sq (by rw [K.sq_sqrt ha']; karith [ha]) (K.sqrt_nonneg _)
  have e : a-b = (K.sqrt a-K.sqrt b) * (K.sqrt a + K.sqrt b) := by
    karith [K.sq_sqrt ha', K.sq_sqrt hb']
  have hh : 1 ≤ 10^20 * |K.sqrt a + K.sqrt b| := by
    karith [low, K.sqrt_nonneg b, le_abs_self (K.sqrt a + K.sqrt b)]
  rw [size_k, size_k, e, abs_mul]
  karith [hh * abs_nonneg (K.sqrt a-K.sqrt b)]

theorem div (ha : Pair g δ i a b) (hc : Pair g δ j c d)
    (lc : 0.01 ≤ c) (ld : 0.01 ≤ d) :
    Pair g δ (i+(j-1)-1) (a / c) (b / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ha.mul (hc.inv lc ld)

theorem pair {x' y' : B} (h : Pair g δ i x y) (h' : Pair g δ i x' y') :
    Pair g δ i (x,x') (y,y') :=
  ⟨⟨size_prod_le h.left.val h'.left.val⟩, ⟨size_prod_le h.right.val h'.right.val⟩,
    size_prod_le h.diff h'.diff⟩

variable {m n : Type} [Finite m] [Finite n]

theorem apply {f f' : m → A} (h : Pair g δ i f f') (k : m) :
    Pair g δ i (f k) (f' k) :=
  ⟨⟨(size_apply_le _ _).trans h.left.val⟩,
    ⟨(size_apply_le _ _).trans h.right.val⟩,
    (size_apply_le (f - f') k).trans h.diff⟩

theorem pi [Nonempty m] {f f' : m → A} (h : ∀ k, Pair g δ i (f k) (f' k)) :
    Pair g δ i f f' :=
  ⟨⟨size_pi_le_iff.mpr fun k => (h k).left.val⟩,
    ⟨size_pi_le_iff.mpr fun k => (h k).right.val⟩,
    size_pi_le_iff.mpr fun k => (h k).diff⟩

theorem matrix [Nonempty m] [Nonempty n] {M M' : Matrix m n A}
    (h : ∀ k l, Pair g δ i (M k l) (M' k l)) : Pair g δ i M M' :=
  pi (f := fun k => M k) (f' := fun k => M' k) fun k => pi (h k)

theorem row {M M' : Matrix m n A} (h : Pair g δ i M M') (k : m) :
    Pair g δ i (M k) (M' k) :=
  apply (f := fun k => M k) (f' := fun k => M' k) h k

theorem entry {M M' : Matrix m n A} (h : Pair g δ i M M') (k : m) (l : n) :
    Pair g δ i (M k l) (M' k l) :=
  (h.row k).apply l

theorem sum {k : ℕ} [NeZero k] {f f' : Fin k → A}
    (h : ∀ t, Pair g δ i (f t) (f' t)) (hk : k ≤ 100) :
    Pair g δ (i-1) (∑ t, f t) (∑ t, f' t) := by
  have hc : ((Finset.univ : Finset (Fin k)).card : K) * g.pow i ≤ g.pow (i-1) := by
    apply le_trans _ (g.step i)
    apply mul_le_mul_of_nonneg_right _ (g.nn i)
    rw [Finset.card_univ, Fintype.card_fin]
    have : (k : K) ≤ 100 := by exact_mod_cast hk
    karith [this]
  refine ⟨⟨(size_sum_le_of_le fun t _ => (h t).left.val).trans hc⟩,
    ⟨(size_sum_le_of_le fun t _ => (h t).right.val).trans hc⟩, ?_⟩
  rw [← Finset.sum_sub_distrib]
  apply (size_sum_le_of_le fun t _ => (h t).diff).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (h 0).nn

variable {k : ℕ} [NeZero k] {f f' t t' : Fin k → K}

theorem dot (hf : Pair g δ i f f') (ht : Pair g δ j t t') (hk : k ≤ 100 := by decide) :
    Pair g δ (i+j-1-1) (f ⬝ᵥ t) (f' ⬝ᵥ t') :=
  sum (fun a => (hf.apply a).mul (ht.apply a)) hk

theorem mulVec [Nonempty m] {M M' : Matrix m (Fin k) K} (h : Pair g δ i M M')
    (hf : Pair g δ j f f') (hk : k ≤ 100 := by decide) :
    Pair g δ (i+j-1-1) (M *ᵥ f) (M' *ᵥ f') :=
  pi (fun a => (h.row a).dot hf hk)

theorem matMul [Nonempty m] [Nonempty n] {M M' : Matrix m (Fin k) K} (h : Pair g δ i M M')
    {N N' : Matrix (Fin k) n K} (h' : Pair g δ j N N') (hk : k ≤ 100 := by decide) :
    Pair g δ (i+j-1-1) (M * N) (M' * N') :=
  matrix fun a b => sum (fun l => (h.entry a l).mul (h'.entry l b)) hk

/-- Coupling two inverses when we have pointwise bounds on them both. -/
theorem matInv {M M' : Matrix (Fin 4) (Fin 4) K} (h : Pair g δ i M M')
    (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    (hb : size M⁻¹ ≤ 10) (hb' : size M'⁻¹ ≤ 10) :
    Pair g δ (min i 0 - 1) M⁻¹ M'⁻¹ := by
  have q := (show (10 : K) ≤ 10^20 by karith).trans
    (g.large.trans (g.mono (by
      simpa only [zero_sub] using sub_le_sub_right (min_le_right i 0) 1)))
  refine ⟨⟨hb.trans q⟩, ⟨hb'.trans q⟩, ?_⟩
  have e : M⁻¹ - M'⁻¹ = M⁻¹ * ((M' - M) * M'⁻¹) := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hM', mul_sub, mul_one, ← mul_assoc,
      Matrix.nonsing_inv_mul _ hM, one_mul]
  rw [e]
  apply (size_matMul_le_of_le hb (size_matMul_le_of_le
    ((size_sub_rev M' M).trans_le h.diff) hb')).trans
  rw [Fintype.card_fin, Nat.cast_ofNat]
  have hs : 10^20 * g.pow i ≤ g.pow (min i 0 - 1) :=
    g.drop ((sub_lt_self _ Int.zero_lt_one).trans_le (min_le_left ..))
  karith [hs * h.nn, g.nn i * h.nn]

end Pair

namespace Pair

omit [GenericTheory]
theorem wider {δ' : K} (h : Pair g δ i x y) (e : δ ≤ δ') : Pair g δ' i x y :=
  ⟨h.left, h.right, h.diff.trans (mul_le_mul_of_nonneg_right e (g.nn _))⟩

theorem rate (h : Pair g (δ * g.pow i) j x y) :
    size (x-y) ≤ δ * g.pow (i+j) := by
  rw [← g.mul, ← mul_assoc]
  exact h.diff

theorem gap (h : Pair g (g.pow i) j x y) : Bound g (i+j) (x-y) :=
  ⟨h.diff.trans_eq (g.mul ..)⟩

theorem scale (h : Pair g (δ * g.pow i) j x y) (hi : i ≤ 0) :
    Pair g δ (i+j) x y :=
  ⟨h.left.weaken (add_le_of_nonpos_left hi), h.right.weaken (add_le_of_nonpos_left hi),
    h.rate⟩

theorem around (h : Pair g (δ * g.pow i) j x y)
    (hx : Pair g (g.pow i) j x u) (hy : Pair g (g.pow i) j y u) :
    Pair g δ (i+j) (x-u) (y-u) :=
  ⟨hx.gap, hy.gap, by rw [sub_sub_sub_cancel_right]; exact h.rate⟩

end Pair

end

/-! ## Price-no-loss stability

Designed for composition: `Stable w x f` says `f` takes
the w-disc around x analytically to the w-disc around f x.
Hence differences or derivatives in this disc preserve any finer
price. No value bound needed (e.g., the unbounded time coordinate).
-/

variable {X A B C : Type}
variable [AddCommGroup X] [Prices X] [Arcs X]
  [AddCommGroup A] [Prices A] [Arcs A]
  [AddCommGroup B] [Prices B] [Arcs B]
  [AddCommGroup C] [Prices C] [Arcs C]

structure Stable (w : ℝ) (x : X) (f : X → A) : Prop where
  hol : Hol f (disc w x)
  maps : Set.MapsTo f (disc w x) (disc w (f x))

/-- Stability plus a value bound; closed under algebraic operations
(provided lower bounds when dividing), paying no loss of width. -/
structure Soft (w : ℝ) (x : X) (f : X → A) : Prop extends stable : Stable w x f where
  price : Price 0 (f x)
  nonneg : 0 ≤ w

variable {w p : ℝ} {x y z : X} {f g : X → A}

namespace Stable

theorem holAt (h : Stable w x f) : HolAt f x := ⟨_, h.hol⟩

theorem comp {g : A → B} (hg : Stable w (f x) g) (hf : Stable w x f) :
    Stable w x (fun t => g (f t)) :=
  ⟨hg.hol.comp hf.hol hf.maps, hg.maps.comp hf.maps⟩

theorem id : Stable w x (fun t => t) := ⟨.id, fun _ h => h⟩

theorem inc (hf : Stable w x f) (hy : High w (y-x)) : High w (f y - f x) := hf.maps hy

theorem soft (hf : Stable w x f) (hw : 0 ≤ w) (h : Price 0 (f x)) : Soft w x f := ⟨hf, h, hw⟩

theorem pair {g : X → B} (hf : Stable w x f) (hg : Stable w x g) :
    Stable w x (fun t => (f t, g t)) :=
  ⟨hf.hol.pair hg.hol, fun _ h => (hf.inc h).pair (hg.inc h)⟩

theorem fst {f : X → A × B} (hf : Stable w x f) :
    Stable w x (fun t => (f t).1) :=
  ⟨hf.hol.fst, fun _ h => (hf.inc h).fst⟩

theorem snd {f : X → A × B} (hf : Stable w x f) :
    Stable w x (fun t => (f t).2) :=
  ⟨hf.hol.snd, fun _ h => (hf.inc h).snd⟩

variable {m n : Type}

theorem apply {f : X → m → A} (hf : Stable w x f) (i : m) :
    Stable w x (fun t => f t i) :=
  ⟨hf.hol.apply i, fun _ h => (hf.inc h).apply i⟩

theorem pi [Finite m] {f : X → m → A} (hf : ∀ i, Stable w x (fun t => f t i)) :
    Stable w x f :=
  ⟨hol_pi_iff.mpr fun i => (hf i).hol, fun _ h => high_pi_iff.mpr fun i => (hf i).inc h⟩

end Stable

namespace Soft

theorem comp {g : A → B} (hg : Soft w (f x) g) (hf : Stable w x f) :
    Soft w x (fun t => g (f t)) :=
  ⟨hg.stable.comp hf, hg.price, hg.nonneg⟩

theorem pair {g : X → B} (hf : Soft w x f) (hg : Soft w x g) :
    Soft w x (fun t => (f t, g t)) :=
  ⟨hf.stable.pair hg.stable, hf.price.pair hg.price, hf.nonneg⟩

theorem apply {m : Type} {f : X → m → A} (hf : Soft w x f) (i : m) :
    Soft w x (fun t => f t i) :=
  ⟨hf.stable.apply i, hf.price.apply i, hf.nonneg⟩

theorem pi {m : Type} [Finite m] [Nonempty m] {f : X → m → A}
    (hf : ∀ i, Soft w x (fun t => f t i)) : Soft w x f :=
  ⟨.pi (fun i => (hf i).stable), fun i => (hf i).price, (hf (Classical.arbitrary _)).nonneg⟩

end Soft

variable [Module K A] [Cart A] [Module K B] [Cart B] [Module K C] [Cart C]

namespace Stable

theorem const (a : A) : Stable w x (fun _ => a) :=
  ⟨.const _, fun _ _ => mem_disc_self⟩

theorem add (hf : Stable w x f) (hg : Stable w x g) :
    Stable w x (fun t => f t + g t) := by
  refine ⟨hf.hol.add hg.hol, fun t h => mem_disc.mpr ?_⟩
  rw [add_sub_add_comm]
  exact (hf.inc h).add (hg.inc h)

theorem neg (hf : Stable w x f) : Stable w x (fun t => -f t) := by
  refine ⟨hf.hol.neg, fun t h => mem_disc.mpr ?_⟩
  rw [neg_sub_neg]
  exact (hf.inc h).sub_symm

theorem sub (hf : Stable w x f) (hg : Stable w x g) :
    Stable w x (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul_const {a : K} (hf : Stable w x f) (ha : Price 0 a) :
    Stable w x (fun t => a • f t) := by
  refine ⟨(Hol.const a).smul hf.hol, fun t h => mem_disc.mpr ?_⟩
  rw [← smul_sub]
  simpa only [zero_add] using ha.smul_high (hf.inc h)

end Stable

namespace Soft

theorem const (hw : 0 ≤ w) {a : A} (h : Price 0 a) :
    Soft w x (fun _ => a) :=
  ⟨.const _, h, hw⟩

theorem add (hf : Soft w x f) (hg : Soft w x g) :
    Soft w x (fun t => f t + g t) :=
  ⟨hf.stable.add hg.stable, hf.price.add hg.price, hf.nonneg⟩

theorem neg (hf : Soft w x f) : Soft w x (fun t => -f t) :=
  ⟨hf.stable.neg, hf.price.neg, hf.nonneg⟩

theorem sub (hf : Soft w x f) (hg : Soft w x g) :
    Soft w x (fun t => f t - g t) :=
  ⟨hf.stable.sub hg.stable, hf.price.sub hg.price, hf.nonneg⟩

theorem price_of_mem (hf : Soft w x f) (hy : y ∈ disc w x) : Price 0 (f y) := by
  rw [← sub_add_cancel (f y) (f x)]
  exact ((hf.inc hy).price.mono hf.nonneg).add hf.price

end Soft

namespace Stable

section
variable [Module K X] [Cart X]

theorem center (hf : Stable w x f) (hy : y ∈ disc w x) : Stable w y f :=
  ⟨hf.hol.center hy, fun _ hz => disc_subset ((hf.inc hy).sub_symm) (hf.maps (disc_subset hy hz))⟩

variable [ArcTheory]

theorem of_deriv (hf : Hol f (disc w x))
    (h : ∀ t ∈ disc w x, ∀ v, Price 0 v → Price 0 (difZ f t v)) :
    Stable w x f := by
  refine ⟨hf, fun t ht => mem_disc.mpr ?_⟩
  simpa only [zero_add] using hf.high_sub_of_difZ h ht mem_disc_self (mem_disc.mp ht)

theorem deriv (hf : Stable w x f) {v} (hv : Price p v) :
    Price p (difZ f x v) := by
  have h := (hf.sub (.const (f x))).hol.price_difZ_disc
    (fun t ht => (hf.inc ht).price) mem_disc_self hv
  rwa [hf.holAt.difZ_sub (.const (f x)), difZ_const, sub_zero,
    add_comm w p, add_sub_cancel_right] at h

theorem price_sub (hf : Stable w x f) (hy : y ∈ disc w x) (hz : z ∈ disc w x)
    (h : Price p (y-z)) : Price p (f y - f z) := by
  simpa only [zero_add] using hf.hol.price_sub_of_difZ
    (fun t ht _ hv => (hf.center ht).deriv hv) hy hz h

theorem mono (hf : Stable w x f) (h : w ≤ p) : Stable p x f :=
  .of_deriv (hf.hol.mono (disc_anti h)) fun _ hy _ hv =>
    (hf.center (disc_anti h hy)).deriv hv

end
end Stable

namespace Soft

theorem center [Module K X] [Cart X] (hf : Soft w x f) (hy : y ∈ disc w x) :
    Soft w y f :=
  ⟨hf.stable.center hy, hf.price_of_mem hy, hf.nonneg⟩

variable [ArcTheory]

theorem mono [Module K X] [Cart X] (hf : Soft w x f) (h : w ≤ p) : Soft p x f :=
  ⟨hf.stable.mono h, hf.price, hf.nonneg.trans h⟩

theorem of_fair [Module K X] [Cart X] (hf : FairZ 0 x f) : Soft 0 x f :=
  ⟨⟨hf.hol, by simpa using hf.mapsTo (show -(0:ℝ) ≤ 0 by simp)⟩, by simpa using hf.price, le_rfl⟩

theorem post (hf : Soft w x f) {g : A → B}
    (hg : FairZ 0 (f x) (fun t => t) → FairZ 0 (f x) g) :
    Soft w x (fun t => g (f t)) :=
  have h : Soft 0 (f x) g := of_fair (hg (.id le_rfl (by simpa using hf.price)))
  (h.mono hf.nonneg).comp hf.stable

variable {c d : X → K}

theorem smul (hc : Soft w x c) (hf : Soft w x f) :
    Soft w x (fun t => c t • f t) :=
  (hc.pair hf).post (g := fun z => z.1 • z.2) fun h => (h.fst.smul h.snd).mono (by simp)

theorem mul (hc : Soft w x c) (hd : Soft w x d) :
    Soft w x (fun t => c t * d t) :=
  hc.smul hd

theorem sq (hc : Soft w x c) : Soft w x (fun t => c t ^ 2) := by
  simp only [pow_two]; exact hc.mul hc

theorem inv (hc : Soft w x c) (hl : Low 0 (c x)) :
    Soft w x (fun t => (c t)⁻¹) :=
  hc.post fun h => (h.inv hl).mono (by simp)

theorem div (hc : Soft w x c) (hd : Soft w x d) (hl : Low 0 (d x)) :
    Soft w x (fun t => c t / d t) := by
  simp only [div_eq_mul_inv]; exact hc.mul (hd.inv hl)

theorem sqrt [ElemTheory] (hc : Soft w x c) (hl : Low 0 (c x)) :
    Soft w x (fun t => K.sqrt (c t)) :=
  hc.post fun h => (h.sqrt hl).mono (by simp)

variable {m n : Type} [Finite m] [Fintype n]

theorem dot {u v : X → n → K} (hu : Soft w x u) (hv : Soft w x v) :
    Soft w x (fun t => u t ⬝ᵥ v t) :=
  (hu.pair hv).post (g := fun z => z.1 ⬝ᵥ z.2) fun h => (h.fst.dot h.snd).mono (by simp)

theorem mulVec {M : X → Matrix m n K} (hM : Soft w x M)
    {v : X → n → K} (hv : Soft w x v) :
    Soft w x (fun t => M t *ᵥ v t) :=
  (hM.pair hv).post (g := fun z => z.1 *ᵥ z.2) fun h => (h.fst.mulVec h.snd).mono (by simp)

theorem matInv [DecidableEq n] {M : X → Matrix n n K} (hM : Soft w x M)
    (hl : Low 0 (M x).det) : Soft w x (fun t => (M t)⁻¹) :=
  hM.post fun h => (h.matrix_inv hl).mono (by simp)

end Soft

open ZoomCalc.Cart (size_nonneg size_zero)

/-- Stability in two variables gives a useful two-point estimate:
changing the first input moves slopes in the second input by strictly
positive price. Here we just use a bound by one.
-/
theorem Stable.rectangle [ArcTheory] [GenericTheory] {a a' : A} {b u v : B} {d : A × B → C}
    (h : Stable w (a,b) d) (ha : a' ∈ disc w a) (hu : u ∈ disc w b) (hv : v ∈ disc w b) :
    size ((d (a',u) - d (a',v)) - (d (a,u) - d (a,v))) ≤ size (u-v) := by
  rw [sub_sub_sub_comm]
  by_cases huv : u = v
  · rw [huv, sub_self, sub_self, size_zero, size_zero]
  obtain ⟨r, hr⟩ := exists_exact (size_pos.mpr (sub_ne_zero.mpr huv)).ne'
  obtain ⟨q, hq, hqa⟩ := mem_disc.mp ha
  have hm {p : A} (hp : p ∈ disc w a) : Set.MapsTo (fun y => (p,y)) (disc w b)
      (disc w (a,b)) :=
    fun _ hy => (mem_disc.mp hp).pair (mem_disc.mp hy)
  have hs {p : A} (hp : p ∈ disc w a) : Hol (fun y => d (p,y)) (disc w b) :=
    h.hol.comp ((Hol.const _).pair .id) (hm hp)

  have hd t (ht : t ∈ disc w b) : Price q (d (a',t) - d (a,t)) :=
    h.price_sub (hm ha ht) (hm mem_disc_self ht)
      (hqa.pair (show Price q (t-t) from sub_self t ▸ Price.zero))
  have hh := ((hs ha).sub (hs mem_disc_self)).price_sub_disc hd hu hv
    (Cart.price_size.mp hr.price)
  have hi := (Cart.price_size.mpr hh).high (show r < q+r-w from by karith [hq])
  exact ((le_abs_self _).trans (hi.abs_lt hr.low).le).trans
    (abs_of_nonneg (size_nonneg _)).le

/-! ## Size versus price -/

private theorem exact_large : ExactPrice 0 ((10 : K)^20) := by
  have h := ExactPrice.real (show (10 : ℝ)^20 ≠ 0 by intro h; karith [h])
  rwa [map_pow, map_ofNat] at h

theorem price_of_abs {c : K} (h : |c| ≤ 10^20) : Price 0 c := by
  rcases le_total 0 c with hc|hc
  · exact exact_large.price.of_le hc ((le_abs_self _).trans h)
  · have : Price 0 (-c) :=
      exact_large.price.of_le (neg_nonneg.mpr hc) ((neg_le_abs _).trans h)
    simpa only [neg_neg] using this.neg

theorem low_of_pos {c : K} (h : 1 / 10^20 ≤ c) : Low 0 c := by
  intro hc
  have hlow := ExactPrice.one.div exact_large
  rw [sub_zero] at hlow
  exact (hc.abs_lt hlow.low).not_ge
    ((abs_of_nonneg (by karith)).trans_le (h.trans (le_abs_self _)))

variable [GenericTheory]

theorem price_of_size {a : A} (h : size a ≤ 10^20) : Price 0 a :=
  Cart.price_size.mp (exact_large.price.of_le (size_nonneg _) h)

theorem high_of_size {a : A} {c : K} (hc : High p c) (h : size a ≤ c) : High p a :=
  let ⟨q,hq,hc'⟩ := hc
  ⟨q, hq, Cart.price_size.mp (hc'.of_le (size_nonneg _) h)⟩

theorem tiny_size {a : A} {c : K} (ha : High p a) (hc : Low p c) (h : 0 ≤ c) :
    10^20 * size a < c := by

  have hh := exact_large.price.mul_high (Cart.high_size.mpr ha)
  rw [zero_add] at hh
  exact (le_abs_self _).trans_lt ((hh.abs_lt hc).trans_eq (abs_of_nonneg h))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
