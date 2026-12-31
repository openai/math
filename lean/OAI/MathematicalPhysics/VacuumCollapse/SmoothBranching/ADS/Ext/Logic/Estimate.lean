module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLogicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Quadratic estimate for the Einstein density

Pack two jets into a pair, with a price bonus on the difference. Keep
the domain and tariff variable. Use two adjustments to the tariff:

* Lose 20 widths of reserve on positive coefficients to get a fixed fee
  for **all** the powers in the inverse determinant and square root.
* To estimate a degree with the input coefficient suppressed, increase
  its tariff by almost the full reserve. It had better have been there:
  it's the quadratic gain used in the wave solution!

First an algebraic estimate at a point given prices on the jets
(`AtPair.dens`); then a local analytic estimate (`Board.Pair.quad`)
and the global API (`Lit.quad_paid` etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc

/-! ## Price of pairs -/

/-- Each pays `p`; the difference pays `p+d`. -/
structure PairPay {A : Type} [Prices A] [Sub A]
    (d p : ℝ) (a b : A) : Prop where
  left : Price p a
  right : Price p b
  diff : Price (p+d) (a-b)

variable {p q w d : ℝ}

namespace PairPay

variable {A : Type} [Prices A]

theorem mono [Sub A] {a b : A} (h : PairPay d p a b) (l : q ≤ p) :
    PairPay d q a b where
  left := h.left.mono l
  right := h.right.mono l
  diff := h.diff.mono (add_le_add_left l d)

theorem shrink [Sub A] {a b : A} (h : PairPay d p a b) {e : ℝ} (l : e ≤ d) :
    PairPay e p a b where
  left := h.left
  right := h.right
  diff := h.diff.mono (add_le_add_right l p)

section

variable [AddCommGroup A] [PriceGroup A] {a a' b b' : A}

theorem refl (h : Price p a) : PairPay d p a a :=
  ⟨h, h, by rw [sub_self]; exact Price.zero⟩

theorem zero : PairPay d p (0 : A) 0 := refl Price.zero

theorem add (h : PairPay d p a a') (k : PairPay d p b b') :
    PairPay d p (a+b) (a'+b') where
  left := h.left.add k.left
  right := h.right.add k.right
  diff := by rw [add_sub_add_comm]; exact h.diff.add k.diff

theorem neg (h : PairPay d p a a') : PairPay d p (-a) (-a') where
  left := h.left.neg
  right := h.right.neg
  diff := by rw [neg_sub_neg]; exact h.diff.sub_symm

theorem sub (h : PairPay d p a a') (k : PairPay d p b b') :
    PairPay d p (a-b) (a'-b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg a']
  exact h.add k.neg

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → A}
    (h : ∀ i ∈ s, PairPay d p (f i) (g i)) :
    PairPay d p (∑ i ∈ s, f i) (∑ i ∈ s, g i) where
  left := Price.sum fun i hi => (h i hi).left
  right := Price.sum fun i hi => (h i hi).right
  diff := by rw [← Finset.sum_sub_distrib]; exact Price.sum fun i hi => (h i hi).diff

end

theorem mul [Ring A] [PriceGroup A] [PriceMul A] {a a' b b' : A}
    (h : PairPay d p a a') (k : PairPay d q b b') :
    PairPay d (p+q) (a*b) (a'*b') where
  left := h.left.mul k.left
  right := h.right.mul k.right
  diff := by
    apply Price.sub_trans (b := a'*b)
    · rw [← sub_mul, add_right_comm p]
      exact h.diff.mul k.left
    · rw [← mul_sub, add_assoc]
      exact h.right.mul k.diff

variable [Zoom]

theorem entry {a b : KM} (h : PairPay d p a b) (i j) :
    PairPay d p (a i j) (b i j) :=
  ⟨h.left i j, h.right i j, h.diff i j⟩

theorem matrix {a b : KM} (h : ∀ i j, PairPay d p (a i j) (b i j)) :
    PairPay d p a b :=
  ⟨fun i j => (h i j).left, fun i j => (h i j).right, fun i j => (h i j).diff⟩

end PairPay

section

variable [Zoom]

theorem price_half : Price 0 (EE.half : KC) := by
  rw [← EE.map_half KC.complex]
  exact Price.complex _

/-- Polynomial relation on a pair, with cost measured in multiples of `w`. -/
def PairPay.rel (hw : 0 ≤ w) (d : ℝ) : EE.Rel KC KC where
  r k a b := PairPay d (-(k*w)) a b
  mono h l := h.mono (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) hw))
  add := PairPay.add
  neg := PairPay.neg
  mul h k := by rw [Nat.cast_add, add_mul, neg_add]; exact h.mul k
  zero := PairPay.zero
  one := by rw [Nat.cast_zero, zero_mul, neg_zero]; exact PairPay.refl Price.one
  half := by rw [Nat.cast_zero, zero_mul, neg_zero]; exact PairPay.refl price_half

theorem PairPay.det (hw : 0 ≤ w) {g g' : KM} (h : PairPay d (-w) g g') :
    PairPay d (-(4*w)) g.det g'.det := by
  have hg : (PairPay.rel hw d).mat 1 g g' := by
    change ∀ i j, PairPay d (-(↑(1:ℕ)*w)) (g i j) (g' i j)
    rw [Nat.cast_one, one_mul]
    exact h.entry
  have hd := (PairPay.rel hw d).det hg
  rw [Fintype.card_fin, mul_one] at hd
  change PairPay d (-(↑(4:ℕ)*w)) _ _ at hd
  rwa [Nat.cast_ofNat] at hd

/-! ## Healthy matrices -/

theorem low_of_re {z : KC} (h : Low p z.re) : Low p z := by
  rintro ⟨q, hpq, hq⟩
  exact h ⟨q, hpq, hq.re⟩

/-- Price Lipschitz estimate for the square root on a region
where the real part is positive and suitably bounded below. -/
theorem price_sqrt_sub {x y : KC} (hx : 0 < x.re) (hy : 0 < y.re)
    (hl : Low q x.re) (h : Price p (x-y)) :
    Price (p-q/2) (x.sqrt-y.sqrt) := by
  have hp : K.sqrt x.re ≤ x.sqrt.re := by
    rw [K.sqrt_le_left (KC.sqrt_re_pos hx).le]
    have he := congrArg KC.re (KC.sq_sqrt hx)
    rw [sq, KC.mul_re] at he
    rw [sq, ← he]
    exact sub_le_self _ (mul_self_nonneg _)
  have hs : Low (q/2) (x.sqrt+y.sqrt) := by
    refine low_of_re ((hl.sqrt hx.le).of_abs_le ?_)
    rw [abs_of_nonneg (K.sqrt_nonneg _), KC.add_re]
    exact hp.trans ((le_add_of_nonneg_right (KC.sqrt_re_pos hy).le).trans (le_abs_self _))
  have e : x.sqrt-y.sqrt = (x-y) / (x.sqrt+y.sqrt) := by
    rw [eq_div_iff hs.ne_zero, mul_comm, ← sq_sub_sq, KC.sq_sqrt hx, KC.sq_sqrt hy]
  rw [e]
  exact h.div hs

namespace Background

variable {g : KM}

theorem low_det (h : Background w g) : Low w g.det := low_of_re h.lower

theorem det_ne (h : Background w g) : g.det ≠ 0 := h.low_det.ne_zero

theorem price_inv_det (h : Background w g) : Price (-w) g.det⁻¹ := h.low_det.inv

theorem neg_det (h : Background w g) : 0 < (-g.det).re := by
  rw [KC.neg_re, neg_pos]
  exact h.negative

theorem mono (h : Background w g) (hp : w ≤ p) : Background p g where
  symmetric := h.symmetric
  price := h.price.mono (neg_le_neg hp)
  negative := h.negative
  lower := h.lower.mono hp

theorem price_det (h : Background w g) (hw : 0 ≤ w) : Price (-(4*w)) g.det :=
  (PairPay.det hw (PairPay.refl (d := 0) h.price)).left

theorem price_root (h : Background w g) (hw : 0 ≤ w) :
    Price (-(2*w)) (KC.sqrt (-g.det)) :=
  ((h.price_det hw).neg.csqrt h.neg_det).mono (by linarith)

end Background

theorem PairPay.det_inv {g g' : KM} (h : PairPay d (-w) g g')
    (hw : 0 ≤ w) (hg : Background w g) (hg' : Background w g') :
    PairPay d (-(6*w)) g.det⁻¹ g'.det⁻¹ where
  left := hg.price_inv_det.mono (by linarith only [hw])
  right := hg'.price_inv_det.mono (by linarith only [hw])
  diff := by
    rw [inv_sub_inv' hg.det_ne hg'.det_ne]
    exact ((hg.price_inv_det.mul (h.det hw).diff.sub_symm).mul hg'.price_inv_det).mono
      (by linarith only)

theorem PairPay.root {g g' : KM} (h : PairPay d (-w) g g')
    (hw : 0 ≤ w) (hg : Background w g) (hg' : Background w g') :
    PairPay d (-(6*w)) (KC.sqrt (-g.det)) (KC.sqrt (-g'.det)) where
  left := (hg.price_root hw).mono (by linarith only [hw])
  right := (hg'.price_root hw).mono (by linarith only [hw])
  diff :=
    (price_sqrt_sub hg.neg_det hg'.neg_det
      (by rw [KC.neg_re]; exact hg.lower.neg)
      (h.det hw).neg.diff).mono (by linarith only [hw])

end

/-! ## Tariff adjustments -/

variable {σ : Type} {t : Tariff σ}

namespace Tariff
open scoped Classical

/-- Normalized base price, including zero. -/
def base (t : Tariff σ) (n : MI σ) := if n = 0 then 0 else t.p n

@[simp] theorem base_zero (t : Tariff σ) : t.base 0 = 0 := ite_eq_left rfl

theorem base_of_ne (t : Tariff σ) {n : MI σ} (h : n ≠ 0) : t.base n = t.p n :=
  ite_eq_right h

theorem Balanced.subadd (ht : t.Balanced) (hr : 0 ≤ t.reserve) {m n : MI σ}
    (hmn : m+n ∈ t.D) : t.base (m+n) ≤ t.base m + t.base n := by
  by_cases hm : m = 0
  · rw [hm, zero_add, base_zero, zero_add]
  by_cases hn : n = 0
  · rw [hn, add_zero, base_zero, add_zero]
  have hs : m+n ≠ 0 := fun h => hm (add_eq_zero_iff_of_nonneg zero_le zero_le |>.mp h).1
  rw [base_of_ne _ hs, base_of_ne _ hm, base_of_ne _ hn]
  exact (le_add_of_nonneg_right hr).trans (ht.add hmn hm hn)

/-- Change reserve and all positive prices by a fixed amount. -/
def shift (t : Tariff σ) (c : ℝ) : Tariff σ where
  D := t.D
  p n := t.p n + c
  reserve := t.reserve + c

theorem Balanced.shift (ht : t.Balanced) (c : ℝ) : (t.shift c).Balanced where
  down := ht.down
  add h hm hn := by
    dsimp only [Tariff.shift]
    linarith only [ht.add h hm hn]

/-- Spend some reserve on just one degree. -/
def bump (t : Tariff σ) (n : MI σ) (c : ℝ) : Tariff σ where
  D := t.D
  p m := if m = n then t.p m + c else t.p m
  reserve := t.reserve - c

theorem Balanced.bump (ht : t.Balanced) (n : MI σ) {c : ℝ} (hc : 0 ≤ c) :
    (t.bump n c).Balanced where
  down := ht.down
  add {i j} h hi hj := by
    have le (k) : t.p k ≤ (t.bump n c).p k := by
      dsimp only [Tariff.bump]; split
      · exact le_add_of_nonneg_right hc
      · exact le_rfl
    apply le_trans _ ((ht.add h hi hj).trans (add_le_add (le i) (le j)))
    dsimp only [Tariff.bump]
    split <;> linarith only [hc]

/-- A smaller reserve suffices for the density estimate itself. -/
structure Modest (t : Tariff σ) (w : ℝ) : Prop extends t.Balanced where
  width : 0 ≤ w
  bound : 20*w ≤ t.reserve

theorem Valid.modest (ht : t.Valid w) : t.Modest w :=
  ⟨ht.toBalanced, ht.width.le, by linarith only [ht.bound, ht.width]⟩

theorem Modest.nonneg (ht : t.Modest w) : 0 ≤ t.reserve := by
  linarith only [ht.bound, ht.width]

theorem Modest.bump (ht : t.Modest w) (n : MI σ) :
    (t.bump n (t.reserve - 20*w)).Modest w :=
  ⟨ht.toBalanced.bump _ (sub_nonneg.mpr ht.bound),
    ht.width, le_of_eq (sub_sub_cancel ..).symm⟩

end Tariff

/-! ## Price of pairs of series -/

def PairSeries {R : Type} [Prices R] [Sub R]
    (t : Tariff σ) (d extra : ℝ) (f g : Series σ R) : Prop :=
  ∀ ⦃n⦄, n ∈ t.D → PairPay d (t.base n + extra) (f n) (g n)

namespace PairSeries

variable {R : Type} [Prices R] {f f' g g' : Series σ R}

theorem mono [Sub R] (h : PairSeries t d p f g) (l : q ≤ p) :
    PairSeries t d q f g :=
  fun _ hn => (h hn).mono (add_le_add_right l _)

section

variable [AddCommGroup R] [PriceGroup R]

theorem zero : PairSeries t d p (0 : Series σ R) 0 :=
  fun _ _ => PairPay.zero

theorem add (h : PairSeries t d p f f') (k : PairSeries t d p g g') :
    PairSeries t d p (f+g) (f'+g') :=
  fun _ hn => (h hn).add (k hn)

theorem neg (h : PairSeries t d p f g) : PairSeries t d p (-f) (-g) :=
  fun _ hn => (h hn).neg

omit [PriceGroup R] in
theorem cheaper (h : PairSeries t d p f g) {s : ℝ} (hs : 0 ≤ s) :
    PairSeries (t.shift (-s)) d p f g := by
  intro n hn
  refine (h hn).mono ?_
  refine add_le_add_left ?_ p
  by_cases h0 : n = 0
  · rw [h0, Tariff.base_zero, Tariff.base_zero]
  rw [Tariff.base_of_ne _ h0, Tariff.base_of_ne _ h0]
  exact add_le_of_nonpos_right (neg_nonpos.mpr hs)

theorem bonus (h : PairSeries t d p f g) (hf : f 0 = 0) (hg : g 0 = 0)
    {s : ℝ} (hs : -s ≤ p) : PairSeries (t.shift (-s)) d 0 f g := by
  intro n hn
  by_cases h0 : n = 0
  · rw [h0, hf, hg]
    exact PairPay.zero
  refine (h hn).mono ?_
  rw [add_zero, Tariff.base_of_ne _ h0, Tariff.base_of_ne _ h0]
  exact add_le_add_right hs _

end

theorem charge [Sub R] {s : ℝ} (hs : 0 ≤ s) (h : PairSeries (t.shift (-s)) d p f g) :
    PairSeries t d (p-s) f g := by
  intro n hn
  refine (h hn).mono ?_
  by_cases h0 : n = 0
  · rw [h0, Tariff.base_zero, Tariff.base_zero]
    exact add_le_add_right (sub_le_self p hs) _
  rw [Tariff.base_of_ne _ h0, Tariff.base_of_ne _ h0, sub_eq_add_neg, add_comm p, ← add_assoc]
  exact le_rfl

section

variable [Finite σ] [CommRing R] [PriceGroup R]

theorem C {a b : R} (h : PairPay d p a b) :
    PairSeries t d p (Series.C a) (Series.C b) := by
  intro n _
  classical
  rw [Series.C_apply, Series.C_apply]
  split
  · rename_i h0
    rwa [h0, Tariff.base_zero, zero_add]
  · exact PairPay.zero

theorem mul [PriceMul R] (ht : t.Balanced) (hr : 0 ≤ t.reserve)
    (h : PairSeries t d p f f') (k : PairSeries t d q g g') :
    PairSeries t d (p+q) (f*g) (f'*g') := by
  intro n hn
  rw [Series.mul_apply, Series.mul_apply]
  refine PairPay.sum fun x hx => ?_
  obtain rfl := MI.mem_split.mp hx
  refine ((h (ht.down.mem hn le_self_add)).mul (k (ht.down.mem hn le_add_self))).mono ?_
  rw [add_add_add_comm (t.base _) p]
  exact add_le_add_left (ht.subadd hr hn) _

end

/-- The price relation on series. -/
def rel [Zoom] [Finite σ] (ht : t.Balanced) (hr : 0 ≤ t.reserve) (hw : 0 ≤ w)
    (d : ℝ) : EE.Rel (Series σ KC) (Series σ KC) where
  r k := PairSeries t d (-(k*w))
  mono h l := h.mono (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) hw))
  add := PairSeries.add
  neg := PairSeries.neg
  mul h k := by rw [Nat.cast_add, add_mul, neg_add]; exact PairSeries.mul ht hr h k
  zero := PairSeries.zero
  one := by
    rw [Nat.cast_zero, zero_mul, neg_zero, ← (Series.C (σ := σ) (R := KC)).map_one]
    exact C (PairPay.refl Price.one)
  half := by
    rw [Nat.cast_zero, zero_mul, neg_zero, ← EE.map_half (Series.C (σ := σ) (R := KC))]
    exact C (PairPay.refl price_half)

end PairSeries

/-! ## The estimate -/

variable [Zoom] {α : Type} {ι : α → Type}
variable {g g' : Meter σ ι} {z : Clocks ι × K4}

/-- Matrix series pair at a single point. -/
def AtPair (t : Tariff σ) (d p : ℝ) (z : Clocks ι × K4)
    (g g' : Meter σ ι) : Prop :=
  ∀ ⦃n⦄, n ∈ t.D → PairPay d (t.base n + p) (g n z) (g' n z)

theorem AtPair.mono (h : AtPair t d p z g g') (l : q ≤ p) :
    AtPair t d q z g g' :=
  fun _ hn => (h hn).mono (add_le_add_right l _)

theorem atPair_iff :
    AtPair t d p z g g' ↔
      ∀ i j, PairSeries t d p (pack g z i j) (pack g' z i j) :=
  ⟨fun h i j _ hn => (h hn).entry i j, fun h _ hn => PairPay.matrix fun i j => h i j hn⟩

variable [Finite σ]

private theorem ratio_zero (hg : Background w (g 0 z)) :
    (Series.C (σ := σ) (g 0 z).det⁻¹ * (pack g z).det - 1) 0 = 0 := by
  rw [Series.sub_apply, Series.mul_apply_zero, Series.C_zero, Series.det_zero, Series.one_apply_zero]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ hg.det_ne)

/-- Cost of the upper metric and volume, including increments. -/
theorem AtPair.inverse (h : AtPair t d (-w) z g g')
    (ht : t.Modest w) (hg : Background w (g 0 z)) (hg' : Background w (g' 0 z)) :
    AtPair t d (-(30*w)) z (upper g) (upper g') ∧
    PairSeries t d (-(30*w)) (point (volume g) z) (point (volume g') z) := by
  let di : Series σ KC := Series.C (g 0 z).det⁻¹
  let di' : Series σ KC := Series.C (g' 0 z).det⁻¹
  let vm : Series σ KC := Series.C (KC.sqrt (-(g 0 z).det))
  let vm' : Series σ KC := Series.C (KC.sqrt (-(g' 0 z).det))
  let δ := di * (pack g z).det - 1
  let δ' := di' * (pack g' z).det - 1
  let t' := t.shift (-(20*w))
  have hb := h ht.down.zero
  rw [Tariff.base_zero, zero_add] at hb
  have hw := ht.width
  have hw20 : 0 ≤ 20*w := mul_nonneg (by norm_num) hw
  have hres : 0 ≤ t'.reserve := sub_nonneg.mpr ht.bound
  let R := PairSeries.rel ht.toBalanced ht.nonneg hw d
  let S := PairSeries.rel (ht.toBalanced.shift _) hres hw d

  have rg : R.mat 1 (pack g z) (pack g' z) := by
    change ∀ i j, PairSeries t d (-(↑(1:ℕ)*w)) _ _
    rw [Nat.cast_one, one_mul]
    exact atPair_iff.mp h
  have ri : R.r 6 di di' := PairSeries.C (hb.det_inv hw hg hg')
  have sg : S.mat 1 (pack g z) (pack g' z) :=
    fun i j => PairSeries.cheaper (rg i j) hw20
  have si : S.r 6 di di' := PairSeries.cheaper ri hw20
  have sv : S.r 6 vm vm' := PairSeries.C (hb.root hw hg hg')
  have sd : S.r 0 δ δ' := by
    have hdet := R.det rg
    rw [Fintype.card_fin, mul_one] at hdet
    have rd : R.r 10 δ δ' :=
      R.sub (R.mul ri hdet) (R.mono R.one (by decide))
    change PairSeries t d (-(↑(10:ℕ)*w)) δ δ' at rd
    rw [Nat.cast_ofNat] at rd
    change PairSeries t' d (-(↑(0:ℕ)*w)) δ δ'
    rw [Nat.cast_zero, zero_mul, neg_zero]
    exact rd.bonus (ratio_zero hg) (ratio_zero hg') (by linarith only [hw])

  have release {f f'} (hf : S.r 10 f f') :
      PairSeries t d (-(30*w)) f f' :=
    (PairSeries.charge hw20 hf).mono (by push_cast; linarith only)
  constructor
  · intro n hn
    refine PairPay.matrix fun i j => ?_
    rw [upper_apply, upper_apply]
    have hi := S.invMIt_fee n.size si sg sd
    rw [Fintype.card_fin] at hi
    exact release (hi i j) hn
  · intro n hn
    rw [point_apply, point_apply, volume_apply, volume_apply]
    have sh : S.r 0 (Series.C EE.half) (Series.C EE.half) := by
      rw [EE.map_half]
      exact S.half
    exact release (S.mono (S.volMIt_fee n.size sh sv sd) (by decide)) hn

/-- Cost of the density given derivatives, including increments. -/
theorem AtPair.dens (h : AtPair t d (-w) z g g')
    (ht : t.Modest w) (hg : Background w (g 0 z)) (hg' : Background w (g' 0 z))
    {Λ : KC} (hΛ : Price (-w) Λ)
    (hd : ∀ k, AtPair t d (-(30*w)) z (dxMeter k g) (dxMeter k g'))
    (hdd : ∀ k l, AtPair t d (-(30*w)) z
      (dxMeter k (dxMeter l g)) (dxMeter k (dxMeter l g'))) :
    AtPair t d (-(270*w)) z (Logic.dens Λ g) (Logic.dens Λ g') := by
  obtain ⟨hu, hv⟩ := h.inverse ht hg hg'
  let R := PairSeries.rel ht.toBalanced ht.nonneg ht.width d
  have le : -(30*w) ≤ -w := by linarith only [ht.width]
  have rΛ : R.r 30 (Series.C Λ) (Series.C Λ) :=
    PairSeries.C (PairPay.refl (hΛ.mono le))
  rw [atPair_iff, pack_dens, pack_dens]
  exact R.density
    (g := pack g z) (g' := pack g' z)
    rΛ hv (atPair_iff.mp (h.mono le)) (atPair_iff.mp hu)
    (fun k => atPair_iff.mp (hd k)) (fun k l => atPair_iff.mp (hdd k l))

end

open ZoomCalc

/-! ## Local estimate

A board at `z` asks for holomorphy and prices only on one spacetime disc,
with clock shifts frozen. It is useful e.g. for mixed rate regimes. For
simplicity use the same width allowance at zero and positive degrees.
-/

variable [Zoom] {σ α : Type} {ι : α → Type}
variable {t : Tariff σ} {w d p : ℝ} {z : Clocks ι × K4}

structure Board (t : Tariff σ) (w : ℝ) (z : Clocks ι × K4) (g : Meter σ ι) : Prop where
  hol {n} : n ∈ t.D → Hol (freeze (g n) z.1) (disc w z.2)
  head : Background w (g 0 z)
  price {n} : n ∈ t.D → ∀ x ∈ disc w z.2, Price (t.base n + -w) (g n (z.1,x))

structure Board.Pair (t : Tariff σ) (w d : ℝ) (z : Clocks ι × K4)
    (g g' : Meter σ ι) : Prop where
  left : Board t w z g
  right : Board t w z g'
  diff {n} : n ∈ t.D → ∀ x ∈ disc w z.2,
    Price (t.base n + -w + d) (g n (z.1,x) - g' n (z.1,x))

/-- Positive-degree nonlinear part of a metric operation. -/
def remainder (op : Meter σ ι → Meter σ ι) (g : Meter σ ι) :
    Meter σ ι := by
  classical
  exact ⟨fun n => if n = 0 then 0 else op (excise n g) n⟩

variable {g g' : Meter σ ι}

section

variable (op : Meter σ ι → Meter σ ι) (f : Meter σ ι)

@[simp] theorem remainder_zero : remainder op f 0 = 0 := ite_eq_left rfl

theorem remainder_of_ne {n : MI σ} (h : n ≠ 0) :
    remainder op f n = op (excise n f) n :=
  ite_eq_right h

theorem remainder_dens [Finite σ] (Λ : KC) :
    remainder (dens Λ) f = quad Λ f := by
  apply Series.ext; intro n
  by_cases h : n = 0
  · rw [h, remainder_zero, quad_zero]
  rw [remainder_of_ne _ _ h, quad_of_ne _ _ h]

end

/-- Excise both inputs and raise the price at that degree.

More generally, one could make *any* change to the tariff at the suppressed
degree; to *use* a tariff, we usually need it balanced. -/
theorem atPair_excise {n : MI σ} {c : ℝ} (h : AtPair t d p z g g') :
    AtPair (t.bump n c) d p z (excise n g) (excise n g') := by
  intro m hm
  by_cases he : m = n
  · rw [he, excise_same, excise_same]
    exact PairPay.zero
  rw [excise_of_ne _ he, excise_of_ne _ he]
  have e : (t.bump n c).base m = t.base m := by
    simp only [Tariff.base, Tariff.bump, ite_eq_right he]
  rw [e]
  exact h hm

namespace Board

theorem refl (h : Board t w z g) : Pair t w d z g g where
  left := h
  right := h
  diff _ _ _ := by rw [sub_self]; exact Price.zero

theorem Pair.onDisc (h : Pair t w d z g g') {x} (hx : x ∈ disc w z.2) :
    AtPair t d (-w) (z.1,x) g g' :=
  fun _ hn => ⟨h.left.price hn x hx, h.right.price hn x hx, h.diff hn x hx⟩

theorem Pair.center (h : Pair t w d z g g') : AtPair t d (-w) z g g' :=
  h.onDisc mem_disc_self

theorem bump (h : Board t w z g) {n : MI σ} (hn : n ≠ 0) (c : ℝ) :
    Board (t.bump n c) w z (excise n g) where
  hol {m} hm := by
    by_cases he : m = n
    · rw [he, excise_same]
      exact Hol.const _
    rw [excise_of_ne _ he]
    exact h.hol hm
  head := by rw [excise_of_ne _ (Ne.symm hn)]; exact h.head
  price hm _ hx := (atPair_excise (c := c) ((h.refl (d := 0)).onDisc hx) hm).left

theorem Pair.bump (h : Pair t w d z g g') {n : MI σ} (hn : n ≠ 0) (c : ℝ) :
    Pair (t.bump n c) w d z (excise n g) (excise n g') where
  left := h.left.bump hn c
  right := h.right.bump hn c
  diff hm _ hx := (atPair_excise (c := c) (h.onDisc hx) hm).diff

private theorem gain (op : Meter σ ι → Meter σ ι)
    (hw : 0 ≤ w)
    (h : ∀ n ∈ t.D, n ≠ 0 →
      AtPair (t.bump n (t.reserve - 20*w)) d (-(270*w)) z
        (op (excise n g)) (op (excise n g'))) :
    AtPair t d (t.reserve - 500*w) z (remainder op g) (remainder op g') := by
  intro n hn
  by_cases h0 : n = 0
  · rw [h0, remainder_zero, remainder_zero]
    exact PairPay.zero
  rw [remainder_of_ne _ _ h0, remainder_of_ne _ _ h0]
  refine (h n hn h0 hn).mono ?_
  rw [t.base_of_ne h0, Tariff.base_of_ne _ h0]
  simp only [Tariff.bump, ite_true]
  linarith only [hw]

end Board

/-- Higher-order estimate for the inverse. No derivatives needed. -/
theorem AtPair.upper_tail [Finite σ] (h : AtPair t d (-w) z g g')
    (ht : t.Modest w) (hg : Background w (g 0 z)) (hg' : Background w (g' 0 z)) :
    AtPair t d (t.reserve - 500*w) z (remainder upper g) (remainder upper g') := by
  apply Board.gain upper ht.width
  intro n hn h0
  rw [← excise_of_ne g (Ne.symm h0)] at hg
  rw [← excise_of_ne g' (Ne.symm h0)] at hg'
  exact ((atPair_excise h).inverse (ht.bump n) hg hg').1.mono (by linarith only [ht.width])

private structure AnalyticPay (w d p : ℝ) (z : Clocks ι × K4)
    (f g : Scalar ι) : Prop where
  left : Hol (freeze f z.1) (disc w z.2)
  right : Hol (freeze g z.1) (disc w z.2)
  pay : ∀ x ∈ disc w z.2, PairPay d p (f (z.1,x)) (g (z.1,x))

private theorem AnalyticPay.dx [ArcTheory]
    {f f' : Scalar ι} (h : AnalyticPay w d p z f f') (k : Fin 4) :
    AnalyticPay w d (p-w) z (dx k f) (dx k f') where
  left := h.left.hol_difZ_const (.disc _ _) _
  right := h.right.hol_difZ_const (.disc _ _) _
  pay x hx := by
    have hv : Price 0 (Pi.single k 1 : K4) := by
      intro i
      rw [Pi.single_apply]
      split
      · exact Price.one
      · exact Price.zero
    unfold Ext.dx
    rw [← add_zero p]
    refine ⟨h.left.price_difZ_disc (fun y hy => (h.pay y hy).left) hx hv,
      h.right.price_difZ_disc (fun y hy => (h.pay y hy).right) hx hv, ?_⟩
    dsimp only
    rw [← (h.left.at_disc hx).difZ_sub (h.right.at_disc hx),
      show p+0-w+d = p+d+0-w by ring]
    exact (h.left.sub h.right).price_difZ_disc (fun y hy => (h.pay y hy).diff) hx hv

namespace Board.Pair

variable (h : Pair t w d z g g')
include h

private theorem analytic {n : MI σ} (hn : n ∈ t.D) (i j : Fin 4) :
    AnalyticPay w d (t.base n + -w) z
      (fun u => g n u i j) (fun u => g' n u i j) where
  left _ ha hu := (h.left.hol hn ha hu).entry i j
  right _ ha hu := (h.right.hol hn ha hu).entry i j
  pay _ hx := (h.onDisc hx hn).entry i j

variable [ArcTheory]

theorem dxMeter (k : Fin 4) :
    AtPair t d (-(2*w)) z (dxMeter k g) (dxMeter k g') :=
  fun _ hn => PairPay.matrix fun i j =>
    (((h.analytic hn i j).dx k).pay _ mem_disc_self).mono (by linarith only)

theorem dd (k l : Fin 4) :
    AtPair t d (-(3*w)) z (Logic.dxMeter k (Logic.dxMeter l g))
      (Logic.dxMeter k (Logic.dxMeter l g')) :=
  fun _ hn => PairPay.matrix fun i j =>
    ((((h.analytic hn i j).dx l).dx k).pay _ mem_disc_self).mono (by linarith only)

variable [Finite σ]

/-- Estimate the density (and difference), locally. -/
theorem dens (ht : t.Modest w) {Λ : KC} (hΛ : Price (-w) Λ) :
    AtPair t d (-(270*w)) z (dens Λ g) (dens Λ g') :=
  h.center.dens ht h.left.head h.right.head hΛ
    (fun k => (h.dxMeter k).mono (by linarith only [ht.width]))
    (fun k l => (h.dd k l).mono (by linarith only [ht.width]))

/-- **Quadratic estimate**, local and with differences. -/
theorem quad (ht : t.Modest w) {Λ : KC} (hΛ : Price (-w) Λ) :
    AtPair t d (t.reserve - 500*w) z (quad Λ g) (quad Λ g') := by
  rw [← remainder_dens, ← remainder_dens]
  refine gain (Logic.dens Λ) ht.width ?_
  intro n hn h0
  exact (h.bump h0 _).dens (ht.bump n) hΛ

end Board.Pair

/-! ## Helpers for positive-degree payment -/

section

omit [Zoom]

variable {R : Type} [Prices R] {f f' : Series σ R} {q : ℝ}

namespace Paid

theorem mono (h : Paid t p f) (l : q ≤ p) : Paid t q f :=
  fun _ hn h0 => (h hn h0).mono (add_le_add_right l _)

theorem price (h : Paid t 0 f) {n} (hn : n ∈ t.D) (h0 : n ≠ 0) :
    Price (t.p n) (f n) := by
  simpa only [add_zero] using h hn h0

theorem through (h : Paid t p f) (e : Series.Agree t.D f f') : Paid t p f' := by
  intro n hn h0
  rw [← e hn]
  exact h hn h0

theorem cheaper {s : Tariff σ} (h : Paid t p f) (hD : s.D ⊆ t.D)
    (l : ∀ n ∈ s.D, n ≠ 0 → s.p n + q ≤ t.p n + p) :
    Paid s q f :=
  fun n hn h0 => (h (hD hn) h0).mono (l n hn h0)

variable [AddCommGroup R] [PriceGroup R]

theorem zero : Paid t p (0 : Series σ R) := fun _ _ _ => Price.zero

theorem add (h : Paid t p f) (h' : Paid t p f') : Paid t p (f+f') :=
  fun _ hn h0 => (h hn h0).add (h' hn h0)

theorem neg (h : Paid t p f) : Paid t p (-f) := fun _ hn h0 => (h hn h0).neg

theorem sub (h : Paid t p f) (h' : Paid t p f') : Paid t p (f-f') :=
  fun _ hn h0 => (h hn h0).sub (h' hn h0)

theorem sub_trans {f''} (h : Paid t p (f-f')) (h' : Paid t p (f'-f'')) :
    Paid t p (f-f'') :=
  fun _ hn h0 => Price.sub_trans (h hn h0) (h' hn h0)

theorem sub_symm (h : Paid t p (f-f')) : Paid t p (f'-f) :=
  fun _ hn h0 => (h hn h0).sub_symm

theorem sum {κ : Type*} {v : κ → Series σ R} {s : Finset κ}
    (h : ∀ i ∈ s, Paid t p (v i)) : Paid t p (∑ i ∈ s, v i) := by
  intro n hn h0
  rw [Series.sum_apply]
  exact Price.sum fun i hi => h i hi hn h0

end Paid

namespace PairSeries

variable [Sub R]

theorem left (h : PairSeries t d p f f') : Paid t p f := by
  intro n hn h0
  rw [← t.base_of_ne h0]
  exact (h hn).left

theorem right (h : PairSeries t d p f f') : Paid t p f' := by
  intro n hn h0
  rw [← t.base_of_ne h0]
  exact (h hn).right

theorem diff (h : PairSeries t d p f f') : Paid t (p+d) (f-f') := by
  intro n hn h0
  rw [← t.base_of_ne h0, ← add_assoc]
  exact (h hn).diff

theorem of_paid (h0 : PairPay d p (f 0) (f' 0))
    (hl : Paid t p f) (hr : Paid t p f') (hd : Paid t (p+d) (f-f')) :
    PairSeries t d p f f' := by
  intro n hn
  by_cases hz : n = 0
  · rwa [hz, Tariff.base_zero, zero_add]
  rw [t.base_of_ne hz]
  exact ⟨hl hn hz, hr hn hz, by rw [add_assoc]; exact hd hn hz⟩

end PairSeries
end

theorem PairSeries.atPair (h : PairSeries t d p g g') (u) : AtPair t d p u g g' :=
  fun _ hn => ⟨(h hn).left u, (h hn).right u, (h hn).diff u⟩

theorem pairSeries_metric (h : ∀ u, AtPair t d p u g g') : PairSeries t d p g g' :=
  fun _ hn => ⟨fun u => (h u hn).left, fun u => (h u hn).right, fun u => (h u hn).diff⟩

/-! ## Global estimates -/

/-- Simple global hypotheses. -/
structure Lit [Finite α] [∀ a, Finite (ι a)] (t : Tariff σ) (w : ℝ)
    (g : Meter σ ι) : Prop where
  uniform {n} : n ∈ t.D → UniformZ w (g n)
  star (z : _) : Background w (g 0 z)
  paid : Paid t 0 g

variable [Finite α] [∀ a, Finite (ι a)]

structure Lit.Pair (t : Tariff σ) (w d : ℝ) (g g' : Meter σ ι) : Prop where
  left : Lit t w g
  right : Lit t w g'
  head : Price (-w + d) (g 0 - g' 0)
  paid : Paid t d (g - g')

namespace Lit

theorem refl (h : Lit t w g) : Pair t w d g g where
  left := h
  right := h
  head := by rw [sub_self]; exact Price.zero
  paid := by rw [sub_self]; exact Paid.zero

theorem Pair.pairSeries (h : Pair t w d g g') (hw : 0 ≤ w) :
    PairSeries t d (-w) g g' :=
  .of_paid
    ⟨fun z => (h.left.star z).price, fun z => (h.right.star z).price, h.head⟩
    (h.left.paid.mono (neg_nonpos.mpr hw))
    (h.right.paid.mono (neg_nonpos.mpr hw))
    (h.paid.mono (add_le_of_nonpos_left (neg_nonpos.mpr hw)))

theorem board (h : Lit t w g) (hw : 0 ≤ w) (z) : Board t w z g where
  hol hn := by
    apply (h.uniform hn).hol z |>.comp ((Hol.const z.1).pair Hol.id)
    intro x hx
    exact High.pair (mem_disc.mp (mem_disc_self (x := z.1))) (mem_disc.mp hx)
  head := h.star z
  price hn _ _ := ((h.refl (d := 0)).pairSeries hw hn).left _

namespace Pair
variable (h : Pair t w d g g')
include h

theorem board (hw : 0 ≤ w) (z) : Board.Pair t w d z g g' where
  left := h.left.board hw z
  right := h.right.board hw z
  diff hn _ _ := (h.pairSeries hw hn).diff _

variable [Finite σ]

theorem upper (ht : t.Modest w) :
    PairSeries t d (-(30*w)) (upper g) (upper g') :=
  pairSeries_metric fun z =>
    ((h.pairSeries ht.width).atPair z |>.inverse ht (h.left.star z) (h.right.star z)).1

theorem upper_tail (ht : t.Modest w) :
    PairSeries t d (t.reserve - 500*w) (remainder Logic.upper g) (remainder Logic.upper g') :=
  pairSeries_metric fun z =>
    ((h.pairSeries ht.width).atPair z).upper_tail ht (h.left.star z) (h.right.star z)

theorem volume (ht : t.Modest w) :
    PairSeries t d (-(30*w)) (volume g) (volume g') := by
  intro n hn
  have hpoint := fun z =>
    (((h.pairSeries ht.width).atPair z).inverse ht (h.left.star z) (h.right.star z)).2 hn
  exact ⟨fun z => (hpoint z).left, fun z => (hpoint z).right, fun z => (hpoint z).diff⟩

variable [ArcTheory]

theorem dens (ht : t.Modest w) {Λ : KC} (hΛ : Price (-w) Λ) :
    PairSeries t d (-(500*w)) (dens Λ g) (dens Λ g') :=
  pairSeries_metric fun z =>
    ((h.board ht.width z).dens ht hΛ).mono (by linarith only [ht.width])

theorem quad (ht : t.Modest w) {Λ : KC} (hΛ : Price (-w) Λ) :
    PairSeries t d (t.reserve - 500*w) (quad Λ g) (quad Λ g') :=
  pairSeries_metric fun z => (h.board ht.width z).quad ht hΛ

end Pair

variable [Finite σ] (h : Lit t w g)
include h

theorem upper_paid (ht : t.Modest w) : Paid t (-(30*w)) (upper g) :=
  ((h.refl (d := 0)).upper ht).left

theorem volume_paid (ht : t.Modest w) : Paid t (-(30*w)) (volume g) :=
  ((h.refl (d := 0)).volume ht).left

theorem upper_tail_paid (ht : t.Modest w) :
    Paid t (t.reserve - 500*w) (remainder upper g) :=
  ((h.refl (d := 0)).upper_tail ht).left

variable [ArcTheory] {Λ : KC}

theorem dens_paid (ht : t.Modest w) (hΛ : Price (-w) Λ) :
    Paid t (-(500*w)) (dens Λ g) :=
  ((h.refl (d := 0)).dens ht hΛ).left

theorem quad_paid (ht : t.Modest w) (hΛ : Price (-w) Λ) :
    Paid t (t.reserve - 500*w) (quad Λ g) :=
  ((h.refl (d := 0)).quad ht hΛ).left

end Lit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
