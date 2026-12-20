module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Balance
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Band
public import OAI.NumberTheory.HeckeWeil.G.Mix

/-!
# Fine stack lemma

Here T is a test family in product; a point is good when
coordinates are tight and agree on pairings against every test. Call a good
point fine if moreover coordinates are centered modulo scalars.

Secure a fine family closed under tensor, gate, mix, dilation and stack,
starting with a tensor and dilation closed fine family containing the tests.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} {A B : F}
variable {J : Type} [Fintype J] [Nonempty J] {W : J → Web F} [∀ j, Lat (W j)]
variable {T : Pool (band W)}

/-- Coordinate agreement on all pairings against T. -/
structure Good (T : Pool (band W)) (x : band W A) : Prop where
  tight (j) : Tight (coord j x)
  agree {m} : m ∈ T A → ∀ j k,
    pair (coord j m) (coord j x) = pair (coord k m) (coord k x)

structure Fine (T : Pool (band W)) (x : band W A) : Prop extends Good T x where
  center (j) : Center (dev (coord j x))

variable {x : band W A}

lemma Good.length (hx : Good T x) (ha : anchor 1 ∈ T A) (j : J) :
    len (coord j x) = len x := by
  rw [band_len]
  have h k : len (coord k x) = len (coord j x) := by simpa using hx.agree ha k j
  simp_rw [show (fun k => len (coord k x)) = _ from funext h, Fintype.expect_const]

omit [∀ j, Lat (W j)] in
lemma center_band (h : ∀ j, Center (coord j x)) : Center x := by
  unfold Center
  rw [band_size_sq, band_size_sq, Finset.mul_expect]
  exact Finset.expect_congr rfl (fun j _ => h j)

lemma Fine.center_band_dev (hx : Fine T x) (ha : anchor 1 ∈ T A) :
    Center (dev x) := by
  apply center_band
  intro j
  rw [dev, coord_shift, ← hx.length ha j]
  exact hx.center j

lemma center_act_dev {Y : Web F} [Lat Y] (g : A ⟶ᵍ B) (x : Y A) :
    Center (dev (g ▷ᵍ x)) ↔ Center (dev x) := by
  rw [dev, len_act, ← Lat.act_shift, center_act]
  rfl

lemma Fine.act (hx : Fine T x) (a : Acts T) (g : A ⟶ᵍ B) : Fine T (g ▷ᵍ x) where
  tight j := (hx.tight j).gact g
  agree {m} hm j k := by
    have e (p : J) :
        pair (coord p m) (coord p (g ▷ᵍ x)) =
        pair (coord p (g⁻¹ᵍ ▷ᵍ m)) (coord p x) := by
      unfold pair
      rw [← (W p).dist_act g⁻¹ᵍ]
      simp
    rw [e, e]
    exact hx.agree (a g⁻¹ᵍ hm) j k
  center j := (center_act_dev ..).mpr (hx.center j)

lemma Fine.remix [Copies F] [∀ j, Blocks (W j)] (a : Mixes T) (I : Slots) (g : I.GLQ)
    {x : band W (F.copy I ▣ A)} (hx : Fine T x) : Fine T (mix I g x) where
  tight j := tight_mix I g (hx.tight j)
  agree {m} hm j k := by
    have e (p : J) :
        pair (coord p m) (coord p (mix I g x)) =
        pair (coord p (mix I g.symm m)) (coord p x) := by
      rw [← pair_mix I g.symm, coord_mix, mix_symm, coord_mix]
    rw [e, e]
    exact hx.agree (a I g.symm hm) j k
  center j := by rw [coord_mix, dev_mix, center_mix]; exact hx.center j


/-- If discrepancy times N bounded by K sqrt(N), discrepancy vanishes. -/
lemma vanish (d K : ℝ) (b : ℕ) (hb : 0 < b)
    (h : ∀ n : ℕ, let N := n * b; (N : ℝ) * d ≤ √N * K) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((K / d) ^ 2)
  have hn' : (K / d) ^ 2 < ((n * b : ℕ) : ℝ) := hn.trans_le (by exact_mod_cast Nat.le_mul_of_pos_right _ hb)
  have pos : 0 < ((n * b : ℕ) : ℝ) := (sq_nonneg _).trans_lt hn'
  have h₁ : K < √(n * b : ℕ) * d := (div_lt_iff₀ hd).mp (Real.lt_sqrt_of_sq_lt hn')
  have h₂ := mul_lt_mul_of_pos_left h₁ (Real.sqrt_pos.mpr pos)
  rw [← mul_assoc, ← sq, Real.sq_sqrt pos.le] at h₂
  exact (h n).not_gt h₂

omit [∀ j, Lat (W j)] in
lemma coord_powPt (j : J) (x : band W A) (n : ℕ) :
    coord j (powPt x n) = powPt (coord j x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => coord j x ⊗ᵍ z) ih

lemma pair_powPt {Y : Web F} [Lat Y] {m : Y A} (hm : Center m) (x : Y A) (n : ℕ) :
    pair (powPt m n) (powPt x n) = n * pair m x := by
  induction n with
  | zero => change pair (0 : Y _) 0 = _; simp
  | succ n ih =>
    change pair (m ⊗ᵍ powPt m n) (x ⊗ᵍ powPt x n) = _
    rw [hm.pair_ten_left (hm.pow n), ih, Nat.cast_succ]
    ring

/-- Pair with a centered power, estimating on an approximate power. -/
lemma power_error (j : J) {m : band W A} (hm : Center (coord j m))
    (n : ℕ) (D : F) {y} {C : ℝ}
    (hd : dist (powPt x n ⊗ᵍ (band W).o D) y ^ 2 ≤ C) :
    ((n : ℝ) * pair (coord j m) (coord j x) -
      pair (coord j (powPt m n ⊗ᵍ (band W).o D)) (coord j y)) ^ 2 ≤
        n * size (coord j m) ^ 2 * (Fintype.card J * C) := by
  let m' := powPt m n ⊗ᵍ (band W).o D
  let x' := powPt x n ⊗ᵍ (band W).o D
  have e : pair (coord j m') (coord j x') = n * pair (coord j m) (coord j x) := by
    simp [m', x', Web.o, coord_powPt, (hm.pow n).pair_ten_left center_zero, pair_powPt hm]
  have s : size (coord j m') ^ 2 = n * size (coord j m) ^ 2 := by
    simp [m', Web.o, coord_powPt, hm.size_sq_pow]
  rw [← e, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_pair_sub_right ..) 2).trans ?_
  rw [mul_pow, s]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pow_le_pow_left₀ dist_nonneg (dist_coord ..) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

lemma Stable.power {Y : Web F} {S : Pool Y} (s : Stable S) {x : Y A} (hx : x ∈ S _)
    (n : ℕ) : powPt x n ∈ S _ := by
  induction n with
  | zero => exact s.zero _
  | succ n ih => exact s.ten hx ih

/-- Agreement with centered tests follows from approximate powering into Good. -/
lemma power_agree (s : Stable T) (b : ℕ) (hb : 0 < b) (C : ℝ)
    (h : ∀ n : ℕ, let N := n * b; ∃ (D : F) (y : band W _), Good T y ∧
      dist (powPt x N ⊗ᵍ (band W).o D) y ^ 2 ≤ √N * C)
    {m} (hm : m ∈ T A) (c : ∀ j, Center (coord j m)) (j k : J) :
    pair (coord j m) (coord j x) = pair (coord k m) (coord k x) := by
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  apply vanish _ (2 * (size (coord j m)^2 + size (coord k m)^2) * Fintype.card J * C) b hb
  intro n N
  rcases eq_or_ne N 0 with e|e
  · simp [e]
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))
  obtain ⟨D, y, g, hd⟩ := h n
  change dist (powPt x N ⊗ᵍ (band W).o D) y ^ 2 ≤ √N * C at hd
  have hj := power_error j (c j) N D hd
  have hk := power_error k (c k) N D hd
  rw [g.agree (s.ten (s.power hm N) (s.zero D)) j k] at hj
  have aux (a b c : ℝ) : (a-b)^2 ≤ 2 * ((a-c)^2 + (b-c)^2) := by
    linarith [sq_nonneg (a+b-2*c)]
  rw [← mul_assoc, ← sq, ← mul_pow, mul_sub]
  refine (aux ..).trans ((mul_le_mul_of_nonneg_left (add_le_add hj hk) (by norm_num)).trans_eq ?_)
  ring

def Scalars {Y : Web F} [Lat Y] (P : Pool Y) : Prop :=
  ∀ A s, anchor s ∈ P A

def Shifts {Y : Web F} [Lat Y] (P : Pool Y) : Prop :=
  ∀ {A} {x}, x ∈ P A → ∀ s, shift x s ∈ P A

lemma Stable.shifts {Y : Web F} [Lat Y] {P : Pool Y} (s : Stable P) (a : Scalars P) :
    Shifts P := by
  intro A x hx t
  simpa [anchor, ten_shift, Lat.act_shift] using s.acts (F.unitor A) (s.ten hx (a F.unit t))

variable [Copies F] [∀ j, Blocks (W j)]

/-- Test closure. -/
structure Tests {Y : Web F} [Lat Y] [Blocks Y] (T : Pool Y) : Prop extends Stable T where
  scalar : Scalars T
  mixes : Mixes T
  layers : Stacks T

lemma Tests.shifts (t : Tests T) : Shifts T := t.toStable.shifts t.scalar

def fine (T : Pool (band W)) : Pool (band W) := fun _ => {x | Fine T x}

/-- Stacking fine points within a stable family. -/
lemma fine_stack {P : Pool (band W)}
    (t : Tests T) (p : Stable P) (tp : T ≤ P) (f : P ≤ fine T)
    (I : Slots) {x} (hx : ∀ i, x i ∈ P A) : Fine T (stack I x) := by
  have g (i : I) : Fine T (x i) := f A (hx i)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j
    rw [coord_stack]
    exact tight_stack I (fun i => (g i).tight j)
  · intro m hm j k
    have l (r : J) : len (coord r (stack I x)) = len (stack I x) := by
      rw [coord_stack, len_stack, len_stack]
      exact Finset.expect_congr rfl (fun i _ => (g i).length (t.scalar ..) r)
    have fm : Fine T m := f _ (tp _ hm)
    suffices pair (coord j (dev m)) (coord j (stack I x)) =
        pair (coord k (dev m)) (coord k (stack I x)) by
      simpa [dev, pair_shift_left, l, -coord_stack] using this
    refine power_agree t.toStable (Fintype.card I) Fintype.card_pos
      (∑ i, size (dev (x i)) ^ 2) ?_ (t.shifts hm _) ?_ j k
    · intro n N
      obtain ⟨D, y, hy, hd⟩ := balance p
        (fun K _ => tp _ (t.layers K (fun _ => t.scalar ..)))
        I x hx (fun i => (g i).center_band_dev (t.scalar ..)) n
      exact ⟨D, y, (show Fine T y from f _ hy).toGood, hd⟩
    · intro r
      rw [coord_shift, ← fm.length (t.scalar ..) r]
      exact fm.center r
  · intro j
    rw [coord_stack]
    exact center_dev_stack I (fun i => (g i).center j)


variable [∀ j, Conic (W j)]

/-- Stack growth. -/
theorem grow_fine (t : Tests T) {S : Pool (band W)}
    (ts : T ≤ S) (sf : S ≤ fine T) (sc : Scales S)
    (ten : ∀ {A B} {x y}, x ∈ S A → y ∈ S B → x ⊗ᵍ y ∈ S _) :
    ∃ P, S ≤ P ∧ P ≤ fine T ∧ Tests P ∧ Scales P := by
  obtain ⟨P, sp, pf, p, m, c, s⟩ := stack_pool (fun A => ts _ (t.zero A)) ten sc sf
    (fun g _ hx => Fine.act hx t.acts g)
    (fun I g _ hx => Fine.remix t.mixes I g hx)
    (fun P p sp pf _ I _ hx => fine_stack t p (ts.trans sp) pf I hx)
  exact ⟨P, sp, pf, ⟨p, fun _ _ => sp _ (ts _ (t.scalar ..)), m, s⟩, c⟩

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
