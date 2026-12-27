module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Loom

/-!
# Array cocycles and paired traces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

namespace Weave

variable {J : Subgroup (Zephyr p)} {n : ℕ} {I I' : Type}

/-! ### Target of all pairings -/

private def boundaries (J : Subgroup (Zephyr p)) (n : ℕ) :
    AddSubgroup (J → J → Zinc p n) where
  carrier := { a | ∃ e : J → Zinc p n, (∀ᶠ g in mist J, e g = 0) ∧ ∀ g h,
    a g h = (Zinc.chi n g * (g • e h) - e (g*h) + e g) }
  zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl, fun _ _ => by simp⟩
  add_mem' := by
    rintro a b ⟨e,he,ha⟩ ⟨d,hd,hb⟩
    exact ⟨e+d, (he.and hd).mono fun _ h => by simp [h],
      fun g h => by simp only [Pi.add_apply, ha, hb, smul_add]; ring⟩
  neg_mem' := by
    rintro a ⟨e,he,ha⟩
    exact ⟨-e, he.mono fun _ h => by simp [h],
      fun g h => by simp only [Pi.neg_apply, ha, smul_neg]; ring⟩

@[no_expose]
def Foam (J : Subgroup (Zephyr p)) (n : ℕ) :=
  (J → J → Zinc p n) ⧸ boundaries J n

@[no_expose]
instance : AddCommGroup (Foam J n) := by unfold Foam; infer_instance

@[no_expose]
def castOff : (J → J → Zinc p n) →+ Foam J n :=
  QuotientAddGroup.mk' _

theorem castOff_eq (a b : J → J → Zinc p n) :
    castOff a = castOff b ↔ Rinsed a b := by
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff _

/-! ### Action with a Boolean for the cyclotomic twist -/

abbrev Cord (J : Subgroup (Zephyr p)) (I : Type) (n : ℕ) :=
  J → I → Zinc p n

def paint (m : I → Zinc p n) (a : Cord J I n) : Cord J I n :=
  fun g => m * a g

lemma paint_apply (m : I → Zinc p n) (a : Cord J I n) g i :
    paint m a g i = m i * a g i := rfl

lemma paint_paint (m m' : I → Zinc p n) (a : Cord J I n) :
    paint m (paint m' a) = paint (m*m') a :=
  funext fun _ => (mul_assoc _ _ _).symm

def reach (f : I → I') (a : Cord J I' n) : Cord J I n :=
  fun g i => a g (f i)

def turn (t : Bool) (g : J) (x : Zinc p n) : Zinc p n :=
  (if t then Zinc.chi n g else 1) * (g • x)

lemma turn_true (g : J) (x : Zinc p n) : turn true g x = Zinc.chi n g * (g • x) := rfl
lemma turn_false (g : J) (x : Zinc p n) : turn false g x = g • x := one_mul _

lemma turn_sub (t) (g : J) (x y : Zinc p n) :
    turn t g (x-y) = turn t g x - turn t g y := by simp [turn, smul_sub, mul_sub]

lemma turn_mul (t) (g h : J) (x : Zinc p n) :
    turn t (g*h) x = turn t g (turn t h x) := by
  cases t
  · simp only [turn_false, mul_smul]
  · have hc : g • Zinc.chi n h.val = Zinc.chi n h.val := Zinc.chi_smul (n := n) g.val h.val
    rw [turn_true, turn_true, turn_true, mul_smul, Subgroup.coe_mul, map_mul,
      smul_mul', hc, mul_assoc]

lemma turn_nsmul (t) (g : J) (x : Zinc p n) (k : ℕ) :
    turn t g (k • x) = k • turn t g x := by
  rw [turn, turn, smul_comm g, mul_smul_comm]

variable [MulAction J I] [MulAction J I']

def wind (t : Bool) (g : J) (a : I → Zinc p n) (i : I) : Zinc p n :=
  turn t g (a (g⁻¹ • i))

lemma wind_mul (t) (g h : J) (a : I → Zinc p n) :
    wind t (g*h) a = wind t g (wind t h a) := by
  funext i; simp [wind, turn_mul, mul_smul]

lemma wind_pair (g : J) (a b : I → Zinc p n) :
    wind true g (a*b) = wind true g a * wind false g b := by
  funext i
  simp [wind, turn_true, turn_false, smul_mul', mul_assoc]

lemma wind_add (t) (g : J) (a b : I → Zinc p n) :
    wind t g (a+b) = wind t g a + wind t g b := by
  funext i; simp [wind, turn, mul_add]

variable {m m' : I → Zinc p n}

/-- Scalar multiplication intertwines twists `s` to `t`. -/
def Tint (J : Subgroup (Zephyr p)) [MulAction J I]
    (s t : Bool) (m : I → Zinc p n) : Prop :=
  ∀ (g : J) i x, turn t g (m (g⁻¹ • i) * x) = m i * turn s g x

def Flat (J : Subgroup (Zephyr p)) [MulAction J I] (m : I → Zinc p n) : Prop :=
  ∀ (g : J) i, g • m (g⁻¹ • i) = m i

variable {s t r : Bool}

lemma Tint.wind_mul (hm : Tint J s t m) (g : J) (x : I → Zinc p n) :
    wind t g (m*x) = m * wind s g x :=
  funext fun i => hm g i _

lemma Flat.tint (h : Flat J m) : Tint J t t m := by
  intro g i x
  rw [turn, smul_mul', h, turn, mul_left_comm]

lemma Tint.mul (h : Tint J s t m) (h' : Tint J r s m') :
    Tint J r t (m*m') := by
  intro g i x
  rw [Pi.mul_apply, mul_assoc, h, h', Pi.mul_apply, mul_assoc]

/-- Cocycles, continuous in the geometric direction. -/
structure Lace (t : Bool) (a : Cord J I n) : Prop where
  law (g h) : a (g*h) = a g + wind t g (a h)
  near : ∀ᶠ g in mist J, a g = 0

variable {a b a' b' : Cord J I n}

lemma Lace.paint (ha : Lace s a) (hm : Tint J s t m) : Lace t (paint m a) where
  law g h := by
    unfold Weave.paint
    rw [ha.law, hm.wind_mul, mul_add]
  near := ha.near.mono fun g e => by rw [Weave.paint, e, mul_zero]

lemma Lace.nsmul (ha : Lace t a) (k : ℕ) : Lace t (k • a) where
  law g h := by
    funext i
    simp only [Pi.smul_apply, ha.law, Pi.add_apply, wind, turn_nsmul, smul_add]
  near := ha.near.mono fun g e => by rw [Pi.smul_apply, e, smul_zero]

lemma Lace.reach {c : Cord J I' n} {f : I → I'} (h : Lace t c)
    (hf : ∀ (g : J) i, f (g • i) = g • f i) : Lace t (reach f c) where
  law g k := by funext i; simp [Weave.reach, h.law, wind, hf]
  near := h.near.mono fun g e => funext fun i => by rw [Weave.reach, e]; rfl

/-- A change of cochain. -/
structure Dye (t : Bool) (a a' : Cord J I n) : Prop where
  left : Lace t a
  right : Lace t a'
  eq : ∃ x, ∀ g, a g - a' g = wind t g x - x

lemma Dye.paint (ha : Dye s a a') (hm : Tint J s t m) :
    Dye t (paint m a) (paint m a') where
  left := ha.left.paint hm
  right := ha.right.paint hm
  eq := by
    obtain ⟨x,hx⟩ := ha.eq
    exact ⟨m*x, fun g => by
      rw [hm.wind_mul, Weave.paint, Weave.paint, ← mul_sub, hx, mul_sub]⟩

lemma exists_thread (J : Subgroup (Zephyr p)) (I : Type) [MulAction J I] :
    ∃ (o : I → I) (s : I → J),
      (∀ (g : J) i, o (g • i) = o i) ∧ (∀ i, s i • o i = i) := by
  let o i := (Quotient.mk (MulAction.orbitRel J I) i).out
  have this (i) : ∃ g : J, g • o i = i :=
    Quotient.exact (s := MulAction.orbitRel J I) (Quotient.out_eq _).symm
  choose s hs using this
  exact ⟨o, s, (fun g i => congrArg Quotient.out (Quotient.sound ⟨g,rfl⟩)), hs⟩

/-- Stabilizer test, by affine continuation. -/
lemma dye_of_stab (ha : Lace t a) (ha' : Lace t a')
    (h : ∀ i, ∃ x : Zinc p n, ∀ g : J, g • i = i →
      a g i - a' g i = turn t g x - x) : Dye t a a' := by
  choose x hx using h
  let f (g : J) i z := turn t g z - (a g i - a' g i)
  have mul (g k : J) i z : f (g*k) i z = f g i (f k (g⁻¹ • i) z) := by
    unfold f
    rw [ha.law, ha'.law, turn_mul, turn_sub, turn_sub]
    simp only [Pi.add_apply, wind]; abel

  obtain ⟨o,s,ho,hs⟩ := exists_thread J I
  let y i := f (s i) i (x (o i))
  have any (i) (k : J) (hk : k • o i = i) : f k i (x (o i)) = y i := by
    let r := (s i)⁻¹ * k
    have hr : r • o i = o i := by rw [show r = _ from rfl, mul_smul, hk, inv_smul_eq_iff, hs]
    have z : f r (o i) (x (o i)) = x (o i) := by unfold f; rw [hx _ _ hr, sub_sub_cancel]
    rw [show k = s i * r by simp [r], mul, inv_smul_eq_iff.mpr (hs i).symm, z]
  refine ⟨ha, ha', y, fun g => funext fun i => ?_⟩
  have eq : f g i (y (g⁻¹ • i)) = y i := by
    change f g i (f _ _ (x (o (g⁻¹ • i)))) = _
    rw [ho, ← mul, any]
    rw [mul_smul, ← ho g⁻¹ i, hs, smul_inv_smul]
  change a g i - a' g i = turn t g (y (g⁻¹ • i)) - y i
  exact (sub_eq_iff_eq_add.mp eq).symm ▸ (by abel)

/-! ### The trace of a cup -/

variable [Finite I] [Finite I']

omit [MulAction J I] in
def spill : (I → Zinc p n) →+ Zinc p n where
  toFun x := ∑ᶠ i, x i
  map_zero' := by simp
  map_add' x y := by
    cases nonempty_fintype I
    simp [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

lemma spill_wind (g : J) (x : I → Zinc p n) :
    spill (wind true g x) = turn true g (spill x) := by
  cases nonempty_fintype I
  change (∑ᶠ i, turn true g (x (g⁻¹ • i))) = turn true g (∑ᶠ i, x i)
  simp only [finsum_eq_sum_of_fintype, turn_true, Finset.smul_sum, Finset.mul_sum]
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun i => turn true g (x i))

def cup (a b : Cord J I n) (g h : J) : Zinc p n :=
  spill (a g * wind false g (b h))

def pair (a b : Cord J I n) : Foam J n :=
  castOff (cup a b)

lemma Dye.pair_left (ha : Dye true a a') (hb : Lace false b) :
    pair a b = pair a' b := by
  obtain ⟨x,hx⟩ := ha.eq
  refine (castOff_eq ..).mpr ⟨fun g => spill (x * b g),
    hb.near.mono (fun g e => by beta_reduce; rw [e, mul_zero, map_zero]), ?_⟩
  intro g h; beta_reduce
  rw [cup, cup, ← turn_true g, ← spill_wind, wind_pair, hb.law,
    ← map_sub, ← map_sub, ← map_add, ← sub_mul, hx]
  congr 1
  ring

omit [Finite I] in
lemma wind_sub (t) (g : J) (a b : I → Zinc p n) :
    wind t g (a-b) = wind t g a - wind t g b :=
  funext fun _ => turn_sub ..

lemma Dye.pair_right (hb : Dye false b b') (ha : Lace true a) :
    pair a b = pair a b' := by
  obtain ⟨x,hx⟩ := hb.eq
  have y (g) : b g - b' g = -x - wind false g (-x) := by
    rw [hx]; funext i; simp [wind, turn_false, sub_eq_add_neg, add_comm]
  refine (castOff_eq ..).mpr ⟨fun g => spill (a g * wind false g (-x)),
    ha.near.mono (fun g e => by beta_reduce; rw [e, zero_mul, map_zero]), ?_⟩
  intro g h; beta_reduce
  rw [cup, cup, ← turn_true g, ← spill_wind, wind_pair, ha.law, wind_mul,
    ← map_sub, ← map_sub, ← map_add, ← mul_sub, ← wind_sub, y, wind_sub]
  congr 1
  ring

lemma pair_congr (ha : Dye true a a') (hb : Dye false b b') :
    pair a b = pair a' b' :=
  (ha.pair_left hb.left).trans (hb.pair_right ha.right)

variable (a b a' b' : Cord J I n)

lemma pair_slide (hm : Flat J m) :
    pair (paint m a) b = pair a (paint m b) := by
  unfold pair; congr 1; funext g h
  rw [cup, cup, paint, paint, hm.tint.wind_mul]; congr 1; ring

lemma pair_sub_left :
    pair (a - a') b = pair a b - pair a' b := by
  unfold pair; rw [← map_sub]; congr 1; funext g h
  simp [cup, sub_mul]

lemma pair_nsmul_left (k : ℕ) :
    pair (k • a) b = k • pair a b := by
  unfold pair; rw [← map_nsmul]; congr 1; funext g h
  rw [Pi.smul_apply, Pi.smul_apply, cup, cup, Pi.smul_apply, smul_mul_assoc, map_nsmul]

lemma pair_nsmul_right (k : ℕ) :
    pair a (k • b) = k • pair a b := by
  unfold pair; rw [← map_nsmul]; congr 1; funext g h
  have aux : wind false g ((k • b) h) = k • wind false g (b h) :=
    funext fun _ => turn_nsmul ..
  rw [Pi.smul_apply, Pi.smul_apply, cup, cup, aux, mul_smul_comm, map_nsmul]

variable {a b a' b'}

/-- Pairing antisymmetry after inserting a dual twist. -/
lemma pair_swap (hm : Tint J true false m) (ha : Lace true a) (hb : Lace true b) :
    pair a (paint m b) = - pair b (paint m a) := by
  suffices H : pair b (paint m a) = - pair a (paint m b) by rw [H, neg_neg]
  -- δ(a·mb) = −pair(a,mb)−pair(b,ma).
  symm; unfold pair; rw [← map_neg]
  refine (castOff_eq ..).mpr ⟨fun g => spill (a g * (m * b g)),
    ha.near.mono (fun g e => by beta_reduce; rw [e, zero_mul, map_zero]), ?_⟩
  intro g h; beta_reduce
  rw [Pi.neg_apply, Pi.neg_apply, cup, cup, paint, paint, ← turn_true g, ← spill_wind,
    wind_pair, ha.law, hb.law, hm.wind_mul, hm.wind_mul,
    ← map_neg, ← map_sub, ← map_sub, ← map_add]
  congr 1; ring

/-- Alternating determinant step at the cochain level. No exterior
square identification is needed. -/
lemma pair_det (hm : Tint J true false m)
    (ha : Lace true a) (hb : Lace true b)
    (ha' : Lace true a') (hb' : Lace true b')
    {s t s' t' : I → Zinc p n}
    (hs : Flat J s) (ht : Flat J t) (hs' : Flat J s') (ht' : Flat J t')
    (hx : ∀ g, a g = s * a' g + t * b' g)
    (hy : ∀ g, b g = s' * a' g + t' * b' g)
    (det : s * t' - t * s' = 1) :
    (2 : ℕ) • pair a (paint m b) = (2 : ℕ) • pair a' (paint m b') := by
  suffices pair a (paint m b) - pair b (paint m a) =
      pair a' (paint m b') - pair b' (paint m a') by
    rwa [pair_swap hm hb ha, pair_swap hm hb' ha', sub_neg_eq_add, sub_neg_eq_add,
      ← two_nsmul, ← two_nsmul] at this
  unfold pair; rw [← map_sub, ← map_sub]; congr 1; funext g h
  simp only [Pi.sub_apply, cup, paint, hm.wind_mul, ← map_sub]
  congr 1
  rw [hx, hy, hx, hy, wind_add, wind_add, hs.tint.wind_mul, ht.tint.wind_mul,
    hs'.tint.wind_mul, ht'.tint.wind_mul]
  conv_rhs => rw [← one_mul (_ - _), ← det]
  ring

lemma pair_permute (a b : Cord J I n) (π : I ≃ I)
    (hπ : ∀ (g : J) i, π (g • i) = g • π i) :
    pair (reach π a) (reach π b) = pair a b := by
  unfold pair; congr 1; funext g h
  cases nonempty_fintype I
  have total (x : I → Zinc p n) : spill x = ∑ i, x i :=
    finsum_eq_sum_of_fintype x
  rw [cup, cup, total, total, ← Equiv.sum_comp π (a g * wind false g (b h))]
  simp [wind, reach, hπ]

lemma pair_lower (a b : Cord J I' n) {f : I → I'} {μ : I' → Zinc p n}
    (hf : ∀ (g : J) i, f (g • i) = g • f i)
    (htr : ∀ i', ∑ᶠ i : {i // f i = i'}, m i = μ i') :
    pair (paint m (reach f a)) (reach f b) = pair (paint μ a) b := by
  unfold pair; congr 1; funext g h
  classical
  cases nonempty_fintype I
  cases nonempty_fintype I'
  change ∑ᶠ i, (m i * a g (f i)) * turn false g (b h (f (g⁻¹ • i))) =
    ∑ᶠ i, (μ i * a g i) * turn false g (b h (g⁻¹ • i))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← htr, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hf, i.property]

end Weave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
