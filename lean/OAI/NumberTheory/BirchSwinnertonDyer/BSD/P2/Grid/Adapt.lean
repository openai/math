module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.FiberSeed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SecLevel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spot.Peak

/-! Integral and local section bookkeeping. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P2.Grid

noncomputable section

variable {F : Level} {S : Spot F} {P : Pencil} {x : P.Point} {s t : P.USec}
  {n m : ℕ} {a : Qbar}

/-- Global integrality at a level. -/
structure Clean (F : Level) (n : ℕ) (s : P.USec) : Prop where
  pure : s.Pure (fun _ ↦ n)
  entire : s.Entire
  level : s.AtLevel F

namespace Clean

lemma mul (hP : P.AtLevel F) (hs : Clean F n s) (ht : Clean F m t) : Clean F (n+m) (s*t) :=
  ⟨pure_mul hs.pure ht.pure, hs.entire.mul ht.entire, hs.level.mul (fun _ ↦ hP) ht.level⟩

lemma pow (hP : P.AtLevel F) (hs : Clean F n s) (k : ℕ) : Clean F (k*n) (s^k) :=
  ⟨pure_pow hs.pure _, hs.entire.pow _, hs.level.pow (fun _ ↦ hP) _⟩

lemma sub (hs : Clean F n s) (ht : Clean F n t) : Clean F n (s-t) :=
  ⟨hs.pure.sub ht.pure, hs.entire.sub ht.entire, hs.level.sub ht.level⟩

lemma smul (hs : Clean F n s) (ha : IntAt F a) : Clean F n (a • s) :=
  ⟨hs.pure.smul _, hs.entire.smul ha.2, hs.level.smul ha.1⟩

lemma uMon (i : P.HMon n) : Clean F n (P.uMon i.val) :=
  ⟨uMon_pure i, Sec.entire_ofMon _ _, Sec.AtLevel.ofMon⟩

end Clean

/-- Integrality locally. -/
structure Here (S : Spot F) (n : ℕ) (s : P.USec) : Prop where
  pure : s.Pure (fun _ ↦ n)
  ok (m : _) : S.OK (s.coeff m)

lemma Clean.here (hs : Clean F n s) : Here S n s :=
  ⟨hs.pure, fun m ↦ S.int_ok ⟨hs.level m, hs.entire m⟩⟩

/-- All Taylor coefficients of all monomials are integral at this spot (and in F). -/
def Tame (S : Spot F) (P : Pencil) (x : P.Point) : Prop :=
  ∀ m, S.OKSeries (P.term x m)

lemma tame (hg : ∀ g, S.OKSeries (P.tGen x g)) (hx : S.OKSeries (P.tX x))
    (hy : S.OKSeries (P.tY x)) : Tame S P x :=
  fun _ ↦ ((hg _).mul (hx.pow _)).mul (hy.pow _)

namespace Here

lemma zero : Here S n (0 : P.USec) :=
  ⟨Sec.pure_zero _ _, fun m ↦ by simpa using S.zero_ok⟩

lemma add (hs : Here S n s) (ht : Here S n t) : Here S n (s+t) :=
  ⟨hs.pure.add ht.pure, fun m ↦ by simpa using (hs.ok m).add (ht.ok m)⟩

lemma sub (hs : Here S n s) (ht : Here S n t) : Here S n (s-t) :=
  ⟨hs.pure.sub ht.pure, fun m ↦ by simpa using (hs.ok m).sub (ht.ok m)⟩

lemma smul (hs : Here S n s) (ha : S.OK a) : Here S n (a • s) :=
  ⟨hs.pure.smul _, fun m ↦ by simpa using ha.mul (hs.ok m)⟩

lemma mul (hP : P.AtLevel F) (hs : Here S n s) (ht : Here S m t) : Here S (n+m) (s*t) := by
  refine ⟨pure_mul hs.pure ht.pure, fun u ↦ ?_⟩
  rw [Sec.coeff_mul]
  refine Spot.OK.sum fun i _ ↦ Spot.OK.sum fun j _ ↦ ((hs.ok i).mul (ht.ok j)).mul ?_
  rw [Fintype.prod_unique]
  exact S.int_ok ⟨hP.times _ _ _, P.integral_times _ _ _⟩

lemma uni (hs : Here S n s) (m : P.Mon) : S.OK (s.uni m) := by
  rw [Sec.uni_apply]; exact hs.ok _

lemma row_ok (hs : Here S n s) (i : P.HMon n) : S.OK (row P n s i) := hs.uni _

lemma expansion (hs : Here S n s) (hx : Tame S P x) : S.OKSeries (P.uExpansion x s) := by
  rw [← s.sum_uMon, map_sum]
  refine Spot.OKSeries.sum fun m _ ↦ ?_
  rw [map_smul, P.uExpansion_uMon]; exact (hx m).smul (hs.uni m)

lemma clear (D : Digits S) (hs : Here S n s) :
    ∃ a : Qbar, S.abs a = 1 ∧ Clean F n (a • s) := by
  obtain ⟨a,-,ha,h⟩ := D.clear_family (fun i : s.support ↦ hs.ok i)
  have hall (m) : IntAt F ((a • s).coeff m) := by
    rw [Sec.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : s.coeff m = 0
    · rw [hm,mul_zero]; exact ⟨zero_mem _,isIntegral_zero⟩
    exact h ⟨m,(s.mem_support m).mpr hm⟩
  exact ⟨a,ha,hs.pure.smul _,fun m ↦ (hall m).2, fun m ↦ (hall m).1⟩

end Here

end

end BSD.P2.Grid

end

/-! Adapted bases: specification and expansion. -/

@[expose] public section

namespace BSD.P2.Grid

noncomputable section

open Real

variable {F : Level} {S : Spot F} {P : Pencil} {x : P.Point}
  {s t : P.USec} {n m i j : ℕ}

/-- A peak section at index j, for all weights in (0,1). -/
structure Spike (S : Spot F) (x : P.Point) (n : ℕ) (s : P.USec) (j : ℕ)
    : Prop extends Clean F n s where
  peak (β : ℝ) : 0 < β → β < 1 →
    S.Peak (fun i : ℕ ↦ β*i) (fun i ↦ PowerSeries.coeff i (P.uExpansion x s)) (β*j) j

namespace Spike

lemma ne (hs : Spike S x n s j) : s ≠ 0 :=
  fun e ↦ (hs.peak (1/2) (by norm_num) (by norm_num)).ne (by rw [e,map_zero,map_zero])

lemma mul (hP : P.AtLevel F) (hs : Spike S x n s i) (ht : Spike S x m t j) :
    Spike S x (n+m) (s*t) (i+j) where
  toClean := hs.toClean.mul hP ht.toClean
  peak β h h' := by
    simp only [map_mul, PowerSeries.coeff_mul, Nat.cast_add, mul_add]
    exact (hs.peak β h h').conv (ht.peak β h h')
      (fun _ _ ↦ Finset.mem_antidiagonal) (fun _ _ ↦ by rw [Nat.cast_add, mul_add])

lemma pow (hP : P.AtLevel F) (hs : Spike S x n s j) (k : ℕ) :
    Spike S x (k*n) (s^k) (k*j) := by
  induction k with
  | zero =>
    refine ⟨hs.toClean.pow hP _, fun β _ _ ↦ ?_⟩
    rw [pow_zero, map_one, zero_mul]
    constructor
    · simp
    · intro k ne
      simpa [PowerSeries.coeff_one,ne] using Real.exp_pos (β*k)
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, Nat.succ_mul]
    exact mul hP ih hs

end Spike

/-- Powers of u and e account for all but bounded degree; the power of u accounts
for all but a bounded amount of the leading index. -/
def Powered (F : Level) (d : ℕ) (u e : P.USec) (basket : Finset P.USec)
    (n : ℕ) (s : P.USec) (j : ℕ) : Prop :=
  ∃ q r c : ℕ, n = q*d + r*d + c ∧ c ≤ 2*d ∧ j ≤ (q*d + c)*P.deg ∧
    ∃ t ∈ basket, Clean F c t ∧ s = u^q * e^r * t

structure SpikeBasis (S : Spot F) (x : P.Point) (d : ℕ) (u e : P.USec) (basket : Finset P.USec)
    (n : ℕ) where
  B : P.HMon n → P.USec
  J : P.HMon n → ℕ
  inj : Function.Injective J
  spike (i : _) : Spike S x n (B i) (J i)
  powered (i : _) : Powered F d u e basket n (B i) (J i)

structure Adapt (S : Spot F) (P : Pencil) (x : P.Point) where
  level : P.AtLevel F
  tame : Tame S P x
  d : ℕ
  pos : 0 < d
  u : P.USec
  e : P.USec
  u_spike : Spike S x d u (d*P.deg)
  e_spike : Spike S x d e 0
  basket : Finset P.USec
  basis {n : ℕ} : d ∣ n → SpikeBasis S x d u e basket n

namespace SpikeBasis

variable {d : ℕ} {u e : P.USec} {basket : Finset P.USec} (L : SpikeBasis S x d u e basket n)

lemma index_le (i : P.HMon n) : L.J i ≤ n*P.deg := by
  obtain ⟨q,r,c,hn,-,hj,-⟩ := L.powered i
  exact hj.trans (Nat.mul_le_mul_right _ (by omega))

lemma clean (i : P.HMon n) : Clean F n (L.B i) := (L.spike i).toClean

end SpikeBasis

end

end BSD.P2.Grid

namespace BSD.P2.Grid

open Filter

/-- Supply of good spots, on any high enough level. -/
structure Ready (F : Level) (P : Pencil) (x : P.Point) : Prop where
  good : P.GoodPoint x F
  adapt : ∀ᶠ S in Spot.large F, Nonempty (Adapt S P x)

end BSD.P2.Grid

end

public section

namespace BSD.P2.Grid.Spread

open Filter PowerSeries

variable {F : Level} {P : Pencil} {x : P.Point}

lemma eventually_series {f : Qbar⟦X⟧} (h : SeriesAtLevel f F) (g : SeriesGrowth f) :
    ∀ᶠ S in Spot.large F, S.OKSeries f := by
  obtain ⟨p,-,-,hp⟩ := g
  filter_upwards [eventually_off p] with S hs
  refine fun n ↦ ⟨h n, ?_⟩
  simpa only [hs S.w S.res,mul_zero,Real.exp_zero] using hp S.w n

variable [P.IsArith]

lemma eventually_tame (x : P.Point) :
    ∀ᶠ F in atTop, ∀ᶠ S in Spot.large F, Tame S P x := by
  filter_upwards [P.eventually_goodPoint x] with F h
  filter_upwards [eventually_all.mpr
    (fun g ↦ eventually_series (h.tGen g) (Pencil.IsArith.growth_tGen x g)),
    eventually_series h.tX (Pencil.IsArith.growth_tX x),
    eventually_series h.tY (Pencil.IsArith.growth_tY x)]
    with S hg hx hy
  exact tame hg hx hy

end BSD.P2.Grid.Spread
end
end OAI.NumberTheory.BirchSwinnertonDyer
