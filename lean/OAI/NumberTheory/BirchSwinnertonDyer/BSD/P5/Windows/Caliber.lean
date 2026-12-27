module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Thin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Affordable

/-!
# Caliber: cardinality and rank, uniformly per depth

Used on the original long-window lane and the low-degree widening.
Count slots as well as rank: we can afford this cost in ambient
estimates; it's for images that we will need a finer estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

open Real

variable {C : Type*} {I : Type*}

def barrel (r : C → ℝ≥0∞) (X : DSeq C) (d : ℤ) : ℝ≥0∞ :=
  ∑' x : X.ι, if X.d x = d then 1 + r (X.obj x) else 0

def Caliber (r : C → ℝ≥0∞) (T : I → ℝ) (X : I → DSeq C) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i d, barrel r (X i) d ≤ ENNReal.ofReal (exp (M * pace (T i)))

namespace Caliber

variable {r : C → ℝ≥0∞} {T : I → ℝ} {X : I → DSeq C}

theorem mk {g : I → ℝ} (hg : ExpLin T g)
    (b : ∀ i d, barrel r (X i) d ≤ ENNReal.ofReal (g i)) :
    Caliber r T X :=
  let ⟨M,hM,p⟩ := hg.bound
  ⟨M,hM,fun i d => (b i d).trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (p i)))⟩

theorem reindex {J : Type*} (hx : Caliber r T X) (e : J → I) :
    Caliber r (fun j => T (e j)) (fun j => X (e j)) :=
  let ⟨M,hM,b⟩ := hx; ⟨M,hM,fun j => b (e j)⟩

theorem mono {u : I → ℝ} (hx : Caliber r T X) (le : Lin u T) : Caliber r u X :=
  let ⟨M,_,b⟩ := hx
  mk ((((lin_pace T).const_mul M).exp).mono le) b

theorem map {D : Type*} {s : D → ℝ≥0∞} (hx : Caliber r T X)
    (F : I → C → D) (le : ∀ i A, s (F i A) ≤ r A) :
    Caliber s T (fun i => ⟨(X i).toShape, fun x => F i ((X i).obj x)⟩) := by
  obtain ⟨M,hM,b⟩ := hx
  refine ⟨M,hM,fun i d => le_trans ?_ (b i d)⟩
  refine ENNReal.tsum_le_tsum fun x => ?_
  split
  · exact add_le_add le_rfl (le i _)
  · exact le_rfl

theorem prefix_bound {X : DSeq C} {M : ℝ} (hM : 0 ≤ M)
    (b : ∀ d, barrel r X d ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : 0 ≤ t) :
    radiusRank (fun A => 1 + r A) X t ≤ ENNReal.ofReal (2 * M * (1+t)) := by
  calc
    _ ≤ ∑ d ∈ Finset.Icc (-⌊t⌋) ⌊t⌋, barrel r X d := by
      unfold barrel
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine ENNReal.tsum_le_tsum fun x => ?_
      split
      · next hx =>
          have hxd : |X.d x| ≤ ⌊t⌋ := Int.le_floor.mpr (by rwa [Int.cast_abs])
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le)
            (Finset.mem_Icc.mpr (abs_le.mp hxd)))
          simp
      · exact bot_le
    _ ≤ ∑ _d ∈ Finset.Icc (-⌊t⌋) ⌊t⌋, ENNReal.ofReal M := Finset.sum_le_sum fun d _ => b d
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Int.card_Icc, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by have := Int.floor_nonneg.mpr ht; omega)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_right_comm 2 M]
      gcongr
      push_cast
      linarith [Int.floor_le t]

theorem uniform (hx : Caliber r T X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i h, 0 ≤ h →
    radiusRank (fun A => 1 + r A) (X i) h ≤
      ENNReal.ofReal (exp (M * pace (T i)) * (1+h)) := by
  obtain ⟨M,_,b⟩ := hx
  obtain ⟨N,hN,p⟩ := ((ExpLin.const T 2).mul (((lin_pace T).const_mul M).exp)).bound
  exact ⟨N,hN,fun i h hh => (prefix_bound (exp_pos _).le (b i) hh).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (p i)) (by positivity)))⟩

theorem rank (hx : Caliber r T X) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i h, 0 ≤ h →
      radiusRank r (X i) h ≤ ENNReal.ofReal (exp (M * pace (T i)) * (1+h)) := by
  obtain ⟨M,hM,b⟩ := hx.uniform
  refine ⟨M,hM,fun i h hh => le_trans ?_ (b i h hh)⟩
  exact ENNReal.tsum_le_tsum fun x => by split <;> simp

private theorem card_le (r : C → ℝ≥0∞) (X : DSeq C) (n : ℕ) :
    ENNReal.ofReal (Nat.card (X.Ball n)) ≤ radiusRank (fun A => 1 + r A) X n := by
  rw [radiusRank_nat, ENNReal.tsum_add]
  refine le_trans ?_ le_self_add
  let := Fintype.ofFinite (X.Ball n)
  simp [tsum_fintype, Nat.card_eq_fintype_card]

theorem cards (hx : Caliber r T X) :
    ∃ M : ℝ, ∀ i (n : ℕ), |(Nat.card ((X i).Ball n) : ℝ)| ≤ exp (M * pace (T i)) * (1+n) := by
  obtain ⟨M,_,b⟩ := hx.uniform
  refine ⟨M,fun i n => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  exact (card_le ..).trans (b i n (by positivity))

theorem card (hx : Caliber r T X) {n : I → ℕ} (hn : ExpLin T (fun i => n i)) :
    ExpLin T (fun i => Nat.card ((X i).Ball (n i))) := by
  obtain ⟨M,b⟩ := hx.cards
  exact ((((lin_pace T).const_mul M).exp).mul ((ExpLin.const _ _).add hn)).of_le' (fun _ => b _ _)

theorem format (hx : Caliber r T X) : Format T (fun i => (X i).toShape) := by
  let v (p : I × ℕ) := |T p.1| + ell p.2
  have hT : Poly v (fun p => T p.1) :=
    (Poly.refl v).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)
  have hn : Moderate v (fun p => p.2) :=
    (Poly.refl v).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨M,b⟩ := hx.cards
  exact (((((lin_pace T).const_mul M).exp.moderate.comp Prod.fst).mono hT).mul
    ((Moderate.const _ _).add hn)).of_le' (fun _ => b _ _)

theorem low_ranked (hx : Caliber r T X) {N : I → ℝ}
    (hT : ∀ i, 1 ≤ T i) (hN : Lin T N) :
    ∃ M > 0, ∃ δ > 0, ∀ i h, 0 ≤ h →
      radiusRank r (X i) h ≤ ENNReal.ofReal (exp (M * (T i + ell (N i)) - δ * N i) * (1+h)) := by
  obtain ⟨A,hA,b⟩ := hx.rank
  obtain ⟨B,hB,n⟩ := hN
  refine ⟨2*(A+B)+1,by positivity,1,zero_lt_one,fun i h hh => (b i h hh).trans ?_⟩
  have p : pace (T i) ≤ 2 * (T i + ell (N i)) := by
    rw [pace, abs_of_pos (by linarith [hT i])]
    linarith [hT i, ell_nonneg (N i)]
  have nb : N i ≤ B * pace (T i) := (le_abs_self _).trans (n i)
  apply ENNReal.ofReal_le_ofReal
  gcongr
  linarith [mul_le_mul_of_nonneg_left p (add_nonneg hA hB),pace_pos (T i)]

theorem sigma {J : I → Type} [∀ i, Finite (J i)] {X : ∀ i, J i → DSeq C}
    (hc : ExpLin T (fun i => Nat.card (J i)))
    (hx : Caliber r (fun p : Sigma J => T p.1) (fun p => X p.1 p.2)) :
    Caliber r T (fun i => .sigma (X i)) := by
  obtain ⟨M,_,b⟩ := hx
  refine mk (hc.mul (((lin_pace T).const_mul M).exp)) (fun i h => ?_)
  refine le_trans (ENNReal.tsum_sigma (fun j x => if (X i j).d x = h then
    1 + r ((X i j).obj x) else 0)).le ?_
  refine (ENNReal.tsum_le_tsum (fun j => b ⟨i,j⟩ h)).trans ?_
  let := Fintype.ofFinite (J i)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), tsum_fintype]
  simp [Nat.card_eq_fintype_card]

theorem cover {A : Type} [Finite A] {J : A → Type*}
    (e : ∀ a, J a → I) (s : ∀ i, ∃ a j, e a j = i)
    (h : ∀ a, Caliber r (fun j => T (e a j)) (fun j => X (e a j))) :
    Caliber r T X := by
  choose m hm b using h
  let := Fintype.ofFinite A
  refine ⟨∑ a, m a, Finset.sum_nonneg (fun a _ => hm a), fun i x => ?_⟩
  obtain ⟨a,j,rfl⟩ := s i
  refine (b a j x).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp
  gcongr
  exact Finset.single_le_sum (fun u _ => hm u) (Finset.mem_univ a)

theorem of_grid {J : I → Type} [∀ i, Finite (J i)]
    (tag : ∀ i, (X i).ι → J i)
    (disc : ∀ i x y, tag i x = tag i y → (X i).d x = (X i).d y → x = y)
    (card : ExpLin T (fun i => Nat.card (J i)))
    {g : I → ℝ} (hg : ExpLin T g)
    (rank : ∀ i x, r ((X i).obj x) ≤ ENNReal.ofReal (g i)) :
    Caliber r T X := by
  refine mk (card.mul ((ExpLin.const _ 1).add hg.abs)) fun i d => ?_
  let s : Set (X i).ι := {x | (X i).d x = d}
  have he : Function.Injective (fun x : s => tag i x.1) :=
    fun x y e => Subtype.ext (disc i _ _ e ((show (X i).d x.1 = d from x.2).trans
      (Eq.symm y.2)))
  have : Finite s := Finite.of_injective _ he
  calc
    _ = ∑' x : s, (1 + r ((X i).obj x)) := by
      rw [tsum_subtype s (fun x => 1 + r ((X i).obj x))]
      refine tsum_congr fun x => ?_
      simp [Set.indicator, s]
    _ ≤ ∑' _x : s, ENNReal.ofReal (1 + |g i|) := by
      rw [ENNReal.ofReal_add zero_le_one (abs_nonneg _), ENNReal.ofReal_one]
      exact ENNReal.tsum_le_tsum fun x => add_le_add le_rfl
        ((rank i x).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    _ ≤ _ := by
      let := Fintype.ofFinite s
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, tsum_fintype,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      exact mul_le_mul_left (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ he)) _

theorem dot {A : I → C} {g : I → ℝ} (hg : ExpLin T g)
    (b : ∀ i, r (A i) ≤ ENNReal.ofReal (g i)) :
    Caliber r T (fun i => .single 0 (A i)) :=
  of_grid (fun _ _ => ()) (fun _ => by intros; exact Subsingleton.elim ..)
    (.const ..) hg (fun i _ => b i)

/-- Collapse a bounded assortment of slots to some other depths. -/
theorem compress (hx : Caliber r T X) {k : I → ℝ} (hk : ExpLin T k)
    (Y : I → DSeq C) (f : ∀ i, (Y i).ι ≃ (X i).ι)
    (obj : ∀ i x, (Y i).obj x = (X i).obj (f i x))
    (mov : ∀ i x, (Y i).d x = (X i).d (f i x) ∨ |((X i).d (f i x) : ℝ)| ≤ |k i|) :
    Caliber r T Y := by
  obtain ⟨M,_,b⟩ := hx
  have p := ((lin_pace T).const_mul M).exp
  refine mk (p.add (((ExpLin.const _ 2).mul p).mul ((ExpLin.const _ 1).add hk.abs))) fun i d => ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add (b i d) (prefix_bound (exp_pos _).le (b i) (abs_nonneg (k i))))
  rw [barrel,barrel,radiusRank,← ENNReal.tsum_add,← (f i).tsum_eq]
  exact ENNReal.tsum_le_tsum fun x => by
    rw [obj]
    split
    · next h =>
        rcases mov i x with e | e
        · rw [_root_.ite_eq_left (e.symm.trans h)]; exact le_self_add
        · rw [_root_.ite_eq_left e]; exact le_add_self
    · exact bot_le

end Caliber

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
