module

public import OAI.NumberTheory.EllipticRank.Star.Power.Keys
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition
public import OAI.NumberTheory.RankCircuits.Modular.Normalization

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Filter Pump
open scoped Pointwise

local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

private theorem tiny_small {c : ℝ} {k : ℕ} (h : c ≤ k)
    {x : ℚ} (hx : ShortEntry c x) : Sm k x := by
  obtain ⟨hi,g⟩ := (hx.mono h) inferInstance
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine Whole.small ⟨a,by simpa using ha.symm⟩ ?_
  have hh := g (Rat.castHom ℂ)
  have : |(x:ℝ)| ≤ 2 ^ k := by simpa using hh
  exact_mod_cast this

private theorem small_err {k : ℕ} {x : ℚ} (hx : Sm k x) (g : Error (k+2) x) : x = 0 := by
  have sq : (1:ℚ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  obtain ⟨a,ha⟩ := g
  have h : |(a:ℚ)| < 1 := by
    apply (mul_lt_mul_iff_right₀ (show (0:ℚ) < 2 ^ (k+2) by positivity)).mp
    rw [mul_one, ← abs_of_pos (show (0:ℚ) < 2 ^ (k+2) by positivity),
      ← abs_mul, abs_of_pos (show (0:ℚ) < 2 ^ (k+2) by positivity)]
    have e : |2 ^ (k+2) * (a:ℚ)| ≤ |x| + |x - 2 ^ (k+2) * (a:ℚ)| :=
      by simpa using abs_sub x (x - 2 ^ (k+2) * (a:ℚ))
    refine e.trans_lt ((add_le_add hx.1 (ha.trans
      (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)))).trans_lt ?_)
    rw [pow_add]; linarith only [sq]
  norm_cast at h
  rw [abs_lt] at h
  have az : a = 0 := by omega
  rw [az, Int.cast_zero, mul_zero, sub_zero, ← one_div, le_div_iff₀ (by positivity),
    pow_add, ← mul_assoc] at ha
  obtain ⟨b,hb⟩ := hx.2
  have hb' : |(b:ℚ)| < 1 := by
    rw [← hb, abs_mul, abs_of_pos (show (0:ℚ) < 2 ^ k by positivity)]
    linarith only [ha]
  norm_cast at hb'
  rw [abs_lt] at hb'
  rw [show b = 0 by omega, Int.cast_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_right (by positivity)

variable {S X Y : Type}

private theorem orthogonal [Fintype X] {I : Type}
    (s : Finset I) (t f : X → ℚ) (w : I → X → ℚ)
    {a b d k : ℕ}
    (hc : Fintype.card X ≤ 2 ^ d)
    (hf : ∀ x, Sm a (f x)) (ht : ∀ x, Sm b (t x))
    (hk : a+b+d+2+d+a ≤ k)
    (he : ∀ x, Error k (t x - ∑ i ∈ s, w i x))
    (hw : ∀ i ∈ s, ∑ x, f x * w i x = 0) :
    ∑ x, f x * t x = 0 := by
  apply small_err (k := a+b+d)
  · exact OAI.NumberTheory.RankCircuits.Modular.Small.sum (fun x _ => (hf x).mul (ht x)) (by simpa)
  · have z : ∑ x, f x * (t x - ∑ i ∈ s, w i x) = ∑ x, f x * t x := by
      simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun x i => f x * w i x), Finset.sum_eq_zero hw, sub_zero]
    rw [← z]
    exact Error.sum (fun x => Error.mul_left (hf x) ((he x).mono hk)) hc

/-- Dual test tickets for scalar multiples of a slot. -/
private theorem tickets [Fintype X] {I : Type} [Fintype I]
    (L : Layout S X) (t : X → ℚ) (w : I → X → ℚ)
    {a b d k r : ℕ} (T : Train r k t w)
    (hc : Fintype.card X ≤ 2 ^ d) (ht : ∀ x, Sm b (t x))
    (hk : a+b+d+2+d+a ≤ k)
    {q : ℕ} (hq : 0 < q) (A : Alpha ℚ S)
    (ha : ∀ i, (q,(Raw.of L (w i)).obj) ∈ A)
    (c : ℚ) {n : ℕ} (hn : 0 < n)
    {p cost : ℝ} (hp : p ≤ ((a*n : ℕ) : ℝ)) (hcost : ((r*n : ℕ) : ℝ) ≤ cost) :
    DualBound (Words A (q*n)) p cost ((Raw.of L (fun x => t x * c)).obj ^ n) := by
  rw [← Raw.power_obj]
  refine Tests.ticket (L := L.pow n) (t := tpow (fun x => t x * c) n)
    (Tests.of_family (T.use n) (message w) ?_ ?_ ?_)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two hcost)
    rw [Real.rpow_natCast]; exact_mod_cast T.card n
  · intro u _
    exact ⟨Fin n, inferInstance, fun _ => q, fun i => (Raw.of L (w (u i))).obj, fun _ => hq,
      fun i => ha _, by simp [mul_comm], (Raw.pi_obj (fun i => Raw.of L (w (u i)))).symm⟩
  · intro f hf hw
    have g : ∑ x, f x * tpow t n x = 0 := by
      refine orthogonal _ _ _ _ (d := d*n) ?_ (fun x => tiny_small hp (hf x))
        (OAI.NumberTheory.RankCircuits.Modular.Small.pow_entries ht)
        ?_ (T.error n) hw
      · rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
        exact Nat.pow_le_pow_left hc n
      · refine le_trans ?_ (Nat.mul_le_mul_right n hk)
        simp only [add_mul]; omega
    simp only [tpow_apply, Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
    simp only [tpow_apply] at g
    rw [g, zero_mul]

private theorem scalar_pow {t : X → ℚ} (c : ℚ) (n : ℕ) :
    tpow (fun x => t x * c) n = fun x => tpow t n x * c ^ n := by
  funext x
  simp [Finset.prod_mul_distrib]

variable {L : Layout S X} {M : Layout S Y}

private theorem buy_scaled [Fintype S] [Fintype X] [Fintype Y]
    {t : X → ℤ} {u : Y → ℤ}
    (h : Comparison L (fun x => (t x : ℚ)) M (fun y => (u y : ℚ)))
    (scale : ℚ) (y : Obj ℚ S)
    (hy : y.Res (Raw.of M (fun i => (u i : ℚ))).obj)
    (hu : (fun i => (u i : ℚ)) ≠ 0) :
    AsymptoticSpan (Raw.of L (fun i => (t i : ℚ) * scale)).obj {y} := by
  have hu' : (Raw.of M (fun i => (u i : ℚ))).obj ≠ 0 := Raw.obj_ne.mpr hu
  refine splice _ _ ⟨y,rfl,hy.ne hu'⟩ ?_
  intro c _ ε he
  obtain ⟨a,ha⟩ := exists_nat_gt c
  obtain ⟨rate,hr⟩ := exists_nat_gt (1 / ε)
  obtain ⟨b,hb⟩ := OAI.NumberTheory.RankCircuits.Modular.Small.exists_forall
    (f := fun x => (t x : ℚ)) (fun _ => ⟨_,rfl⟩)
  let d := Fintype.card X
  obtain ⟨q,hq,T,hT⟩ :=
    ((eventually_gt_atTop 0).and (punch h (a+b+d+2+d+a) rate)).exists
  have huq : tpow (fun i => (u i : ℚ)) q ≠ 0 := by
    have : ((Raw.of M (fun i => (u i : ℚ))).power q).obj ≠ 0 := by
      rw [Raw.power_obj]; exact pow_ne_zero _ hu'
    exact Raw.obj_ne.mp this
  refine ⟨q, hq, Set.range (fun i => (q,(Raw.of (L.pow q) (T.w i)).obj)),
    Set.finite_range _, ?_, ?_⟩
  · rintro m z ⟨i,hiz⟩ -
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hiz
    rw [Set.singleton_pow]
    refine AsymptoticSpan.res ⟨_,rfl,(hy.pow q).trans ?_⟩
    rw [← Raw.power_obj]
    change (M.pow q).Res (tpow (fun i => (u i : ℚ)) q) _ _
    rw [← cast_tpow u]
    exact (T.valid i).res (by rwa [cast_tpow])
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [pow_mul, ← Raw.power_obj]
    change DualBound _ _ _ ((Raw.of (L.pow q) (tpow (fun i => (t i : ℚ) * scale) q)).obj ^ n)
    rw [scalar_pow]
    refine tickets _ _ _ T.train (d := d*q) (a := a*q) (card_words X q)
      (OAI.NumberTheory.RankCircuits.Modular.Small.pow_entries hb) ?_ hq _ ?_ _ hn ?_ ?_
    · simp only [add_mul]; omega
    · exact fun i => ⟨i,rfl⟩
    · push_cast
      rw [← mul_assoc]
      gcongr
    · have hh : (T.bits : ℝ) ≤ ε * q :=
        calc
          _ ≤ rate * ε * T.bits := le_mul_of_one_le_left (by positivity)
            ((div_lt_iff₀ he).mp hr).le
          _ = ε * (rate * T.bits) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hT) he.le
      push_cast
      rw [← mul_assoc ε]
      exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem buy_comparison [Finite S] [Nonempty S] [Finite X] [Finite Y]
    {t : X → ℚ} {u : Y → ℚ} (h : Comparison L t M u) :
    AsymptoticSpan (Raw.of L t).obj {(Raw.of M u).obj} := by
  by_cases ht : t = 0
  · have e : (Raw.of L t).obj = 0 := Raw.obj_zero.mpr ht
    rw [e]; exact AsymptoticSpan.zero _
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite S
  obtain ⟨a,ha,g⟩ := Whole.clear t
  obtain ⟨b,hb,f⟩ := Whole.clear u
  choose T e using g
  choose U k using f
  have g' := (Comparison.scalar L t (a:ℚ)).trans
    (h.trans (Comparison.unscale M u (d := b) (by positivity)))
  rw [funext e, funext k] at g'
  have hu' : (fun y => (U y : ℚ)) ≠ 0 := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp (h.ne_zero ht)
    rw [← funext k]
    exact Function.ne_iff.mpr ⟨y, mul_ne_zero hy (by positivity)⟩
  have eq : t = fun i => (T i : ℚ) * (a:ℚ)⁻¹ := by
    funext i; rw [← e, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  rw [eq]
  refine buy_scaled g' _ _ ?_ hu'
  rw [← funext k]
  exact Layout.res_mul _ (M.pure_const _)

end OAI.NumberTheory.EllipticRank.Star
