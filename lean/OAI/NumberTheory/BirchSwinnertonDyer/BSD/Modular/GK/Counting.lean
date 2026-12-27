module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Digits

/-!
# Counting lemma

Bound the number of independent rows when q-series lie simultaneously in

* a modular-form-like realization (`Seen`) at every complex conjugate,
* the fixed field of a fixed finite-index Galois subgroup,
* integral series at finite places away from p,
* series with very mild growth of p denominators (`Small`).

We use auxiliary polynomials/pigeonhole over a compact ball and then
the archimedean leading-coefficient estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups


structure Small (S : Scope) (p : Nat.Primes) (N : ℕ) (F : ℂ⸨X⸩) : Prop where
  nonneg : 0 ≤ F.orderTop
  fixed : ∀ σ ∈ S.grp, coeffMap σ F = F
  finite (q) : q ≠ p → ∀ (σ : CA) (i : ℕ), ‖atPlace q (σ (F.coeff i))‖ ≤ 1
  wild (σ : CA) (i : ℕ) :
    ‖atPlace p (σ (F.coeff i))‖ ≤ exp ((i * (scale N : ℝ)⁻¹)/2)

variable {S : Scope} {p : Nat.Primes} {M N k : ℕ} {F G : ℂ⸨X⸩}

namespace Small
open HahnSeries

lemma const (h : Small S p N F) (i : ℤ) : S.Const (F.coeff i) := by
  intro σ g
  rw [← coeffMap_coeff, h.fixed σ g]


lemma zero : Small S p N 0 where
  nonneg := by simp
  fixed := by simp
  finite := by simp
  wild _ _ := by simp [(exp_pos _).le]

lemma add (h : Small S p N F) (g : Small S p N G) :
    Small S p N (F+G) where
  nonneg := (le_min h.nonneg g.nonneg).trans (min_orderTop_le_orderTop_add ..)
  fixed σ e := by rw [map_add, h.fixed σ e, g.fixed σ e]
  finite q e σ i := by
    rw [coeff_add,map_add,map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (h.finite q e σ i) (g.finite q e σ i))
  wild σ i := by
    rw [coeff_add,map_add,map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le (h.wild σ i) (g.wild σ i))

lemma neg (h : Small S p N F) : Small S p N (-F) where
  nonneg := by simpa using h.nonneg
  fixed σ e := by rw [map_neg,h.fixed σ e]
  finite q e σ i := by simpa using h.finite q e σ i
  wild σ i := by simpa using h.wild σ i

def group (S : Scope) (p : Nat.Primes) (N : ℕ) : AddSubgroup ℂ⸨X⸩ where
  carrier := {F | Small S p N F}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

end Small

private lemma two_size (p : Nat.Primes) (r : ℕ) :
    exp ((r:ℝ)/2) ≤ (p.val:ℝ)^r := by
  rw [div_eq_mul_inv,exp_nat_mul]
  gcongr
  have : exp (2:ℝ)⁻¹ ≤ 2 := by
    have l : (1:ℝ)/2 ≤ exp (-(2:ℝ)⁻¹) := by
      linarith [add_one_le_exp (-(2:ℝ)⁻¹)]
    rwa [exp_neg, ← one_div, one_div_le_one_div (by norm_num) (exp_pos _)] at l
  exact this.trans (by exact_mod_cast p.2.two_le)

open HahnSeries in
private lemma separated (hmn : M ≤ N) (hn : 10 ≤ N)
    (hs : 100 ≤ (scale N : ℝ)) (hk : 0 < k) (h : Small S p N F)
    {r : ℕ} (er : r = k * (scale N)^3)
    (seen : ∀ σ : CA, Seen M N (24*k) (coeffMap σ F)
      (exp (16*k*scale N)))
    (low : ∀ (σ : CA) (i : ℕ), i < r →
      ‖atPlace p (σ (F.coeff i))‖ ≤ ((p.val:ℝ)^r)⁻¹) : F = 0 := by
  by_contra nz
  let X : ℝ := scale N
  have xp : 0 < X := by unfold X; linarith
  obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (zero_le_orderTop_iff.mp h.nonneg)
  have na : F.coeff d ≠ 0 := by rw [← hd,← leadingCoeff_eq]; exact leadingCoeff_ne_zero.mpr nz
  have ha (σ : CA) : ‖σ (F.coeff d)‖ ≤ exp (40*k*X - d*X⁻¹) := by
    have ed : (coeffMap σ F).order = d := by
      rw [← hd,← WithTop.coe_eq_coe,
        order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr nz),
        order_eq_orderTop_of_ne_zero nz,coeffMap_order]
    have b := (seen σ).leading hmn hn ed
    rw [leadingCoeff_eq,ed,coeffMap_coeff] at b
    push_cast at b
    refine b.trans ?_
    unfold X
    exact le_of_eq (congrArg exp (by ring))
  have hc := fun q e σ => h.finite q e σ d
  have er' : (r:ℝ) = k * X^3 := by unfold X; rw [er]; push_cast; rfl
  have rbig : 40*k*X < ((r:ℝ)*X⁻¹)/2 := by
    rw [er']
    calc
      _ < (X/2) * k*X := by
        gcongr
        linarith only [show (100:ℝ) ≤ X from hs]
      _ = _ := by field_simp
  by_cases l : d < r
  · have hb (σ : CA) : ‖atPlace p (σ (F.coeff d))‖ ≤ exp (-((r:ℝ)/2)) :=
      (low σ d l).trans (by
        rw [exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) (two_size p r))
    have b := Scope.product na (h.const _) ha hb hc
    rw [← exp_add, one_le_exp_iff] at b
    have hr : (r:ℝ)*X⁻¹ ≤ r := mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by unfold X; linarith))
    linarith only [b,rbig,hr,show 0 ≤ (d:ℝ)*X⁻¹ by positivity]
  · have hb (σ : CA) : ‖atPlace p (σ (F.coeff d))‖ ≤ exp (((d:ℝ)*X⁻¹)/2) :=
      h.wild σ d
    have b := Scope.product na (h.const _) ha hb hc
    rw [← exp_add, one_le_exp_iff] at b
    have hr : (r:ℝ)*X⁻¹ ≤ d*X⁻¹ := by gcongr; omega
    linarith only [b,rbig,hr]

private lemma Seen.neg {w : ℕ} {C : ℝ} (h : Seen M N w F C) : Seen M N w (-F) C := by
  exact (neg_one_mul F) ▸ (by simpa using (Seen.intCast h.pos (-1)).mul h : Seen M N w (-1*F) C)

lemma counting (S : Scope) (p : Nat.Primes) (M : ℕ) :
    ∀ᶠ N in atTop,
    ∀ {k : ℕ}, 0 < k → ∀ (ι : Type) (f : ι → ℂ⸨X⸩),
      Function.Injective f →
      (∀ i, Small S p N (f i)) →
      (∀ i σ, Seen M N (24*k) (coeffMap σ (f i)) (exp (15*k*scale N))) →
      Nat.card ι ≤ 2 ^ (k^2 * (scale N)^7) := by
  obtain ⟨D,d,cd⟩ := S.codes p
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 10,
    scale_real.eventually (eventually_ge_atTop 100),
    scale_top.eventually (eventually_ge_atTop (Nat.card D * 2 * Nat.card S.Index))] with
    N hmn hn hs hsize
  intro k hk ι f hf sm seen
  let r := k * (scale N)^3
  obtain ⟨code, c⟩ := cd r
  let encode (i : ι) (σ : S.Index) (n : Fin r) := code
    (atPlace p (σ.out ((f i).coeff n.val)))

  have np : 1 ≤ (scale N : ℝ) := by linarith
  have bnd (i : ι) (σ : CA) (n : ℕ) (hn : n < r) :
      ‖atPlace p (σ ((f i).coeff n))‖ ≤ (p.val : ℝ)^r := by
    have u : (n:ℝ)*(scale N : ℝ)⁻¹ ≤ r :=
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ np)).trans
        (by exact_mod_cast hn.le)
    refine ((sm i).wild σ n).trans (.trans ?_ (two_size p r))
    exact exp_le_exp.mpr (by linarith)
  have inj : Function.Injective encode := by
    intro i j h
    apply hf
    rw [← sub_eq_zero,sub_eq_add_neg]
    refine separated hmn hn hs hk ((sm i).add (sm j).neg) (r := r) rfl ?_ ?_
    · intro σ
      rw [map_add,map_neg]
      refine ((seen i σ).add (seen j σ).neg).mono ?_
      rw [show 16*(k:ℝ)*scale N = 15*k*scale N + k*scale N by ring,
        exp_add, ← mul_two]
      have one : 1 ≤ (k:ℝ) := by exact_mod_cast hk
      gcongr
      nlinarith [add_one_le_exp (k*(scale N : ℝ))]
    · intro σ n nh
      obtain ⟨a,τ,g,rfl⟩ := S.mod σ
      rw [HahnSeries.coeff_add,HahnSeries.coeff_neg,map_add,map_neg,map_add,map_neg,
        ← sub_eq_add_neg]
      change ‖atPlace p (a.out (τ _)) - atPlace p (a.out (τ _))‖ ≤ _
      rw [(sm i).const _ _ g, (sm j).const _ _ g]
      exact c _ _ (((sm i).const _).conj _ |>.here p) (((sm j).const _).conj _ |>.here p)
        (bnd _ _ _ nh) (bnd _ _ _ nh) (congrFun (congrFun h a) ⟨n,nh⟩)
  refine (Nat.card_le_card_of_injective _ inj).trans ?_
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_mul, ← pow_mul]
  calc
    _ ≤ (2 ^ Nat.card D) ^ (2*r*(r*Nat.card S.Index)) := by
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (k^2 * scale N ^ 6 * (Nat.card D * 2 * Nat.card S.Index)) := by
      rw [← pow_mul]
      congr 1
      unfold r
      ring
    _ ≤ 2 ^ (k^2 * scale N ^ 6 * scale N) := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_succ]

/-- Integral independence. -/
def Free {ι : Type} [Fintype ι] (f : ι → ℂ⸨X⸩) :=
  ∀ c : ι → ℤ, ∑ i, (c i:ℂ⸨X⸩) * f i = 0 → ∀ i, c i = 0

lemma Free.inj {ι : Type} [Fintype ι] {f : ι → ℂ⸨X⸩} (h : Free f) (n : ℕ) :
    Function.Injective (fun c : ι → Fin n =>
      ∑ i, ((c i).val : ℂ⸨X⸩) * f i) := by
  intro a b e
  have hh := h (fun i => (a i).val - ((b i).val:ℤ)) (by
    simpa [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using e)
  exact funext fun i => Fin.ext (by simpa [sub_eq_zero] using hh i)

private lemma costs {ι : Type} [Fintype ι] (f : ι → ℂ⸨X⸩)
    (hm : 0 < M) (hs : 1 ≤ (scale N : ℝ))
    (bd : ∀ i σ, Seen M N (24*k) (coeffMap σ (f i)) (exp (10*k*scale N)))
    (sz : (Fintype.card ι : ℝ) ≤ exp k)
    (c : ι → Fin (2^k)) (σ : CA) :
    Seen M N (24*k) (coeffMap σ (∑ i, ((c i).val:ℂ⸨X⸩) * f i))
      (exp (15*k*scale N)) := by
  rw [map_sum]
  have t (i : ι) :
      Seen M N (24*k) (coeffMap σ (((c i).val:ℂ⸨X⸩) * f i))
        (exp k * exp (10*k*scale N)) := by
    rw [map_mul,map_natCast]
    have low : ((c i).val : ℝ) ≤ exp k :=
      calc
        _ ≤ (2:ℝ)^k := by exact_mod_cast (c i).isLt.le
        _ ≤ _ := by
          rw [show exp (k:ℝ) = (exp 1)^k by rw [← exp_nat_mul,mul_one]]
          gcongr
          linarith [add_one_le_exp 1]
    have m : Seen M N 0 ((c i).val : ℂ⸨X⸩) (exp k) :=
      (show Seen M N 0 ((c i).val : ℂ⸨X⸩) ((c i).val) by
        simpa using (Seen.intCast (N:=N) hm (c i).val)).mono low
    simpa only [zero_add] using m.mul (bd i σ)
  refine (Seen.sum hm t Finset.univ).mono ?_
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right sz (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  nlinarith

/-- If for arbitrarily large weights 24k we can generate `k` independent
rows for each of our classes, this bounds the number of classes. -/
lemma rank_bound (S : Scope) (p : Nat.Primes) (M : ℕ) (hm : 0 < M) :
    ∀ᶠ N in atTop,
      ∀ (ι : Type) [Fintype ι],
        (∃ᶠ k in atTop, ∃ f : ι × Fin k → ℂ⸨X⸩,
          Free f ∧ (∀ i, Small S p N (f i)) ∧
          (∀ i σ, Seen M N (24*k) (coeffMap σ (f i)) (exp (10*k*scale N)))) →
        Nat.card ι ≤ (scale N)^7 := by
  filter_upwards [counting S p M, scale_real.eventually (eventually_ge_atTop 1)] with N hn hs
  intro ι _ h
  have slow : Tendsto (fun k : ℕ => Fintype.card ι * ((k:ℝ) * exp (-(k:ℝ)))) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        tendsto_natCast_atTop_atTop).const_mul (Fintype.card ι : ℝ))
  obtain ⟨k,⟨f,fr,sm,seen⟩,ks,kp⟩ := (h.and_eventually
    ((slow.eventually (ge_mem_nhds zero_lt_one)).and (eventually_gt_atTop 0))).exists
  change (Fintype.card ι : ℝ) * (_ * _) ≤ _ at ks
  rw [← mul_assoc, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at ks
  have t := hn kp _ _ (fr.inj (2^k)) (fun c => ?_)
    (costs f hm hs seen (by simpa using ks))
  · rw [Nat.card_fun,Nat.card_fin,Nat.card_prod,Nat.card_fin, ← pow_mul,
      pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))] at t
    apply (mul_le_mul_iff_right₀ (pow_pos kp 2)).mp
    simpa [pow_two, mul_assoc,mul_left_comm,mul_comm] using t
  · change (∑ i, ((c i).val:ℂ⸨X⸩) * f i) ∈ Small.group S p N
    refine (Small.group ..).sum_mem (fun i _ => ?_)
    rw [← nsmul_eq_mul]
    exact (Small.group ..).nsmul_mem (sm i) _

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
