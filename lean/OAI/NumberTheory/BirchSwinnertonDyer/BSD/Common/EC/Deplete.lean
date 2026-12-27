module
import Mathlib.NumberTheory.PrimesCongruentOne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Turn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset

/-!
# Depleted primitive and cusp values

* `weft`: primitive of depleted form `carded`. `fringe`: cusp values.
* `fringe_hecke`, `fringe_deplete`: Hecke identities.
* `bob_periods`: torsion periods of some depleted primitive imply
  uniformly torsion cusp values without depletion.
  * First get torsion cusp values depleted, by a Hecke identity
    (choosing an auxiliary split prime).
  * Un-deplete a prime at a time. On the finite set of cusp values
    of bounded denominator, a quadratic energy cannot grow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter Modular Modular.Auto UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Topology MatrixGroups OnePoint
open Nat (Primes)

variable (E : EC ℚ)

def bit (p : Primes) : ℤ := if p.val ∣ E.conductor then 0 else 1

lemma detCoeff_bit (p : Primes) : E.detCoeff p = E.bit p * p.val := by
  rw [detCoeff_eq, bit]; split <;> simp

def comb (d n : ℕ) := if n.Coprime d then E.an n else 0

lemma comb_mul {d : ℕ} {p : Primes} (hp : ¬ p.val ∣ d) (n : ℕ) :
    E.comb d (p.val*n) = E.ap p * E.comb d n -
      E.bit p * (p.val * if p.val ∣ n then E.comb d (n/p.val) else 0) := by
  have h := p.prop.coprime_iff_not_dvd.mpr hp
  unfold comb
  simp only [Nat.coprime_mul_iff_left, and_iff_right h, an_mul, detCoeff_bit]
  by_cases hn : p.val ∣ n
  · have e : (n/p.val).Coprime d ↔ n.Coprime d :=
      calc
        _ ↔ (p.val * (n/p.val)).Coprime d := by rw [Nat.coprime_mul_iff_left, and_iff_right h]
        _ ↔ _ := by rw [Nat.mul_div_cancel' hn]
    simp only [_root_.ite_eq_left hn, e]; split <;> ring
  · simp only [_root_.ite_eq_right hn]; split <;> simp

def carded (d : ℕ) : ℍ → ℂ :=
  qsum 1 fun n => E.comb d n

def fringe (d : ℕ) (u : OnePoint ℚ) : ℂ := edge ∞ u (E.carded d)

def weft (d : ℕ) : ℍ → ℂ :=
  qsum 1 fun n => E.comb d n / (n:ℂ)

lemma fringe_one (u) : E.fringe 1 u = E.bob u := by
  simp [fringe, bob, carded, comb, form]

variable (d : ℕ) [NeZero d]

private lemma carded_spec : QSeries 1 (E.carded d) (fun n => E.comb d n) ∧
    ∃ M, M ≠ 0 ∧ IsCuspForm (Gamma M) 2 (E.carded d) := by
  let χ : DirichletCharacter ℂ d := 1
  have hs : QSeries 1 (E.wash χ) (fun n => E.comb d n) := by
    convert E.qSeries_wash χ using 1
    funext n
    rw [comb]
    split_ifs with h
    · rw [show χ n = 1 from MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr h), one_mul]
    · rw [χ.map_nonunit ((ZMod.isUnit_iff_coprime n d).not.mpr h)]
      simp
  have e : E.carded d = E.wash χ := funext fun z => (hs z).tsum_eq
  rw [e]
  exact ⟨hs,E.cusp_wash χ⟩

lemma qSeries_carded : QSeries 1 (E.carded d) (fun n => E.comb d n) :=
  (E.carded_spec d).1

lemma cusp_carded : ∃ M, M ≠ 0 ∧ IsCuspForm (Gamma M) 2 (E.carded d) :=
  (E.carded_spec d).2

private lemma weft_spec :
    IsPrimitive (E.carded d) (E.weft d) ∧
    QSeries 1 (E.weft d) (fun n => E.comb d n / (n:ℂ)) := by
  obtain ⟨_,_,hc⟩ := E.cusp_carded d
  obtain ⟨F,hF,hq⟩ := (E.qSeries_carded d).primitive_one hc
  have e : E.weft d = F := funext fun z => (hq z).tsum_eq
  rw [e]
  exact ⟨hF,hq⟩

lemma primitive_weft : IsPrimitive (E.carded d) (E.weft d) :=
  (E.weft_spec d).1

lemma qSeries_weft : QSeries 1 (E.weft d) (fun n => E.comb d n / (n:ℂ)) :=
  (E.weft_spec d).2

lemma fringe_infty : E.fringe d ∞ = 0 := by
  obtain ⟨M,hM,h⟩ := E.cusp_carded d
  have : NeZero M := ⟨hM⟩
  exact h.edge_self ∞

lemma tendsto_fringe (u : OnePoint ℚ) :
    Tendsto (E.weft d) (cuspFilter u) (𝓝 (E.fringe d u)) := by
  obtain ⟨M,hM,h⟩ := E.cusp_carded d
  have : NeZero M := ⟨hM⟩
  obtain ⟨c,hc⟩ := (E.primitive_weft d).limit h u
  have hz : Tendsto (E.weft d) (cuspFilter ∞) (𝓝 0) := by
    simpa using (E.qSeries_weft d).limit one_pos
  rwa [fringe, (E.primitive_weft d).edge_eq hz hc, sub_zero]

lemma fringe_upper (k : ℤ) (u : OnePoint ℚ) :
    E.fringe d (GQ.upper k • u) = E.fringe d u := by
  refine tendsto_nhds_unique
    ((E.tendsto_fringe d _).comp (tendsto_cuspFilter _ u) |>.congr fun z => ?_)
    (E.tendsto_fringe d u)
  simpa [GQ.smul_upper] using ((E.qSeries_weft d).period one_ne_zero).int_mul k z

lemma fringe_period (k : ℤ) (x : ℚ) :
    E.fringe d ((x+k:ℚ) : OnePoint ℚ) = E.fringe d x := by
  simpa [GQ.smul_coe] using E.fringe_upper d k x

lemma weft_gamma {M} (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    {g : SL(2, ℤ)} (hg : g ∈ Gamma M) (z : ℍ) :
    E.weft d (g • z) = E.weft d z + E.fringe d (GQ.int g • ∞) := by
  have h := (E.primitive_weft d).comp (GQ.int g)
  rw [GQ.slash_int, hc.invariant g hg] at h
  have e := h.sub_const_limit (E.primitive_weft d)
    ((E.tendsto_fringe d _).comp (tendsto_cuspFilter (GQ.int g) ∞)) (E.tendsto_fringe d ∞) z
  rw [fringe_infty, sub_zero, GQ.real_int] at e
  exact sub_eq_iff_eq_add'.mp e

lemma fringe_gamma {M} (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    {g : SL(2, ℤ)} (hg : g ∈ Gamma M) (u : OnePoint ℚ) :
    E.fringe d (GQ.int g • u) = E.fringe d u + E.fringe d (GQ.int g • ∞) := by
  have h := (E.tendsto_fringe d _).comp (tendsto_cuspFilter (GQ.int g) u)
  rw [GQ.real_int] at h
  exact tendsto_nhds_unique (h.congr (E.weft_gamma d hc hg))
    ((E.tendsto_fringe d u).add tendsto_const_nhds)

open Hecke
variable (p : Primes)

lemma carded_hecke (hp : ¬ p.val ∣ d) :
    U p (E.carded d) = (E.ap p : ℂ) • E.carded d -
      (E.bit p : ℂ) • V p (E.carded d) := by
  have h := E.qSeries_carded d
  refine (h.heckeU p).ext ?_
  convert (h.smul (E.ap p)).sub ((h.heckeV p).smul (E.bit p)) using 1
  funext n
  simp [comb_mul _ hp, apply_ite Int.cast]

lemma carded_deplete :
    (p.val : ℂ) • E.carded (p.val*d) =
      (p.val : ℂ) • E.carded d - V p (U p (E.carded d)) := by
  have h := E.qSeries_carded d
  refine ((E.qSeries_carded (p.val*d)).smul (p.val : ℂ)).ext ?_
  convert (h.smul (p.val : ℂ)).sub ((h.heckeU p).heckeV p) using 1
  funext n
  have e : n.Coprime (p.val*d) ↔ ¬ p.val ∣ n ∧ n.Coprime d := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, p.prop.coprime_iff_not_dvd]
  simp only [comb, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hn : p.val ∣ n
  · simp [hn, Nat.mul_div_cancel' hn]
  · simp [hn]

omit [NeZero d] in
lemma fringe_no_change (hp : p.val ∣ d) :
    E.fringe (p.val*d) = E.fringe d := by
  have e (n : ℕ) : n.Coprime (p.val*d) ↔ n.Coprime d := by
    rw [Nat.coprime_mul_iff_right, and_iff_right_iff_imp]
    exact fun h => h.of_dvd_right hp
  funext u
  simp [fringe, carded, comb, e]

lemma fringe_deplete (hp : ¬ p.val ∣ d) (x : ℚ) :
    (p.val : ℂ) • E.fringe (p.val*d) x = (p.val : ℂ) • E.fringe d x -
      ((E.ap p : ℂ) • E.fringe d (p.val*x : ℚ) -
        (E.bit p : ℂ) • E.fringe d (p.val*(p.val*x) : ℚ)) := by
  obtain ⟨M,hM,hc⟩ := E.cusp_carded d
  have : NeZero M := ⟨hM⟩
  unfold fringe
  rw [← map_smul, carded_deplete, carded_hecke _ _ _ hp]
  simp only [map_sub, map_smul]
  rw [V_apply, V_apply, ← SlashAction.slash_mul, hc.edge_slash, hc.edge_slash, mul_smul,
    mul_smul]
  have e (y : ℚ) : vMat p • (y : OnePoint ℚ) = (p.val*y : ℚ) := by simp [GQ.smul_coe]
  have i : vMat p • (∞ : OnePoint ℚ) = ∞ := by simp [GQ.smul_infty]
  rw [i,i,e,e]

private lemma rep_infty (i : Idx p) :
    Delta.rat (rep i) • (∞ : OnePoint ℚ) = ∞ := by
  cases i <;> simp [GQ.smul_infty]

lemma fringe_hecke (hp : ¬ p.val ∣ d) (hq : ¬ p.val ∣ E.conductor)
    (u : OnePoint ℚ) :
    (E.ap p : ℂ) • E.fringe d u =
      ∑ i : Idx p, E.fringe d (Delta.rat (rep i) • u) := by
  obtain ⟨M,hM,hc⟩ := E.cusp_carded d
  have : NeZero M := ⟨hM⟩
  have h : (E.ap p : ℂ) • E.carded d = T p (E.carded d) := by
    rw [T_apply, carded_hecke _ _ _ hp, bit, _root_.ite_eq_right hq]
    simp
  simp only [fringe]
  rw [← map_smul, h, T_sum, map_sum]
  simp only [hc.edge_slash, rep_infty]

private def red (M : ℕ) := (Int.castRingHom (ZMod M)).mapMatrix (m := Fin 2)
private def tau (k : ℤ) : SL(2,ℤ) :=
  ⟨!![1,k;0,1], by simp [Matrix.det_fin_two]⟩

private lemma tau_int (k : ℤ) : GQ.int (tau k) = GQ.upper k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tau]

variable {M : ℕ}

private lemma red_rep (hm : (p.val : ZMod M) = 1) (i : Idx p) :
    ∃ k : ℤ, red M (rep i).1 = red M (tau k).1 := by
  cases i with
  | none =>
    use 0; ext a b
    fin_cases a <;> fin_cases b <;> simp [red, rep, tau, hm]
  | some b =>
    use b.val; ext a c
    fin_cases a <;> fin_cases c <;> simp [red, rep, tau, hm]

private lemma rep_orbit (hm : (p.val : ZMod M) = 1) (i : Idx p)
    (u : OnePoint ℚ) :
    ∃ g ∈ Gamma M, ∃ t : ℤ,
      Delta.rat (rep i) • u = GQ.int g • (GQ.upper t • u) := by
  obtain ⟨γ,rfl⟩ := GQ.exists_int u
  obtain ⟨j,δ,e⟩ := exists_rep (Delta.right (rep i) γ)
  obtain ⟨t,ht⟩ := red_rep p hm i
  obtain ⟨k,hk⟩ := red_rep p hm j
  let g := δ * tau k * (tau t * γ)⁻¹
  refine ⟨g, ?_, t, ?_⟩
  · have h := congrArg (fun A => red M A.1) e
    simp only [Delta.val_right, Delta.val_smul, map_mul, ht, hk] at h
    rw [Gamma_mem', map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    exact Subtype.ext h.symm
  · rw [←mul_smul, ←Delta.rat_right, e, Delta.rat_smul, mul_smul, rep_infty]
    rw [←tau_int, ←mul_smul (GQ.int (tau t)), ←mul_smul, ←map_mul, ←map_mul,
      show g * (tau t * γ) = δ * tau k from inv_mul_cancel_right _ _, map_mul, mul_smul,
      tau_int]
    simp [GQ.smul_infty]

lemma fringe_from_periods [NeZero M]
    (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    (L : ℂ →ₗ[ℚ] ℚ)
    (h : ∀ g ∈ Gamma M, L (E.fringe d (GQ.int g • ∞)) = 0)
    (u : OnePoint ℚ) :
    L (E.fringe d u) = 0 := by
  obtain ⟨q,hq,lt,e⟩ := Nat.exists_prime_gt_modEq_one (max d E.conductor) (NeZero.ne M)
  obtain ⟨p,rfl⟩ : ∃ p : Primes, p.val = q := ⟨⟨q,hq⟩, rfl⟩
  have hp : (p.val : ZMod M) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr e
  have same (i : Idx p) :
      L (E.fringe d (Delta.rat (rep i) • u)) = L (E.fringe d u) := by
    obtain ⟨g,hg,t,he⟩ := rep_orbit p hp i u
    rw [he, E.fringe_gamma d hc hg, fringe_upper, map_add, h _ hg, add_zero]
  have f := congrArg L (E.fringe_hecke d p
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos d) (max_lt_iff.mp lt).1)
    (Nat.not_dvd_of_pos_of_lt E.conductor_pos (max_lt_iff.mp lt).2) u)
  rw [Int.cast_smul_eq_zsmul, map_zsmul, map_sum] at f
  simp [same, Idx, ZMod.card] at f
  by_contra hn
  have : E.ap p = p.val + 1 := by exact_mod_cast f.resolve_right hn
  have b := E.ap_sq_lt p
  rw [this] at b
  nlinarith only [b, sq_nonneg ((p.val:ℤ)-1)]

/-! ### Un-depletion -/

private lemma energy_max (p : Primes) (x e : ℚ → ℚ)
    (peri : ∀ t (k : ℤ), e (t+k) = e t)
    (pos : ∀ t, x t ≠ 0 → 0 < e t)
    (step : ∀ t, 0 < e t → e t < e (p.val*t)) (u : ℚ) : x u = 0 := by
  let D := u.den
  have hD : 0 < (D:ℤ) := by exact_mod_cast u.den_pos
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.Ico (0:ℤ) D) (fun n => e (n/D))
    (Finset.nonempty_Ico.mpr hD)
  have bound (n : ℤ) : e (n/D) ≤ e (m/D) := by
    have h := hm (n%D) (Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ hD.ne', Int.emod_lt_of_pos _ hD⟩)
    nth_rw 1 [← Int.emod_add_mul_ediv n D, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      add_div, mul_div_cancel_left₀ _ (by exact_mod_cast hD.ne'), peri]
    exact h
  by_contra hn
  have hp : 0 < e (m/D) :=
    lt_of_lt_of_le (by simpa [D, Rat.num_div_den] using pos u hn) (bound u.num)
  refine (step _ hp).not_ge ?_
  simpa [mul_div_assoc] using bound (p.val*m)


private lemma energy (x : ℚ → ℚ) (peri : ∀ t (k : ℤ), x (t+k) = x t)
    (recurr : ∀ t, p.val*x t =
      E.ap p*x (p.val*t) - E.bit p*x (p.val*(p.val*t)))
    (u : ℚ) : x u = 0 := by
  have hp : 1 < (p.val:ℚ) := by exact_mod_cast p.prop.one_lt
  by_cases hc : p.val ∣ E.conductor
  · simp only [bit, _root_.ite_eq_left hc, Int.cast_zero, zero_mul, sub_zero] at recurr
    apply energy_max p x (fun t => |x t|) (by simp [peri]) (fun _ => abs_pos.mpr) _ u
    intro t ht
    calc
      _ < p.val * |x t| := lt_mul_of_one_lt_left ht hp
      _ = |(E.ap p:ℚ)| * |x (p.val*t)| := by
        rw [← abs_mul, ← recurr, abs_mul, abs_of_pos (one_pos.trans hp)]
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (by
        rcases E.ap_bad hc with h|h|h <;> simp [h])
  simp only [bit, _root_.ite_eq_right hc, Int.cast_one, one_mul] at recurr
  have b : (E.ap p:ℚ)^2 < 4*p.val := by exact_mod_cast E.ap_sq_lt p
  let e (t) := p.val*x t^2 - E.ap p*x t*x (p.val*t) + x (p.val*t)^2
  refine energy_max p x e ?_ ?_ ?_ u
  · intro t k
    dsimp [e]
    rw [peri, mul_add, show (p.val:ℚ)*k = ((p.val*k:ℤ):ℚ) by simp, peri]
  · intro t ht
    dsimp [e]
    linarith only [sq_nonneg (E.ap p*x t - 2*x (p.val*t)),
      mul_lt_mul_of_pos_right b (sq_pos_of_ne_zero ht)]
  · intro t ht
    have : e (p.val*t) = p.val*e t := by
      dsimp [e]
      rw [show x (p.val*(p.val*t)) = E.ap p*x (p.val*t) - p.val*x t by
        linear_combination recurr t]
      ring
    rw [this]
    exact lt_mul_of_one_lt_left ht hp

private lemma undeplete (L : ℂ →ₗ[ℚ] ℚ)
    (h : ∀ u, L (E.fringe (p.val*d) u) = 0) (u) :
    L (E.fringe d u) = 0 := by
  by_cases hp : p.val ∣ d
  · simpa [E.fringe_no_change d p hp] using h u
  induction u
  · simp [fringe_infty]
  · rename_i u
    refine E.energy p (fun t : ℚ => L (E.fringe d t)) (by simp [fringe_period]) ?_ u
    intro t
    have a := congrArg L (E.fringe_deplete d p hp t)
    simp only [map_sub, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, map_nsmul, map_zsmul] at a
    simp only [nsmul_eq_mul, zsmul_eq_mul, h, mul_zero] at a
    exact sub_eq_zero.mp a.symm

lemma undeplete_all (L : ℂ →ₗ[ℚ] ℚ)
    (h : ∀ u, L (E.fringe d u) = 0) (u) :
    L (E.bob u) = 0 := by
  have hn := NeZero.pos d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 1
    · simpa [hd, fringe_one] using h u
    obtain ⟨q,hq,k,rfl⟩ := Nat.exists_prime_and_dvd hd
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have : NeZero k := ⟨hk.ne'⟩
    exact ih k (lt_mul_of_one_lt_left hk hq.one_lt) (E.undeplete k ⟨q,hq⟩ L h) hk

variable {A : Type*} [AddCommGroup A] (π : ℂ →+ A)

private def good : Submodule ℚ ℂ where
  carrier := {z | IsOfFinAddOrder (π z)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    show IsOfFinAddOrder (π (x+y))
    rw [map_add]
    exact IsOfFinAddOrder.add hx hy
  smul_mem' := by
    intro q x hx
    show IsOfFinAddOrder (π (q • x))
    refine IsOfFinAddOrder.of_nsmul ?_ q.den_pos.ne'
    rw [←map_nsmul, ←Nat.cast_smul_eq_nsmul ℚ, ←mul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, map_zsmul]
    exact IsOfFinAddOrder.zsmul hx

open IsCuspForm

theorem bob_periods [NeZero M] (hc : IsCuspForm (Gamma M) 2 (E.carded d))
    (h : ∀ g ∈ Gamma M, IsOfFinAddOrder (π (E.fringe d (GQ.int g • ∞)))) :
    ∃ n : ℕ, 0 < n ∧ ∀ u, n • π (E.bob u) = 0 := by
  have b (u) : IsOfFinAddOrder (π (E.bob u)) := by
    change E.bob u ∈ good π
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=good π),
      Submodule.mem_dualCoannihilator]
    intro L hL
    rw [Submodule.mem_dualAnnihilator] at hL
    exact E.undeplete_all d L (E.fringe_from_periods d hc L fun g hg => hL _ (h g hg)) u
  have : NeZero E.conductor := ⟨E.conductor_pos.ne'⟩
  have c := E.cusp_form.mono (gamma_le_gamma0 _)
  have t : IsOfFinAddOrder (fun i : Side E.conductor => π (i.value E.form)) := by
    refine IsOfFinAddOrder.pi fun i => ?_
    have e : i.value E.form = E.bob i.finish - E.bob i.start :=
      eq_sub_of_add_eq' (c.edge_triangle ∞ i.start i.finish)
    rw [e,map_sub, sub_eq_add_neg]
    exact (b _).add (b _).neg
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  exact ⟨n,hn,fun u => c.edge_induct (LinearMap.ker (n • π.toIntLinearMap))
    (fun i => congrFun hz i) ∞ u⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
