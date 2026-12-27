module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Herbrand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Depth and small moving subfields

A deep inertia element moving a point forces p-divisibility of the
minimal local orbit size. More precisely for an element of positive
upper-numbering group not in a subgroup J of inertia, twice one plus
twice the valuation (at residue prime, normalized on ℚₚ) of the
index [I:J] bounds its upper depth plus one, over ℚₚ.

We sum jumps outside J. For a uniformizer x of the J-fixed field the
coset formula computes the sum as the valuation of the minimal-polynomial
derivative (over inertia-fixed field). Cancellation-free by distinct valuation classes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Depth
open Common.Herbrand

section

variable {G : Type*} [Group G] [Fintype G]
variable {L : ℕ → Subgroup G}

private lemma triangle (h : IsLower L) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a*b ≠ 1) :
    min (mass (upper L) a) (mass (upper L) b) ≤ mass (upper L) (a*b) := by
  have hle : min (jump L a) (jump L b) ≤ jump L (a*b) := by
    by_contra! e
    rw [lt_min_iff, h.lt_jump ha, h.lt_jump hb] at e
    exact lt_irrefl _ ((h.lt_jump hab _).mpr ((L _).mul_mem e.1 e.2))
  rw [h.mass_eq ha, h.mass_eq hb, h.mass_eq hab]
  rcases min_le_iff.mp hle with ha|hb
  · exact min_le_of_left_le (by gcongr)
  · exact min_le_of_right_le (by gcongr)

open scoped Classical in
lemma via_off (h : IsLower L) (J : Subgroup G)
    {a : G} (hJ : a ∉ J) {r : ℝ} (hr : -1 < r) (ha : a ∈ upper L r) :
    r + 1 ≤ 2 * ((∑ x : G with x ∈ L 0 ∧ x ∉ J, jump L x : ℕ) : ℝ) / Nat.card (L 0) := by
  have ha' : a ≠ 1 := by rintro rfl; exact hJ (one_mem _)
  let w (x : G) := if x ∈ J then (0 : ℝ) else mass (upper L) x
  have hw (x) : 0 ≤ w x := by unfold w; split; exact le_rfl; exact mass_nonneg ..
  refine (((h.isUpper.mem_iff ha' hr).mp ha).trans
    (Finset.sum_le_sum (g := fun x => w x + w (a*x)) (fun x _ => ?_))).trans_eq ?_
  · by_cases hx : x ∈ J
    · have hn : a*x ∉ J := mt (J.mul_mem_cancel_right hx).mp hJ
      refine le_add_of_nonneg_of_le (hw _) ?_
      unfold w; rw [_root_.ite_eq_right hn]
      split
      · simp [‹x = 1›]
      · exact triangle h ha' ‹_› (fun e => hn (by rw [e]; exact one_mem _))
    · refine le_add_of_le_of_nonneg ?_ (hw _)
      unfold w; rw [_root_.ite_eq_right (show x ≠ 1 from by rintro rfl; exact hx (one_mem _)), _root_.ite_eq_right hx]
      exact min_le_right ..
  · rw [Finset.sum_add_distrib, show ∑ x, w (a*x) = _ from Equiv.sum_comp (Equiv.mulLeft a) w,
      ← two_mul, mul_div_assoc]
    congr 1
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : x ∈ J
    · simp [w,hx]
    unfold w; rw [_root_.ite_eq_right hx, h.mass_eq (show x ≠ 1 from by rintro rfl; exact hx (one_mem _))]
    by_cases hi : x ∈ L 0
    · rw [_root_.ite_eq_left ⟨hi,hx⟩]
    · simp [hi, jump_of_notMem hi]

end

open WithZero Polynomial

section

variable {K : Type*} [Field K]

private lemma distinct (v : Valuation K ℤᵐ⁰)
    {d h : ℕ} (hh : 0 < h) (x : K) (hx : v x = exp (-(h : ℤ)))
    (P : K[X])
    (hc : ∀ i, v (P.coeff i) ≠ 0 → ∃ a : ℤ, v (P.coeff i) = exp ((d : ℤ)*a*h))
    (hp : P.natDegree < d)
    (i : ℕ) (hi : i < d) :
    v (P.coeff i * x^i) ≤ v (P.eval x) := by
  let f j := P.coeff j * x^j
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range d) (fun j => v (f j)) ⟨i, by simpa⟩
  refine (hm i (by simpa)).trans ?_
  by_cases hz : v (f j) = 0
  · rw [hz]; exact zero_le
  rw [P.eval_eq_sum_range' hp]
  refine (v.map_sum_eq_of_lt (f := f) hj (fun k hk => ?_)).ge
  obtain ⟨hk,hne⟩ := Finset.mem_sdiff.mp hk
  refine lt_of_le_of_ne (hm k hk) (fun e => hne (Finset.mem_singleton.mpr ?_))
  have nz (l) (h : v (f l) ≠ 0) : v (P.coeff l) ≠ 0 := by
    intro hh; exact h (by unfold f; rw [_root_.map_mul, hh, zero_mul])
  obtain ⟨a,ha⟩ := hc k (nz k (by rwa [e]))
  obtain ⟨b,hb⟩ := hc j (nz j hz)
  unfold f at e
  simp only [_root_.map_mul, _root_.map_pow, ha,hb,hx, ← exp_nsmul, ← exp_add, exp_inj,
    nsmul_eq_mul] at e
  have e' : (k : ℤ) = j + d * (a - b) := by
    apply mul_right_cancel₀ (show (h : ℤ) ≠ 0 by positivity)
    linear_combination -e
  have ek : (k : ℤ) % d = (j : ℤ) % d := by rw [e', Int.add_mul_emod_self_left]
  rw [Finset.mem_range] at hj hk
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at ek
  exact_mod_cast ek

end

open scoped Classical

section
variable {G : Type*} [Group G] (I J : Subgroup G)

private abbrev Q := I ⧸ J.subgroupOf I
private abbrev e : Q I J := (1 : I)

private lemma eq_e (a : I) : e I J = (a : Q I J) ↔ a.val ∈ J := by
  unfold e
  rw [QuotientGroup.eq, inv_one, one_mul, Subgroup.mem_subgroupOf]

private lemma out_mem (q : Q I J) : q = e I J ↔ q.out.val ∈ J := by
  rw [← eq_e, show (q.out : Q I J) = q from Quotient.out_eq _, eq_comm]

private lemma cosets [Fintype G] [Fintype (Q I J)] [Fintype J]
    (h : J ≤ I) (f : G → ℕ) :
    (∑ x : G with x ∈ I ∧ x ∉ J, f x) =
      ∑ q ∈ Finset.univ.erase (e I J), ∑ y : J, f (q.out.val * y.val) := by
  have he (q : Q I J) (y : J) :
      ((q.out * Subgroup.inclusion h y : I) : Q I J) = q :=
    (QuotientGroup.mk_mul_of_mem _ (show Subgroup.inclusion h y ∈ J.subgroupOf I from y.property)).trans (Quotient.out_eq _)
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1.out.val * p.2.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q,y⟩ hp
    have hq := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.mul_mem q.out.property (h y.property),
      fun hh => hq ((out_mem I J q).mpr ((J.mul_mem_cancel_right y.property).mp hh))⟩
  · rintro ⟨q,y⟩ _ ⟨q',y'⟩ _ heq
    have e' : q.out * Subgroup.inclusion h y = q'.out * Subgroup.inclusion h y' :=
      Subtype.ext heq
    obtain rfl : q = q' := by rw [← he q y, e', he]
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  · intro x hx
    obtain ⟨_,hi,hj⟩ := Finset.mem_filter.mp hx
    let q : Q I J := (⟨x,hi⟩ : I)
    have hy : (q.out.val)⁻¹ * x ∈ J := (QuotientGroup.eq (s := J.subgroupOf I) (a := q.out) (b := ⟨x,hi⟩)).mp (Quotient.out_eq q)
    have hq : q ≠ e I J := Ne.symm (mt (eq_e I J ⟨x,hi⟩).mp hj)
    refine ⟨(q, ⟨_,hy⟩), by simp [hq], mul_inv_cancel_left ..⟩

end

open IntermediateField

private lemma orbit_polynomial {F K : Type*} [Field F] [Field K] [Algebra F K]
    (I J : Subgroup Gal(K/F)) [Fintype (Q I J)] (x : K) (hx : x ∈ fixedField J) :
    ∃ P : K[X], P.Monic ∧ P.natDegree = J.relIndex I ∧
      (∀ n, (derivative P).coeff n ∈ fixedField I) ∧
      (derivative P).eval x =
        ∏ q ∈ Finset.univ.erase (e I J), (x - q.out.val x) := by
  let y (q : Q I J) := q.out.val x
  have hy : y (e I J) = x :=
    (mem_fixedField_iff ..).mp hx _ ((out_mem I J _).mp rfl)
  let P := ∏ q, (X - C (y q))
  refine ⟨P,monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), ?_, ?_, ?_⟩
  · unfold P
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp [show J.relIndex I = Nat.card (Q I J) from rfl, Nat.card_eq_fintype_card]
  · intro n
    rw [coeff_derivative]
    refine mul_mem ((mem_fixedField_iff ..).mpr ?_) (add_mem (_root_.natCast_mem _ _) (one_mem _))
    intro σ hσ
    suffices P.map (σ : K →+* K) = P from
      (coeff_map ..).symm.trans (congrArg (fun p => coeff p (n+1)) this)
    simp only [P,Polynomial.map_prod,Polynomial.map_sub,map_X,map_C]
    let τ : I := ⟨σ,hσ⟩
    refine Fintype.prod_equiv (MulAction.toPerm τ) _ _ (fun q => ?_)
    suffices σ (y q) = y (τ • q) from congrArg (fun z => X - C z) this
    let a := (τ • q).out
    let b := τ * q.out
    have e : (a : Q I J) = (b : Q I J) :=
      (Quotient.out_eq _).trans (congrArg (fun q : Q I J => τ • q) (Quotient.out_eq q).symm)
    have hd := (mem_fixedField_iff ..).mp hx (a⁻¹*b).val ((QuotientGroup.eq (s := J.subgroupOf I)).mp e)
    change b.val x = a.val x
    change a.val.symm (b.val x) = x at hd
    exact a.val.toEquiv.symm_apply_eq.mp hd
  · unfold P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (e I J)), hy, derivative_mul]
    simp [eval_prod, y]

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]
    (K : Type*) [NontriviallyNormedField K] [LocalFld K]
    [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]

open LocalFld
open scoped LocalNorm

local notation "I" => localLower F K 0

private lemma val_fixed (J : Subgroup Gal(K/F)) (h : J ≤ I) (x : fixedField J) :
    val K x.val = LocalFld.val (fixedField J) x ^ Nat.card J := by
  rw [← localRam_fixed _ _ _ h]
  exact val_algebraMap _ K x

private lemma realized [Fintype Gal(K/F)]
    (J : Subgroup Gal(K/F)) (h : J ≤ I) :
    ∃ x : K, val K x = exp (-(Nat.card J : ℤ)) ∧
      ∃ P : K[X], P.Monic ∧ P.natDegree = J.relIndex I ∧
      (∀ n, (derivative P).coeff n ∈ fixedField I) ∧
      val K ((derivative P).eval x) = exp (-((∑ σ : Gal(K/F) with σ ∈ I ∧ σ ∉ J,
        jump (localLower F K) σ : ℕ) : ℤ)) := by
  let := Fintype.ofFinite (Q I J)
  obtain ⟨x,hx⟩ := val_surjective (fixedField J) (exp (-1))
  have hx' : val K x.val = exp (-(Nat.card J : ℤ)) := by
    rw [val_fixed F K J h, hx, ← exp_nsmul]
    simp
  obtain ⟨P,hP,hdeg,hc,eP⟩ := orbit_polynomial I J x x.property
  refine ⟨x,hx',P,hP,hdeg,hc,?_⟩
  rw [eP, _root_.map_prod, cosets I J h, Nat.cast_sum, ← Finset.sum_neg_distrib,
    BSD.exp_int_sum]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  rw [← neg_sub, Valuation.map_neg]
  exact (sum_jump_coset F K _ q.out.property J h
    (mt (out_mem I J q).mpr (Finset.mem_erase.mp hq).1) x x.property hx').symm

private lemma val_div (x : K) (hx : x ∈ fixedField I) (hn : val K x ≠ 0) :
    ∃ a : ℤ, val K x = exp ((Nat.card I : ℤ) * a) := by
  let y : fixedField I := ⟨x,hx⟩
  change val K y.val ≠ 0 at hn
  rw [val_fixed F K I le_rfl] at hn
  have hn' : LocalFld.val (fixedField I) y ≠ 0 := by
    intro e
    rw [e,zero_pow Nat.card_pos.ne'] at hn
    exact hn rfl
  refine ⟨log (LocalFld.val _ y), ?_⟩
  rw [← nsmul_eq_mul, exp_nsmul, exp_log hn']
  exact val_fixed F K I le_rfl y

lemma bound {r : ℝ} (hr : -1 < r)
    {σ : Gal(K/F)} (hσ : σ ∈ localUpperOver F K r)
    (J : Subgroup Gal(K/F)) (h : J ≤ I) (hs : σ ∉ J)
    (d : ℕ) (hd : J.relIndex I = d)
    (v : ℕ) (hv : val F d = exp (-(v : ℤ))) :
    r + 1 ≤ 2 * (v + 1 : ℝ) := by
  let := Fintype.ofFinite Gal(K/F)
  let n := Nat.card J
  have hd0 : 0 < d := hd ▸ (Nat.card_pos (α := Q I J))
  have he : d * n = Nat.card I := by
    rw [← hd, mul_comm]
    simpa only [Subgroup.relIndex_bot_left] using Subgroup.relIndex_mul_relIndex ⊥ J I bot_le h
  obtain ⟨x,hx,P,hP,hdeg,hc,eP⟩ := realized F K J h
  rw [hd] at hdeg
  have hdv := distinct (val K) (h := n) Nat.card_pos x hx (derivative P) (d := d) (by
    intro i hi
    obtain ⟨a,ha⟩ := val_div F K _ (hc i) hi
    rw [ha, ← he, Nat.cast_mul]
    exact ⟨a, by ring_nf⟩)
    ((natDegree_derivative_le P).trans_lt (by omega)) (d-1) (by omega)
  have ed : val K d = exp ((Nat.card I : ℤ) * -(v : ℤ)) := by
    rw [← map_natCast (algebraMap F K), val_algebraMap, ← card_localLower_zero, hv,
      ← exp_nsmul, nsmul_eq_mul]
  have hd' : d-1+1 = d := by omega
  have lead := hP.coeff_natDegree
  rw [hdeg] at lead
  rw [eP, coeff_derivative, ← Nat.cast_add_one, hd', lead, one_mul, _root_.map_mul, ed,
    _root_.map_pow, hx, ← exp_nsmul, nsmul_eq_mul, ← exp_add, exp_le_exp] at hdv
  refine (via_off (isLower_localLower F K) J hs hr hσ).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  generalize (∑ σ : Gal(K/F) with σ ∈ I ∧ σ ∉ J, jump (localLower F K) σ) = a at hdv ⊢
  suffices (a : ℤ) ≤ (v + 1 : ℤ) * (Nat.card I : ℤ) by exact_mod_cast this
  rw [← he, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hdv
  rw [← he, Nat.cast_mul]
  linarith

lemma card_le_two (h : ∀ σ ∈ I, σ^2 = 1) (h2 : val F 2 = 1) : Nat.card I ≤ 2 := by
  obtain ⟨x,hx⟩ := val_surjective K (exp (-1))
  have small (σ : Gal(K/F)) (hs : σ ∈ I) (hn : σ ≠ 1) (y : K) (hy : val K y = exp (-1)) :
      val K (σ y + y) < exp (-1) := by
    have hy' : val K (σ y) = _ := ((val_eq_val K).mpr (norm_gal_apply ..)).trans hy
    apply lt_of_le_of_ne ((val K).map_add_le hy'.le hy.le)
    have hz : σ y + y ∈ fixedField (Subgroup.zpowers σ) := by
      have hl : Subgroup.zpowers σ ≤ MulAction.stabilizer Gal(K/F) (σ y + y) := by
        refine Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr ?_)
        change σ _ = _
        rw [_root_.map_add, show σ (σ y) = (σ^2) y from by rw [sq]; rfl,
          h σ hs, add_comm]
        rfl
      exact (mem_fixedField_iff ..).mpr fun _ h => hl h
    have eq := val_fixed F K _ (Subgroup.zpowers_le.mpr hs) ⟨_,hz⟩
    rw [Nat.card_zpowers, orderOf_eq_prime (h σ hs) hn] at eq
    intro hh
    have := congrArg log (hh.symm.trans eq)
    rw [log_exp,log_pow,nsmul_eq_mul] at this
    omega
  rw [← show Nat.card Bool = 2 by simp]
  apply Nat.card_le_card_of_injective (fun σ : I => decide (σ.val = 1))
  rintro ⟨σ,hσ⟩ ⟨τ,hτ⟩ he
  have he : σ = 1 ↔ τ = 1 := by simpa using he
  apply Subtype.ext
  change σ = τ
  by_cases hs : σ = 1
  · exact hs.trans (he.mp hs).symm
  by_contra hn
  have hd : val K (σ x + τ x) < exp (-1) := by
    have hi := small (σ*τ⁻¹) ((I).mul_mem hσ ((I).inv_mem hτ)) (by simpa [← div_eq_mul_inv, div_eq_one]) (τ x)
      (((val_eq_val K).mpr (norm_gal_apply ..)).trans hx)
    simpa using hi
  have hz : val K (2*x) < exp (-1) := by
    rw [show 2*x = ((σ x + x)+(τ x+x)) + -(σ x + τ x) by ring]
    apply (val K).map_add_lt ((val K).map_add_lt (small σ hσ hs _ hx)
      (small τ hτ (mt he.mpr hs) _ hx))
    rwa [Valuation.map_neg]
  rw [_root_.map_mul, hx, ← map_ofNat (algebraMap F K), val_algebraMap, h2, one_pow, one_mul] at hz
  exact lt_irrefl _ hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Depth
