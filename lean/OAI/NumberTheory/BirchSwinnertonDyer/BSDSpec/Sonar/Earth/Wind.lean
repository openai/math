module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Counting
public import OAI.NumberTheory.BirchSwinnertonDyer.Audio

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Earth.Poisson

/-! # Expansion of a point count -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Sonar.Earth

open Abelian Filter Set
open scoped Topology ComplexConjugate

open BSD.Sonar

variable {K : Type} [Field K] [NumberField K]
variable (A : Points K) (v : FinitePrime K)

def tick := Real.log (q v)

lemma qpos : 0 < (q v : ℝ) := by exact_mod_cast (band K).q_pos v

lemma tick_pos : 0 < tick v := Real.log_pos (by exact_mod_cast (band K).two_le v)

lemma exp_tick : Real.exp (tick v) = q v := Real.exp_log (qpos v)

lemma tick_bound {y : ℝ} : tick v ≤ y ↔ (q v : ℝ) ≤ Real.exp y := by
  rw [← exp_tick,Real.exp_le_exp]

lemma finite_tick (y : ℝ) : {v : FinitePrime K | tick v ≤ y}.Finite := by
  simp_rw [tick_bound]
  exact (band K).finite_q _

/-- Scale of a normalized local root. -/
def r := (Real.sqrt (q v))⁻¹

lemma rpos : 0 < r v := by have := qpos v; unfold r; positivity

lemma rle : r v ≤ 3/4 := by
  have p : 2 ≤ (q v : ℝ) := by exact_mod_cast (band K).two_le v
  unfold r
  rw [inv_le_comm₀ (by positivity) (by norm_num), Real.le_sqrt (by norm_num) (by positivity)]
  linarith

lemma q_sq : (q v : ℝ) * r v ^ 2 = 1 := by
  rw [r,inv_pow,Real.sq_sqrt (by positivity), mul_inv_cancel₀ (qpos v).ne']

lemma r_exp : r v = Real.exp (-1/2 * tick v) := by
  rw [r, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (qpos v), ← Real.exp_neg,tick]
  congr 1
  ring

def D := ((2 * A.dim : ℕ):ℝ)

omit [NumberField K] in
lemma D_nonneg : 0 ≤ D A := Nat.cast_nonneg _

/-- Real log of a count (placed in ℂ). -/
def ℓ (m : ℕ) : ℂ := Real.log (A.normalized v m)

/-- Negative normalized trace. -/
def beep (m : ℕ) : ℂ := -tones A.euler v m / (q v : ℂ)^m

theorem amp_eq (j : ℕ) :
    amp q (tones A.euler) (v,j) = beep A v (j+1) / (j+1) := by
  simp [amp,size,beep,div_right_comm]

variable {A} (h : A.IsAV)
include h

lemma beep_bound (m : ℕ) : ‖beep A v m‖ ≤ D A * r v ^ m := by
  rw [beep,norm_div,norm_neg,norm_pow,Complex.norm_natCast,
    div_le_iff₀ (pow_pos (qpos _) _), mul_assoc, ← mul_pow]
  have p := Real.sqrt_pos.mpr (qpos v)
  rw [show r v * (q v:ℝ) = Real.sqrt (q v) from
    (inv_mul_eq_iff_eq_mul₀ p.ne').mpr (by rw [← sq, Real.sq_sqrt (qpos v).le])]
  exact (h.wellTuned v).norm_jet _

lemma conj_beep (m : ℕ) : conj (beep A v m) = beep A v m := by
  simp [beep,h.conj_tones]

lemma log_expansion {m : ℕ} (hm : 0 < m) :
    HasSum (fun j : ℕ => beep A v (m*(j+1)) / (j+1)) (ℓ A v m) := by
  have root (a) (ha : a ∈ reciprocalRoots (A.euler v)) :
      ‖a^m * ((q v : ℂ)⁻¹)^m‖ < 1 := by
    rw [← mul_pow, ← div_eq_mul_inv,norm_pow,norm_div,Complex.norm_natCast]
    apply pow_lt_one₀ (by positivity) _ hm.ne'
    rw [div_lt_one (qpos v)]
    have p : 2 ≤ (q v : ℝ) := by exact_mod_cast (band K).two_le v
    apply ((h.wellTuned v).norm_le a ha).trans_lt
    nlinarith [Real.sq_sqrt (qpos v).le]
  obtain ⟨u,hu,e⟩ := local_expansion _ _ _ root
  simp_rw [← pow_mul, inv_pow, ← div_eq_mul_inv] at hu
  change HasSum (fun j : ℕ => beep A v (m*(j+1)) / (j+1)) u at hu
  have real : conj u = u := by
    rw [← hu.tsum_eq, Complex.conj_tsum]
    simp_rw [map_div₀,conj_beep _ h,map_add,map_natCast,map_one]
  simp_rw [← mul_pow,← div_eq_mul_inv] at e
  rw [reciprocalRoots, ← h.counted.formula v hm, ← Complex.conj_eq_iff_re.mp real,
    ← Complex.ofReal_exp,Complex.ofReal_inj] at e
  rwa [ℓ, ← e, Real.log_exp, Complex.conj_eq_iff_re.mp real]

lemma log_one : HasSum (fun j => amp q (tones A.euler) (v,j)) (ℓ A v 1) := by
  simp_rw [amp_eq]
  simpa using log_expansion v h (by decide : 0 < 1)

lemma log_even :
    HasSum (fun j : ℕ => if Even (j+1) then amp q (tones A.euler) (v,j) else 0)
      (ℓ A v 2 / 2) := by
  have inj : Function.Injective (fun j : ℕ => 2*j+1) := by intro x y e; dsimp at e; omega
  rw [← inj.hasSum_iff]
  · convert! (log_expansion v h (by decide : 0 < 2)).div_const 2 using 1
    funext j
    dsimp
    rw [_root_.ite_eq_left (Nat.even_iff.mpr (by omega)), amp_eq, show 2*j+1+1 = 2*(j+1) by omega,
      div_div]
    push_cast
    ring
  · intro j hj
    exact _root_.ite_eq_right (fun hj' => hj ⟨j/2, by rw [Nat.even_iff] at hj'; dsimp; omega⟩)

lemma beat_bound (m j : ℕ) :
    ‖beep A v (m*(j+1)) / (j+1)‖ ≤ D A * r v ^ (m*(j+1)) := by
  refine le_trans ?_ (beep_bound v h _)
  rw [norm_div]
  apply div_le_self (by positivity)
  rw [← Nat.cast_succ, Complex.norm_natCast]
  simp

section
variable {m : ℕ} (hm : 0 < m)
include hm

omit h in
lemma rp_le : r v ^ m ≤ 3/4 :=
  le_trans ((pow_le_pow_of_le_one (rpos v).le (by linarith [rle v]) hm).trans_eq
    (pow_one _)) (rle v)

lemma log_first :
    ‖ℓ A v m - beep A v m‖ ≤ 4 * D A * (r v ^ m)^2 := by
  have s : HasSum (fun j : ℕ => beep A v (m*(j+1+1)) / ((j+1 : ℕ)+1))
      (ℓ A v m - beep A v m) := by
    refine (hasSum_nat_add_iff (f := fun j => beep A v (m*(j+1)) / (j+1)) 1).mpr ?_
    simpa using log_expansion v h hm
  have := rpos v
  have := D_nonneg A
  rw [mul_assoc,mul_comm 4, show (4:ℝ) = (1-3/4)⁻¹ by norm_num]
  refine s.norm_le_of_bounded ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left _) (fun j => (beat_bound v h m (j+1)).trans ?_)
  rw [pow_mul,pow_succ,pow_succ,mul_assoc,mul_assoc, sq,
    mul_comm ((r v ^ m)^j) (r v ^ m * r v ^ m)]
  gcongr
  exact rp_le v hm

lemma log_small : ‖ℓ A v m‖ ≤ 5 * D A * r v ^ m := by
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (log_first v h hm)
    (beep_bound v h _)).trans ?_)
  have := D_nonneg A
  have := rpos v
  nlinarith [mul_nonneg (by positivity : 0 ≤ D A * r v ^ m)
    (by linarith [rp_le v hm] : 0 ≤ 1 - r v ^ m)]

end

omit h in
lemma rescale {x : ℂ} {m : ℕ} {B : ℝ} (hb : ‖x‖ ≤ B * (r v ^ m)^2) :
    ‖(q v : ℂ)^m * x‖ ≤ B := by
  rw [norm_mul,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  rw [mul_left_comm,pow_right_comm, ← mul_pow,q_sq,one_pow,mul_one]

omit h in
lemma rescale_beep (A : Points K) (m : ℕ) :
    (q v : ℂ)^m * beep A v m = -tones A.euler v m := by
  rw [beep,mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast (qpos v).ne'))]

lemma log_error :
    ∃ C : ℝ, ∀ (v : FinitePrime K) (j : ℕ), 0 < j →
      ‖(q v : ℂ)^j * Real.log (A.normalized v j) + tones A.euler v j‖ ≤ C := by
  refine ⟨4 * D A, fun v j hj => ?_⟩
  simpa only [mul_sub,rescale_beep,sub_neg_eq_add,ℓ] using rescale v (log_first v h hj)

omit h in
private lemma exp_error {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖Complex.exp z - 1 - z‖ ≤ (Real.exp M + 1 + M) * ‖z‖^2 := by
  have : 0 ≤ M := (norm_nonneg _).trans hz
  rcases le_total ‖z‖ 1 with hz'|hz'
  · exact (Complex.norm_exp_sub_one_sub_id_le hz').trans
      (le_mul_of_one_le_left (by positivity) (by linarith [Real.exp_pos M]))
  refine (norm_sub_le ..).trans (le_trans (add_le_add (norm_sub_le ..) le_rfl)
    (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz'))))
  rw [norm_one,Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm z).trans hz

lemma count_error :
    ∃ C : ℝ, ∀ (v : FinitePrime K) (j : ℕ), 0 < j →
      ‖(q v : ℂ)^j * (1 - (A.normalized v j : ℂ)) - tones A.euler v j‖ ≤ C := by
  let M := 5 * D A
  have : 0 ≤ M := mul_nonneg (by positivity) (D_nonneg _)
  refine ⟨(Real.exp M + 1 + M)*M^2 + 4*D A, fun v j hj => ?_⟩
  let z := ℓ A v j
  rw [show (A.normalized v j : ℂ) = Complex.exp z by
    dsimp [z,ℓ]; rw [← Complex.ofReal_exp, Real.exp_log (h.normalized_pos v hj)]]
  have l := log_small v h hj
  have l' : ‖z‖ ≤ M := l.trans (mul_le_of_le_one_right this (by linarith [rp_le v hj]))
  rw [← norm_neg, neg_sub, ← neg_neg (tones _ _ _), ← rescale_beep, ← mul_neg, ← mul_sub,
    show -beep A v j - _ = (Complex.exp z - 1 - z) + (z - beep A v j) by ring]
  apply rescale
  rw [add_mul, mul_assoc _ (M^2), ← mul_pow M]
  refine (norm_add_le ..).trans (add_le_add ((exp_error l').trans ?_) (log_first v h hj))
  gcongr

lemma amp_bound (j : ℕ) :
    ‖amp q (tones A.euler) (v,j)‖ ≤ D A * r v ^ (j+1) := by
  rw [amp_eq]
  simpa using beat_bound v h 1 j

end BSDSpec.Sonar.Earth

/-! # Moving the prime powers -/

namespace BSDSpec.Sonar.Earth

open Weighted Abelian Filter Set
open scoped Topology ComplexConjugate

open BSD.Sonar

variable {K : Type} [Field K] [NumberField K]

abbrev Powers (K : Type) [Field K] [NumberField K] := FinitePrime K × ℕ

/-- `now`: each prime power at its own time.
`back false`: all terms together with the prime.
`back true`: except even powers together with the square. -/
inductive Clock where
  | now
  | back (two : Bool)
open Clock

def lag : Clock → Powers K → ℝ
  | now => time q
  | back t => fun i => if t ∧ Even (i.2+1) then 2 * tick i.1 else tick i.1

variable (A : Points K) (k : Clock)

lemma lag_one (v : FinitePrime K) : lag k (v,0) = tick v := by
  cases k <;> simp [lag,time_eq,tick]

lemma bounds (i : Powers K) :
    tick i.1 ≤ lag k i ∧ lag k i ≤ ((i.2:ℝ)+1)*tick i.1 := by
  have := tick_pos i.1
  have : tick i.1 ≤ ((i.2:ℝ)+1)*tick i.1 := by nlinarith
  cases k with
  | now =>
    rw [lag,time_eq]; exact ⟨this,le_rfl⟩
  | back t =>
    simp only [lag]
    split_ifs with ht
    · have n : 1 ≤ (i.2:ℝ) := by
        exact_mod_cast (show 1 ≤ i.2 by have := Nat.even_iff.mp ht.2; omega)
      constructor <;> nlinarith
    · exact ⟨le_rfl,this⟩

/-- Dirichlet series of all terms. -/
def full : Series (Powers K) where
  c := amp q (tones A.euler)
  u := lag k
  pos i := (tick_pos _).trans_le (bounds k i).1

/-- The terms strictly past the square. -/
def tail : Series (Powers K) := { full A k with
  c := fun i => if 2 ≤ i.2 then (full A k).c i else 0 }

variable {A} (h : A.IsAV)

include h in
private lemma norm_c (i : Powers K) :
    ‖(full A k).c i‖ ≤
      D A * Real.exp (-((i.2:ℝ)+1)/2 * tick i.1) := by
  refine (amp_bound i.1 h i.2).trans_eq ?_
  rw [r_exp,← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one]; ring_nf

private lemma split_sum (s : ℝ) (hs : 1 < s) (J C : ℝ) :
    Summable (fun i : Powers K => C * Real.exp
      (-s * tick i.1 - ((i.2:ℝ)-J) / 3 * Real.log 2)) := by
  have a := (band K).summable_q hs
  have b := summable_geometric_of_lt_one (Real.exp_pos (-Real.log 2/3)).le
    (Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]))
  refine (((a.mul_of_nonneg b (fun v => Real.rpow_nonneg (qpos v).le _)
    (fun j => pow_nonneg (Real.exp_pos _).le _)).mul_right (Real.exp (J/3 * Real.log 2))).mul_left C).congr
    (fun i => ?_)
  rw [Real.rpow_def_of_pos (qpos _), ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,tick]
  ring_nf

private lemma split_term (v : FinitePrime K) {x : ℝ} (hx : 0 ≤ x) :
    x / 3 * Real.log 2 ≤ x / 3 * tick v :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast (band K).two_le v))
    (by positivity)

include h

lemma full_regular : (full A k).Regular (1/2) := by
  intro b hb
  refine (split_sum (1/2+b) (by linarith) 0 (D A)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun i => ?_)
  refine (mul_le_mul_of_nonneg_right (norm_c k h i) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (D_nonneg _)
  apply Real.exp_le_exp.mpr
  have p : tick i.1 ≤ (full A k).u i := (bounds k i).1
  have x : 0 ≤ (i.2:ℝ) := by positivity
  nlinarith [tick_pos i.1, split_term i.1 x, show 0 ≤ b by linarith]

lemma tail_regular : (tail A k).Regular (-1/6) := by
  intro b hb
  let c := min b 0
  have hc : -1/6 < c := lt_min hb (by norm_num)
  refine (split_sum (3*(1/2+c)) (by linarith) 2 (D A)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (fun i => ?_)
  simp only [tail]
  split_ifs with h2
  · refine (mul_le_mul_of_nonneg_right (norm_c k h i) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (D_nonneg _)
    apply Real.exp_le_exp.mpr
    have x : 0 ≤ (i.2:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast h2)
    have g : -b * (full A k).u i ≤ -c * (((i.2:ℝ)+1)*tick i.1) :=
      mul_le_mul (neg_le_neg (min_le_left _ _)) (bounds k i).2 ((full A k).pos _).le
        (neg_nonneg.mpr (min_le_right _ _))
    linarith [mul_nonneg (mul_nonneg x (tick_pos i.1).le)
      (show 0 ≤ c + 1/6 by linarith), split_term i.1 x]
  rw [norm_zero, zero_mul]
  exact mul_nonneg (D_nonneg _) (Real.exp_pos _).le

omit h

/-- The mismatch from moving squares to prime time. -/
def defect (A : Points K) (f : ℝ → ℂ) (v : FinitePrime K) : ℂ :=
  -(tones A.euler v 2 / (q v : ℂ)^2) / 2 * (f (tick v) - f (2 * tick v))

/-- Test convergence for both full and tail. -/
def Tests (A : Points K) (f : ℝ → ℂ) : Prop :=
  ∀ k, HasSum ((full A k).term f) ((full A k).sum f) ∧
    HasSum ((tail A k).term f) ((tail A k).sum f)

variable {f : ℝ → ℂ}

lemma move (m : Tests A f) (t : Bool) :
    HasSum (fun v => if t then 0 else defect A f v)
      (((full A (back t)).sum f - (full A now).sum f) -
       ((tail A (back t)).sum f - (tail A now).sum f)) := by
  have hs := ((m (back t)).1.sub (m now).1).sub ((m (back t)).2.sub (m now).2)
  apply hs.prod_fiberwise
  intro v
  convert! hasSum_ite_eq (1:ℕ) (if t then 0 else defect A f v) using 1
  funext j
  simp only [Series.term,tail,full]
  match j with
  | 0 => simp [lag_one]
  | 1 =>
    cases t <;> norm_num [amp_eq,lag,time_eq,defect,beep,tick]
    ring
  | j+2 => simp

/-- Combine at one place after moving. -/
def listen (A : Points K) (t : Bool) (f : ℝ → ℂ) (v : FinitePrime K) :=
  ℓ A v 1 * f (tick v) +
    if t then ℓ A v 2 / 2 * (f (2 * tick v) - f (tick v)) else 0

include h

lemma grouping {t : Bool} {s : ℂ} (m : HasSum ((full A (back t)).term f) s) :
    HasSum (listen A t f) s := by
  apply m.prod_fiberwise
  intro v
  cases t
  · simpa [Series.term,full,lag,listen] using (log_one v h).mul_right (f (tick v))
  simp only [listen,_root_.ite_true]
  convert! ((log_one v h).mul_right (f (tick v))).add
    ((log_even v h).mul_right (f (2 * tick v) - f (tick v))) using 1
  funext j
  simp only [Series.term,full,lag,true_and]
  split_ifs <;> ring

/-- Product with optional use of the second counts. -/
def product (A : Points K) : Bool → ℕ → ℝ → ℝ
  | false => ordinary A
  | true => two A

lemma product_value (t : Bool) (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    0 < product A t n a ∧
      (full A (back t)).wt a n = Real.log (product A t n a) := by
  classical
  let s := (finite_tick (K := K) (8*n/a)).toFinset
  have off (v) (hv : v ∉ s) :
      W n a (tick v) = 0 ∧ W n a (2 * tick v) = 0 := by
    simp only [s,Finite.mem_toFinset,_root_.Set.mem_ofPred_eq,le_div_iff₀ (by linarith : 0 < a),
      not_le] at hv
    constructor <;> exact _root_.ite_eq_right (by nlinarith [tick_pos v])
  have g := grouping h ((full_regular (back t) h).wt ha n)
  have value : (full A (back t)).wt a n =
      ∑ v ∈ s, listen A t (fun x => W n a x) v := by
    rw [← g.tsum_eq]
    refine tsum_eq_sum fun v hv => ?_
    simp [listen,(off v hv).1,(off v hv).2]
  rw [value]
  have calc_prod (m : ℕ) (hm : 0 < m) (f : FinitePrime K → ℝ) (hf : ∀ v ∉ s, f v = 0) :
      0 < ∏ᶠ v, A.normalized v m ^ f v ∧
      (Real.log (∏ᶠ v, A.normalized v m ^ f v) : ℂ) = ∑ v ∈ s, ℓ A v m * f v := by
    have p (v) := Real.rpow_pos_of_pos (h.normalized_pos v hm) (f v)
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
    · refine ⟨Finset.prod_pos (fun v _ => p v),?_⟩
      rw [Real.log_prod (fun v _ => (p v).ne'),Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun v _ => by
        rw [Real.log_rpow (h.normalized_pos _ hm),Complex.ofReal_mul,mul_comm,ℓ]
    · exact fun v hv => by_contra fun hv' => hv (by dsimp; rw [hf v hv',Real.rpow_zero])
  obtain ⟨p,e⟩ := calc_prod 1 (by decide) (fun v => W n a (tick v)) (fun v hv => (off _ hv).1)
  cases t
  · exact ⟨p, by simpa [listen, product,ordinary,tick] using e.symm⟩
  obtain ⟨p',e'⟩ := calc_prod 2 (by decide)
    (fun v => (W n a (2 * tick v) - W n a (tick v))/2)
    (fun v hv => by simp [(off _ hv).1,(off _ hv).2])
  refine ⟨mul_pos p p',?_⟩
  simp only [product,two,ordinary, ← tick.eq_def]
  rw [Real.log_mul p.ne' p'.ne', Complex.ofReal_add, e,e',← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [listen,_root_.ite_true]
  push_cast
  ring

end BSDSpec.Sonar.Earth

end OAI.NumberTheory.BirchSwinnertonDyer
