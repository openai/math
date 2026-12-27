module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PairingDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Height

/-!
# Height bounds for the star family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

variable {d : ℕ} [NeZero d]

/-- Quadratic height for twice the origin. -/
def H (P : (E d).pts ℚ) : ℝ := (E d).pairing P P

@[simp] theorem H_zero : H (0 : (E d).pts ℚ) = 0 := by simp [H]

theorem H_zsmul (n : ℤ) (P : (E d).pts ℚ) : H (n • P) = n^2 * H P := by
  simp only [H, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
  ring

theorem H_dup (P : (E d).pts ℚ) : H (P + P) = 4 * H P := by
  have := H_zsmul 2 P
  norm_num [two_smul] at this
  exact this

theorem H_add_root (P : (E d).pts ℚ) {Q : (E d).pts ℚ} (h : Q + Q = 0) :
    H (P + Q) = H P := by
  have := H_dup (P + Q)
  rw [add_add_add_comm, h, add_zero, H_dup] at this
  linarith

private theorem bounded (d : ℕ) [NeZero d] : ∃ C : ℝ, ∀ P : (E d).pts ℚ,
    |H P - Height.logHeight₁ (x P)| ≤ C := by
  exact Comparator.Elliptic.logHeight₁_bounded (W d)

/-- Good ratio after scaling. -/
structure Good (P : (E d).pts ℚ) (a b : ℕ) : Prop where
  pos : 0 < b
  lt : b < a
  cop : a.Coprime b
  odd : Odd (a+b)
  eqn : x P / d = a / (b : ℚ)

variable {P : (E d).pts ℚ} {a b : ℕ}

namespace Good

private theorem odd_sq {a b : ℕ} (h : Odd (a+b)) : Odd (a^2 + b^2) := by
  simpa [Nat.odd_add, sq, Nat.odd_mul, Nat.even_mul] using h

private theorem dup_cop (h : a.Coprime b) (o : Odd (a^2 + b^2)) (lt : b < a) :
    (a^2 + b^2).Coprime (4*a*b*(a^2 - b^2)) := by
  have ha : (a^2 + b^2).Coprime a := by simpa [sq, add_comm] using h.symm.pow_left 2
  have hb : (a^2 + b^2).Coprime b := by simpa [sq] using h.pow_left 2
  have h₂ : (a^2+b^2).Coprime 2 := (Nat.coprime_two_right.mpr o)
  refine (((h₂.pow_right 2).mul_right ha).mul_right hb).mul_right ?_
  have h' := h₂.mul_right (hb.pow_right 2)
  have hab : b^2 ≤ a^2 := by gcongr
  have eq : a^2-b^2 = a^2+b^2 - 2*b^2 := by omega
  rwa [eq, Nat.coprime_self_sub_right (by omega)]

theorem dup (g : Good P a b) :
    Good (P+P) ((a^2+b^2)^2) (4*a*b*(a^2-b^2)) := by
  have bp := g.pos
  have ab := g.lt
  have ap := bp.trans ab
  have lt : b^2 < a^2 := by gcongr
  have sub := Nat.sub_pos_of_lt lt
  have o := odd_sq g.odd
  have odd' := o.pow (n := 2)
  have even' : Even (4*a*b*(a^2-b^2)) := (((by decide : Even 4).mul_right a).mul_right b).mul_right _
  refine ⟨by positivity, ?_, (dup_cop g.cop o ab).pow_left _, odd'.add_even even', ?_⟩
  · refine lt_of_le_of_ne ?_ (by intro e; rw [e] at even'; exact (Nat.not_even_iff_odd.mpr odd') even')
    zify [lt.le]
    nlinarith only [sq_nonneg ((a : ℤ)^2 - 2*a*b - b^2)]
  · have xp : x P = d * a / (b : ℚ) := by
      rw [(div_eq_iff (dne d ℚ)).mp g.eqn]
      ring
    rw [x_dup, div_pow, mul_pow, eqnE, xp]
    push_cast [Nat.cast_sub lt.le]
    have d' : (0:ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    have sq' : 0 < (a : ℚ)^2 - b^2 := sub_pos.mpr (by exact_mod_cast lt)
    rw [show ((d : ℚ)*a/b)^3 - (d : ℚ)^2*(d*a/b) =
      d^3*a*((a : ℚ)^2-b^2)/b^3 by field_simp]
    field_simp
    ring

private theorem amplify {d : ℕ} [NeZero d] (f : (E d).pts ℚ → ℕ → ℝ)
    (hf : ∀ {P a b}, Good P a b → 4 * f P a ≤ f (P+P) ((a^2+b^2)^2))
    (hb : ∃ C, ∀ {P a b}, Good P a b → f P a ≤ C) :
    ∀ {P a b}, Good P a b → f P a ≤ 0 := by
  obtain ⟨C,hC⟩ := hb
  have h (n : ℕ) : ∀ {P a b}, Good P a b → 4^n * f P a ≤ C := by
    induction n with
    | zero => intro P a b h; simpa using hC h
    | succ n ih =>
      intro P a b g
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hf g) (by positivity)).trans (ih g.dup)
  intro P a b g
  by_contra! pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / f P a) (by norm_num : (1:ℝ)<4)
  exact (div_lt_iff₀ pos).mp hn |>.not_ge (h n g)

open Real Height

theorem bounds (g : Good P a b) : log a ≤ H P ∧ H P ≤ log a + log 4/3 := by
  obtain ⟨C,hC⟩ := bounded d
  let D := C + logHeight₁ (d : ℚ)
  have bound {P : (E d).pts ℚ} {a b : ℕ} (h : Good P a b) :
      |H P - log a| ≤ D := by
    have bp : (0 : ℤ) < b := by exact_mod_cast h.pos
    have hn : ((a : ℚ)/b).num = a := by
      simpa using Rat.num_div_eq_of_coprime (a := a) bp h.cop
    have hd : ((a : ℚ)/b).den = b := by
      simpa using Rat.den_div_eq_of_coprime (a := a) bp h.cop
    have logx : logHeight₁ (x P / d) = log a := by
      rw [h.eqn, Rat.logHeight₁_eq_log_max, hn, hd, Int.natAbs_natCast, max_eq_left h.lt.le]
    have le := logHeight₁_mul_le (x P) (d : ℚ)⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv, logx] at le
    have ge := logHeight₁_mul_le (x P / d) (d : ℚ)
    rw [div_mul_cancel₀ _ (dne d ℚ), logx] at ge
    rw [abs_le]
    unfold D
    constructor <;> linarith [abs_le.mp (hC P)]
  constructor
  · apply sub_nonpos.mp
    refine amplify (fun P a => log a - H P) ?_ ⟨D, ?_⟩ g
    · intro P a b h
      have ap := h.pos.trans h.lt
      have le : (a : ℝ)^2 ≤ a^2 + b^2 := le_add_of_nonneg_right (by positivity)
      have log_le := Real.log_le_log (by positivity) le
      rw [Real.log_pow] at log_le
      push_cast
      rw [Real.log_pow, H_dup]
      push_cast at log_le ⊢
      linarith only [log_le]
    · intro P a b h
      exact (le_abs_self _).trans ((abs_sub_comm ..).trans_le (bound h))
  · apply sub_nonpos.mp
    refine amplify (fun P a => H P - (log a + log 4/3)) ?_ ⟨D, ?_⟩ g
    · intro P a b h
      have ap := h.pos.trans h.lt
      have lt : (b : ℝ) < a := by exact_mod_cast h.lt
      have le : (a : ℝ)^2 + b^2 ≤ 2*a^2 := by nlinarith
      have log_le := Real.log_le_log (by positivity) le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at log_le
      push_cast
      rw [Real.log_pow, H_dup, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      push_cast at log_le ⊢
      linarith only [log_le]
    · intro P a b h
      linarith [(abs_le.mp (bound h)).2, Real.log_pos (by norm_num : (1:ℝ)<4)]

end Good

theorem G_good : Good (G + Dplus 7 ℚ) 16 9 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [x_add_root G_ne (Dplus_ne 7 ℚ) (y_Dplus ..) (by rw [x_G,x_Dplus]; norm_num)]
  rw [x_Dplus, x_G]
  norm_num


/-- Reduced positive square root of the doubled abscissa. -/
structure Abscissa (P : (E d).pts ℚ) (m n : ℕ) : Prop where
  num_pos : 0 < m
  den_pos : 0 < n
  cop : m.Coprime n
  eqn : x (P+P) = ((m : ℚ)/n)^2

theorem exists_abscissa (h : P+P ≠ 0) : ∃ m n, Abscissa P m n := by
  let z := (x P^2 + d^2)/(2*y P)
  have hz : z ≠ 0 := div_ne_zero
    (ne_of_gt <| add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero <| dne d ℚ))
    (mul_ne_zero two_ne_zero <| mt (dup_zero_E P).mpr h)
  refine ⟨_,_, ?_, z.den_pos, z.reduced, ?_⟩
  · exact Int.natAbs_pos.mpr (by simpa)
  rw [x_dup]
  change z^2 = _
  conv_rhs => rw [div_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← div_pow, Rat.num_div_den]

variable {m n : ℕ}

namespace Abscissa
variable (h : Abscissa P m n)
include h

theorem y_ne : y P ≠ 0 := by
  intro hy
  have hm := h.num_pos
  have hn := h.den_pos
  have pos : 0 < x (P+P) := h.eqn.symm ▸ by positivity
  rw [x_dup, hy] at pos
  simp at pos

private theorem shifted (e : ℚ) (he : e^2 = (d : ℚ)^2) :
    IsSquare ((m : ℚ)^2 + e*n^2) := by
  have := h.y_ne
  have := h.den_pos
  refine ⟨(x P^2 + 2*x P*e - e^2)/(2*y P) * n, ?_⟩
  rw [show (m : ℚ)^2 = x (P+P) * n^2 by rw [h.eqn]; field_simp,
    ← add_mul, ← sq, mul_pow]
  congr 1
  rw [x_dup, ← he]
  field_simp
  have hp := eqnE P
  rw [← he] at hp
  linear_combination 4 * e * hp

theorem plus : ∃ k : ℕ, m^2 + d*n^2 = k^2 := by
  rw [← isSquare_iff_exists_sq, ← Rat.isSquare_natCast_iff]
  push_cast
  exact h.shifted d rfl

theorem minus : ∃ k : ℕ, m^2 = d*n^2 + k^2 := by
  have sq : IsSquare ((m : ℤ)^2 + -(d : ℤ)*n^2) := by
    rw [← Rat.isSquare_intCast_iff]
    push_cast
    exact h.shifted (-d) (by simp)
  rw [isSquare_iff_exists_sq] at sq
  obtain ⟨k,hk⟩ := sq
  refine ⟨k.natAbs, ?_⟩
  zify
  rw [sq_abs]
  linear_combination hk

theorem cop_d (hd : Squarefree d) : m.Coprime d := by
  let c := m.gcd d
  have cm : c ∣ m := Nat.gcd_dvd_left ..
  have cd : c ∣ d := Nat.gcd_dvd_right ..
  have cn : c.Coprime n := h.cop.of_dvd_left cm
  obtain ⟨k,e⟩ := h.plus
  have ck : c ∣ k^2 := by
    rw [← e]
    exact dvd_add (dvd_pow cm (by decide)) (dvd_mul_of_dvd_left cd _)
  have ck₁ : c ∣ k := (hd.squarefree_of_dvd cd).isRadical _ _ ck
  have sq : c^2 ∣ d := by
    apply (cn.pow 2 2).dvd_of_dvd_mul_right
    rw [Nat.dvd_add_iff_right (pow_dvd_pow_of_dvd cm 2), e]
    exact pow_dvd_pow_of_dvd ck₁ 2
  rw [pow_two] at sq
  exact Nat.isUnit_iff.mp (hd _ sq)

theorem even_den (hd : Squarefree d) : Even n := by
  obtain ⟨k,hk⟩ := h.plus
  obtain ⟨l,hl⟩ := h.minus
  have mod (t : ℕ) : t^2 % 4 ≤ 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt t (by decide : 0 < 4)
    interval_cases t % 4 <;> decide
  have a := mod m
  have b := mod k
  have c := mod l
  have dvd : 2^2 ∣ d*n^2 := by norm_num; omega
  by_contra hn
  have cop := Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hn)
  have dvd' := (cop.pow 2 2).dvd_of_dvd_mul_right dvd
  exact (by decide : (2:ℕ) ≠ 1) (Nat.isUnit_iff.mp (hd 2 dvd'))

theorem odd_num (hd : Squarefree d) : Odd m :=
  Nat.coprime_two_right.mp (h.cop.of_dvd_right ((h.even_den hd).two_dvd))

theorem even_den_sq (hd : Squarefree d) : Even (d * n^2) := by
  simpa [sq] using ((h.even_den hd).mul_right n).mul_left d

theorem lt (hd : Squarefree d) : d*n^2 < m^2 := by
  obtain ⟨_,e⟩ := h.minus
  refine lt_of_le_of_ne (by omega) (fun eq => ?_)
  have even := h.even_den_sq hd
  rw [eq] at even
  exact (Nat.not_even_iff_odd.mpr ((h.odd_num hd).pow)) even

theorem good (hd : Squarefree d) : Good (P+P) (m^2) (d*n^2) where
  pos := Nat.mul_pos (NeZero.pos _) (pow_pos h.den_pos _)
  lt := h.lt hd
  cop := ((h.cop_d hd).mul_right (h.cop.pow_right _)).pow_left _
  odd := ((h.odd_num hd).pow).add_even (h.even_den_sq hd)
  eqn := by rw [h.eqn]; push_cast; rw [div_pow]; simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem bounds (hd : Squarefree d) :
    Real.log m / 2 ≤ H P ∧ H P ≤ Real.log m / 2 + Real.log 4 / 12 := by
  have := (h.good hd).bounds
  rw [H_dup, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at this
  constructor <;> linarith

end Abscissa

theorem H_pos (hd : Squarefree d) (h : P+P ≠ 0) : 0 < H P := by
  obtain ⟨m,n,a⟩ := exists_abscissa h
  refine lt_of_lt_of_le (half_pos (Real.log_pos ?_)) (a.bounds hd).1
  have : 1 < m^2 := lt_of_le_of_lt (a.good hd).pos (a.lt hd)
  exact_mod_cast show 1 < m by nlinarith

theorem tors_iff (hd : Squarefree d) (P : (E d).pts ℚ) :
    P ∈ Submodule.torsion ℤ _ ↔ P+P = 0 := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨n,hn⟩,h⟩
    by_contra hz
    have pos : 0 < H (n • P) :=
      (H_zsmul n P).symm ▸ mul_pos
        (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))) (H_pos hd hz)
    exact pos.ne' (by rw [show n • P = 0 from h, H_zero])
  · intro h
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    exact (two_smul ℤ P).trans h

theorem two_card (d : ℕ) [NeZero d] (K : Type) [Field K] [Algebra ℚ K] :
    ({P : (E d).pts K | P+P = 0} : Set _).ncard = 4 := by
  rw [show ({P : (E d).pts K | P+P = 0} : Set _) =
    {0, D d K, Dplus d K, Dminus d K} from Set.ext two_E]
  have := Algebra.charZero_of_charZero ℚ K
  have d₁ : D d K ≠ Dplus d K :=
    ne_of_apply_ne x (by simpa using (dne d K).symm)
  have d₂ : D d K ≠ Dminus d K :=
    ne_of_apply_ne x (by simpa using (neg_ne_zero.mpr (dne d K)).symm)
  have d₃ : Dplus d K ≠ Dminus d K :=
    ne_of_apply_ne x (by rw [x_Dplus,x_Dminus]; have := dne d K; grind)
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
  all_goals simp [d₁,d₂,d₃, Ne.symm (D_ne d K), Ne.symm (Dplus_ne d K), Ne.symm (Dminus_ne d K)]

theorem tors_count (hd : Squarefree d) : (E d).torsCount = 4 := by
  change Nat.card ↥(Submodule.torsion ℤ ((E d).pts ℚ) : Set ((E d).pts ℚ)) = 4
  rw [Nat.card_coe_set_eq, show (Submodule.torsion ℤ ((E d).pts ℚ) : Set ((E d).pts ℚ)) = {P | P+P=0}
    from Set.ext (tors_iff hd)]
  exact two_card d ℚ


theorem sf7 : Squarefree (7:ℕ) := (by decide : Nat.Prime 7).squarefree

theorem H_G_pos : 0 < H G :=
  H_pos sf7 (by rw [Ne, dup_zero_E G, y_G]; norm_num)

open Real in
private theorem H_G_lt {P : (E 7).pts ℚ} (h : P+P ≠ 0) : H G < 4 * H P := by
  have hi := G_good.bounds.2
  rw [H_add_root _ ((dup_zero_E _).mpr (y_Dplus ..)), Nat.cast_ofNat] at hi
  obtain ⟨m,n,a⟩ := exists_abscissa h
  have hn : 2 ≤ n := Nat.le_of_dvd a.den_pos (a.even_den sf7).two_dvd
  have hm : 6 ≤ m := by nlinarith [a.lt sf7]
  have lo := (a.bounds sf7).1
  have le := Real.log_le_log (by norm_num) (show (6:ℝ) ≤ m by exact_mod_cast hm)
  have lt := Real.log_lt_log (by positivity) (show (16:ℝ)^3 * 4 < 6^6 by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at lt
  push_cast at lt
  linarith only [hi,lo,le,lt]


theorem H_zero_of_dup (h : P+P = 0) : H P = 0 := by
  simpa using H_add_root 0 h

theorem G_primitive (P : (E 7).pts ℚ) (n : ℤ)
    (h : G - n • P ∈ Submodule.torsion ℤ _) :
    n = 1 ∨ n = -1 := by
  have ht := (tors_iff sf7 _).mp h
  have ht' := H_add_root (n • P) ht
  rw [add_sub_cancel, H_zsmul] at ht'
  have nz : n ≠ 0 := by rintro rfl; simp at ht'; exact H_G_pos.ne' ht'
  have he : P+P ≠ 0 := by intro he; simp [H_zero_of_dup he] at ht'; exact H_G_pos.ne' ht'
  by_contra! hn
  have hle : 4 ≤ n^2 := by
    rcases (show n ≤ -2 ∨ n ≥ 2 by omega) with h | h <;> nlinarith
  exact (H_G_lt he).not_ge (ht'.symm ▸ mul_le_mul_of_nonneg_right
    (by exact_mod_cast hle) (H_pos sf7 he).le)

attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul in
theorem mw_G_of_rank (h : (E 7).rank = 1) : IsMWBasis (fun _ : Fin 1 => G) := by
  obtain ⟨v,b,hb⟩ := (E 7).exists_isMWBasis_of_rank h
  let T := Submodule.torsion ℤ ((E 7).pts ℚ)
  let n := b.repr (T.mkQ G) 0
  have hn : n • b 0 = T.mkQ G := by simpa [n] using b.sum_repr (T.mkQ G)
  have ht : G - n • v 0 ∈ T := by
    rw [← T.ker_mkQ, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero, ← hn, hb]
  let hu := Int.isUnit_iff.mpr (G_primitive _ _ ht)
  refine ⟨b.unitsSMul (fun _ => hu.unit), fun i => ?_⟩
  rw [Subsingleton.elim i 0, Module.Basis.unitsSMul_apply]
  exact hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
