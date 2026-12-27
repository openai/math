module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Height
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.PythagoreanTriples

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Common

def P : (E 34).pts ℚ := pt 34 (-2) 48 (by norm_num)
def Q : (E 34).pts ℚ := pt 34 (-16) 120 (by norm_num)

theorem sf34 : Squarefree (34:ℕ) := by decide +kernel

private theorem bound17 {x y a : ℤ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (ht : PythagoreanTriple x y a) (hcop : Int.gcd x y = 1) (hodd : Odd x)
    (hdvd : 17 ∣ x*y) :
    145 ≤ a ∧ (a = 145 → x = 17 ∧ y = 144) := by
  obtain ⟨u,v,rfl,rfl,rfl,_,_,hu⟩ := ht.coprime_classification' hcop (by rcases hodd with ⟨_,h⟩; omega) ha
  have hv : 0 < v := pos_of_mul_pos_right hy (by positivity)
  have huv : v < u := by nlinarith
  have s : 17 ≤ u+v := by
    have p : Prime (17 : ℤ) := by norm_num; decide
    rw [sq_sub_sq, p.dvd_mul, p.dvd_mul, p.dvd_mul, p.dvd_mul] at hdvd
    rcases hdvd with (h|h)|((h|h)|h)
    all_goals have := Int.le_of_dvd (by omega) h; omega
  have d : 1 ≤ u-v := by omega
  constructor
  · nlinarith only [s, d]
  intro he
  have : u+v ≤ 17 := by nlinarith only [s,d,he]
  have : u-v ≤ 1 := by nlinarith only [s,d,he]
  rw [show u=9 by omega, show v=8 by omega]
  decide

variable {R : (E 34).pts ℚ} {a d : ℕ}

/-- The half-sum and half-difference give this primitive triangle.
-/
theorem triangle (h : Abscissa R a d) :
    ∃ x y : ℤ, 0 < y ∧ y < x ∧ Odd (x+y) ∧
     PythagoreanTriple x y a ∧ x*y = 17 * (d:ℤ)^2 ∧ Int.gcd x y = 1 := by
  obtain ⟨k,hk⟩ := h.plus
  obtain ⟨l,hl⟩ := h.minus
  have e := h.even_den_sq sf34
  have o : Odd (a^2) := (h.odd_num sf34).pow
  have ok : Odd k := by simpa [sq,Nat.odd_mul] using (hk ▸ o.add_even e : Odd (k^2))
  rw [hl] at o
  have ol : Odd l := by
    have odd : Odd (l^2) := by simpa [Nat.even_add, ← Nat.not_even_iff_odd, e] using o
    simpa [sq,Nat.odd_mul] using odd
  have op : 0 < l := ol.pos
  have dp := h.den_pos
  have kl : l < k := by nlinarith only [op,dp,hk,hl]
  let x := ((k:ℤ) + l) / 2
  let y := (k:ℤ)-x
  have ek : x+y = k := by omega
  have el : x-y = l := by rcases ok with ⟨_,h⟩; rcases ol with ⟨_,h⟩; omega
  zify at hk hl
  rw [← ek] at hk
  rw [← el] at hl
  have t : (a:ℤ)^2 = x^2 + y^2 := by linarith
  have p : x*y = 17 * (d:ℤ)^2 := by linarith
  refine ⟨x,y,by omega,by omega,ek.symm ▸ ok.natCast,?_,p,?_⟩
  · simpa [PythagoreanTriple, ← sq] using t.symm
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    have c : IsCoprime ((a:ℤ)^2) (34 * (d:ℤ)^2) := by
      exact_mod_cast (h.good sf34).cop
    rw [t, show 34 * (d:ℤ)^2 = 2 * (x*y) by rw [p]; ring] at c
    obtain ⟨u,v,c⟩ := c
    exact ⟨u*x, u*y + 2*v*x, by linear_combination c⟩

theorem hypotenuse (h : Abscissa R a d) :
    145 ≤ a ∧ (a = 145 → d = 12) := by
  obtain ⟨x,y,hy,hxy,o,t,p,c⟩ := triangle h
  have hx := hy.trans hxy
  have ha : (0:ℤ) < a := by exact_mod_cast h.num_pos
  have h17 : 17 ∣ x*y := by rw [p]; simp
  have b : 145 ≤ (a:ℤ) ∧ ((a:ℤ) = 145 → x=144 ∧ y=17) := by
    by_cases ox : Odd x
    · obtain ⟨lo,e⟩ := bound17 hx hy ha t c ox h17
      exact ⟨lo,fun he => by obtain ⟨rfl,rfl⟩ := e he; omega⟩
    have oy : Odd y := by simpa [Int.odd_add,ox] using o
    simpa only [and_comm] using bound17 hy hx ha t.symm ((Int.gcd_comm ..).trans c) oy
      (by rwa [mul_comm])
  refine ⟨by omega,fun he => ?_⟩
  obtain ⟨rfl,rfl⟩ := b.2 (by omega)
  zify
  nlinarith

theorem abs_P : Abscissa P 145 12 :=
  ⟨by decide, by decide, by decide, by rw [x_dup]; norm_num [P]⟩

theorem abs_Q : Abscissa Q 353 60 :=
  ⟨by decide, by decide, by decide, by rw [x_dup]; norm_num [Q]⟩

open Real

theorem lower (h : R ∉ Submodule.torsion ℤ _) : 7/3 < H R := by
  obtain ⟨a,d,abs⟩ := exists_abscissa (mt (tors_iff sf34 R).mpr h)
  have b := (hypotenuse abs).1
  refine lt_of_lt_of_le ?_ (abs.bounds sf34).1
  have l := Real.log_le_log (by positivity) (show (2:ℝ)^7 ≤ a by exact_mod_cast (show 2^7 ≤ a by omega))
  rw [log_pow] at l
  push_cast at l
  linarith [Real.log_two_gt_d9]

theorem test_bounds : H P < 4 ∧ H Q < 4 := by
  have hi {R : (E 34).pts ℚ} {a d : ℕ} (h : Abscissa R a d) (hb : (a:ℝ) ≤ 2^9) : H R < 4 := by
    have := h.num_pos
    have l := Real.log_le_log (by positivity) hb
    rw [log_pow] at l
    refine lt_of_le_of_lt (h.bounds sf34).2 ?_
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast at *
    linarith [Real.log_two_lt_d9]
  exact ⟨hi abs_P (by norm_num), hi abs_Q (by norm_num)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
