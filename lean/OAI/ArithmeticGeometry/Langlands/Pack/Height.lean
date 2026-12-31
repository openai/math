module

public import OAI.ArithmeticGeometry.Langlands.Pack.Separation

/-!
# Log-width stocks, coordinate height & a stock determinant bound

Further preliminaries for number boxes.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Real Finset

theorem exp_add_one_pair (x : ℝ) : exp x + exp x ≤ exp (x+1) := by
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

theorem bump_mono (K : Type) [NormedField K] {x y : ℝ} (h : x ≤ y) :
    bump K x ≤ bump K y := by
  unfold bump; split <;> simp [h]

namespace NF

variable {E : Type} [Field E] [NumberField E] {L R : ℝ} {x y : E}

/-- Log coordinate height. -/
def htE (x : E) : ℝ :=
  univ.sup' univ_nonempty (fun i ↦ ht (coord x i))

theorem htE_le : htE x ≤ L ↔ ∀ i, ht (coord x i) ≤ L := by simp [htE, sup'_le_iff]

theorem le_htE (x : E) (i : Axis E) : ht (coord x i) ≤ htE x :=
  htE_le.mp le_rfl _

theorem htE_nonneg (x : E) : 0 ≤ htE x :=
  (ht.nonneg _).trans (le_htE x Classical.ofNonempty)

theorem htE_smul (q : ℚ) (x : E) : htE (q • x) ≤ ht q + htE x := by
  apply htE_le.mpr
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  exact (ht.mul ..).trans (add_le_add le_rfl (le_htE ..))

theorem wide_htE (x : E) : wide x ≤ exp (htE x) := by
  apply wide_le.mpr
  intro i
  exact (ht.norm_cast ℝ _).trans (exp_le_exp.mpr (le_htE ..))

theorem coord_nat_mul (d : ℕ) (x : E) (i : Axis E) :
    coord (d*x) i = d * coord x i := by
  rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem coord_int_mul (z : ℤ) (x : E) (i : Axis E) :
    coord (z*x) i = z * coord x i := by
  rw [← zsmul_eq_mul, map_zsmul, Pi.smul_apply, zsmul_eq_mul]

theorem clear_iff (d : ℕ) :
    IsIntegral ℤ (d*x) ↔ ∀ i, (coord x i).den ∣ d := by
  constructor
  · intro h i
    obtain ⟨z,hz⟩ := icoord h i
    rw [coord_nat_mul] at hz
    obtain ⟨c,-,hc⟩ := ht.witness (coord x i) z d (by simpa)
    exact_mod_cast dvd_of_mul_left_eq c hc.symm
  · intro h
    apply coord_integral
    intro i
    rw [coord_nat_mul]
    obtain ⟨z,hz,-⟩ := ht.lift (h i)
    exact ⟨z,hz⟩

theorem clear (x : E) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ exp (rank E * htE x) ∧ IsIntegral ℤ (d*x) := by
  obtain ⟨d,a,b,c⟩ := ht.clear _ _ (le_htE x)
  exact ⟨d,a,b,(clear_iff _).mpr c⟩

theorem rank_one (E : Type) [Field E] [NumberField E] : (1:ℝ) ≤ rank E := by
  exact_mod_cast rank_pos E

/-- Reservoir: integral elements of bounded log width. -/
def stock (E : Type) [Field E] [NumberField E] (L : ℝ) := plate E (exp L)

structure Fits (x : E) (L : ℝ) : Prop where
  int : IsIntegral ℤ x
  wide : NF.wide x ≤ exp L

theorem mem_stock : x ∈ stock E L ↔ Fits x L :=
  mem_plate.trans ⟨fun h ↦ ⟨h.1,h.2⟩, fun h ↦ ⟨h.int,h.wide⟩⟩

theorem stock_size (E : Type) [Field E] [NumberField E] (h : 0 ≤ L) :
    exp (rank E * L) ≤ (stock E L).card ∧
    ((stock E L).card : ℝ) ≤ exp (rank E * (L+2)) := by
  rw [exp_nat_mul, exp_nat_mul, exp_add, mul_comm]
  obtain ⟨lo,hi⟩ := card_plate E (one_le_exp h)
  exact ⟨lo,hi.trans (by gcongr; linarith [add_one_le_exp 2])⟩

theorem fits_basis (i : Axis E) : Fits (basis E i) 0 :=
  ⟨integral i, by simpa using wide_basis i⟩

namespace Fits

theorem mono (hx : Fits x L) (h : L ≤ R) : Fits x R :=
  ⟨hx.int,hx.wide.trans (exp_le_exp.mpr h)⟩

theorem zero : Fits (0:E) L :=
  ⟨isIntegral_zero, by simp; positivity⟩

theorem neg (hx : Fits x L) : Fits (-x) L :=
  ⟨hx.int.neg, by simpa using hx.wide⟩

theorem add (hx : Fits x L) (hy : Fits y L) : Fits (x+y) (L+1) :=
  ⟨hx.int.add hy.int,(wide_add ..).trans ((add_le_add hx.wide hy.wide).trans (exp_add_one_pair _))⟩

theorem sub (hx : Fits x L) (hy : Fits y L) : Fits (x-y) (L+1) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem cleared {d : ℕ} (hw : NF.wide x ≤ exp L) (hi : IsIntegral ℤ (d*x))
    (hd : (d : ℝ) ≤ exp R) : Fits (d*x) (L+R) := by
  refine ⟨hi,(wide_nat_mul ..).trans ?_⟩
  rw [exp_add, mul_comm (exp L)]
  exact mul_le_mul hd hw (wide_nonneg _) (exp_pos _).le

theorem nat (hx : Fits x L) {d : ℕ} (hd : (d : ℝ) ≤ exp R) : Fits (d*x) (L+R) :=
  cleared hx.wide ((isIntegral_natCast _).mul hx.int) hd

end Fits

variable {K : Type} [NontriviallyNormedField K]

/-- Some bounds with a fixed overhead `C`, suitable for building
number boxes. -/
structure Overhead (f : E →+* K) (C : ℝ) : Prop where
  one : 1 ≤ C
  unit : Fits (1:E) C
  mul : ∀ {x y : E} {L R : ℝ}, Fits x L → Fits y R → Fits (x*y) (L+R+C)
  upper : ∀ {x : E} {L}, Fits x L → ‖f x‖ ≤ exp C * bump K (exp L)
  lower : ∀ {x : E} {L}, Fits x L → x ≠ 0 →
    bump K (exp L) ≤ exp (rank E * L + C) * ‖f x‖
  shell : ∀ r : ℝ, 0 < r → ∃ u : K, ‖u‖ ≤ r ∧ r ≤ ‖u‖ * exp C

private theorem five_bounds (a b c d e : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ a ≤ exp C ∧ b ≤ exp C ∧ c ≤ exp C ∧ d ≤ exp C ∧ e ≤ exp C := by
  let C := max 1 (max a (max b (max c (max d e))))
  refine ⟨C,le_max_left ..,?_⟩
  simp only [← max_le_iff]
  exact (le_max_right ..).trans (add_one_le_exp C |>.trans' (by linarith))

theorem overhead [Ground K] (f : E →+* K) : ∃ C, Overhead f C := by
  obtain ⟨m,hm⟩ := wide_mul_bound E
  obtain ⟨u,hu⟩ := upper_bound f
  obtain ⟨l,hl⟩ := lower_bound f
  obtain ⟨d,-,hd⟩ := shell K
  obtain ⟨C,hc,h1,m',u',l',d'⟩ := five_bounds (wide (1:E)) m u l d
  refine ⟨C,hc,⟨isIntegral_one,h1⟩,?_,?_,?_,?_⟩
  · intro x y L R hx hy
    refine ⟨hx.int.mul hy.int,(hm ..).trans ?_⟩
    rw [exp_add, mul_comm _ (exp C), exp_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul m' hx.wide (wide_nonneg _) (exp_pos _).le)
      hy.wide (wide_nonneg _) (by positivity)
  · intro x L hx
    apply (hu _ _ hx.int hx.wide).trans
    exact mul_le_mul_of_nonneg_right u' (bump_pos K (exp_pos _)).le
  · intro x L hx ne
    apply (hl _ _ hx.int hx.wide (exp_pos _) ne).trans
    rw [exp_add, mul_comm _ (exp C), exp_nat_mul]
    gcongr
  · intro r hr
    obtain ⟨x,a,b⟩ := hd _ hr
    exact ⟨x,a,b.trans (mul_le_mul_of_nonneg_left d' (norm_nonneg _))⟩

end NF
end OAI.ArithmeticGeometry.Langlands.Pack
