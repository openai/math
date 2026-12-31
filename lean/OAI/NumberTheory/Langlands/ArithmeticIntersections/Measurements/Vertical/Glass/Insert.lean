module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Binom

/-!
Extraction after inserting a fresh oscillator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

open MvPolynomial

variable {M : Osc p L} {o : Var}

theorem free_of_uses {P} (ho : o ∉ M.dom) (h : Uses (p := p) P M.dom) : Free o P :=
  h.mono (by rintro _ hx rfl; exact ho hx)

theorem powers_free (h : M.Valid) (ho : o ∉ M.dom) (l) (j : Ix) :
    Free o (M.powers l (j.erase o)) := by
  apply uses_prod
  intro a ha
  have ne : a ≠ o := by rintro rfl; simp at ha
  apply Uses.pow
  exact (uses_X.mpr ne).add (free_of_uses ho ((h.prior _ _).mono fun _ h ↦ h.1))

theorem insert_off (M : Osc p L) (r Z) {a} (hne : a ≠ o) :
    (M.insert o r Z).port a = M.port a ∧
    (M.insert o r Z).delta a = M.delta a := by
  by_cases h : a ∈ M.dom
  · simp [Osc.insert, Osc.union,h]
  · rw [(M.outside a h).1,(M.outside a h).2]
    exact (M.insert o r Z).outside a (by simp [hne,h])

theorem powers_insert (ho : o ∉ M.dom) (r Z l j) :
    (M.insert o r Z).powers l j =
      M.powers l (j.erase o) * (X o + Z l) ^ (j o) := by
  conv_lhs => rw [←Finsupp.erase_add_single o j, Osc.powers_add, Osc.powers_single,
      Osc.power, Osc.insert_delta ho]
  congr 1
  unfold Osc.powers Finsupp.prod
  refine Finset.prod_congr rfl fun a ha ↦ ?_
  have ne : a ≠ o := by rintro rfl; simp at ha
  simp only [Osc.power,(insert_off M r Z ne).2]

variable {Z Z' : L → Poly p Var} {D P : Poly p Var} {l : L}

theorem degree_insert (h : M.Valid) (ho : o ∉ M.dom) (hz : Free o (Z l))
    (r P j) : degreeOf o (P * (M.insert o r Z).powers l j) ≤ degreeOf o P + j o := by
  rw [powers_insert ho]
  have e : degreeOf o (X o + Z l) ≤ 1 :=
    (degreeOf_add_le ..).trans (max_le (by simp) ((free_degree hz).trans (Nat.zero_le _)))
  exact (degreeOf_mul_le ..).trans (add_le_add le_rfl
    ((degreeOf_mul_le ..).trans ((add_le_add (free_degree (powers_free h ho _ _))
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ e))).trans (by simp))))

theorem ex_support (h : M.Valid) (ho : o ∉ M.dom) (hz : Free o (Z l))
    (hp : Free o P) {r i j} (hne : (M.insert o r Z).ex l i j P ≠ 0) :
    i o ≤ j o := by
  have h' := degreeOf_le_iff.mp (degree_insert h ho hz r P j) i (mem_support_iff.mpr hne)
  have := free_degree hp
  omega

/-- Same stamp, translated transition pays a power-end shift. -/
theorem ex_power (ho : o ∉ M.dom) (hz : Z l = Z' l + D)
    (r i) (j : Ix) (P) {n : ℕ} (hn : j o ≤ n) :
    (M.insert o r Z).ex l i j P =
      ∑ b ∈ Finset.range (n+1),
        (M.insert o r Z').ex l i (j.erase o + Finsupp.single o b) (P * binom (j o) b D) := by
  simp only [Osc.ex_apply, powers_insert ho, hz]
  rw [←add_assoc, binom_sum _ D hn, Finset.mul_sum, Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have eq : Finsupp.erase o (j.erase o + Finsupp.single o b) = j.erase o := by
    ext; simp [Finsupp.erase_apply]
  rw [eq,Finsupp.add_apply,Finsupp.erase_same,Finsupp.single_eq_same,zero_add]
  congr 1
  ring

/-- Simultaneous translation of the transition and stamp pays a row-end shift. -/
theorem ex_row (h : M.Valid) (ho : o ∉ M.dom) (hz : Z l = Z' l + D)
    (free : Free o (Z' l)) (hd : Free o D) (r i) (j : Ix) (P)
    {n : ℕ} (hn : degreeOf o P + j o ≤ n) :
    (M.insert o r Z).ex l i j (shearPoly o D P) =
      ∑ b ∈ Finset.range (n+1),
        (M.insert o r Z').ex l (i.erase o + Finsupp.single o b) j (P * binom b (i o) D) := by
  trans (shearPoly o D (P * (M.insert o r Z').powers l j)).coeff i
  · rw [Osc.ex_apply,powers_insert ho,powers_insert ho, hz,map_mul,map_mul,map_pow,map_add,
      free_fix (powers_free h ho _ _), free_fix free,
      show shearPoly o D (X o) = X o + D by simp [shearPoly],
      add_assoc, add_comm D]
  rw [coeff_shear hd i ((degree_insert h ho free _ _ _).trans hn)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Osc.ex_apply,mul_right_comm]

/-- Extraction independent of port parameters with same ordering of ends. -/
theorem extract_port (ho : o ∉ M.dom) {r r' : Port} (h : r.rowFirst = r'.rowFirst) (l) :
    (M.insert o r Z).extract l = (M.insert o r' Z).extract l := by
  have e (y x) : (M.insert o r Z).rowIx y x = (M.insert o r' Z).rowIx y x := by
    ext a
    rw [Osc.rowIx_apply,Osc.rowIx_apply]
    by_cases ha : a = o
    · rw [ha,Osc.insert_port ho,Osc.insert_port ho,h]
    · rw [(insert_off M _ _ ha).1,(insert_off M _ _ ha).1]
  funext y x
  apply LinearMap.ext
  intro P
  simp only [Osc.extract_apply,Osc.ex_apply,powers_insert ho,Osc.powerIx,e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
