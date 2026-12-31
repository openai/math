module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent.Layout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Echo

/-!
# Approximating echo columns

Paper 1, `mixed:sections`. We approximate echoes (center and exterior columns)
by Laurent combinations on a layout excluding the exterior pole. Rate, costs,
and field of definition are controlled.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent

open Filter Literal Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p} {E : Subfield (Cp p)} {o v w : Pt P} {b : Pin p}
  {G : Layout (Cp p)} {n N : ℕ}

open Pin

namespace Frame

/-! Expose coefficient bounds for the decomposition in
`Literal.Panel.Fraction`, `Parts.center_pure`. -/

private def term (k r : ℕ) (y : Pt P) : K :=
  ((P.F.coeff k).eval y.z * y.u ^ (k-1-r)) / diffU y y

private theorem term_control (hE : BaseField P E) (k r : ℕ) :
    Control Set.univ 2 E (term k r (P := P)) where
  bound y _ := by
    have hn : ‖y.u ^ (k-1-r)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) y.norm_u
    rw [term, norm_div]
    exact (div_le_div₀ zero_le_one (Ultra.left ((P.bound k).eval y.norm_z) hn)
      (by norm_num) (le_diffU y)).trans (by norm_num)
  over y _ hy :=
    E.div_mem (E.mul_mem (eval_mem (hE.eqn k) hy.1) (E.pow_mem hy.2 _))
      (diffU_mem hE hy hy)
  reg {Ω A y} _ hy _ :=
    A.div (A.mul (A.poly_eval hy.1 _) (A.pow hy.2 _)) (hy.diffU hy) (by norm_num)
      (fun _ => le_diffU _)

private theorem coef_term (hE : BaseField P E) (j : ℕ) :
    b.coef v (fun y => numerator y w) j =
      ∑ k ∈ Finset.range (P.F.natDegree + 1),
        ∑ r ∈ Finset.range k, b.coef v (term k r) j * w.u ^ r := by
  let D := diskArena K
  have hnum (y : Pt P) :
      numerator y w = ∑ k ∈ Finset.range (P.F.natDegree + 1),
        ∑ r ∈ Finset.range k, term k r y * w.u ^ r := by
    rw [numerator]
    conv_lhs => enter [1]; rw [diffU]
    simp only [gs, Finset.mul_sum, Finset.sum_div, term]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have ht (k r : ℕ) : b.On v (term k r) :=
    ((term_control hE k r).small (fun _ _ _ _ => trivial) (Set.mem_univ v)).reg
  have hg (k r : ℕ) : b.On v (fun y => term k r y * w.u ^ r) :=
    D.mul (ht k r) (D.const _)
  simp_rw [hnum]
  rw [coef_sum]
  · simp_rw [coef_sum (fun r _ => hg _ r), coef_mul_const (ht ..)]
  · exact fun _ _ => D.sum (fun _ _ => hg ..)

/-- It suffices to approximate polynomial terms of the center column, even after
a multiplier `a`. One coefficient cost `(2R)^n`; no summation loss. -/
theorem fits_center_mul {I : Type} [Fintype I] {L : Frame K (Pt P) I}
    (hE : b.FieldOK P L.field) (hv : Over L.field v)
    {a : Pt P → K} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h : ∀ k < n, ∀ r < P.F.natDegree,
      L.Fits B ε (fun w => (w.z - v.z)^k * w.u^r * a w))
    {i : ℕ} (hi : i < n) :
    L.Fits ((2*b.R)^n * B) ((2*b.R)^n * ε) (fun w => b.center v n i w * a w) := by
  have := b.R_pos
  unfold Pin.center
  simp only [coef_term hE.toBaseField, Finset.sum_mul]
  refine .sum (by positivity) (by positivity) fun j hj =>
    .sum (by positivity) (by positivity) fun k hk =>
      .sum (by positivity) (by positivity) fun r hr => ?_
  simp only [Finset.mem_range] at hj hk hr
  have hc := term_control hE.toBaseField k r
  have hg : Panel.Guard b (Set.univ : Set (Pt P)) := fun _ _ _ _ => trivial
  have hn : ‖b.coef v (term k r) j‖ ≤ (2*b.R)^n := by
    refine ((hc.small hg (Set.mem_univ v)).coef j).trans ?_
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ (by norm_num) (by omega))
      (pow_le_pow_right₀ b.R_ge (by omega)) (by positivity) (by positivity)
  refine ((h (j + (n-1-i)) (by omega) r (by omega)).mul
    (hc.coef_mem hg hE (Set.mem_univ v) hv j) hn).congr ?_
  intro w _
  rw [pow_add]
  ring

end Frame

namespace Layout

abbrev table (G : Layout K) (P : Panel p) (E : Subfield K) (N : ℕ) :=
  G.frame E (Pt.z (P := P)) Pt.u N P.F.natDegree

/-- Pin is finer than all the gauges. -/
@[expose]
def Fine (G : Layout K) (b : Pin p) : Prop := ∀ i, ‖b.a‖ < ‖G.rad i‖

theorem Fine.guard (hf : G.Fine b) : Panel.Guard b {w : Pt P | G.Guard w.z} := by
  intro w hw v hd
  exact Guard.stable hw (fun i => ((dist_eq_norm ..).symm.le.trans
    ((dist_z v w).trans hd)).trans_lt (hf i))

theorem Fine.far (hf : G.Fine b) (hv : ¬ G.Guard v.z) (hw : G.Guard w.z) :
    ‖b.a‖ < dist v w :=
  lt_of_not_ge (fun hd => hv (hf.guard hw hd))

@[expose]
def base (b : Pin p) := (2*b.R) * b.R

theorem base_one (b : Pin p) : 1 ≤ base b :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) b.R_ge) b.R_ge

theorem fits_center (d : G.Descends E)
    (hE : b.FieldOK P E) (ho : Over E o) (hN : n ≤ N) {i : ℕ} (hi : i < n) :
    (G.table P E N).Fits (base b ^ n) 0 (b.center o n i) := by
  have := b.R_pos
  refine (fun h => ?_) (Frame.fits_center_mul (L := G.table P E N) hE ho
    (a := fun _ => 1) (show 0 ≤ b.R ^ n by positivity) le_rfl ?_ hi)
  · simpa only [base, mul_pow, mul_zero, mul_one] using h
  · intro k hk r hr
    simp only [mul_one]
    exact (fits_poly d ho.1 o.norm_z (hk.trans_le hN) hr).mono (one_le_pow₀ b.R_ge) le_rfl

private def factorAt (o v : Pt P) (n : ℕ) (w : Pt P) : K :=
  (w.z - v.z)⁻¹ ^ n * (w.z - o.z)^n

private theorem coef_echo (hE : BaseField P E) (hz : w.z - v.z ≠ 0)
    (hd : ‖b.a‖ < dist v w) {i : ℕ} (hi : i < n) :
    b.coef v (fun y => echo o n y w) i = b.center v n i w * factorAt o v n w := by
  have hr := ((pair_cauchy hE hd).swap.small (dist_comm v w).le).reg
  rw [center_far hE hd le_rfl hi, Pin.outer, jet_center _ hi]
  unfold echo factorAt
  rw [coef_mul_const hr, coef_mul_const hr, mul_assoc, ← mul_assoc ((w.z - v.z)^n),
    ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

private theorem cancel (hz : w.z - v.z ≠ 0) {k : ℕ} (hk : k ≤ n) (r : ℕ) :
    (w.z - o.z)^n * ((w.z - v.z)⁻¹ ^ (n-k) * w.u^r) =
    (w.z - v.z)^k * w.u^r * factorAt o v n w := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold factorAt
  rw [Nat.add_sub_cancel_left, pow_add ((w.z - v.z)⁻¹)]
  rw [inv_pow _ k]
  field_simp

theorem fits_outer (hf : G.Fine b) (d : G.Descends E)
    (hE : b.FieldOK P E) (ho : Over E o) (hv : Over E v)
    {a : G.Axis} (ha : ¬ G.allows a v.z)
    {s : ℕ} (hN : s + n < N) (i : ℕ) :
    (G.table P E N).Fits (base b ^ n) (base b ^ n * ‖G.ratio a v.z‖ ^ s)
      (b.outer o v n i) := by
  have := b.R_pos
  have hb : 0 < base b := zero_lt_one.trans_le (base_one b)
  have hz (w : Pt P) (hw : G.Guard w.z) : w.z - v.z ≠ 0 :=
    sub_ne_zero.mpr (fun e => ha (e ▸ hw a))
  unfold Pin.outer Pin.jet
  simp only [mul_comm _ (shiftCoeff ..)]
  refine .sum (by positivity) (by positivity) fun j hj => .unit_mul ?_
    (shiftCoeff_mem (E.sub_mem ho.1 hv.1) ..)
    (norm_shiftCoeff (Ultra.sub o.norm_z v.norm_z) ..)
  have hj' := Finset.mem_range.mp hj
  rw [base, mul_pow, mul_assoc]
  refine (Frame.fits_center_mul hE hv (a := factorAt o v n) (by positivity)
    (by positivity) ?_ hj').congr ?_
  · intro k hk r hr
    exact (fits_product d Pt.norm_u ho.1 o.norm_z hv.1 v.norm_z ha
      (inv_anti₀ b.pos (hf a).le) le_rfl (Nat.sub_le n k) hN hr).congr
      (fun w hw => cancel (hz w hw) hk.le _)
  · intro w hw
    exact (coef_echo hE.toBaseField (hz w hw) (hf.far (fun h => ha (h _)) hw) hj').symm

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent
