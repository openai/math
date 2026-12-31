module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process

/-!
Instantaneous costs and a wire estimate for oscillator DAGs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type} {D : ProbeData.{1}}

namespace Wire

variable {f : Frame s} {r : Reader s (QpBar p) N D} (law : r.Law (localBudget f p))

private lemma oneTag (x : Book N) :
    Tags.one = Tags.single x (fun _ : Unit ↦ 0) := by
  unfold Tags.one Tags.single
  congr 1
  apply Tensor.Format.ext
  intro y a b
  rw [Tensor.Format.single_eqAt]
  exact iff_of_true trivial (fun _ ↦ Subsingleton.elim _ _)

include law in
lemma instant {A B : Bundle s} {t} (ha : A.At t) (hb : B.At t)
    {g} (hg : Allowed (localBudget f p) A B g)
    (c : ℝ)
    (h : ∀ c' > c, ∀ᶠ i in s.U, ∀ y x, (localBudget f p).le i (g i y x)
      (c' - (A.score i x + B.score i y))) :
    r.cost A B g ≤ c := by
  rw [Reader.cost,oneTag (0,t)]
  refine law.instant _ _ _ (fun i ↦ by rw [ha i]) (fun i ↦ by rw [hb i])
    hg.grade (fun _ ↦ hg) c ?_
  intro c' hc _
  simpa only [add_zero] using h c' hc

include law in
lemma tie (X : Space s) (t) (c d : Scores X)
    (h : ∀ i j, c.val i j + d.val i j ≤ 0) :
    r.wire X t t c d ≤ (0 : ℝ) := by
  rw [Reader.wire]
  refine instant law (A := .leaf X t c) (B := .leaf X t d) (t := t)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ⟨rfl,?_⟩ _ ?_
  · refine (localBudget f p).adm_mono (localBudget f p).adm_bool (.of_forall ?_)
    rintro i _ ⟨y,x,rfl⟩
    split <;> simp
  · refine fun c' hc ↦ .of_forall fun i y x ↦ ?_
    rw [Bundle.score_leaf,Bundle.score_leaf]
    split
    · subst y
      exact (localBudget f p).le_mono ((localBudget f p).le_one _)
        (sub_nonneg.mpr ((h i x).trans hc.le))
    · exact (localBudget f p).le_zero _ _

lemma lim_mem {g : s.ι → ℝ} {a b} (h : ∀ i, g i ∈ Set.Icc a b) :
    s.lim g ∈ Set.Icc a b := by
  have hh : Set.Icc a b ∈ s.U.map g := show ∀ᶠ i in s.U, g i ∈ Set.Icc a b from .of_forall h
  obtain ⟨x,hx,hg⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
  rwa [Scale.lim, (show Tendsto g s.U (nhds x) from hg).limUnder_eq]

/-- Truncated geometric sum estimate. -/
lemma geom {z : ℝ} (hz : 0 < z) (m : ℕ) :
    ∑ j : Fin m, Real.exp (j.val * -z) ≤ 1 + 1/z := by
  have hx : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  simp only [Real.exp_nat_mul]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
  rw [← Finset.sum_range, geom_sum_mul_neg]
  refine (sub_le_self _ (by positivity)).trans ?_
  have h : (z+1) * Real.exp (-z) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos z)).mpr (Real.add_one_le_exp z)
  field_simp
  linarith only [h]

lemma damp_sum (f : Frame s) (n : ℕ) {h a b : ℝ} (hh : 0 < h) (hab : 0 < a+b) (i) :
    (∑ᶠ j : Fin (n * f.k i + 1),
      Real.exp ((-(a * f.pos i j) + -(b * f.pos i j)) / h)) / (s.K i : ℝ) ^ 1
      ∈ Set.Icc (0 : ℝ) (1 + h/(a+b)) := by
  have hk : 0 < (f.k i : ℝ) := by exact_mod_cast f.k_pos i
  have hK : 1 ≤ (s.K i : ℝ) := by exact_mod_cast (s.K_pos i : 1 ≤ _)
  let z := (a+b) / (h * f.k i)
  have he (j : ℕ) : (-(a * f.pos i j) + -(b * f.pos i j)) / h = j * -z := by
    unfold z Frame.pos
    ring
  simp only [he,finsum_eq_sum_of_fintype,pow_one]
  constructor
  · positivity
  rw [div_le_iff₀ (by positivity)]
  refine (geom (div_pos hab (mul_pos hh hk)) _).trans ?_
  rw [one_div,inv_div,mul_div_right_comm,add_mul,one_mul]
  exact add_le_add hK (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (f.k_le i))
    (div_pos hh hab).le)

/-- Uniform fee for a wire with opposed linear scores of total negative slope. -/
def fee (t u a b : ℝ) := (u-t) * (1 + (u-t)/(a+b))

include law in
lemma bound {t u a b : ℝ} (ht : t ≤ u) (hab : 0 < a+b) (n) :
    r.wire (f.space n) t u (-f.linear n a) (-f.linear n b) ≤ (fee t u a b : ℝ) := by
  rcases ht.eq_or_lt with rfl|hlt
  · have h (i : s.ι) (j : Fin (n * f.k i + 1)) :
        -(a * f.pos i j) + -(b * f.pos i j) ≤ 0 := by
      rw [← neg_add, ← add_mul]
      exact neg_nonpos.mpr (mul_nonneg hab.le (f.pos_mem n i j).1)
    rw [fee,sub_self,zero_mul]
    exact tie law _ _ _ _ h
  · rw [law.wire _ _ _ hlt]
    have hm := lim_mem (damp_sum f n (sub_pos.mpr hlt) hab)
    dsimp only
    split
    · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left
        ((Real.log_le_self hm.1).trans hm.2) (sub_nonneg.mpr hlt.le))

end Wire
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
