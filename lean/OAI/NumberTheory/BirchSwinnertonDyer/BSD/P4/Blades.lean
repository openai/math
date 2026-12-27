module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.BridgeGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Blades
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Interp.Stand

open BSD.P2

variable (B : Stand) (n : ℕ+) (w : ℚ)

/-- Fee by table, as a pole shift. -/
def fee : Pole :=
  (constant B.M * (w : ℝ)) • B.cost n

lemma fee_nonneg (hw : 0 ≤ w) : 0 ≤ B.fee n w :=
  smul_nonneg (mul_nonneg (constant_pos _).le (by exact_mod_cast hw)) (B.cost_nonneg n)

lemma cost_arch (x : AbsPlace) (hx : x.base = .infinite ratInf) :
    B.cost n (.inl x) = B.b (.inl x) := by
  have ha : x.IsArch := hx
  apply level_bound
  rw [ha.abs_natCast]
  exact_mod_cast n.2

lemma fee_arch (x : AbsPlace) (hx : x.base = .infinite ratInf) :
    B.fee n w (.inl x) = constant B.M * (w : ℝ) * B.b (.inl x) := by
  rw [fee, Pole.smul_apply, cost_arch _ _ x hx]

end BSD.P4.Interp.Stand

namespace BSD.P4.Interp.Blades

open BSD.P2

variable (B : Blades) (n : ℕ+) (w : ℚ)

open Classical in
@[instance_reducible] def shape (e : Entry) : Log.Shape :=
  .of (B.Index e n)

lemma admissible (hw : 0 < w) (e : Entry) :
    ((B.table e).table B.S n w).Admissible (B.fee n w) :=
  ((B.windows e n).criteria B.branch (B.paired e) hw).admissible


/-- Bridge with mask admissibility data, for one level and one scale. Index
types are definitionally the same as for the constituent Blades tables;
likewise the eligibility condition is `ok` on the base index. -/
@[instance_reducible] def bridge (hw : 0 < w) : Hol.Bridge where
  P := B.S.pencil n
  w := B.S.width n w
  geom := B.S.isGeom n
  I a := B.shape n (.first a)
  J := B.shape n .last
  K := B.shape n .middle
  A a := (B.table (.first a)).table B.S n w
  B := (B.table .last).table B.S n w
  C := (B.table .middle).table B.S n w
  eligible a := {i : B.Index (.first a) n | B.ok a i.base}
  select i := B.select (i : B.Index .middle n).base
  kill a i hi := by
    change B.Index (.first a) n at i
    obtain ⟨j,hp,hm,h⟩ := B.kill_index a i hi
    exact ⟨j,congrArg (B.S.point n) hp,
      congrArg (fun e : ℕ => (w : ℝ) * e) hm,h⟩
  fee := B.fee n w
  admA a := B.admissible n w hw _
  admB := B.admissible n w hw _
  admC := B.admissible n w hw _

lemma bridge_fee (hw : 0 < w) : (B.bridge n w hw).fee = B.fee n w := rfl

lemma affordable_down (hw : 0 < w) (e : Entry)
    {m : ℕ+} (h : (m : ℕ) ∣ n) (s : Set (B.Index e m)) (x : AbsPlace) :
    ((B.table e).table B.S n w).Affordable x.abs
      (DivTable.Index.down h ⁻¹' s) (B.fee m w (.inl x)) := by
  by_cases hx : x.base = .infinite ratInf
  · rw [B.fee_arch m w x hx, ← B.fee_arch n w x hx]
    exact (B.admissible n w hw e).affordable _ _
  exact ((B.windows e m).criteria B.branch (B.paired e) hw).coarse x hx h s

end BSD.P4.Interp.Blades

namespace BSD.P4.Hol

open BSD.P2

lemma gate_nonneg (F : Finset (Place ℚ)) : 0 ≤ gate F :=
  Finset.sum_nonneg (fun _ _ => Pole.atBase_nonneg _)

lemma gate_mono : Monotone gate := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Pole.atBase_nonneg _)

lemma exists_le_gate (p : Pole) (h : p.IsPin) :
    ∃ (F : Finset (Place ℚ)) (C : ℝ), 0 < C ∧ p ≤ C • gate F := by
  classical
  obtain ⟨C,hC,hp⟩ := p.exists_bound
  let F := p.finite_baseSupport.toFinset
  have h₀ : 0 < C + 1 := by positivity
  refine ⟨F,C+1,h₀,?_⟩
  have h₁ : 0 ≤ (C+1) • gate F := smul_nonneg h₀.le (gate_nonneg _)
  rintro (x|x)
  · by_cases hx : p (.inl x) = 0
    · rw [hx]; exact h₁ _
    have hm : x.base ∈ F := by simpa [F] using Pole.mem_baseSupport hx
    rw [Pole.smul_apply, gate, Pole.sum_apply]
    simp only [Pole.atBase_inl, Finset.sum_ite_eq, hm, _root_.ite_true, mul_one]
    exact (le_abs_self _).trans ((hp _).trans (le_add_of_nonneg_right zero_le_one))
  · rw [h]; exact h₁ _

end BSD.P4.Hol

namespace BSD.P4.Interp.Stand

open BSD.P2

variable (B : Stand) (n : ℕ+)


lemma cost_pow_le (k : ℕ) : B.cost (n ^ k) ≤ (1+(k:ℝ)) • B.cost n := by
  have h₀ : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h₁ := add_nonneg zero_le_one h₀
  unfold cost levelCost
  rw [smul_add]
  apply add_le_add
  · exact le_smul_of_one_le_left B.nonneg (le_add_of_nonneg_right h₀)
  · rw [smul_comm (1+(k:ℝ))]
    refine smul_le_smul_of_nonneg_left ?_ (by positivity)
    rw [PNat.pow_coe, Nat.cast_pow, Pole.growth_pow, ← Nat.cast_smul_eq_nsmul ℝ]
    refine sup_le ?_ (smul_nonneg h₁ (negPart_nonneg _))
    rw [← smul_neg]
    exact (smul_le_smul_of_nonneg_left (neg_le_negPart _) h₀).trans
      (smul_le_smul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (negPart_nonneg _))

lemma gate_bound :
    ∃ F, ∃ (C : ℝ), 0 < C ∧ ∀ (k : ℕ) (w : ℚ), 0 ≤ w →
      B.fee (n ^ k) w ≤ (C * w * (1+k)) • Hol.gate F := by
  obtain ⟨F,C,hC,hF⟩ := Hol.exists_le_gate _ (B.cost_pin n)
  refine ⟨F, constant B.M * C, mul_pos (constant_pos _) hC, fun k w hw => ?_⟩
  rw [mul_right_comm (constant _) C, mul_right_comm _ C, mul_smul, mul_smul]
  exact smul_le_smul_of_nonneg_left
    ((B.cost_pow_le n k).trans (smul_le_smul_of_nonneg_left hF (by positivity)))
    (mul_nonneg (constant_pos _).le (by exact_mod_cast hw))

end BSD.P4.Interp.Stand

namespace BSD.P4.Interp.Stand

open BSD.P2 Hol Filter

private lemma lin_quad (C : ℝ) : ∀ᶠ n : ℕ in atTop, (1+(n:ℝ)^2) * C ≤ Hol.D n := by
  filter_upwards [pow_le_D (2*|C|) 2, eventually_ge_atTop 1] with n h hn
  have hz := one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast hn) (n:=2)
  calc
    _ ≤ (1+(n:ℝ)^2) * |C| := by gcongr; exact le_abs_self _
    _ ≤ (2*(n:ℝ)^2) * |C| := by gcongr; linarith
    _ = 2 * |C| * (n:ℝ)^2 := mul_right_comm _ _ _
    _ ≤ _ := h

variable (B : Stand) (m : ℕ+)

lemma cost_width_le_D : ∀ᶠ n : ℕ in atTop, (B.cost (m ^ (n^2))).width ≤ Hol.D n := by
  filter_upwards [lin_quad (B.cost m).width] with n h
  apply (Pole.width_le_width (B.cost_pow_le m (n^2))).trans
  rwa [Pole.width_smul, Nat.cast_pow]

lemma fee_le_gate : ∃ F, ∀ᶠ n : ℕ in atTop,
    B.fee (m ^ (n^2)) (wD n) ≤ (Hol.D n ^ 3)⁻¹ • gate F := by
  obtain ⟨F,C,_,h⟩ := B.gate_bound m
  refine ⟨F, ?_⟩
  filter_upwards [lin_quad C] with n hn
  refine (h (n^2) (wD n) (wD_pos n).le).trans
    (smul_le_smul_of_nonneg_right ?_ (gate_nonneg F))
  rw [mul_comm _ (1 + _), ← mul_assoc, Nat.cast_pow, wD]
  push_cast
  have hd := D_pos n
  have hN := hd.trans_le (D_le_N n)
  rw [← mul_div_assoc, mul_one, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ Hol.D n * Hol.D n ^ 3 := by gcongr
    _ = Hol.D n ^ 4 := (pow_succ' _ 3).symm
    _ ≤ Hol.D n ^ 50 := pow_le_pow_right₀ (one_le_D n) (by decide)
    _ ≤ _ := pow_le_pow_left₀ hd.le (D_le_N n) _

end BSD.P4.Interp.Stand

end OAI.NumberTheory.BirchSwinnertonDyer
