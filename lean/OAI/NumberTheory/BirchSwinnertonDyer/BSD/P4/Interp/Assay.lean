module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Windows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.DivTable.Lake.Lake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Square

/-!
# Uniform forward and local full recovery estimates

We encode what we need from canonical disks via `Assay`. Here L > 0
is a log cost (reciprocal radius and cross-transition bound), M bounds
multiplicities, and we will write `rate M L = M * L`. Constants are
chosen for convenience.

Full recovery uses grouped inverse through the whole common disk.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2 Filter DiskSeries
open scoped PowerSeries
open Real (exp)

/-- Chain exponential costs. -/
lemma pay {a b d A B : ℝ} (h : A ≤ exp b * B) (hB : 0 ≤ B) (hle : a+b ≤ d) :
    exp a * A ≤ exp d * B := by
  apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hB

lemma pay_mono {a b A : ℝ} (hle : a ≤ b) (hA : 0 ≤ A) :
    exp a * A ≤ exp b * A :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hA

lemma exp_absorb {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, C ≤ exp (a*d) :=
  (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually
    (eventually_ge_atTop C)

lemma exp_linear {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    ∀ᶠ d : ℕ in atTop, A*d + B ≤ exp (a*d) := by
  have h := ((Real.tendsto_exp_div_pow_atTop 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually
    (eventually_ge_atTop ((A+|B|)/a))
  filter_upwards [h,eventually_ge_atTop 1] with d hd hd1
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd1
  rw [Function.comp_apply,pow_one,le_div_iff₀ (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ ha.ne', add_mul] at hd
  exact (add_le_add le_rfl ((le_abs_self B).trans
    (le_mul_of_one_le_right (abs_nonneg B) hd'))).trans hd

lemma finite_uniform {ι : Type*} [Finite ι] {p : ι → ℝ → Prop}
    (h : ∀ i, ∃ c, p i c) (mono : ∀ i a b, p i a → a ≤ b → p i b) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, p i c := by
  choose f hf using h
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  exact ⟨max c 1,by positivity,fun i =>
    mono _ _ _ (hf i) ((hc (Set.mem_range_self i)).trans (le_max_left ..))⟩

namespace DivTable

variable {T : Tower} {K : Type} [NormedField K]

def rate (M : ℕ) (L : ℝ) : ℝ := M*L

/-- Disk quality assay for reading columns of S in jets of U. -/
structure Assay (U S : DivTable T) (n : ℕ+) (σ : Ω →+* K) (M : ℕ) (L : ℝ) : Prop where
  pos : 0 < L
  arch : ¬ IsUltrametricDist K → 16 ≤ exp L
  cap : U.Capped M
  gen (a : U.Index n) (g : S.Gen n) :
    ∃ B, Bound (PowerSeries.map σ (a.gen S g)) (exp (-L)) B
  cross (a : U.Index n) :
    Bound (PowerSeries.map σ (a.cross S)) (exp (-L)) (exp L)

/-- All four assays. -/
structure SetUp (U S : DivTable T) (n : ℕ+) (σ : Ω →+* K) (M : ℕ) (L : ℝ) : Prop where
  uu : U.Assay U n σ M L
  us : U.Assay S n σ M L
  su : S.Assay U n σ M L
  ss : S.Assay S n σ M L

variable {U S : DivTable T} {n : ℕ+} {σ : AlgebraicClosure ℚ →+* K}
  {M : ℕ} {L : ℝ}

lemma Capped.one_le (h : U.Capped M) : 1 ≤ M := by
  let a : U.Index 1 := Classical.ofNonempty
  exact a.pos.trans_le (h _)

lemma Assay.le_rate (h : U.Assay S n σ M L) : L ≤ rate M L :=
  le_mul_of_one_le_left h.pos.le (by exact_mod_cast h.cap.one_le)

lemma Assay.rate_pos (h : U.Assay S n σ M L) : 0 < rate M L :=
  h.pos.trans_le h.le_rate

lemma absorb_mon (S : DivTable T) (n : ℕ+) (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ d in atTop, Fintype.card (S.Mon n d) * C ≤ exp (L*d) := by
  let D : ℝ := (S.pencil n).deg
  filter_upwards [exp_linear hL (D*C) (D*C)] with d hd
  refine hd.trans' ?_
  rw [show D*C*d+D*C = ((d:ℝ)+1)*D*C by ring]
  exact mul_le_mul_of_nonneg_right (by unfold D; exact_mod_cast (S.pencil n).card_hMon_upper d) hC

lemma forward_general (hL : 0 < L) {r : ℝ} {x : K⟦X⟧} {f : S.Gen n → K⟦X⟧}
    (hx : Bound x r (exp L)) (hf : ∀ g, ∃ B, Bound (f g) r B) :
    ∀ᶠ d in atTop, ∀ z : S.Mon n d → K,
      Bound (∑ m, z m • (f m.1.gen * x ^ m.1.x)) r (exp (2*L*d) * ‖z‖) := by
  obtain ⟨C,hC,hb⟩ := finite_uniform hf (fun _ _ _ h => h.of_le)
  filter_upwards [S.absorb_mon n hL hC.le] with d hd z
  have hx' (m : S.Mon n d) : Bound (x ^ m.1.x) r (exp (L*d)) := by
    apply (hx.pow _).of_le
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_right₀ (Real.one_le_exp hL.le) (S.x_le m)
  have hz (m : S.Mon n d) : Bound (z m • (f m.1.gen * x ^ m.1.x)) r
      (‖z‖ * (C * exp (L*d))) := by
    rw [Algebra.smul_def]
    exact ((bound_algebraMap (z m) r).of_le (norm_le_pi_norm z m)).mul ((hb _).mul (hx' m))
  apply (bound_sum (fun m _ => hz m)).of_le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show 2*L*d = L*d + L*d by ring, Real.exp_add]
  calc
    _ = Fintype.card (S.Mon n d)*C * exp (L*d) * ‖z‖ := by ring
    _ ≤ _ := by gcongr

lemma Assay.forward (h : U.Assay S n σ M L) :
    ∀ᶠ d in atTop, ∀ (a : U.Index n) (z : S.Mon n d → K),
      Bound (a.read S σ z) (exp (-L)) (exp (2*L*d) * ‖z‖) := by
  simp only [Index.read_apply,Index.term,map_mul,map_pow]
  apply eventually_all.mpr
  intro a
  exact forward_general (f:= fun g => PowerSeries.map σ (a.gen S g)) h.pos (h.cross a) (h.gen a)

lemma norm_coeff_exp {f : K⟦X⟧} {A B : ℝ} (h : Bound f (exp (-L)) (exp B * A)) (i : ℕ) :
    ‖f.coeff i‖ ≤ exp (B + L*i) * A := by
  have := h.norm_coeff_le_mul (Real.exp_pos _).le i
  rw [← Real.exp_nat_mul, mul_comm (i:ℝ), neg_mul, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _), mul_right_comm, ← Real.exp_add] at this
  exact this

lemma Assay.forward_coeff (h : U.Assay S n σ M L) :
    ∀ᶠ d in atTop, ∀ (a : U.Index n) (z : S.Mon n d → K) (i : ℕ), i ≤ 4*M*d →
      ‖(a.read S σ z).coeff i‖ ≤ exp (6*rate M L*d) * ‖z‖ := by
  filter_upwards [h.forward] with d hd a z i hi
  refine (norm_coeff_exp (hd a z) i).trans (pay_mono ?_ (norm_nonneg z))
  calc
    _ ≤ 2*rate M L*d + L*(4*M*d) :=
      add_le_add (by gcongr; exact h.le_rate)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) h.pos.le)
    _ = _ := by unfold rate; ring

-- For recovery, the grouped matrix has bounded entries at exp(-2 rate).
open scoped Classical

lemma Assay.conv_group (h : U.Assay U n σ M L) (i j : U.Gen n) :
    Converges (U.Flocal σ n i j) (exp (-rate M L)) := by
  unfold Flocal F
  rw [Matrix.map_apply,Matrix.of_apply, ← group_map]
  generalize U.slot n i = p
  obtain ⟨a,r⟩ := p
  obtain ⟨B,hB⟩ := h.gen a j
  apply converges_of_sparse_bound
  intro t ht ht'
  refine ⟨B * exp (L * r.val),fun k => ?_⟩
  rw [coeff_group, ← div_le_iff₀ (Real.exp_pos _)]
  rw [div_eq_mul_inv,mul_assoc]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans
    (hB.norm_coeff_le_mul (Real.exp_pos _).le _)
  rw [← Real.exp_neg, ← neg_mul, mul_comm (-L), Real.exp_nat_mul, pow_add,pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (ht'.le.trans ?_) k) (by positivity)
  rw [← Real.exp_nat_mul, mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.cap a.base) h.pos.le

variable [CompleteSpace K] [IsAlgClosed K]

lemma Assay.conv_V (h : U.Assay U n σ M L) (i j : U.Gen n) :
    Converges (PowerSeries.map σ (U.V n i j)) (exp (-rate M L)) := by
  obtain ⟨_,p⟩ := fsquare U σ n
  exact Lake.mirror (Real.exp_pos _) h.conv_group p i j

/-- Through a single slot. -/
def Spool (U : DivTable T) (σ : Ω →+* K) (n : ℕ+) (d : ℕ) (B : ℝ) : Prop :=
  ∀ (m : U.Mon n d) (i : U.Gen n) (f : K⟦X⟧) {A : ℝ}, 0 ≤ A →
    (∀ j < (U.slot n i).1.mult * (d+1), ‖f.coeff j‖ ≤ A) →
    ‖(PowerSeries.map σ (U.V n m.1.gen i) * group (U.slot n i).2 f).coeff m.1.x‖ ≤ exp (B*d) * A

lemma Assay.spool (h : U.Assay U n σ M L) :
    ∀ᶠ d in atTop, U.Spool σ n d (4*rate M L) := by
  let E := rate M L
  have hE : 0 < E := h.rate_pos
  obtain ⟨C,hC,hb⟩ := finite_uniform
    (p:=fun p : U.Gen n × U.Gen n => Bound (PowerSeries.map σ (U.V n p.1 p.2)) (exp (-(2*E))))
    (fun p => (h.conv_V _ _).exists_bound (Real.exp_pos _).le
      (Real.exp_lt_exp.mpr (show -(2*E) < -E by linarith)))
    (fun _ _ _ hh => hh.of_le)
  filter_upwards [exp_linear (show 0 < 2*E by positivity) C C] with d hd m i f A hA hf
  rw [PowerSeries.coeff_mul]
  refine (norm_sum_le_of_le _ (n:=fun _ => exp (2*E*d) * C * A) ?_).trans ?_
  · rintro ⟨j,k⟩ hj
    have hll := (Finset.mem_antidiagonal.mp hj).le.trans (U.x_le m)
    dsimp at hll ⊢
    rw [norm_mul,coeff_group]
    refine mul_le_mul ?_ (hf _ ?_) (norm_nonneg _) (by positivity)
    · refine (norm_coeff_exp (B:=0) (by simpa using hb (m.1.gen,i)) j).trans (pay_mono ?_ hC.le)
      rw [zero_add]; gcongr; omega
    · rw [mul_add,mul_one]
      exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) (U.slot n i).2.isLt
  · rw [Finset.sum_const, Finset.Nat.card_antidiagonal,nsmul_eq_mul, ← mul_assoc]
    rw [show 4 * rate M L * d = 2*E*d + 2*E*d by unfold E; ring, Real.exp_add, mul_left_comm]
    gcongr
    rw [Nat.cast_add,Nat.cast_one, mul_comm, mul_add, mul_one]
    refine hd.trans' ?_
    gcongr; exact U.x_le m

lemma Assay.recover (h : U.Assay U n σ M L) :
    ∀ᶠ d in atTop,
      ∀ (z : U.Mon n d → K) {A : ℝ}, 0 ≤ A →
      (∀ (a : U.Index n) (j : ℕ), j < a.mult*(d+1) → ‖(a.read U σ z).coeff j‖ ≤ A) →
      ‖z‖ ≤ exp (8*rate M L*d) * A := by
  filter_upwards [h.spool, exp_absorb (show 0 < 4*rate M L by linarith [h.rate_pos])
    (Fintype.card (U.Gen n))] with d hd hc z A hA hf
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [← encode_coeff U z m, ← decode_local U σ, Matrix.mulVec,dotProduct,map_sum]
  refine (norm_sum_le_of_le _ (fun i _ => hd m i _ hA (hf _))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    show 8 * rate M L * d = 4*rate M L*d + 4*rate M L*d by ring, Real.exp_add]
  gcongr

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
