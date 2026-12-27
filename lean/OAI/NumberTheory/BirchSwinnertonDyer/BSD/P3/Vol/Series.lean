module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Bin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Entire series with strong-weight coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [ShrinkRank C]
  {X Y : C}

/-- Strong version of `IsEntire`. -/
def StrongEntire (D : RankDeck Y) (f : Series X Y) : Prop :=
  ∀ c : ℝ, Strong (fun n : ℕ => ell n) (fun n => -(c*n)) (fun _ => D) (fun n => f n)

/-- Coefficients have strong weight with quadratic decay. -/
def StrongSquare (D : RankDeck Y) (f : Series X Y) : Prop :=
  Strong (fun n : ℕ => ell n) (fun n => -2 * (n : ℝ)^2) (fun _ => D) (fun n => f n)

variable {D : RankDeck Y} {f : Series X Y}

theorem StrongEntire.isEntire (hf : StrongEntire D f) : IsEntire f :=
  fun c => (hf c).weight

theorem StrongEntire.zero (hf : StrongEntire D f) :
    Strong (fun n : ℕ => ell n) (fun _ => 0) (fun _ => D) (fun n => f n) := by simpa using hf 0

private theorem pay_sq (c x : ℝ) :
    -2 * x^2 ≤ -(c*x) + c^2/8 := by
  linarith [sq_nonneg (4*x-c)]

theorem StrongSquare.strongEntire (hf : StrongSquare D f) : StrongEntire D f := by
  unfold StrongSquare at hf
  intro c
  exact hf.of_le_add (Poly.const _ _) (fun n => pay_sq c n)

theorem StrongSquare.isEntire (hf : StrongSquare D f) : IsEntire f :=
  hf.strongEntire.isEntire

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]

/-- Uniform strong weight on bounded disks. -/
theorem StrongEntire.eval (hf : StrongEntire D f) {ι : Type*} {z : ι → 𝕜}
    {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R) :
    Strong (fun _ => 0) (fun _ => 0) (fun _ => D) (fun i => Formal.eval f (z i)) := by
  have h (p : ι × ℕ) : ‖z p.1 ^ p.2‖ ≤ Real.exp (p.2 * R) := by
    rw [norm_pow,Real.exp_nat_mul]
    gcongr
    linarith [hz p.1,Real.add_one_le_exp R]
  refine (Strong.sum_nat ?_).2
  simp only [abs_zero, zero_add]
  refine ((hf (R+1)).reindex Prod.snd |>.smul h).of_le (fun p => ?_)
  linarith

/-- Only polynomial in the logarithm of the variable is needed in
the quadratic case. -/
theorem StrongSquare.eval (hf : StrongSquare D f) :
    Strong (fun z : 𝕜 => ell ‖z‖) (fun _ => 0) (fun _ => D) (fun z => Formal.eval f z) := by
  unfold StrongSquare at hf
  have hz (p : 𝕜 × ℕ) : ‖p.1 ^ p.2‖ ≤ Real.exp (p.2 * ell ‖p.1‖) := by
    rw [norm_pow,Real.exp_nat_mul,exp_ell,abs_norm]
    gcongr
    simp
  refine (Strong.sum_nat ?_).2
  let u (p : 𝕜 × ℕ) := |ell ‖p.1‖| + ell p.2
  have hu : Poly u (fun p => ell p.2) := by unfold u; growth_bound
  have hv : Poly u (fun p => (ell ‖p.1‖ + 1)^2 / 8) := by unfold u; growth_bound
  refine (((hf.reindex Prod.snd).mono hu).smul hz).of_le_add hv (fun p => ?_)
  linarith only [pay_sq (ell ‖p.1‖ + 1) p.2]

private theorem center_factor (z r : 𝕜) (c : ℝ) (m k : ℕ) :
    ‖Formal.bin z r m k‖ ≤ Real.exp (m*(‖z‖ + ‖r‖*Real.exp c) - k*c) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),Real.exp_nat_mul,Real.exp_nat_mul]
  exact (Formal.norm_bin_mul_le _ _ _ _ (Real.exp_pos _).le).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (‖z‖ + ‖r‖*Real.exp c)]) _)

lemma center_family {ι : Type*} {A B : ι → C} {D : ∀ i, RankDeck (B i)}
    {w : ι → ℝ} {f : ∀ i, Series (A i) (B i)}
    (h : ∀ c : ℝ, Strong (fun p : ι × ℕ => ell p.2) (fun p => -(c*p.2) - w p.1)
      (fun p => D p.1) (fun p => f p.1 p.2)) (z r : 𝕜) (c : ℝ) :
    Strong (fun p : ι × ℕ => ell p.2) (fun p => -(c*p.2) - w p.1)
      (fun p => D p.1) (fun p => Formal.center (f p.1) z r p.2) := by
  refine (Strong.sum_nat ?_).2
  have hw := (h (‖z‖ + ‖r‖*Real.exp c + 1)).reindex (fun t : (ι × ℕ) × ℕ => (t.1.1,t.2))
  refine ((hw.mono ?_).smul (fun t => center_factor z r c t.2 t.1.2)).of_le (fun t => ?_)
  · exact (Poly.refl _).of_le' (fun t => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _))
  · linarith only

theorem StrongEntire.center (hf : StrongEntire D f) (z r : 𝕜) :
    StrongEntire D (Formal.center f z r) := by
  intro c
  have h := center_family (w := fun _ : Unit => 0) (f := fun _ => f) (D := fun _ => D)
    (fun b => by simpa using (hf b).reindex (Prod.snd (α := Unit))) z r c
  simpa using h.reindex (Prod.mk ())

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
