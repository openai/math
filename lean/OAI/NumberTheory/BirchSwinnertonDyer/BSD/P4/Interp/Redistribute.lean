module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Assay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Product

/-!
# Recovery from redistributed jets

Using recovery at U for a product and recovery at S for one factor.
The product lower bound uses that the two factors have the same coefficient
norms on branch disks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

namespace DivTable

open BSD.P2
open scoped PowerSeries

open DiskSeries Filter LineBundle
open Real (exp)

variable {T : Tower} (U S : DivTable T) {n : ℕ+}
  {K : Type} [NormedField K] (σ : AlgebraicClosure ℚ →+* K)

variable {d : ℕ}

/-- Product z · (ι*z), in U coordinates. -/
def fold (z : S.Mon n d → K) : U.Mon n (d+d) → K :=
  (U.sections σ).symm ((S.sections σ z).gmul ((T.inv n).lift σ (S.sections σ z)))

lemma fold_at {V : DivTable T} (a : V.Index n) (z : S.Mon n d → K) :
    ∃ g, a.read U σ (U.fold S σ z) = a.read S σ z * g ∧
      ∀ i, ‖g.coeff i‖ = ‖(a.flip.read S σ z).coeff i‖ := by
  rw [Index.read_eq,fold,LinearEquiv.apply_symm_apply,Index.jet_eq,Total.read_gmul]
  refine ⟨_,rfl,?_⟩
  obtain ⟨ζ,hζ,h⟩ := (T.inv n).jet_lift σ a a.flip a.flip_pt.symm a.flip_mult.symm
  rw [← Index.jet_eq,h]
  intro i
  rw [PowerSeries.coeff_rescale, norm_mul,norm_pow,Index.read_eq]
  have hz : ‖ζ‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one a.flip.pos.ne').mp
    rw [← norm_pow,hζ,norm_one,one_pow]
  rw [hz,one_pow,one_mul]

private lemma lower_aux {t x N P : ℝ} (hN : 0 ≤ N) (hP : 0 ≤ P)
    (hx : N ≤ exp (12*t)*x)
    (h : x^6 ≤ (exp (2*t)*N)^4 * (exp (4*t)*P)) :
    N*N ≤ exp (84*t)*P := by
  rcases hN.eq_or_lt with hn|hn
  · rw [← hn,zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ (pow_pos hn 4)
  calc
    _ = N^6 := by ring
    _ ≤ _ := pow_le_pow_left₀ hN hx 6
    _ = _ := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [show 84*t = ↑(6:ℕ)*(12*t) + ↑(4:ℕ)*(2*t) + 4*t by push_cast; ring]
      simp only [Real.exp_add,Real.exp_nat_mul]
      ring

variable {U S σ} {M : ℕ} {L : ℝ}

private lemma dbl : Tendsto (fun d : ℕ => d+d) atTop atTop :=
  tendsto_atTop_mono (fun d => Nat.le_add_right d d) tendsto_id

variable [CompleteSpace K] [IsAlgClosed K] [RegularField K]

lemma SetUp.fold_lower (h : U.SetUp S n σ M L) (hS : S.Branch) :
    ∀ᶠ d in atTop, ∀ z : S.Mon n d → K,
      ‖z‖ * ‖z‖ ≤ exp (84*rate M L*d) * ‖U.fold S σ z‖ := by
  filter_upwards [h.ss.recover,h.ss.forward,dbl.eventually h.su.forward,
    eventually_ge_atTop 1] with d hrec hf hp hd z
  let r := exp (-2*L)
  let t := rate M L*d
  obtain ⟨⟨a,i⟩,ha⟩ := Finite.exists_max (fun p : S.Index n × Fin (2*M*d+1) =>
    ‖(p.1.read S σ z).coeff p.2‖ * r^(p.2:ℕ))
  let f := a.read S σ z
  let x := ‖f.coeff i‖ * r^(i:ℕ)
  have hx0 : 0 ≤ x := by unfold x r; positivity
  rw [mul_assoc 84]
  refine lower_aux (x := x) (t := t) (norm_nonneg _) (norm_nonneg _) ?_ ?_
  · refine (hrec z (A := exp (4*t)*x) (by positivity) ?_).trans ?_
    · intro p j hj
      have jle : j ≤ 2*M*d := by
        calc j ≤ _ := hj.le
             _ ≤ M*(d+d) := Nat.mul_le_mul (h.ss.cap p.base) (Nat.add_le_add_left hd d)
             _ = _ := by ring
      have hjx : ‖(p.read S σ z).coeff j‖ * r^j ≤ x := ha (p,⟨j,Nat.lt_succ_of_le jle⟩)
      rw [← Real.exp_nat_mul, neg_mul, mul_neg,
        Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm] at hjx
      refine hjx.trans (pay_mono ?_ hx0)
      calc
        _ ≤ (2*M*d)*(2*L) := mul_le_mul_of_nonneg_right (by exact_mod_cast jle)
          (mul_nonneg (by norm_num) h.ss.pos.le)
        _ = _ := by unfold t rate; ring
    · rw [← mul_assoc, ← Real.exp_add]
      exact pay_mono (by unfold t; ring_nf; exact le_rfl) hx0
  · obtain ⟨g,he,hg⟩ := U.fold_at S σ a z
    rw [a.flip_branch hS] at hg
    have hpos := h.ss.pos
    have hle := h.ss.le_rate
    have hbf : Bound f (exp (-L)) (exp (2*t)*‖z‖) :=
      (hf a z).of_le (pay_mono (by unfold t; rw [← mul_assoc]; gcongr) (norm_nonneg _))
    change _ = f*g at he
    have ha (hn : ¬ IsUltrametricDist K) : 2*r < exp (-L) := by
      rw [show -L = L + -2*L by ring,Real.exp_add]
      exact mul_lt_mul_of_pos_right ((by norm_num : (2:ℝ) < 16).trans_le (h.ss.arch hn))
        (Real.exp_pos _)
    refine detector (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith only [hpos])) ha hbf ?_ hg i
    rw [← he]
    refine (hp a _).of_le (pay_mono ?_ (norm_nonneg _))
    calc
      _ ≤ 2*rate M L * (↑(d+d)) := by gcongr
      _ = _ := by unfold t; push_cast; ring

/-- Recovery at length r (using jets of actual numbers of rows). -/
def Safe (U S : DivTable T) (σ : Ω →+* K) (d : ℕ) (r : U.Index n → ℕ) (B : ℝ) : Prop :=
  ∀ z : S.Mon n d → K, ‖z‖ ≤ exp B * ‖U.jets S σ r z‖

/-- Redistribute jet lengths arbitrarily within pairs, with fixed overhead. -/
lemma SetUp.redistribute (h : U.SetUp S n σ M L) (hS : S.Branch) :
    ∀ᶠ d in atTop, ∀ r : U.Index n → ℕ,
      (∀ a, a.mult*(d+d+1) ≤ r a + r a.flip) →
      U.Safe S σ d r (499*rate M L*d) := by
  set E := rate M L
  have hE := h.uu.rate_pos
  filter_upwards [dbl.eventually h.uu.recover,h.fold_lower hS,h.us.forward_coeff,
    eventually_ge_atTop 1,exp_linear hE (4*M) 1] with d hrec hlo hf hd hlin r hr z
  let A := ‖U.jets S σ r z‖
  have hA : 0 ≤ A := norm_nonneg (U.jets S σ r z)
  have hu (a : U.Index n) (i : ℕ) (hi : i < r a) :
      ‖(a.read S σ z).coeff i‖ ≤ A :=
    norm_le_pi_norm (U.jets S σ r z) ⟨a,i,hi⟩
  let B := exp (6*E*d)*‖z‖
  have hB : 0 ≤ B := by unfold B; positivity
  specialize hrec (U.fold S σ z) (A := exp (E*d) * (A*B)) (by positivity)
  have hw : ‖U.fold S σ z‖ ≤ exp (8*E*↑(d+d)) * (exp (E*d)*(A*B)) := by
    apply hrec
    intro a i hi
    obtain ⟨g,he,hg⟩ := U.fold_at S σ a z
    have hil : i ≤ 4*M*d := by
      calc
        _ ≤ _ := hi.le
        _ ≤ M*(4*d) := Nat.mul_le_mul (h.uu.cap _) (by omega)
        _ = _ := by ring
    have hi' := hi.trans_le (hr a)
    rw [he,PowerSeries.coeff_mul]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _p ∈ Finset.antidiagonal i, A*B := by
        refine Finset.sum_le_sum ?_
        rintro ⟨j,k⟩ hj
        rw [norm_mul,hg]
        have heq : j+k = i := Finset.mem_antidiagonal.mp hj
        rcases lt_or_ge j (r a) with hl|hl
        · exact mul_le_mul (hu a j hl) (hf _ z k (by omega)) (norm_nonneg _) hA
        · exact (mul_le_mul (hf a z j (by omega)) (hu a.flip k (by omega))
            (norm_nonneg _) hB).trans (mul_comm B A).le
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add_one]
        exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Nat.succ_le_succ hil) hlin)
          (mul_nonneg hA hB)
  change ‖z‖ ≤ _ * A
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · exact hz.ge.trans (by positivity)
  apply le_of_mul_le_mul_right _ hz
  calc
    _ ≤ _ := (hlo z).trans (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
    _ = exp (107*E*d)*A*‖z‖ := by
      rw [show 107*E*d = 84*E*d + 8*E*↑(d+d) + E*d + 6*E*d by push_cast; ring]
      simp only [Real.exp_add]
      unfold B
      ring
    _ ≤ _ := by gcongr; norm_num

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
