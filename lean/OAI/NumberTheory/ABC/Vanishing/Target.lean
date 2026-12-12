module

public import OAI.NumberTheory.ABC.Vanishing.Statement
public import OAI.NumberTheory.ABC.Zero.Statement
import OAI.NumberTheory.ABC.Vanishing.Bounds
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# Simultaneous vanishing with a target

The target proposition, §3.4 (`wit:target`) in “Witt jets, the abc conjecture,
and uniform heights on marked curves”. `target_of_aux_bad` deduces
our version (`TargetLemma`) from the counting result (`Count.AuxBound`)
and the one-variable zero estimate (`Zero.BadBound`).

As in the paper:

* Get a nonzero polynomial f₀ with strong directional vanishing, by counting.
* Use the zero estimate, scaling and differentiation to get target nonvanishing.
  The differentiation costs some of both directional orders (`Bounds`).
* Take powers to accommodate larger T.

Differences:

* We only pursue the directional-power property for 1 ≤ e < p as needed.
  It is encoded as an order without perturbation in `DirGood`;
  `StabilityLemma` gives the order on jets too.
* We use index threshold P instead of τ D₀; the loss is affordable by
  2s ≤ ε T₀. We spell out sufficient numeric assumptions (see `Statement`).
* We work over the given perfect field (e.g., Fp). After a formal scaling
  and coefficient extraction (`exists_slice`) we can restrict to the
  univariate chart (t, 1) to apply the zero estimate.
  We get boundedly many bad bases of ratios instead of starting with a
  finite list and discarding points.
-/

public section
namespace OAI.NumberTheory.ABC.Vanishing

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial

section Powers

variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R ι : Type*} [CommRing R]
variable {ε D : ℝ} {f : WP (Fin 2) s R}

lemma DirGood.pow (hf : DirGood p ε D f) (n : ℕ) : DirGood p ε (n*D) (f ^ n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm, map_pow]
  exact (hf.2 e he hep).pow n

lemma TargetGood.pow {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf : TargetGood ε D c f) (n : ℕ) :
    TargetGood ε (n*D) c (f ^ n) :=
  ⟨hf.1.pow n, fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩

end Powers

theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D : ℝ := T₀ * P
  obtain ⟨f₀, hne, hd, hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c

  -- Choose f surviving restriction to the chart, and get exceptional bases.
  obtain ⟨n, hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd' : Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i : WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S, hcard, hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S, hcard, ?_⟩

  -- At other targets, find a low-weight derivative after scaling into the chart.
  intro x y hy hxy
  obtain ⟨v, hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z : Unit → W p s K := fun _ => v*x
  have hr : x.slot 0 / y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm, hv, one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low, OnSupp, mem_support_iff, not_forall, not_le] at hnot
  obtain ⟨m, hm, hw⟩ := hnot

  let f₁ := scaledDiff v m f
  have htarget : waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood : TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _, fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)

  rintro T ⟨k, rfl⟩
  refine ⟨f₁ ^ k, ?_, ?_⟩
  · rw [mul_comm T₀, Nat.cast_mul, mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget

end OAI.NumberTheory.ABC.Vanishing
