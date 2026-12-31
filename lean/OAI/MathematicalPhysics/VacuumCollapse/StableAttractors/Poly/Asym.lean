module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import Mathlib.Topology.Instances.Matrix

/-!
# Approximate polynomial interpolation in powers

Main result: `ApproxSep.of_grid`, propagate a bound from an
infinitesimally perturbed grid, assuming separately polynomial
to adequate accuracy in each coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly

set_option autoImplicit false
public section
noncomputable section

section

open Filter Topology

variable {E : ℋ (Type*)}
variable [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
variable {ι : Type*}

/-- Approximation on all tame arguments. -/
@[expose] def Approx (K : Scale) (d : ℕ) (b : ℝ) (f : ℋ (ℝ → E)) : Prop :=
  ∃ g : ℋ (ℝ → E), Ev (Uni d g) ∧
    ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (f t - g t)

/-- Approximation separately in each variable, on all tame arguments. -/
@[expose] def ApproxSep (K : Scale) [DecidableEq ι] (d : ℕ) (b : ℝ)
    (f : ℋ ((ι → ℝ) → E)) : Prop :=
  ∀ x : ℋ (ι → ℝ), (∀ j, K.Bd 0 (x j)) → ∀ i,
    Approx K d b (fun t => f (Function.update x i t))

variable {K : Scale} {d : ℕ} {a b : ℝ}

section univariate

variable {f g : ℋ (ℝ → E)}

theorem Approx.of_poly (hf : Ev (Uni d f)) : Approx K d b f :=
  ⟨f, hf, fun _ _ => by simpa only [sub_self] using Scale.Bd.zero (K := K) (b := b) (E := E)⟩

theorem Approx.sub (hf : Approx K d b f) (hg : Approx K d b g) :
    Approx K d b (fun t => f t - g t) := by
  obtain ⟨f', hp, he⟩ := hf
  obtain ⟨g', hq, he'⟩ := hg
  refine ⟨fun t => f' t - g' t, ?_, fun t ht => ?_⟩
  · evt [hp, hq]
    exact hp.sub hq
  · exact ((he t ht).sub (he' t ht)).congr
      (Ev.all (sub_sub_sub_comm ..))

theorem Approx.mono {d' : ℕ} (hf : Approx K d a f) (hd : d ≤ d') (hab : a ≤ b) :
    Approx K d' b f := by
  obtain ⟨f', hp, he⟩ := hf
  exact ⟨f', hp.mono fun h => h.mono hd, fun t ht => (he t ht).mono hab⟩

theorem weight_bd {t : ℋ ℝ} (ht : K.Bd a t) (ha : 0 ≤ a)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    K.Bd (a * d) (weight z t j) := by
  unfold weight
  refine Scale.Bd.sum _ fun i _ => ?_
  refine ((ht.pow i.val).mul (K.const_bd _)).mono ?_
  rw [add_zero]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) ha

theorem weight_tame {t : ℋ ℝ} (ht : K.Bd 0 t)
    (z : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    K.Bd 0 (weight z t j) := by
  simpa only [zero_mul] using weight_bd ht le_rfl z j

/-- Exact polynomial extrapolation, charging degree if evaluating at large arguments. -/
theorem extrapolate {z : Fin (d + 1) → ℝ} (hf : Ev (Uni d f))
    (hz : Function.Injective z) (h : ∀ j, K.Bd b (f (z j)))
    {t : ℋ ℝ} (ht : K.Bd a t) (ha : 0 ≤ a) :
    K.Bd (a * d + b) (f t) := by
  have he : Ev ((∑ j, weight z t j • f (z j)) = f t) := by
    evt [hf]
    exact (hf.interp hz t).symm
  refine Scale.Bd.congr ?_ he
  exact Scale.Bd.sum _ fun j _ => (weight_bd ht ha z j).smul (h j)

/-- Propagate bound from nodes using approximation. -/
theorem Approx.of_nodes {z : Fin (d + 1) → ℝ} (hf : Approx K d b f)
    (hz : Function.Injective z) (h : ∀ j, K.Bd b (f (z j)))
    {t : ℋ ℝ} (ht : K.Bd 0 t) : K.Bd b (f t) := by
  obtain ⟨g, hp, he⟩ := hf
  have h' (j) : K.Bd b (g (z j)) :=
    ((h j).sub (he _ (K.const_bd (z j)))).congr
      (Ev.all (sub_sub_cancel ..))
  have hb := extrapolate hp hz h' ht le_rfl
  rw [zero_mul, zero_add] at hb
  exact ((he t ht).add hb).congr (Ev.all (sub_add_cancel ..))

end univariate

section sep

variable [DecidableEq ι] {f g : ℋ ((ι → ℝ) → E)}

theorem ApproxSep.of_poly (hf : Ev (Sep d f)) : ApproxSep K d b f := by
  intro x _ i
  apply Approx.of_poly
  evt [hf]
  exact hf x i

theorem ApproxSep.sub (hf : ApproxSep K d b f) (hg : ApproxSep K d b g) :
    ApproxSep K d b (fun x => f x - g x) :=
  fun x hx i => (hf x hx i).sub (hg x hx i)

theorem ApproxSep.mono {d' : ℕ} (hf : ApproxSep K d a f)
    (hd : d ≤ d') (hab : a ≤ b) : ApproxSep K d' b f :=
  fun x hx i => (hf x hx i).mono hd hab

variable [Fintype ι] {z : Fin (d + 1) → ℝ}

/-- Unperturbed grid. -/
theorem ApproxSep.of_nodes (hf : ApproxSep K d b f)
    (hz : Function.Injective z)
    (h : ∀ j : ι → Fin (d + 1), K.Bd b (f (z ∘ j)))
    (x : ℋ (ι → ℝ)) (hx : ∀ i, K.Bd 0 (x i)) :
    K.Bd b (f x) := by
  -- Coordinate space for the induction: tame scalar sequences.
  let T := {t : ℋ ℝ // K.Bd 0 t}
  let Z (j) : T := ⟨z j, K.const_bd _⟩
  suffices ∀ y : ι → T, K.Bd b (f (fun i => (y i).val)) from this fun i => ⟨x i, hx i⟩
  refine grid_induction Z h ?_
  intro y i ih
  let v : ℋ (ι → ℝ) := fun l => (y l).val
  have tests (j) : K.Bd b (f (Function.update v i (z j))) :=
    (ih j).congr (Ev.all (congrArg f (Function.comp_update (fun t : T => t.val) y i (Z j))))
  simpa only [Function.update_eq_self] using
    (hf v (fun l => (y l).property) i).of_nodes hz tests (show K.Bd 0 (v i) from (y i).property)

/-- Approximate interpolation identity on all tame points. -/
theorem ApproxSep.interp (hf : ApproxSep K d b f)
    (hz : Function.Injective z)
    (x : ℋ (ι → ℝ)) (hx : ∀ i, K.Bd 0 (x i)) :
    K.Bd b (f x - gridInterp z (fun j => f (z ∘ j)) x) := by
  have hg : ApproxSep K d b (gridInterp z (fun j => f (z ∘ j))) :=
    .of_poly (Ev.all (gridInterp_sep _ _))
  refine (hf.sub hg).of_nodes hz (fun j => ?_) x hx
  simp only [gridInterp_node hz, sub_self]
  exact Scale.Bd.zero

end sep

private theorem invert_bd [Fintype ι] [DecidableEq ι]
    (A : ℋ (Matrix ι ι ℝ)) (x : ℋ (ι → E))
    (h : Tendsto (fun i => @A i) curU (𝓝 1))
    (hb : ∀ i, K.Bd b (∑ j, A i j • x j)) (i : ι) :
    K.Bd b (x i) := by
  have hd : Ev (A.det ≠ 0) := by
    have hc : Continuous (Matrix.det : Matrix ι ι ℝ → ℝ) :=
      continuous_id.matrix_det
    exact ((hc.tendsto _).comp h).eventually_ne (by rw [Matrix.det_one]; exact one_ne_zero)
  have hi : ContinuousAt Inv.inv (1 : Matrix ι ι ℝ) :=
    continuousAt_matrix_inv _ (by
      rw [Matrix.det_one, Ring.inverse_eq_inv']
      exact continuousAt_inv₀ one_ne_zero)
  have him (j) : K.Bd 0 (A⁻¹ i j) :=
    Scale.Bd.of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hi.tendsto.comp h) i) j)
  have he : Ev ((∑ j, A⁻¹ i j • (∑ k, A j k • x k)) = x i) := by
    evt [hd]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Fintype.sum_ite_eq]
  refine Scale.Bd.congr ?_ he
  exact Scale.Bd.sum _ fun j _ => ((him j).smul (hb j)).mono (zero_add _).le

/-- Propagate bound from an infinitesimally perturbed grid of samples. -/
theorem ApproxSep.of_grid [Fintype ι] [DecidableEq ι]
    {f : ℋ ((ι → ℝ) → E)} (hf : ApproxSep K d b f)
    {z : Fin (d + 1) → ℝ} (hz : Function.Injective z)
    (u : ℋ ((ι → Fin (d + 1)) → ι → ℝ))
    (hu : ∀ i l, Tendsto (fun k => @u k i l) curU (𝓝 (z (i l))))
    (h : ∀ i, K.Bd b (f (u i)))
    (x : ℋ (ι → ℝ)) (hx : ∀ l, K.Bd 0 (x l)) :
    K.Bd b (f x) := by
  let A : ℋ (Matrix _ _ ℝ) :=
    Matrix.of fun i j => gridWeight z (u i) j
  refine hf.of_nodes hz (invert_bd A _ ?_ ?_) x hx
  · refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun k => gridWeight z (@u k i) j) curU (𝓝 ((1 : Matrix _ _ ℝ) i j))
    rw [Matrix.one_apply, ← gridWeight_node hz i j]
    unfold gridWeight weight
    exact tendsto_finsetProd _ fun l _ =>
      tendsto_finsetSum _ fun _ _ => ((hu i l).pow _).mul tendsto_const_nhds
  · intro i
    have hp := hf.interp hz (u i) (fun l => Scale.Bd.of_tendsto (hu i l))
    exact ((h i).sub hp).congr (Ev.all (sub_sub_cancel ..))

/-- Samples in a cell of subpower widths. -/
theorem ApproxSep.of_grid_cell [Fintype ι] [DecidableEq ι]
    {f : ℋ ((ι → ℝ) → E)} (hf : ApproxSep K d b f)
    {z : Fin (d + 1) → ℝ} (hz : Function.Injective z)
    (c r : ℋ (ι → ℝ)) (hc : ∀ l, K.Bd 0 (c l)) (hr : ∀ l, K.Mag 0 (r l))
    (p : ℋ ((ι → Fin (d + 1)) → ι → ℝ))
    (hp : ∀ i l, Tendsto (fun k => (@p k i l - @c k l) / @r k l) curU (𝓝 (z (i l))))
    (h : ∀ i, K.Bd b (f (p i)))
    (x : ℋ (ι → ℝ)) (hx : ∀ l, K.Bd 0 (x l)) :
    K.Bd b (f x) := by
  let C : ℋ ((ι → ℝ) → ι → ℝ) := fun y l => c l + y l * r l
  let S : ℋ ((ι → ℝ) → ι → ℝ) := fun y l => (y l - c l) / r l
  have hCS : Ev (∀ y, C (S y) = y) := by
    have hne : Ev (∀ l, r l ≠ 0) := Ev.forall_finite.mpr fun l => (hr l).lo.ne_zero
    evt [hne]
    exact fun y => funext fun l => by
      dsimp only [C, S]
      rw [div_mul_cancel₀ _ (hne l), add_sub_cancel]
  have hg : ApproxSep K d b (fun y => f (C y)) := by
    intro y hy i
    have htame (l) (t : ℋ ℝ) (ht : K.Bd 0 t) : K.Bd 0 (c l + t * r l) :=
      (hc l).add ((ht.mul (hr l).bd).mono (zero_add _).le)
    obtain ⟨g, hg, he⟩ := hf (C y) (fun l => htame _ _ (hy l)) i
    refine ⟨fun t => g (c i + t * r i), ?_, fun t ht => ?_⟩
    · evt [hg]
      simpa only [smul_eq_mul, Nat.one_mul] using
        hg.comp ((Uni.const (c i)).add (Uni.id.smul_const (r i)))
    · refine (he _ (htame i _ ht)).congr (Ev.all ?_)
      intro
      have e : Function.update (C y) i (c i + t * r i) = C (Function.update y i t) :=
        (funext (Function.apply_update (fun l v => c l + v * r l) y i t)).symm
      simp only [e]
  refine Scale.Bd.congr (hg.of_grid hz (fun i => S (p i)) hp ?_ (S x) ?_) ?_
  · intro i
    refine (h i).congr ?_
    evt [hCS]
    rw [hCS]
  · exact fun l => (((hx l).sub (hc l)).div (hr l).lo).mono (sub_zero _).le
  · evt [hCS]
    rw [hCS]

end

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial approximation along a line via top-order Taylor control. -/
lemma Approx.line {K : Scale} {c : ℋ (ι → ℝ)} {a b e : ℝ} {d : ℕ}
    {f : ℋ (E → F)} {x v : ℋ E}
    (hs : ∀ t : ℋ ℝ, K.Bd 0 t → K.g.Sym ⊤ f (x + t • v) c (K.val ^ b))
    (hv : K.g.Box c v (K.val ^ a))
    (he : b + ((d+1 : ℕ) : ℝ) * a ≤ e) :
    Approx K d e (fun t => f (x + t • v)) := by
  refine ⟨fun t => radPoly (d+1) f x (t • v), ?_, ?_⟩
  · evt []
    exact ⟨_, radPoly_smul _ _ _ _⟩
  · intro t ht
    have hs' (s : ℋ ℝ) (hs' : Ev (s ∈ Set.Icc 0 1)) :
        K.g.Sym ⊤ f (x + s • (t • v)) c (K.val ^ b) := by
      simp only [smul_smul]
      apply hs
      apply ht.mono_left
      evt [hs']
      rw [norm_mul, Real.norm_of_nonneg hs'.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs'.2
    have hv' := hv.smul ht.dom
    simp only [Real.rpow_zero, one_mul] at hv'
    have h := Gauge.TopBound.taylor (n := d+1)
      (fun s hs => ((hs' s hs).lower le_top).topBound) hv'
    apply Scale.Bd.mono _ he
    apply Scale.Bd.of_dom
    apply h.congr_right
    evt []
    rw [Real.rpow_add K.pos, mul_comm _ a, Real.rpow_mul K.pos.le, Real.rpow_natCast]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly
