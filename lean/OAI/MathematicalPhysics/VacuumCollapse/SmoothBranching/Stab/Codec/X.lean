module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# A Hilbert codec

An auxiliary Hilbert space for compact fixed-point arguments in H. In the
wave chamber one needs rectangles in regularity (different numbers
of space and time derivatives); the unknown is not discarded at the chamber
boundary. We can use a fixed linear space anyway, by extending to a torus and
transmitting all Fourier coefficients, after weighting the frequencies.
The codec interface will build on this module (space and projections only).
Instances factor through non-exposed payloads to keep defeq light.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec

set_option autoImplicit false

public section

noncomputable section

open Filter Topology

/-! ## The space and spectral cut -/

abbrev Wave := Fin 4 → ℤ
abbrev Wire := Fin 10 × Wave

/-- Abstract Hilbert space (one complex number on each wire, ℓ²). -/
def X : Type := lp (fun _ : Wire => ℂ) 2

@[instance_reducible]
def X.normed : NormedAddCommGroup X := inferInstanceAs (NormedAddCommGroup (lp _ 2))
instance : NormedAddCommGroup X := X.normed
@[instance_reducible]
def X.inner : InnerProductSpace ℝ X := inferInstanceAs (InnerProductSpace ℝ (lp _ 2))
instance : InnerProductSpace ℝ X := X.inner
instance : CompleteSpace X := inferInstanceAs (CompleteSpace (lp _ 2))

def wire : X →ₗ[ℝ] (Wire → ℂ) :=
  { toFun := fun x => x.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem wire_injective : Function.Injective wire := fun _ _ h => Subtype.ext h

theorem wire_sq (x : X) (s : Finset Wire) :
    ∑ i ∈ s, ‖wire x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using!
    lp.sum_rpow_le_norm_rpow (by norm_num) x s

theorem wire_slice (x : X) (i : Fin 10) (s : Finset Wave) :
    ∑ k ∈ s, ‖wire x (i, k)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Finset.sum_product, Finset.sum_singleton] using wire_sq x ({i} ×ˢ s)

theorem norm_le {x : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s : Finset Wire, ∑ i ∈ s, ‖wire x i‖ ^ 2 ≤ r ^ 2) :
    ‖x‖ ≤ r := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) hr
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using! h

private theorem combine {w : Wire → ℂ} {r : ℝ}
    (h : ∀ i (s : Finset Wave), ∑ k ∈ s, ‖w (i, k)‖ ^ 2 ≤ r ^ 2)
    (s : Finset Wire) :
    ∑ p ∈ s, ‖w p‖ ^ 2 ≤ (4 * r) ^ 2 := by
  let t := s.image Prod.snd
  have hs : s ⊆ Finset.univ ×ˢ t :=
    fun _ hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
  rw [Finset.sum_product]
  apply (Finset.sum_le_sum (fun _ _ => h _ t)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem norm_le_slices {x : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i (s : Finset Wave), ∑ k ∈ s, ‖wire x (i, k)‖ ^ 2 ≤ r ^ 2) :
    ‖x‖ ≤ 4 * r :=
  norm_le (by positivity) (combine h)

private theorem backward : ∃ f : (Wire → ℂ) →ₗ[ℝ] X, f.comp wire = LinearMap.id :=
  wire.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr wire_injective)

/-- A linear retraction; only used on square-summable inputs. -/
def pack : (Wire → ℂ) →ₗ[ℝ] X := backward.choose

theorem pack_wire (x : X) : pack (wire x) = x := DFunLike.congr_fun backward.choose_spec x

theorem wire_pack {w : Wire → ℂ} {r : ℝ}
    (h : ∀ i (s : Finset Wave), ∑ k ∈ s, ‖w (i, k)‖ ^ 2 ≤ r ^ 2) :
    wire (pack w) = w := by
  have hm : Memℓp w 2 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    exact summable_of_sum_le (fun _ => sq_nonneg _) (combine h)
  let x : X := ⟨w, hm⟩
  exact congrArg wire (pack_wire x)

/-- Fourier box. -/
@[expose] def box (n : ℕ) : Finset Wave :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => n)

private def cut (n : ℕ) : Finset Wire := Finset.univ ×ˢ box n

private def chopped (s : Finset Wire) : X →ₗ[ℝ] X :=
  ∑ i ∈ s, lp.lsingle 2 i ∘ₗ LinearMap.proj i ∘ₗ wire

private theorem chopped_sum (s : Finset Wire) (x : X) :
    chopped s x = ∑ i ∈ s, lp.single 2 i (wire x i) := by
  rw [chopped, LinearMap.sum_apply]
  rfl

private theorem wire_chopped (s : Finset Wire) (x : X) (i : Wire) :
    wire (chopped s x) i = if i ∈ s then wire x i else 0 := by
  rw [chopped_sum]
  change (∑ i ∈ s, lp.single 2 i (wire x i)) i = _
  rw [lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_ite_eq s i (wire x)]
  apply Finset.sum_congr rfl
  intro j _
  split
  · subst j
    exact lp.single_apply_self ..
  · exact lp.single_apply_ne _ _ _ ‹_›

private theorem chopped_le (s : Finset Wire) (x : X) :
    ‖chopped s x‖ ≤ ‖x‖ := by
  apply norm_le (norm_nonneg _)
  intro t
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (wire_sq x t)
  rw [wire_chopped]
  split
  · exact le_rfl
  · simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- Project to a spectral box. -/
def proj (n : ℕ) : X →L[ℝ] X :=
  (chopped (cut n)).mkContinuous 1 fun x => by rw [one_mul]; exact chopped_le ..

theorem proj_le (n : ℕ) (x : X) : ‖proj n x‖ ≤ ‖x‖ :=
  chopped_le ..

theorem wire_proj (n : ℕ) (x : X) (p : Wire) :
    wire (proj n x) p = if p.2 ∈ box n then wire x p else 0 := by
  simpa only [cut, Finset.mem_product, Finset.mem_univ, true_and] using!
    wire_chopped (cut n) x p

theorem proj_proj (n : ℕ) (x : X) : proj n (proj n x) = proj n x := by
  apply wire_injective
  funext p
  rw [wire_proj, wire_proj]
  split <;> rfl

theorem finite_proj (n : ℕ) : FiniteDimensional ℝ (proj n).range := by
  let v : X →ₗ[ℝ] (cut n → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj i.val ∘ₗ wire
  apply FiniteDimensional.of_injective (v.comp (proj n).range.subtype)
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  apply Subtype.ext
  apply wire_injective
  funext p
  by_cases hp : p.2 ∈ box n
  · have hw : p ∈ cut n := Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩
    exact congrFun h ⟨p, hw⟩
  · change wire (proj n x) _ = wire (proj n y) _
    simp only [wire_proj, ite_eq_right hp]

theorem eventually_box (k : Wave) : ∀ᶠ n in atTop, k ∈ box n := by
  have h : ∀ᶠ n in atTop, ∀ i, (k i).natAbs ≤ n :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [h] with n hn
  apply Finset.mem_Icc.mpr
  constructor
  · intro i
    specialize hn i
    change -(n : ℤ) ≤ k i
    omega
  · intro i
    specialize hn i
    change k i ≤ (n : ℤ)
    omega

theorem proj_tendsto (x : X) :
    Tendsto (fun n => proj n x) atTop (𝓝 x) := by
  have hc : Tendsto cut atTop atTop := by
    apply tendsto_atTop.mpr
    intro s
    change ∀ᶠ n in atTop, ∀ ⦃i⦄, i ∈ s → i ∈ cut n
    exact s.eventually_all.mpr fun i _ => (eventually_box i.2).mono
      fun _ hi => Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩
  have hs := (lp.hasSum_single (by norm_num) x).comp hc
  apply hs.congr
  intro n
  exact (chopped_sum (cut n) x).symm

theorem compact_closure {s : Set X} {C : ℝ}
    (hb : ∀ x ∈ s, ‖x‖ ≤ C)
    (htail : ∀ ε > 0, ∃ n, ∀ x ∈ s, ‖x - proj n x‖ ≤ ε) :
    IsCompact (closure s) := by
  suffices h : TotallyBounded s from
    isCompact_iff_totallyBounded_isComplete.mpr ⟨h.closure, isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := htail (ε / 2) (half_pos hε)
  have := finite_proj n
  let K := Metric.closedBall (0 : (proj n).range) C
  have hK : IsCompact (Subtype.val '' K) :=
    (isCompact_closedBall ..).image continuous_subtype_val
  obtain ⟨t, ft, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ft, fun x hx => ?_⟩
  have hp : proj n x ∈ Subtype.val '' K := by
    refine ⟨⟨proj n x, x, rfl⟩, ?_, rfl⟩
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (proj_le n x).trans (hb _ hx)
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hp)
  refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  exact Metric.mem_ball.mpr ((dist_triangle x (proj n x) y).trans_lt (by
    rw [dist_eq_norm_sub x]
    simpa only [add_halves] using add_lt_add_of_le_of_lt (hn x hx) (Metric.mem_ball.mp hxy)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec
