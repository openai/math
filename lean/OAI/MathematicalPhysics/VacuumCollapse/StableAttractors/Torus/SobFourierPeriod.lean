module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Periodicity and fundamental cube

* `step`: period lattice and minimum spacing.
* `Per`: operations on periodic functions and sets.
* `orbit`, `cell`: saturating a region or its interior by lattice translates.
* `cube`: a half-open fundamental domain; see `existsUnique_cube`.
* Bounded sets have locally finite translates. Closed periodic
  sets admit finite subcovers (for periodic open covers).
* Passing periodic functions through calculus.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory
open scoped Real

variable {d : ℕ}

theorem cvol_pos (d : ℕ) : 0 < cvol d := by
  unfold cvol; positivity

theorem cvol_nonneg (d : ℕ) : 0 ≤ cvol d :=
  (cvol_pos d).le

theorem cvol_le_one (d : ℕ) : cvol d ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.two_le_pi]))

@[simp]
theorem step_apply (k : Z d) (i : Fin d) : step k i = 2 * π * k i := rfl

@[simp]
theorem step_zero : step (0 : Z d) = 0 := /-impl-/ by
  simp [step]

theorem step_add (k l : Z d) : step (k+l) = step k + step l := /-impl-/ by
  simp [step, lat_add]

theorem step_neg (k : Z d) : step (-k) = -step k := by
  simp [step, lat_neg]

theorem step_sub (k l : Z d) : step (k-l) = step k - step l := /-impl-/ by
  simp [step, lat_sub, smul_sub]

theorem norm_step (k : Z d) : ‖step k‖ = 2 * π * ‖k‖ := /-impl-/ by
  rw [step, norm_smul, Real.norm_of_nonneg (by positivity), norm_lat]

theorem norm_step_ge {k : Z d} (hk : k ≠ 0) : 2 * π ≤ ‖step k‖ := by
  rw [norm_step]
  apply le_mul_of_one_le_right (by positivity)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  refine le_trans ?_ (norm_le_pi_norm k i)
  rw [← Int.norm_cast_real, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

section
variable {A B : Sort*} {f : X d → A} {g : X d → B}

theorem per_const (a : A) : Per (fun _ : X d => a) :=
  fun _ _ => rfl

theorem Per.xslice {f : X (d+1) → A} (hf : Per f) (t : ℝ) :
    Per (fun x => f (X.cons t x)) := by
  intro x k
  have e : X.cons t (x + step k) = X.cons t x + step (Fin.cons 0 k) := by
    funext i
    cases i using Fin.cases <;> simp [X.cons]
  exact (congrArg f e).trans (hf ..)

theorem Per.comp (hf : Per f) (g : A → B) : Per (fun x => g (f x)) :=
  fun x k => congrArg g (hf x k)

theorem Per.map₂ {C : Sort*} (hf : Per f) (hg : Per g) (h : A → B → C) :
    Per (fun x => h (f x) (g x)) :=
  fun x k => congrArg₂ h (hf x k) (hg x k)

theorem Per.sub_step (hf : Per f) (x : X d) (k : Z d) : f (x - step k) = f x := by
  rw [sub_eq_add_neg, ← step_neg, hf]

theorem Per.translate (hf : Per f) (a : X d) : Per (fun x => f (x+a)) := by
  intro x k; dsimp only; rw [add_right_comm, hf]

theorem Per.reflect (hf : Per f) : Per (fun x => f (-x)) := by
  intro x k; dsimp only; rw [neg_add, ← step_neg, hf]

end

section
variable {A : Type*} {f g : X d → A}

theorem Per.add [Add A] (hf : Per f) (hg : Per g) : Per (fun x => f x + g x) :=
  hf.map₂ hg (·+·)

theorem Per.sub [Sub A] (hf : Per f) (hg : Per g) : Per (fun x => f x - g x) :=
  hf.map₂ hg (·-·)

theorem Per.neg [Neg A] (hf : Per f) : Per (fun x => -f x) :=
  hf.comp (-·)

theorem Per.mul [Mul A] (hf : Per f) (hg : Per g) : Per (fun x => f x * g x) :=
  hf.map₂ hg (·*·)

theorem Per.const_smul {R : Type*} [SMul R A] (hf : Per f) (r : R) : Per (fun x => r • f x) :=
  hf.comp (r • ·)

theorem Per.norm [Norm A] (hf : Per f) : Per (fun x => ‖f x‖) :=
  hf.comp (‖·‖)

end

variable {s t : Set (X d)} {x : X d}

theorem Per.mem (hs : Per (· ∈ s)) (hx : x ∈ s) (k : Z d) : x + step k ∈ s :=
  (hs x k).mpr hx

private theorem pre_eq (hs : Per (· ∈ s)) (k : Z d) :
    Homeomorph.addRight (step k) ⁻¹' s = s :=
  Set.ext fun x => (hs x k).to_iff

theorem Per.closure (hs : Per (· ∈ s)) : Per (· ∈ closure s) := by
  intro x k
  change (x ∈ Homeomorph.addRight (step k) ⁻¹' _root_.closure s) = _
  rw [Homeomorph.preimage_closure, pre_eq hs]

theorem Per.interior (hs : Per (· ∈ s)) : Per (· ∈ interior s) := by
  intro x k
  change (x ∈ Homeomorph.addRight (step k) ⁻¹' _root_.interior s) = _
  rw [Homeomorph.preimage_interior, pre_eq hs]

theorem Per.tsupport {A : Type*} [Zero A] {f : X d → A} (hf : Per f) :
    Per (· ∈ tsupport f) :=
  Per.closure (hf.comp (· ≠ 0))

theorem per_orbit (s : Set (X d)) : Per (· ∈ orbit s) := by
  intro x k
  apply propext
  constructor
  · rintro ⟨l, h⟩
    exact ⟨k+l, by rw [step_add, ← add_assoc]; exact h⟩
  · rintro ⟨l, h⟩
    exact ⟨l-k, by rw [step_sub, add_assoc, add_sub_cancel]; exact h⟩

theorem subset_orbit (s : Set (X d)) : s ⊆ orbit s :=
  fun x hx => ⟨0, by simpa⟩

theorem orbit_subset (ht : Per (· ∈ t)) (h : s ⊆ t) : orbit s ⊆ t := by
  rintro x ⟨k, hk⟩
  exact (ht x k).mp (h hk)

theorem Per.orbit_eq (hs : Per (· ∈ s)) : orbit s = s :=
  (orbit_subset hs Set.Subset.rfl).antisymm (subset_orbit _)

theorem orbit_mono (h : s ⊆ t) : orbit s ⊆ orbit t :=
  orbit_subset (per_orbit _) (h.trans (subset_orbit _))

@[simp]
theorem orbit_orbit (s : Set (X d)) : orbit (orbit s) = orbit s :=
  (per_orbit s).orbit_eq

@[simp]
theorem orbit_univ : orbit (Set.univ : Set (X d)) = Set.univ :=
  Set.eq_univ_of_univ_subset (subset_orbit _)

@[simp]
theorem orbit_empty : orbit (∅ : Set (X d)) = ∅ := by
  simp [orbit]

theorem orbit_eq_iUnion (s : Set (X d)) : orbit s = ⋃ k, (· + step k) ⁻¹' s := by
  ext x; simp [orbit]

theorem isOpen_orbit (hs : IsOpen s) : IsOpen (orbit s) := by
  rw [orbit_eq_iUnion]
  exact isOpen_iUnion fun k => hs.preimage (by fun_prop)

theorem measurableSet_orbit (hs : MeasurableSet s) : MeasurableSet (orbit s) := by
  rw [orbit_eq_iUnion]
  exact MeasurableSet.iUnion fun k => hs.preimage (by fun_prop)

theorem per_cell (s : Set (X d)) : Per (· ∈ cell s) :=
  per_orbit _

theorem isOpen_cell (s : Set (X d)) : IsOpen (cell s) :=
  isOpen_orbit isOpen_interior

theorem interior_subset_cell (s : Set (X d)) : interior s ⊆ cell s :=
  subset_orbit _

theorem subset_cell (hs : IsOpen s) : s ⊆ cell s := by
  simpa [hs.interior_eq] using interior_subset_cell s

theorem Per.cell_eq (hs : Per (· ∈ s)) (ho : IsOpen s) : cell s = s := by
  rw [cell, ho.interior_eq, hs.orbit_eq]

theorem cell_subset (ht : Per (· ∈ t)) (h : interior s ⊆ t) : cell s ⊆ t :=
  orbit_subset ht h

theorem cell_mono (h : s ⊆ t) : cell s ⊆ cell t :=
  orbit_mono (interior_mono h)

@[simp]
theorem cell_cell (s : Set (X d)) : cell (cell s) = cell s :=
  (per_cell s).cell_eq (isOpen_cell _)

@[simp]
theorem cell_interior (s : Set (X d)) : cell (interior s) = cell s := by
  simp [cell]

@[simp]
theorem cell_univ : cell (Set.univ : Set (X d)) = Set.univ := by
  simp [cell]

@[simp]
theorem cell_empty : cell (∅ : Set (X d)) = ∅ := by
  simp [cell]

theorem cube_pi (d : ℕ) :
    cube d = Set.univ.pi fun _ => Set.Ioc (-π) π := by
  ext; simp [cube, Set.mem_pi]

theorem measurableSet_cube (d : ℕ) : MeasurableSet (cube d) := by
  rw [cube_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem norm_le_of_mem_cube (hx : x ∈ cube d) : ‖x‖ ≤ π :=
  (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i =>
    abs_le.mpr ⟨(hx i).1.le, (hx i).2⟩

theorem mem_cube_of_lt (hx : ‖x‖ < π) : x ∈ cube d := by
  intro i
  have h := abs_lt.mp ((norm_le_pi_norm x i).trans_lt hx)
  exact ⟨h.1, h.2.le⟩

theorem cube_subset_ball (d : ℕ) : cube d ⊆ Metric.closedBall 0 π := fun _ hx =>
  mem_closedBall_zero_iff.mpr (norm_le_of_mem_cube hx)

theorem ball_subset_cube (d : ℕ) : Metric.ball 0 π ⊆ cube d := fun _ hx =>
  mem_cube_of_lt (mem_ball_zero_iff.mp hx)

theorem interior_cube (d : ℕ) : interior (cube d) = Metric.ball 0 π := by
  apply Set.Subset.antisymm
  · rw [← interior_closedBall _ Real.pi_pos.ne']
    exact interior_mono (cube_subset_ball d)
  · exact interior_maximal (ball_subset_cube d) Metric.isOpen_ball

theorem closure_cube (d : ℕ) : closure (cube d) = Metric.closedBall 0 π := by
  apply Set.Subset.antisymm (closure_minimal (cube_subset_ball d) Metric.isClosed_closedBall)
  rw [← closure_ball _ Real.pi_pos.ne']
  exact closure_mono (ball_subset_cube d)

theorem isBounded_cube (d : ℕ) : Bornology.IsBounded (cube d) :=
  Metric.isBounded_closedBall.subset (cube_subset_ball d)

theorem existsUnique_cube (x : X d) : ∃! k : Z d, x + step k ∈ cube d := by
  have h (i : Fin d) : ∃! k : ℤ, x i + 2 * π * k ∈ Set.Ioc (-π) π := by
    simpa [show -π + 2*π = π by ring, zsmul_eq_mul, mul_comm _ (2*π)] using
      existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (x i) (-π)
  choose k hk using fun i => (h i).exists
  exact ⟨k, hk, fun l hl => funext fun i => (h i).unique (hl i) (hk i)⟩

theorem eq_zero_of_step_mem_cube (hx : x ∈ cube d) {k : Z d} (hk : x + step k ∈ cube d) :
    k = 0 :=
  (existsUnique_cube x).unique hk (by simpa)

@[simp]
theorem orbit_cube (d : ℕ) : orbit (cube d) = Set.univ :=
  Set.eq_univ_of_forall fun x => (existsUnique_cube x).exists

theorem Per.of_cube {P : X d → Prop} (h : Per P) (hh : ∀ x ∈ cube d, P x) (x : X d) : P x := by
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  exact (h x k).mp (hh _ hk)

theorem Per.orbit_inter_cube (hs : Per (· ∈ s)) : orbit (s ∩ cube d) = s := by
  refine (orbit_subset hs Set.inter_subset_left).antisymm (fun x hx => ?_)
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  exact ⟨k, hs.mem hx k, hk⟩

theorem orbit_inter_cube (hs : s ⊆ cube d) : orbit s ∩ cube d = s := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (subset_orbit _) hs)
  rintro x ⟨⟨k, hk⟩, hx⟩
  have := eq_zero_of_step_mem_cube hx (hs hk)
  subst k
  simpa using hk

theorem cell_inter_cube (hs : s ⊆ cube d) : cell s ∩ cube d = interior s :=
  orbit_inter_cube (interior_subset.trans hs)

theorem finite_steps (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t) :
    {k | ∃ x ∈ s, x + step k ∈ t}.Finite := /-impl-/ by
  obtain ⟨a, ha⟩ := hs.exists_norm_le
  obtain ⟨b, hb⟩ := ht.exists_norm_le
  apply (finite_lat ((b+a)/(2*π)) 0).subset
  rintro k ⟨x, hx, hk⟩
  rw [Set.mem_ofPred_eq, sub_zero, norm_lat, le_div_iff₀ Real.two_pi_pos, mul_comm,
    ← norm_step]
  calc
    _ = ‖(x + step k) - x‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (hb _ hk) (ha _ hx))

theorem locallyFinite_steps (hs : Bornology.IsBounded s) :
    LocallyFinite (fun k => (· + step k) ⁻¹' s) := by
  intro x
  refine ⟨_, Metric.ball_mem_nhds x one_pos,
    (finite_steps (s := Metric.ball x 1) Metric.isBounded_ball hs).subset ?_⟩
  rintro k ⟨y, h, hy⟩
  exact ⟨y, hy, h⟩

theorem isClosed_orbit (hs : IsCompact s) : IsClosed (orbit s) := by
  rw [orbit_eq_iUnion]
  exact (locallyFinite_steps hs.isBounded).isClosed_iUnion fun _ =>
    hs.isClosed.preimage (by fun_prop)

theorem closure_orbit (hs : Bornology.IsBounded s) : closure (orbit s) = orbit (closure s) :=
  Set.Subset.antisymm
    (closure_minimal (orbit_mono subset_closure) (isClosed_orbit hs.isCompact_closure))
    (orbit_subset (per_orbit s).closure (closure_mono (subset_orbit s)))

theorem Per.finite_cover (hs : Per (· ∈ s)) (hc : IsClosed s) {ι : Type*} (U : ι → Set (X d))
    (ho : ∀ i, IsOpen (U i)) (hp : ∀ i, Per (· ∈ U i)) (h : s ⊆ ⋃ i, U i) :
    ∃ t : Finset ι, s ⊆ ⋃ i ∈ t, U i := by
  obtain ⟨t, ht⟩ := ((isCompact_closedBall (0 : X d) π).inter_right hc).elim_finite_subcover
    U ho (Set.inter_subset_right.trans h)
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (ht ⟨cube_subset_ball d hk, hs.mem hx k⟩)
  exact Set.mem_iUnion₂.mpr ⟨i, hi, (hp i x k).mp hi'⟩

section
variable {E : Type*} [NormedAddCommGroup E] {f : X d → E}

theorem Per.bounded (hf : Per f) (hc : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, h⟩ := (isCompact_closedBall 0 π).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, by positivity, fun x => ?_⟩
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  rw [← hf x k]; exact le_max_of_le_right (h _ (cube_subset_ball d hk))

theorem Per.uniformContinuous (hf : Per f) (hc : Continuous f) :
    UniformContinuous f := by
  intro s hs
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    ((isCompact_closedBall 0 π).uniformContinuousAt_of_continuousAt f
      (fun _ _ => hc.continuousAt) hs)
  refine Metric.mem_uniformity_dist.mpr ⟨δ, hδ, fun {x y} hxy => ?_⟩
  obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
  change (f x, f y) ∈ s
  rw [← hf x k, ← hf y k]
  exact h (show dist _ (y+step k) < δ by simpa) (cube_subset_ball d hk)

end

section
open Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}

theorem Per.pds (hf : Per f) (w : List (Fin d)) : Per (pds w f) := /-impl-/
  fun x k => Function.Periodic.pds (fun y => hf y k) w x

theorem Per.pd (hf : Per f) (i : Fin d) : Per (pd i f) := hf.pds [i]

theorem Per.cBd {k : ℕ} (hf : Per f) (hc : ContDiff ℝ k f) :
    ∃ C, CBd k f C := /-impl-/ by
  refine CBd.exists_of_pds hc fun w hw => ?_
  obtain ⟨C, _, h⟩ := (hf.pds w).bounded (CBd.continuous_pds hc hw)
  exact ⟨C, h⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
