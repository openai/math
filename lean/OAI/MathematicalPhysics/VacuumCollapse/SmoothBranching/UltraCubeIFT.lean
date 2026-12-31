module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeRaise
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Cube tools for parameter dependence

Two methods useful for implicit solving arguments in calibration
(Hc–Hg).

1. Converging plots on cubes. For example, given a flow which
   preserves converging plots (to some order), use this method
   to get cube bounds on the flow.
2. Cube-based implicit solving: robust even when smooth parameter
   dependence isn't guaranteed, can work with solutions selected
   just on restricted parameters where suitable estimates hold.
-/

/-!
# Converging plots on cubes

Links `TendsCAt` and cube arguments in the ultrapower. One use:
extract quantitative dependence for higher order calibration
from qualitative stability for smoothly converging data.

* A bounded cube extends to a smoothly converging family on
  finite dimensional parameter space (`plot_tends`).
* The same holds for cubes of functions whose coefficients
  converge smoothly (`plot_tends_family`).
* Conversely, smooth convergence implies joint cube bounds
  (`TendsCAt.cube`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

namespace Ultra
open SmoothBranching.Extensions

open _root_.Filter Topology
open scoped _root_.ContDiff FastInstances

namespace Box

open Finset

variable {E F : Type*} {d : ℕ} {b : Box}

/-! ## Extension from a finite cube

Assign each axis a coordinate; the nodes are box vertices
with side-lengths given by the axis scales. Use the canonical
multi-affine extension, with unused coordinates ignored.
-/

private def label (b : Box) (d i : ℕ) : Option (Fin d) :=
  if h : b.dim ≤ d ∧ i ∈ b.axes then
    some (Fin.castLE h.1 (b.axes.equivFin ⟨i, h.2⟩))
  else none

private theorem label_inj (hd : b.dim ≤ d) : Set.InjOn (b.label d) ↑b.axes := by
  intro i hi j hj h
  rw [label, label, dite_eq_left ⟨hd, hi⟩, dite_eq_left ⟨hd, hj⟩] at h
  exact congrArg Subtype.val (b.axes.equivFin.injective
    (Fin.castLE_injective hd (Option.some.inj h)))

private def coord : Option (Fin d) → V d → ℝ
  | some j => fun x => x j
  | none => fun _ => 0

private def delta (b : Box) (d i : ℕ) : V d :=
  fun j => if b.label d i = some j then b.len i else 0

/-- Nodes for interpolation of cubes on box b with dim ≤ d. -/
public def node (b : Box) (d : ℕ) : Cu (V d) :=
  affCu 0 (b.delta d)

public theorem aff_node (b : Box) (d : ℕ) : b.Aff 1 (b.node d) := by
  apply aff_affCu
  intro i _
  rw [one_mul, pi_norm_le_iff_of_nonneg (b.pos i).le]
  intro j
  unfold delta
  split
  · rw [Real.norm_of_nonneg (b.pos i).le]
  · exact (norm_zero.trans_le (b.pos i).le)

@[simp] public theorem vertex_empty_node (b : Box) (d : ℕ) :
    vertex ∅ (b.node d) = 0 :=
  vertex_empty_affCu ..

variable {a t : Finset ℕ}

private theorem coord_node (hd : b.dim ≤ d) (ht : t ⊆ b.axes)
    {i : ℕ} (hi : i ∈ b.axes) :
    coord (b.label d i) (vertex t (b.node d)) = if i ∈ t then b.len i else 0 := by
  have : ∃ j, b.label d i = some j := by
    rw [label, dite_eq_left ⟨hd, hi⟩]; exact ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := this
  change coord _ (vertex t (affCu 0 (b.delta d))) = _
  rw [hj, vertex_affCu, zero_add, coord]
  dsimp only
  rw [Finset.sum_apply, ← sum_ite_eq' t i b.len]
  apply sum_congr rfl
  intro k hk
  rw [delta, ← hj]
  simp only [show b.label d k = b.label d i ↔ k = i from
    ⟨label_inj hd (ht hk) hi, congrArg _⟩]

private abbrev Keys (d : ℕ) := Finset (Option (Fin d))

private def key (b : Box) (d : ℕ) (a : Finset ℕ) : Keys d :=
  a.image (b.label d)

private def weight (k : Keys d) (x : V d) : ℝ :=
  ∏ j ∈ k, coord j x

private theorem key_inj (hd : b.dim ≤ d) (ha : a ⊆ b.axes) (ht : t ⊆ b.axes)
    (e : b.key d a = b.key d t) : a = t := by
  suffices ∀ {p q}, p ⊆ b.axes → q ⊆ b.axes → b.key d p = b.key d q → p ⊆ q from
    Subset.antisymm (this ha ht e) (this ht ha e.symm)
  intro p q hp hq he i hi
  have : b.label d i ∈ b.key d q := he ▸ mem_image_of_mem _ hi
  obtain ⟨j, hj, e⟩ := mem_image.mp this
  exact (label_inj hd (hq hj) (hp hi) e) ▸ hj

private theorem weight_cd {k : Keys d} {m : ℕ∞ω} : ContDiff ℝ m (weight k) := by
  refine contDiff_prod fun j _ => ?_
  cases j
  · exact contDiff_const
  · exact contDiff_apply ℝ ℝ _

private theorem weight_zero (k : Keys d) :
    weight k 0 = if k = ∅ then 1 else 0 := by
  unfold weight
  split
  · subst k; exact prod_empty
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr ‹k ≠ ∅›
    exact prod_eq_zero hj (by cases j <;> rfl)

private theorem weight_node (hd : b.dim ≤ d) (ha : a ⊆ b.axes) (ht : t ⊆ b.axes) :
    weight (b.key d a) (vertex t (b.node d)) = if a ⊆ t then b.step a else 0 := by
  rw [weight, key, prod_image ((label_inj hd).mono (coe_subset.mpr ha))]
  split
  · exact prod_congr rfl fun i hi =>
      (coord_node hd ht (ha hi)).trans (ite_eq_left (‹a ⊆ t› hi))
  · obtain ⟨i, hi, hit⟩ := not_subset.mp ‹¬a ⊆ t›
    exact prod_eq_zero hi ((coord_node hd ht (ha hi)).trans (ite_eq_right hit))

variable [AddCommGroup F] [Module ℝ F]

/-- Extend cube into a d-dimensional parameter space. -/
public def plot (b : Box) (d : ℕ) (u : Cu F) (x : V d) : F :=
  ∑ a ∈ b.axes.powerset, weight (b.key d a) x • b.coeff a u

public theorem plot_node (hd : b.dim ≤ d) (u : Cu F) :
    b.At (b.plot d u (b.node d) = u) := by
  apply onCube_iff.mpr
  intro t ht
  change b.plot d u (vertex t (b.node d)) = vertex t u
  rw [plot, ← sum_subset (powerset_mono.mpr ht), ← sum_cdif t u]
  · refine sum_congr rfl fun a ha => ?_
    rw [mem_powerset] at ha
    rw [weight_node hd (ha.trans ht) ht, ite_eq_left ha, step_smul_coeff]
  · intro a ha ha'
    rw [mem_powerset] at ha ha'
    rw [weight_node hd ha ht, ite_eq_right ha', zero_smul]

@[simp] public theorem plot_zero (b : Box) (d : ℕ) (u : Cu F) :
    b.plot d u 0 = vertex ∅ u := by
  simp [plot, weight_zero, key, ite_smul]

public theorem plot_congr (d : ℕ) {u v : Cu F} (h : b.At (u = v)) :
    b.plot d u = b.plot d v := by
  ext x
  rw [plot, plot]
  refine sum_congr rfl fun a ha => ?_
  rw [b.coeff_congr (h.subset (mem_powerset.mp ha))]

public theorem map_plot (b : Box) [AddCommGroup E] [Module ℝ E]
    (L : F →ₗ[ℝ] E) (d : ℕ) (u : Cu F) (x : V d) :
    L (b.plot d u x) = b.plot d (L u) x := by
  simp only [plot, coeff, map_sum, map_smul, map_cdif]

public theorem plot_apply (b : Box) (d : ℕ) (u : Cu (E → F)) (x : V d) (z : E) :
    b.plot d u x z = b.plot d (u z) x :=
  b.map_plot (LinearMap.proj z) d u x

public theorem plot_apply_eq (d : ℕ) {u : Cu (E → F)} {y z : E}
    (h : b.At (u y = u z)) (x : V d) :
    b.plot d u x y = b.plot d u x z := by
  rw [plot_apply, plot_apply, plot_congr d h]

public theorem plot_periodic [Add E] (d : ℕ) {u : Cu (E → F)} {v : E}
    (h : b.At (Function.Periodic u v)) (x : V d) :
    Function.Periodic (b.plot d u x) v :=
  fun _ => plot_apply_eq d (fun _ hi => h hi _) x

/-! ## Organize coefficients by a fixed finite set of monomials

As the axes can vary, for the limit argument we label terms by
their parameter-space monomials. The corresponding coefficients
just pick out a cube coefficient (or are zero).
-/

private def coef (b : Box) (k : Keys d) (u : Cu F) : F :=
  ∑ a ∈ b.axes.powerset with b.key d a = k, b.coeff a u

private theorem plot_eq (b : Box) (d : ℕ) (u : Cu F) (x : V d) :
    b.plot d u x = ∑ k : Keys d, weight k x • b.coef k u := by
  simp only [plot, coef, sum_filter, Finset.smul_sum]
  rw [sum_comm]
  simp

private theorem coef_empty (b : Box) (d : ℕ) (u : Cu F) :
    b.coef (∅ : Keys d) u = vertex ∅ u := by
  simp [coef, sum_filter, key]

private theorem coef_cases (hd : b.dim ≤ d) {k : Keys d} (hk : k ≠ ∅) (u : Cu F) :
    b.coef k u = 0 ∨ ∃ a ⊆ b.axes, a.Nonempty ∧ b.coef k u = b.coeff a u := by
  let S := b.axes.powerset.filter (fun a => b.key d a = k)
  rcases S.eq_empty_or_nonempty with e|⟨a, ha⟩
  · left
    change ∑ a ∈ S, b.coeff a u = 0
    rw [e, sum_empty]
  right
  obtain ⟨ha', he⟩ := mem_filter.mp ha
  rw [mem_powerset] at ha'
  refine ⟨a, ha', nonempty_iff_ne_empty.mpr ?_, sum_eq_single_of_mem a ha ?_⟩
  · rintro rfl
    exact hk (he.symm.trans (image_empty _))
  · intro t ht hne
    obtain ⟨ht', he'⟩ := mem_filter.mp ht
    exact (hne (key_inj hd (mem_powerset.mp ht') ha' (he'.trans he.symm))).elim

private theorem coef_cases_ev {b : Hy Box} (hd : Ev (b.dim ≤ d)) {k : Keys d} (hk : k ≠ ∅)
    (u : HC F) :
    Ev (b.coef k u = 0) ∨
      ∃ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) ∧ Ev a.Nonempty ∧ Ev (b.coef k u = b.coeff a u) := by
  have h : Ev (b.coef k u = 0 ∨ ∃ a ⊆ b.axes, a.Nonempty ∧ b.coef k u = b.coeff a u) :=
    hd.mono fun hd => coef_cases hd hk _
  simpa only [ev_or, ev_exists, ev_and] using h

end Box

open Box

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Hy Box} {d : ℕ} {n : ℕ∞ω}

/-! ## Extending cubes with smooth convergence -/

public theorem plot_tends_of_near (hd : Ev (b.dim ≤ d)) {u : HC F}
    (h : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → ∃ v : F, Near (𝓝 v) (b.coeff a u)) :
    ∃ g : V d → F, Near (𝓝 (g 0)) (vertex ∅ u) ∧
      ∀ p, TendsCAt ⊤ uf (fun i => (@b i).plot d (@u i)) g p := by
  have step : ∀ k : Keys d, ∃ v : F, Near (𝓝 v) (b.coef k u) := by
    intro k
    by_cases hk : k = ∅
    · simpa only [hk, coef_empty, coeff_empty] using h ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _))
    rcases coef_cases_ev hd hk u with he|⟨a, ha, -, he⟩
    · exact ⟨0, (Near.const _).congr (he.mono Eq.symm)⟩
    · obtain ⟨v, hv⟩ := h a ha
      exact ⟨v, hv.congr (he.mono Eq.symm)⟩
  choose v hv using step
  refine ⟨fun x => ∑ k, weight k x • v k, ?_, fun p => ?_⟩
  · simpa [weight_zero, ite_smul, coef_empty] using hv ∅
  · simp only [funext (plot_eq _ d _)]
    exact .sum fun k _ => weight_cd.contDiffAt.tendsCAt.smul (tendsCAt_const (hv k))

/-- Bounded cubes give smoothly converging plots. -/
public theorem plot_tends [FiniteDimensional ℝ F] (hd : Ev (b.dim ≤ d)) {u : HC F}
    (hu : b.N u ≲ 1) :
    ∃ g : V d → F, Near (𝓝 (g 0)) (vertex ∅ u) ∧
      ∀ p, TendsCAt ⊤ uf (fun i => (@b i).plot d (@u i)) g p := by
  obtain ⟨C, -, hC⟩ := hu
  refine plot_tends_of_near hd fun a ha => exists_near_of_norm_le (C := C) ?_
  filter_upwards [ha, hC] with i ha hC
  rw [abs_one, mul_one] at hC
  exact (b.coeff_le ha u).trans ((le_abs_self _).trans hC)

section

variable {S : Set E} {u : HC (E → F)} {w : E → F}

private theorem tends_congr {f g : UIdx → E → F} {x : E}
    (hf : TendsCAt n uf f w x) (he : f =ᶠ[uf] g) : TendsCAt n uf g w x :=
  hf.congr ((tendsto_fst.eventually he).mono fun _ h => congrFun h _) .rfl

/-- Convergence for plots of functions, preserving linear constraints
on the limit. -/
public theorem plot_tends_family_mem (hd : Ev (b.dim ≤ d)) {A : Submodule ℝ (E → F)}
    (hw : w ∈ A)
    (h0 : ∀ z ∈ S, TendsCAt n uf (fun i => vertex ∅ (@u i)) w z)
    (h : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → Ev a.Nonempty → ∃ v ∈ A,
      ∀ z ∈ S, TendsCAt n uf (fun i => (@b i).coeff (@a i) (@u i)) v z) :
    ∃ g : V d → E → F, g 0 = w ∧ (∀ p, g p ∈ A) ∧
      ∀ p z, z ∈ S → TendsCAt n uf
        (fun i => Function.uncurry ((@b i).plot d (@u i))) (Function.uncurry g) (p, z) := by
  have step : ∀ k : Keys d, ∃ v : E → F, v ∈ A ∧ (k = ∅ → v = w) ∧ ∀ z ∈ S,
      TendsCAt n uf (fun i => (@b i).coef k (@u i)) v z := by
    intro k
    by_cases hk : k = ∅
    · subst k
      exact ⟨w, hw, fun _ => rfl, by simpa only [coef_empty] using h0⟩
    rcases coef_cases_ev hd hk u with he|⟨a, ha, ha', he⟩
    · refine ⟨0, A.zero_mem, fun h => (hk h).elim, fun _ _ => ?_⟩
      exact tends_congr (tendsCAt_fixed (c := (0 : F))) (he.mono Eq.symm)
    · obtain ⟨v, hA, hv⟩ := h a ha ha'
      exact ⟨v, hA, fun h => (hk h).elim, fun z hz => tends_congr (hv z hz) (he.mono Eq.symm)⟩
  choose v hA hw' hv using step
  refine ⟨fun p => ∑ k, weight k p • v k, ?_, fun p => ?_, fun p z hz => ?_⟩
  · simp [weight_zero, ite_smul, hw' ∅ rfl]
  · exact A.sum_mem fun k _ => A.smul_mem _ (hA k)
  · simp only [Function.uncurry_def, plot_eq, Finset.sum_apply, Pi.smul_apply]
    refine TendsCAt.sum fun k _ => ?_
    exact (tendsCAt_fst.andThen weight_cd.contDiffAt.tendsCAt).smul
      (tendsCAt_snd.andThen (hv k z hz))

/-- Convergence for plots of functions, testing cube coefficients. -/
public theorem plot_tends_family (hd : Ev (b.dim ≤ d))
    (h0 : ∀ z ∈ S, TendsCAt n uf (fun i => vertex ∅ (@u i)) w z)
    (h : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → Ev a.Nonempty → ∃ v,
      ∀ z ∈ S, TendsCAt n uf (fun i => (@b i).coeff (@a i) (@u i)) v z) :
    ∃ g : V d → E → F, g 0 = w ∧
      ∀ p z, z ∈ S → TendsCAt n uf
        (fun i => Function.uncurry ((@b i).plot d (@u i))) (Function.uncurry g) (p, z) := by
  simpa using plot_tends_family_mem hd (A := ⊤) trivial h0 (by simpa using h)

/-- Vanishing case. -/
public theorem plot_tends_family_zero (hd : Ev (b.dim ≤ d))
    (h : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) →
      ∀ z ∈ S, TendsCAt n uf (fun i => (@b i).coeff (@a i) (@u i)) 0 z) :
    ∀ p z, z ∈ S → TendsCAt n uf
      (fun i => Function.uncurry ((@b i).plot d (@u i))) 0 (p, z) := by
  obtain ⟨g, _, hg, ht⟩ := plot_tends_family_mem hd (A := ⊥) (Submodule.zero_mem _)
    (by simpa using h ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _)))
    (fun a ha _ => ⟨_, Submodule.zero_mem _, h a ha⟩)
  have : g = 0 := funext hg
  subst g
  exact ht

end

/-! ## Cube bounds from smooth convergence -/

variable {f : Hy (E → F)} {g : E → F} {y : E} {u : HC E}

/-- Smooth convergence gives bounded jets in the halo. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.jetAt {x : Hy E}
    (h : TendsCAt d uf @f g y) (hx : Near (𝓝 y) x) :
    JetAt .base d 1 f x := by
  apply JetAt.of_bound (.const (jnorm d g y + 1))
  exact (tendsto_id.prodMk hx.tendsto).eventually
    ((h.eventually_contDiffAt le_rfl (by simp)).and
      ((h.tendsto_jnorm le_rfl).eventually (ge_mem_nhds (lt_add_one _))))

omit [NormedSpace ℝ E] in
private theorem near_iff {x : Hy E} : Near (𝓝 y) x ↔ ‖x - y‖ ≺[.base] 1 := by
  simp only [near_nhds_iff, dist_eq_norm_sub, Budget.strict_base]

omit [NormedSpace ℝ E] in
private theorem osc_of_N (hN : b.N u ≲ 1) : b.osc u ≲[.base] 1 :=
  .trans (.of_le (.of_forall (osc_nonneg ..)) (.of_forall (osc_le_N ..)))
    (Budget.bound_base.mpr hN)

/-- Smooth convergence gives cube bounds on cubes near the base point. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.cube
    (h : TendsCAt d uf @f g y) (hd : Ev (b.dim ≤ d))
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → Near (𝓝 y) (vertex a u))
    (hN : b.N u ≲ 1) :
    b.N (f u) ≲ 1 :=
  Budget.bound_base.mp <|
  cube_of_jet_halo (fun _ h' => h.jetAt (near_iff.mpr h'))
    (.const d) hd (fun _ ha => near_iff.mp (hx _ ha))
    (osc_of_N hN)

omit [NormedSpace ℝ E] in
public theorem vertexNear
    (hm : b.mesh ≺ 1) (hN : b.N u ≲ 1) (hx : Near (𝓝 y) (vertex ∅ u))
    (a : Hy (Finset ℕ)) (ha : Ev (a ⊆ b.axes)) :
    Near (𝓝 y) (vertex a u) :=
  near_iff.mpr (vertex_halo_of_mesh (Budget.strict_base.mpr hm) (osc_of_N hN)
    (near_iff.mp hx) a ha)

public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.cube_of_mesh
    (h : TendsCAt d uf @f g y) (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺ 1)
    (hN : b.N u ≲ 1) (hx : Near (𝓝 y) (vertex ∅ u)) :
    b.N (f u) ≲ 1 :=
  h.cube hd (vertexNear hm hN hx) hN

public theorem nodeBound (hd : Ev (b.dim ≤ d)) :
    b.N (b.node d) ≲ 1 := by
  refine .trans (.of_le (.of_forall (N_nonneg ..)) ?_) (.const d)
  filter_upwards [hd] with i hi
  rw [N_eq, vertex_empty_node, norm_zero, zero_add]
  exact (b.aff_node d).osc_le.trans (by simpa using hi)

public theorem nodeNear (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺ 1) (a : Hy (Finset ℕ))
    (ha : Ev (a ⊆ b.axes)) :
    Near (𝓝 0) (vertex a (b.node d)) :=
  vertexNear hm (nodeBound hd) (by simp only [vertex_empty_node]; exact Near.const 0) a ha

end Ultra

end

/-!
# Cube-based implicit solving

A form of implicit function theorem used in calibration. Only
assumes cube bounds on the map, plus an inverse bound on the
differential. Works for Banach spaces, with asymptotic losses.
The root is selected by a deterministic rule (`nearestRoot`);
the estimates are in the ultrapower.

See:

* `C11`: cube hypothesis, yields C¹ regularity, derivative
  bounds and stability;
* `cube_fderiv`: additional cube parameter dependence
  for the linearization;
* `Rootable.solve`, `cube_roots`: pointwise solving and
  behavior on cubes.
-/

@[expose] public section

noncomputable section

namespace Ultra
open scoped Grow

open Filter Topology
open scoped FastInstances FastInstances.Normed

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {B : Hy Box} {d : ℕ} {δ : Hy ℝ}

/-- All vertices in a halo. -/
def TinyVertices (b : Budget) (B : Hy Box) (x : HC E) : Prop :=
  ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) → ‖vertex a x‖ ≺[b] 1

/-- A family on a cube acts on cubes in a halo with bounds. -/
def CubeBound (b : Budget) (B : Hy Box) (f : HC (E → F)) : Prop :=
  ∀ x : HC E, TinyVertices b B x →
    (B.N x ≲[b] 1) → B.N (f x) ≲[b] 1

def C11 (b : Budget) (f : Hy (E → F)) : Prop :=
  ∀ B : Hy Box, Ev (B.dim ≤ 2) → B.mesh ≺[b] 1 → CubeBound b B f

/-! ## Adding a cube axis -/

theorem vertex_join_cases {G : Type*} {a : Hy (Finset ℕ)}
    (ha : Ev (a ⊆ (B.raise δ).axes)) (x y : HC G) :
    ∃ t : Hy (Finset ℕ), Ev (t ⊆ B.axes) ∧
      (Ev (vertex a (B.join x y) = vertex t x) ∨
       Ev (vertex a (B.join x y) = vertex t y)) := by
  have h : Ev (∃ t ⊆ B.axes,
      vertex a (B.join x y) = vertex t x ∨ vertex a (B.join x y) = vertex t y) := by
    filter_upwards [ha] with i ha
    exact ((B.at_join δ x y
      (fun z => ∃ t ⊆ B.axes, z = vertex t x ∨ z = vertex t y)).mpr
        ⟨fun _ h => ⟨_, h, .inl rfl⟩, fun _ h => ⟨_, h, .inr rfl⟩⟩).vertex ha
  simpa only [ev_exists, ev_and, ev_or] using h

section

omit [NormedSpace ℝ E]

theorem TinyVertices.join {x y : HC E} (hx : TinyVertices b B x)
    (hy : TinyVertices b B y) :
    TinyVertices b (B.raise δ) (B.join x y) := by
  intro a ha
  obtain ⟨t, ht, he|he⟩ := vertex_join_cases ha x y
  · vgrow [he, hx t ht]
  · vgrow [he, hy t ht]

private theorem raiseLen_eq (hp : Ev (0 < δ)) (ht : δ ≺[b] 1) :
    Ev (Box.raiseLen δ = δ) := by
  have h : Ev (δ ≤ 1) := by ugrow [ht]
  exact (hp.and h).mono Box.raiseLen_eq

theorem bound_N_raise (hp : Ev (0 < δ)) (ht : δ ≺[b] 1) {r : Hy ℝ} {x y : HC E} :
    (B.raise δ).N (B.join x y) ≲[b] r ↔ B.N x ≲[b] r ∧ B.N (y - x) ≲[b] r * δ := by
  have e : Ev ((B.raise δ).N (B.join x y) = B.N x + B.N (y - x) / δ) := by
    filter_upwards [raiseLen_eq hp ht] with i he
    rw [Box.raise]
    change Box.N _ (cjoin _ _ _) = _
    rw [Box.N_extend_cjoin B.newAxis_notMem, he]
  constructor
  · intro h
    ugrow [hp, h, e, show Ev (0 ≤ B.N x) from .of_forall (Box.N_nonneg ..),
      show Ev (0 ≤ B.N (y-x)) from .of_forall (Box.N_nonneg ..)]
  · rintro ⟨hx, hy⟩
    ugrow [hp, hx, hy, e]

theorem tiny_mesh_raise (hm : B.mesh ≺[b] 1) (hp : Ev (0 < δ)) (ht : δ ≺[b] 1) :
    (B.raise δ).mesh ≺[b] 1 := by
  have h : Ev (0 ≤ (B.raise δ).mesh ∧ (B.raise δ).mesh ≤ B.mesh + δ) := by
    filter_upwards [raiseLen_eq hp ht, hp] with i he hp
    exact ⟨Box.mesh_nonneg _, Box.mesh_extend_le (le_add_of_nonneg_right hp.le)
      (he.trans_le (le_add_of_nonneg_left B.mesh_nonneg))⟩
  ugrow [h, hm, ht]

omit [NormedSpace ℝ F] in
/-- Difference bound by appending an axis. -/
theorem delta_of_cubeBound {f g : HC (E → F)} {x y : HC E}
    (h : CubeBound b (B.raise δ) (B.join f g))
    (hp : Ev (0 < δ)) (ht : δ ≺[b] 1)
    (hx : TinyVertices b B x) (hy : TinyVertices b B y)
    (hN : B.N x ≲[b] 1) (hd : B.N (y - x) ≲[b] δ) :
    B.N (g y - f x) ≲[b] δ := by
  have H := h _ (hx.join hy) ((bound_N_raise hp ht).mpr ⟨hN, by simpa using hd⟩)
  have he [UIdx] :
      (fun [CIdx] => B.join f g (B.join x y)) =
      (fun [CIdx] => B.join (f x) (g y)) := by
    funext v
    unfold Box.join cjoin
    split <;> rfl
  simp only [he] at H
  simpa only [one_mul] using ((bound_N_raise hp ht).mp H).2

end

private theorem bound_limit {F : Hy (ℝ → ℝ)} {L : Hy ℝ}
    (ht : Ev (Tendsto F (𝓝[>] 0) (𝓝 L)))
    (h : ∀ t : Hy ℝ, Ev (0 < t) → t ≺[b] 1 → F t ≲[b] 1) :
    L ≲[b] 1 := by
  obtain ⟨ε, he, hp⟩ := b.exists_eps
  have : Ev (∃ t, 0 < t ∧ t ≤ ε ∧ |L| ≤ |F t| + 1) := by
    filter_upwards [ht, hp] with i ht hp
    have h1 := (ht.abs.add_const 1).eventually (le_mem_nhds (lt_add_one _))
    have hp' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ ε :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)
    exact (hp'.and (h2.and h1)).exists
  obtain ⟨t, ht, ht', hl⟩ : ∃ t : Hy ℝ, Ev (0 < t) ∧ Ev (t ≤ ε) ∧ Ev (|L| ≤ |F t| + 1) := by
    simpa only [ev_exists, ev_and] using this
  ugrow [hl, h t ht (by ugrow [he, ht, ht'])]

private theorem bound_N_CLM {L : HC (E →L[ℝ] F)}
    (hd : Ev (B.dim ≤ d))
    (h : ∀ w : Hy E, Ev (‖w‖ ≤ 1) → B.N (L w) ≲[b] 1) :
    B.N L ≲[b] 1 := by
  obtain ⟨w, hw, hw'⟩ := testNCLM (E := E) (F := F) B L
  refine .trans (.of_le (.of_forall (Box.N_nonneg ..)) hw') ?_
  have h2 : (2:ℝ) ^ B.dim ≲[b] 1 := by
    refine .trans (.of_le (.of_forall (pow_nonneg (by norm_num) _)) ?_) (.const (2^d))
    exact hd.mono (pow_le_pow_right₀ (by norm_num))
  ugrow [h w hw, h2]

/-- Cube bound on linearization, testing one further (tiny) axis. -/
theorem cube_fderiv {g : HC (E → F)} {x : HC E}
    (hd : Ev (B.dim ≤ d))
    (hdiff : Ev (B.At (DifferentiableAt ℝ g x)))
    (hx : TinyVertices b B x) (hxN : B.N x ≲[b] 1)
    (h : ∀ δ : Hy ℝ, Ev (0 < δ) → δ ≺[b] 1 → CubeBound b (B.raise δ) (B.join g g)) :
    B.N (fderiv ℝ g x) ≲[b] 1 := by
  apply bound_N_CLM hd
  intro w hw
  let t : Hy (ℝ → ℝ) := fun δ => B.N (δ⁻¹ • (g (x + δ • w) - g x))
  apply bound_limit (F := t)
  · filter_upwards [hdiff] with i hi
    exact B.tendsto_N (x := fun δ : ℝ => δ⁻¹ • (g (x + δ • w) - g x)) fun _ ha =>
      (((hi ha).hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE _)
  · intro δ hp ht
    have hy : TinyVertices b B (x + δ • w) := by
      intro a ha
      change ‖vertex a x + δ • w‖ ≺[b] 1
      vgrow [hx a ha, ht, hw]
    have hN : B.N (x + δ • w - x) ≲[b] δ := by
      simp only [add_sub_cancel_left, Box.N_const]
      vgrow [hw]
    have hb := delta_of_cubeBound (h δ hp ht) hp ht hx hy hxN hN
    simp only [t, Box.N_const_smul, Real.norm_eq_abs]
    ugrow [hb, hp]

/-! ## At one point -/

variable {f : Hy (E → F)} {x y : Hy E}

private theorem const_join (B : Box) {G : Type} (v : G) :
    (fun [CIdx] => B.join v v) = (fun [CIdx] => v) := by
  funext i
  unfold Box.join cjoin
  split <;> rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lip_of_cubeBound
    (h : ∀ B : Hy Box, Ev (B.dim = 1) → B.mesh ≺[b] 1 → CubeBound b B f)
    (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) :
    ‖f y - f x‖ ≲[b] ‖y - x‖ := by
  by_cases he : Ev (y = x)
  · apply Budget.Bound.of_abs_le
    filter_upwards [he] with i hi
    simp [hi]
  have hp : Ev (0 < ‖y - x‖) := (ev_not.mpr he).mono fun h =>
    norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have ht : ‖y - x‖ ≺[b] 1 := by vgrow [hx, hy]
  let B := Box.unit ∅
  have hd : Ev ((B.raise ‖y-x‖).dim = 1) :=
    Ev.of_forall (by intro; rw [Box.dim_raise]; rfl)
  have hm : B.mesh ≺[b] 1 := by
    simp only [Box.mesh_empty (b := B) rfl]
    ugrow []
  have h' : CubeBound b (B.raise ‖y-x‖) (B.join f f) := by
    simpa only [const_join] using h _ hd (tiny_mesh_raise hm hp ht)
  simpa only [Box.N_const] using
    delta_of_cubeBound (x := x) (y := y) h' hp ht (fun _ _ => hx) (fun _ _ => hy)
      (by simp only [Box.N_const]; exact hx.bound)
      (by simp only [Box.N_const]; exact .rfl)

namespace C11

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem lip (h : C11 b f) (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) :
    ‖f y - f x‖ ≲[b] ‖y-x‖ :=
  lip_of_cubeBound (fun _ hd => h _ (hd.mono fun e => e.trans_le (by decide))) hx hy

variable [CompleteSpace F]

theorem jet (h : C11 b f) (hx : ‖x‖ ≺[b] 1) :
    JetAt b 1 1 f x := by
  refine jet_of_affine_halo (R := 1) (k := 2) (.of_forall one_ne_zero)
    ?_ (.of_forall (by intro; decide))
  intro B y hd hm ha hy
  have ht : TinyVertices b B y := by
    intro a ea
    vgrow! [hy a ea, hx]
  have hl : Nat.cast B.dim ≲[b] 1 :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (hd.mono (Nat.cast_le.mpr ·)))
      (.const (Nat.cast 2))
  refine (h B hd hm y ht ?_).top_coeff
  simp only [Box.N_eq]
  exact .add (ht ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _))).bound
    (osc_affine hl ha)

theorem diff (h : C11 b f) (hx : ‖x‖ ≺[b] 1) :
    Ev (DifferentiableAt ℝ f x) :=
  (h.jet hx).cd.mono fun h => h.differentiableAt (by simp)

theorem lip_fderiv (h : C11 b f) (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≲[b] ‖y-x‖ := by
  refine lip_of_cubeBound (f := fderiv ℝ f) ?_ hx hy
  intro B hd hm z hz hN
  refine cube_fderiv (hd.mono Eq.le) ?_ hz hN ?_
  · simp only [Box.At, onCube_iff]
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => h.diff (hz a ha)
  · intro δ hp ht
    have hd' : Ev ((B.raise δ).dim ≤ 2) := hd.mono fun hd => by
      rw [Box.dim_raise, hd]
    simpa only [const_join] using h _ hd' (tiny_mesh_raise hm hp ht)

theorem bound_fderiv (h : C11 b f) (hx : ‖x‖ ≺[b] 1) :
    ‖fderiv ℝ f x‖ ≲[b] 1 :=
  (JetAt.fderiv (k := 0) (h.jet hx)).val

open Metric in
theorem taylor (h : C11 b f) (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[b] ‖y-x‖ ^ 2 := by
  have step (z : Hy E) (hz : Ev (z ∈ closedBall x ‖y-x‖)) :
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z - fderiv ℝ f x‖ ≲[b] ‖y-x‖ := by
    simp only [mem_closedBall, dist_eq_norm] at hz
    have ht : ‖z‖ ≺[b] 1 := by vgrow! [hx,hy,hz]
    exact ⟨h.diff ht, (h.lip_fderiv hx ht).trans (.of_le (.of_forall (norm_nonneg _)) hz)⟩
  obtain ⟨C, hC, _, hB⟩ := b.uniform (· ∈ closedBall x ‖y-x‖)
    (fun z => ‖fderiv ℝ f z - fderiv ℝ f x‖) (fun _ => ‖y-x‖) (fun z hz => (step z hz).2)
  have hd : Ev (∀ z ∈ closedBall x ‖y-x‖, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (step z hz).1
  simp only [abs_norm] at hB
  apply b.of_at hC
  filter_upwards [hd, hB] with i hd hB
  rw [abs_norm, sq, abs_mul, abs_norm, ← mul_assoc]
  exact (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le' hd hB
    (mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])

theorem tiny_fderiv (h : C11 b f) (hx : ‖x‖ ≺[b] 1) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≺[b] 1 := by
  have hz : ‖(0:E)‖ ≺[b] 1 := by simp only [norm_zero]; ugrow []
  have h₀ := h.lip_fderiv hz hx
  simp only [sub_zero] at h₀
  ugrow [hx, h₀]

variable [CompleteSpace E]

theorem unit (h : C11 b f) (hu : UnitOn b (fderiv ℝ f 0)) (hx : ‖x‖ ≺[b] 1) :
    UnitOn b (fderiv ℝ f x) :=
  hu.perturb (h.tiny_fderiv hx)

theorem colip (h : C11 b f) (hu : UnitOn b (fderiv ℝ f 0))
    (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) :
    ‖y-x‖ ≲[b] ‖f y - f x‖ := by
  have hL := h.unit hu hx
  have hd : ‖y-x‖ ≲[b] ‖fderiv ℝ f x (y-x)‖ := by
    have he : Ev ((fderiv ℝ f x).inverse (fderiv ℝ f x (y-x)) = y-x) :=
      hL.isInvertible.mono fun h => h.inverse_apply_self _
    vgrow [he, hL.bound]
  vgrow! [hd, h.taylor hx hy, hx, hy]

theorem unique (h : C11 b f) (hu : UnitOn b (fderiv ℝ f 0))
    (hx : ‖x‖ ≺[b] 1) (hy : ‖y‖ ≺[b] 1) (he : Ev (f x = f y)) :
    Ev (x = y) := by
  obtain ⟨_, -, -, h⟩ := h.colip hu hy hx
  filter_upwards [he,h] with i he h
  simpa [he, sub_eq_zero] using h

end C11

/-! ## Solving -/

def OptimalRoot (g : E → F) (z : E) : Prop :=
  g z = 0 ∧ ∀ w, g w = 0 → ‖z‖ ≤ ‖w‖

/-- Choose a minimum norm root when it exists. -/
def nearestRoot (g : E → F) : E :=
  Classical.epsilon (OptimalRoot g)

structure Rootable (b : Budget) (f : Hy (E → F)) : Prop where
  c11 : C11 b f
  unit : UnitOn b (fderiv ℝ f 0)
  residual : ‖f 0‖ ≺[b] 1

namespace Rootable

variable [CompleteSpace E] [CompleteSpace F]

theorem solve (h : Rootable b f) : Ev (f (nearestRoot f) = 0) ∧
    ‖nearestRoot f‖ ≲[b] ‖f 0‖ := by
  have : ∃ z : Hy E, Ev (f z = 0) ∧ ‖z - 0‖ ≲[b] ‖f 0‖ ∧ UnitOn b (fderiv ℝ f z) := by
    refine h.unit.solve (y := 0) (f' := fderiv ℝ f) .rfl fun z hz => ?_
    simp only [sub_zero] at hz
    have hz : ‖z‖ ≺[b] 1 := by ugrow [hz, h.residual]
    exact ⟨(h.c11.diff hz).mono fun h => h.hasFDerivAt, h.c11.tiny_fderiv hz⟩
  obtain ⟨z, hz, hz', -⟩ := this
  simp only [sub_zero] at hz'
  have hz'' : ‖z‖ ≺[b] 1 := by ugrow [hz', h.residual]
  have ho : Ev (OptimalRoot f z) := by
    refine hz.and (ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_)
    by_cases hle : Ev (‖z‖ ≤ ‖w‖)
    · exact hle
    have hw' : ‖w‖ ≺[b] 1 := by ugrow [hz'', hle]
    exact (h.c11.unique h.unit hz'' hw'
      ((hz.and hw).mono fun h => h.1.trans h.2.symm)).mono (fun he => le_of_eq (congrArg _ he))
  have hopt : Ev (OptimalRoot f (nearestRoot f)) :=
    ho.mono fun ho => Classical.epsilon_spec ⟨_, ho⟩
  exact ⟨hopt.left, .trans (.of_le (.of_forall (norm_nonneg _))
    ((hz.and hopt).mono fun h => h.2.2 _ h.1)) hz'⟩

theorem zero (h : Rootable b f) : Ev (f (nearestRoot f) = 0) := h.solve.1

theorem tiny (h : Rootable b f) : ‖nearestRoot f‖ ≺[b] 1 := by
  ugrow [h.solve.2, h.residual]

theorem eq (h : Rootable b f) (hx : ‖x‖ ≺[b] 1) (hz : Ev (f x = 0)) :
    Ev (nearestRoot f = x) :=
  h.c11.unique h.unit h.tiny hx
    ((h.zero.and hz).mono fun h => h.1.trans h.2.symm)

end Rootable

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem nearestRoot_eq_zero {g : E → F} (h : g 0 = 0) : nearestRoot g = 0 := by
  have h0 : OptimalRoot g 0 := ⟨h, fun _ _ => norm_zero.trans_le (norm_nonneg _)⟩
  have ho : OptimalRoot g (nearestRoot g) := Classical.epsilon_spec ⟨_, h0⟩
  simpa using ho.2 0 h

/-! ## Cube estimate for roots -/

variable {g : HC (E → F)} {u : HC E}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem CubeBound.face (h : CubeBound b B g) {t : Hy Face} (ht : Ev (t.In B.axes)) :
    CubeBound b (t.box B) (t.pull g) := by
  intro y hy hyN
  let z : HC E := (Face.full t.axes).pull y
  have hz : TinyVertices b B z := by
    intro a _
    exact hy ((Face.full t.axes).map a) (.of_forall (by
      intro
      rw [Face.map_full]
      exact Finset.inter_subset_right))
  have hzN : B.N z ≲[b] 1 := by
    refine .trans (.of_ev_eq ?_) hyN
    filter_upwards [ht] with i hi
    rw [Face.N_pull_eq (f := Face.full t.axes) hi.axes]
    exact Box.N_congr _ (fun _ _ => cshift_empty _)
  refine .trans (.of_le (.of_forall (Box.N_nonneg ..)) ?_) (h z hz hzN)
  filter_upwards [ht] with i hi
  refine le_trans (le_of_eq (Box.N_congr _ ?_)) (hi.N_le (g z))
  intro _ ha
  change vertex (t.map bits) g y = vertex (t.map bits) g
    (vertex ((Face.full t.axes).map (t.map bits)) y)
  change bits ⊆ t.axes at ha
  rw [Face.map_full, t.map_eq ha, Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.mp hi.disjoint.symm,
    Finset.union_empty, Finset.inter_eq_left.mpr ha]
  rfl

omit [NormedSpace ℝ E] in
private theorem tiny_disk :
    AddDisk (E := E) 0 (fun x => ‖x‖ ≺[b] 1) where
  loc := local_zero_iff.mpr (by
    intro x y he hx
    change ‖_‖ ≺[b] 1 at hx ⊢
    vgrow [he, hx])
  zero := by simp only [norm_zero]; ugrow []
  sub := by intro x y hx hy; vgrow [hx, hy]

private theorem budget_local : Local 0 b.ok :=
  local_zero_iff.mpr (fun _ _ he => b.down (he.mono fun he => by rw [he]))

/-- General root cube argument with error control at vertices. -/
theorem cube_zero (hd : Ev (B.dim ≤ d)) (h : CubeBound b B g)
    (hu : TinyVertices b B u)
    (hz : Ev (B.At (g u = 0)))
    (hl : ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) → ∀ z : Hy E, ‖z‖ ≺[b] 1 →
      ‖vertex a u - z‖ ≲[b] ‖vertex a g z‖) :
    B.N u ≲[b] 1 := by
  have hp := (Budget.PowClosed.const (b := b) d).of_le hd
  refine (gbound_box_ofNorm_iff (E := E) hp).mp ?_
  refine EvValid.box_of_residual (E := E) (F := F) (q := Gauge.ofNorm)
    (.of_forall Gauge.ofNorm_valid) (.of_forall Gauge.ofNorm_valid)
    budget_local ((Std.const d).of_le hd) tiny_disk hz
    (fun a ha => ⟨hu a ha, gbound_ofNorm_iff.mpr (hu a ha).bound⟩)
    1 ?_ ?_
  · intro t ht _ y hy hyN
    exact gbound_box_of_N (h.face ht _ hy
      (hyN.box_N (hp.of_le (ht.mono fun h => Finset.card_le_card h.axes))))
  · intro a ha z hz _ s _ hs
    exact gbound_ofNorm_iff.mpr ((hl a ha z hz).trans (gbound_ofNorm_iff.mp hs))

/-- Solve for boundedness of an input cube given boundedness of
its image, with inverse Lipschitz estimate near each vertex. -/
theorem cube_arg (hd : Ev (B.dim ≤ d)) (h : CubeBound b B g)
    (hu : TinyVertices b B u)
    (huN : B.N (g u) ≲[b] 1)
    (hl : ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) → ∀ z : Hy E, ‖z‖ ≺[b] 1 →
      ‖vertex a u - z‖ ≲[b] ‖vertex a (g u) - vertex a g z‖) :
    B.N u ≲[b] 1 := by
  refine cube_zero (g := fun x => g u - g x) hd ?_ hu
    (.of_forall (fun _ => sub_self _)) hl
  intro y hy hyN
  change B.N (g u - g y) ≲[b] 1
  cgrow [huN, h y hy hyN]

theorem cube_roots [CompleteSpace E] [CompleteSpace F]
    (hd : Ev (B.dim ≤ d))
    (hr : ∀ a : Hy (Finset ℕ), Ev (a ⊆ B.axes) → Rootable b (vertex a g))
    (h : CubeBound b B g) :
    B.N (nearestRoot g) ≲[b] 1 := by
  refine cube_zero hd h (fun a ha => (hr a ha).tiny) ?_ ?_
  · simp only [Box.At, onCube_iff]
    exact ev_forall.mpr fun a => ev_imp.mpr fun ha => (hr a ha).zero
  · intro a ha z hz
    have hr := hr a ha
    refine (hr.c11.colip hr.unit hz hr.tiny).trans (.of_ev_eq ?_)
    filter_upwards [hr.zero] with i he
    rw [he, zero_sub, norm_neg]

end Ultra

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
