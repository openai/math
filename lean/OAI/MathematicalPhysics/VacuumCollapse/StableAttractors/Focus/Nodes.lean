module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Blend
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Interpolation nodes in a parameter disk

For the blending schemes used in focused-wave recursion. The nodes are
unisolvent for total-degree polynomials. `Fits d f` says a vector-valued
map on the disk is interpolated from its values at the degree d nodes.

Construction: by analyticity, evaluations on the disk span the dual
of the finite-dimensional polynomial space. Choose a basis of evaluations;
the corresponding primal basis gives the interpolation weights.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Nodes

set_option autoImplicit false

variable {n d : ℕ}

open Filter Set Module
open scoped Topology ContDiff Accelerate FastAdditive

private def factor (i : Option (Fin n)) (x : X n) : ℝ :=
  i.elim 1 (fun j => x j)

private def mono (w : Fin d → Option (Fin n)) (x : X n) : ℝ :=
  ∏ i, factor (w i) x

private def space (n d : ℕ) : Submodule ℝ (X n → ℝ) :=
  Submodule.span ℝ (Set.range (@mono n d))

private instance : FiniteDimensional ℝ (space n d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private theorem mono_mem (w : Fin d → Option (Fin n)) : mono w ∈ space n d :=
  Submodule.subset_span ⟨w, rfl⟩

private theorem one_mem : 1 ∈ space n d := by
  have : mono (fun _ => none : Fin d → Option (Fin n)) = 1 := by
    ext; simp [mono, factor]
  exact this ▸ mono_mem _

private theorem coord_mem (i : Fin n) : (fun x => x i) ∈ space n 1 := by
  apply Submodule.subset_span
  exact ⟨fun _ => some i, by ext; simp [mono, factor]⟩

variable {e : ℕ} {f g : X n → ℝ}

private theorem space_mul (hf : f ∈ space n d) (hg : g ∈ space n e) :
    f*g ∈ space n (d+e) := by
  suffices space n d * space n e ≤ space n (d+e) from this (Submodule.mul_mem_mul hf hg)
  simp only [space, Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨Fin.append i j, by ext; simp [mono, Fin.prod_univ_add]⟩

private theorem space_mono (h : d ≤ e) : space n d ≤ space n e := by
  intro f hf
  simpa [Nat.add_sub_of_le h] using space_mul hf (one_mem (d := e-d))

private theorem space_eq (h : f ∈ space n 0) (x y : X n) : f x = f y := by
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨w, rfl⟩ := h; simp [mono]
  | zero => rfl
  | add _ _ _ _ p q => simp [p, q]
  | smul _ _ _ p => simp [p]

private theorem analytic (h : f ∈ space n d) : AnalyticOnNhd ℝ f univ := by
  intro x _
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w, rfl⟩ := h
    have hf (i : Option (Fin n)) : AnalyticAt ℝ (factor i) x := by
      cases i with
      | none => exact analyticAt_const
      | some j => exact (ContinuousLinearMap.proj j : X n →L[ℝ] ℝ).analyticAt _
    exact Finset.analyticAt_fun_prod _ fun i _ => hf _
  | zero => exact analyticAt_const
  | add _ _ _ _ p q => exact p.add q
  | smul _ _ _ p => exact analyticAt_const.smul p

private def ev (d : ℕ) (x : X n) : Dual ℝ (space n d) :=
  (LinearMap.proj x).comp (space n d).subtype

private theorem span_ev :
    Submodule.span ℝ (ev d '' {x : X n | ‖x‖ ≤ 1}) = ⊤ := by
  let W := Submodule.span ℝ (ev d '' {x : X n | ‖x‖ ≤ 1})
  have hw : W.dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun f hf => (show f = 0 from Subtype.ext ?_)
    refine (analytic f.property).eq_of_eventuallyEq
      (analytic (0 : space n d).property) (z₀ := 0) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : X n) (show (0 : ℝ) < 1 from zero_lt_one)]
      with x hx
    have : ev d x ∈ W :=
      Submodule.subset_span ⟨x, (mem_ofPred.mpr (by simpa using hx)), rfl⟩
    exact (Submodule.mem_dualCoannihilator _).mp hf _ this
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hw, Submodule.dualAnnihilator_bot]

private structure Pack (n d : ℕ) where
  count : ℕ
  pt : Fin count → X n
  norm (i) : ‖pt i‖ ≤ 1
  b : Basis (Fin count) ℝ (space n d)
  rep (i) (f : space n d) : b.repr f i = ev d (pt i) f

private theorem exists_pack (n d : ℕ) : Nonempty (Pack n d) := by
  obtain ⟨s, hs, hspan, hli⟩ :=
    exists_linearIndependent ℝ (ev d '' {x : X n | ‖x‖ ≤ 1})
  let b := Basis.mk hli (by rw [Subtype.range_val, hspan, span_ev])
  have := hli.finite
  let := Fintype.ofFinite s
  let e := Fintype.equivFin s
  let c := b.reindex e
  have ex (i) : ∃ x : X n, ‖x‖ ≤ 1 ∧ ev d x = c i := by
    rw [show c i = (e.symm i).val by simp [c, b]]
    exact hs (e.symm i).property
  choose p hp he using ex
  refine ⟨_, p, hp, c.dualBasis.map (evalEquiv _ _).symm, fun i f => ?_⟩
  rw [he, Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply, Basis.dualBasis_repr]
  rfl

private def data (n d : ℕ) := (exists_pack n d).some

/-- Number of nodes in dimension n at degree d. -/
def count (n d : ℕ) := (data n d).count

abbrev Idx (n d : ℕ) := Fin (count n d)

/-- Sampling nodes in the unit disk. -/
def pt : Idx n d → X n := (data n d).pt

/-- Interpolation weights. -/
def wt (x : X n) (i : Idx n d) : ℝ := ((data n d).b i).val x

theorem pt_norm (i : Idx n d) : ‖pt i‖ ≤ 1 := (data n d).norm i

private theorem wt_mem (i : Idx n d) : (wt · i) ∈ space n d :=
  ((data n d).b i).property

theorem wt_smooth (i : Idx n d) : ContDiff ℝ ∞ (wt · i) :=
  (analytic (wt_mem i)).contDiff

private def basis (n d : ℕ) : Basis (Idx n d) ℝ (space n d) := (data n d).b
private theorem repr_eq (f : space n d) (i : Idx n d) : (basis n d).repr f i = f.val (pt i) :=
  (data n d).rep i f

@[simp] theorem wt_pt (i j : Idx n d) :
    wt (pt i) j = if i = j then 1 else 0 := by
  change ((basis n d) j).val _ = _
  rw [← repr_eq, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

/-! ### Interpolation -/

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

@[expose] def interp (a : Idx n d → E) (x : X n) : E :=
  ∑ i, wt x i • a i

private theorem exact_space (hf : f ∈ space n d) (x : X n) :
    interp (d := d) (f ∘ pt) x = f x := by
  have h := congrArg (ev d x) ((basis n d).sum_repr ⟨f, hf⟩)
  simp only [map_sum, map_smul, repr_eq, smul_eq_mul] at h
  exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm (wt x i) _) h

theorem sum_wt (x : X n) (d : ℕ) : ∑ i : Idx n d, wt x i = 1 := by
  simpa [interp] using exact_space (d := d) one_mem x

@[simp] theorem interp_pt (a : Idx n d → E) (i : Idx n d) :
    interp a (pt i) = a i := by simp [interp, ite_smul]

theorem wt_lipschitz (i : Idx n d) :
    ∃ K, LipschitzOnWith K (wt · i) (Metric.closedBall 0 1) :=
  (wt_smooth i).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall ..) (isCompact_closedBall ..)

/-- Interpolated on the closed disk by degree d nodes. -/
@[expose] def Fits (d : ℕ) (f : X n → E) : Prop :=
  ∀ x, ‖x‖ ≤ 1 → interp (d := d) (f ∘ pt) x = f x

section Fits

variable {a b : X n → E}

theorem fits_interp (a : Idx n d → E) : Fits d (interp a) := by
  intro x _
  rw [show interp a ∘ pt (d := d) = a from funext fun i => interp_pt a i]

theorem Fits.congr (h : Fits d a) (he : ∀ x, ‖x‖ ≤ 1 → a x = b x) : Fits d b := by
  intro x hx
  rw [← he x hx, ← h x hx]
  exact congrArg (interp · x) (funext fun i => (he _ (pt_norm i)).symm)

theorem Fits.map (h : Fits d a) (L : E →ₗ[ℝ] F) : Fits d (fun x => L (a x)) := by
  intro x hx
  simpa only [interp, Function.comp_apply, map_sum, map_smul] using congrArg L (h x hx)

theorem Fits.const (v : E) (d : ℕ) : Fits d (fun _ : X n => v) := by
  intro x _
  simp only [interp, Function.comp_apply, ← Finset.sum_smul, sum_wt, one_smul]

theorem Fits.add (ha : Fits d a) (hb : Fits d b) : Fits d (fun x => a x + b x) := by
  intro x hx
  change _ = a x + b x
  rw [← ha x hx, ← hb x hx]
  simp only [interp, Function.comp_apply, smul_add, Finset.sum_add_distrib]

theorem fits_pi {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)] {a : X n → (i : ι) → F i} :
    Fits d a ↔ ∀ i, Fits d (fun x => a x i) := by
  constructor
  · intro h i
    exact h.map (LinearMap.proj i)
  · intro h x hx
    funext i
    simp only [interp, Finset.sum_apply]
    exact h i x hx

theorem Fits.id : Fits 1 (fun x : X n => x) :=
  fits_pi.mpr fun i x _ => exact_space (coord_mem i) x

private theorem interp_mono (hde : d ≤ e) (a : Idx n d → E) : Fits e (interp a) := by
  intro x _
  simp only [interp, Function.comp_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • a i) (exact_space (space_mono hde (wt_mem i)) x)

theorem Fits.mono (h : Fits d a) (hde : d ≤ e) : Fits e a :=
  (interp_mono hde (a ∘ pt)).congr h

end Fits

/-! ### Blending scheme -/

private theorem interp_mem (a : Idx n d → ℝ) : interp a ∈ space n d := by
  have : interp a = ∑ i, a i • (wt · i) := by
    ext
    simp [interp, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (wt_mem i)

/-- Scalar arrays obtained by evaluating degree e polynomials at degree d nodes. -/
def level (n d e : ℕ) : Submodule ℝ (Idx n d → ℝ) :=
  (space n e).map
    ({ toFun := fun f => f ∘ pt, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (X n → ℝ) →ₗ[ℝ] Idx n d → ℝ)

private theorem level_self : level n d d = ⊤ :=
  top_unique fun a _ => ⟨interp a, interp_mem a, funext fun i => interp_pt a i⟩

private theorem level_const (a : ℝ) : (fun _ => a) ∈ level n d e := by
  refine ⟨a • 1, Submodule.smul_mem _ _ one_mem, ?_⟩
  change (a • 1 : X n → ℝ) ∘ pt = _
  ext
  simp

/-- Interpolation at x from nodes through the given cap. -/
@[expose] def scheme (cap : Tick) (pos : 0 < cap) (x : X n) :
    Blend (Idx n cap.degree) where
  cap := cap
  pos := pos
  wt := wt x
  sum_wt := sum_wt x _
  level t := level n cap.degree t.degree
  const _ := by exact level_const
  mono _ _ h := by exact Submodule.map_mono (space_mono (Tick.strictMono_degree.monotone h))
  eq := by
    rintro _ ⟨f, hf, rfl⟩ i j
    exact space_eq hf (pt i) (pt j)
  level_cap := by exact level_self
  mul := by
    rintro t u v m hv _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    have hm : f*g ∈ space n v.degree := m.degree ▸ space_mul hf hg
    refine ⟨⟨f*g, hm, rfl⟩, ?_⟩
    change interp (d := cap.degree) ((f*g) ∘ pt) x =
      interp (d := cap.degree) (f ∘ pt) x * interp (d := cap.degree) (g ∘ pt) x
    rw [exact_space (space_mono (Tick.strictMono_degree.monotone hv) hm),
      exact_space (space_mono (Tick.strictMono_degree.monotone (m.le_left.trans hv)) hf),
      exact_space (space_mono (Tick.strictMono_degree.monotone (m.le_right.trans hv)) hg)]
    rfl

theorem Fits.has {a : X n → E} {t : Tick} (ha : Fits t.degree a)
    (cap : Tick) (pos : 0 < cap) (x : X n) :
    (scheme cap pos x).Has t (a ∘ pt) := by
  intro L
  let u : Idx n t.degree → ℝ := (fun y => L (a y)) ∘ pt
  exact ⟨interp u, interp_mem _, funext fun i => ha.map L (pt i) (pt_norm i)⟩

theorem Fits.rel {a : X n → E} {t cap : Tick} (ha : Fits t.degree a)
    (pos : 0 < cap) (ht : t ≤ cap) {x : X n} (hx : ‖x‖ ≤ 1) :
    (scheme cap pos x).Rel t (a ∘ pt) (a x) :=
  ⟨ha.has _ _ _, ha.mono (Tick.strictMono_degree.monotone ht) x hx⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Nodes
