module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# A finite-dimensional ladder

Polynomial spaces of bounded degree, used for elliptic equations
where the coefficients have low degree. Just the properties needed:
coordinate functions, multiplication, differentiation, finite dimension,
Weierstrass approximation, uniqueness from open subsets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped Extensions.Matrix

open Filter MeasureTheory Topology Ultra
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

private abbrev Aff := ℝ × (X3 →L[ℝ] ℝ)

private def affine : Aff →ₗ[ℝ] (X3 → ℝ) where
  toFun a x := a.1 + a.2 x
  map_add' _ _ := funext fun _ => add_add_add_comm ..
  map_smul' _ _ := funext fun _ => (smul_add ..).symm

/-- Spaces of polynomials of degree ≤ n. -/
def ladder (n : ℕ) : Submodule ℝ (X3 → ℝ) := affine.range ^ n

instance (n : ℕ) : FiniteDimensional ℝ (ladder n) :=
  Module.Finite.iff_fg.mpr (Submodule.FG.pow (Module.Finite.iff_fg.mp inferInstance) n)

@[expose] section

def Rung (n : ℕ) (f : X3 → ℝ) : Prop := f ∈ ladder n

namespace Rung

variable {n k : ℕ} {f g : X3 → ℝ}

theorem zero (n : ℕ) : Rung n (fun _ => 0) := (ladder n).zero_mem

theorem neg (h : Rung n f) : Rung n (fun x => -f x) := (ladder n).neg_mem h

theorem add (h : Rung n f) (j : Rung n g) : Rung n (fun x => f x + g x) :=
  (ladder n).add_mem h j

theorem sub (h : Rung n f) (j : Rung n g) : Rung n (fun x => f x - g x) :=
  (ladder n).sub_mem h j

theorem times (h : Rung n f) (c : ℝ) : Rung n (fun x => c * f x) :=
  (ladder n).smul_mem c h

theorem div (h : Rung n f) (c : ℝ) : Rung n (fun x => f x / c) := by
  simpa only [div_eq_mul_inv, mul_comm _ c⁻¹] using h.times c⁻¹

theorem sum {ι : Type} [Fintype ι] {F : ι → X3 → ℝ}
    (h : ∀ i, Rung n (F i)) : Rung n (fun x => ∑ i, F i x) := by
  have e : (fun x => ∑ i, F i x) = ∑ i, F i := by ext; rw [Finset.sum_apply]
  rw [e]
  exact (ladder n).sum_mem (fun i _ => h i)

theorem mul (h : Rung n f) (j : Rung k g) : Rung (n+k) (fun x => f x * g x) := by
  rw [Rung, ladder, pow_add]
  exact Submodule.mul_mem_mul h j

private theorem aff (a : Aff) : Rung 1 (affine a) := by
  rw [Rung, ladder, pow_one]
  exact ⟨a, rfl⟩

theorem step (h : Rung n f) : Rung (n+1) f := by
  have e : Rung 1 (fun _ => 1) := by
    simpa [affine] using aff (1, 0)
  simpa only [mul_one] using h.mul e

theorem mono (h : Rung n f) (l : n ≤ k) : Rung k f := by
  induction k, l using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.step

theorem zero_iff : Rung 0 f ↔ ∃ c, (fun _ => c) = f := by
  rw [Rung, ladder, pow_zero]
  exact Submodule.mem_one

theorem const (n : ℕ) (c : ℝ) : Rung n (fun _ => c) :=
  (zero_iff.mpr ⟨c, rfl⟩).mono (Nat.zero_le _)

theorem coord (i : I3) : Rung 1 (fun x => x i) := by
  have h := aff (0, ContinuousLinearMap.proj i)
  simpa [affine] using h

private theorem succ_induction {P : (X3 → ℝ) → Prop} (h : Rung (n+1) f)
    (m : ∀ b, Rung n b → ∀ a, P (b * affine a))
    (s : ∀ b c, Rung (n+1) b → Rung (n+1) c → P b → P c → P (b+c)) : P f := by
  rw [Rung, ladder, pow_succ] at h
  suffices g : Rung (n+1) f ∧ P f from g.2
  exact Submodule.mul_induction_on h
    (by rintro b hb _ ⟨a, rfl⟩; exact ⟨mul hb (aff a), m b hb a⟩)
    (by rintro b c ⟨hb, k⟩ ⟨hc, j⟩; exact ⟨add hb hc, s b c hb hc k j⟩)

theorem analytic (h : Rung n f) (x : X3) : AnalyticAt ℝ f x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ := zero_iff.mp h
    exact analyticAt_const
  | succ n ih =>
    apply succ_induction h
    · intro b hb a
      exact (ih hb).mul (analyticAt_const.add (a.2.analyticAt _))
    · intro _ _ _ _ k j
      exact k.add j

theorem smooth (h : Rung n f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr (fun x => (h.analytic x).contDiffAt)

theorem diff (h : Rung n f) (x : X3) : DifferentiableAt ℝ f x :=
  h.smooth.differentiable (by simp) x

private theorem affine_pd (a : Aff) (i : I3) : Rung 0 (pd i (affine a)) := by
  refine zero_iff.mpr ⟨a.2 (Pi.single i 1), ?_⟩
  ext x
  change a.2 _ = pd i (fun y => a.1 + a.2 y) x
  rw [pd_fun_add (differentiableAt_const _) a.2.differentiableAt, pd_const, pd_clm, zero_add]

theorem pd_mem (h : Rung (n+1) f) (i : I3) : Rung n (pd i f) := by
  induction n generalizing f with
  | zero =>
    rw [Rung, ladder, pow_one] at h
    obtain ⟨a, rfl⟩ := h
    exact affine_pd a i
  | succ n ih =>
    apply succ_induction h
    · intro b hb a
      rw [show pd i (b * affine a) = _ from funext (fun x => pd_mul (hb.diff x) ((aff a).diff x))]
      exact ((ih hb).mul (aff a)).add (hb.mul (affine_pd a i))
    · intro b c hb hc jb jc
      rw [show pd i (b+c) = _ from funext (fun x => pd_add (hb.diff x) (hc.diff x))]
      exact jb.add jc

theorem der (h : Rung (n+1) f) (i : I3) : Rung n (fun x => D f x i) := h.pd_mem i

theorem eq_of_near (h : Rung n f) (j : Rung k g) {x : X3} (e : f =ᶠ[𝓝 x] g) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun y _ => h.analytic y) (fun y _ => j.analytic y) e

private def polys : Subalgebra ℝ C(X3, ℝ) where
  carrier := {f | ∃ n, Rung n f}
  add_mem' := by
    rintro _ _ ⟨n, h⟩ ⟨k, j⟩
    exact ⟨max n k, (h.mono (le_max_left _ _)).add (j.mono (le_max_right _ _))⟩
  mul_mem' := by
    rintro _ _ ⟨n, h⟩ ⟨k, j⟩
    exact ⟨n+k, h.mul j⟩
  algebraMap_mem' c := ⟨0, const _ c⟩

theorem approx (hf : Continuous f) {K : Set X3} (hk : IsCompact K) {δ : ℝ} (hp : 0 < δ) :
    ∃ n g, Rung n g ∧ ∀ x ∈ K, ‖g x - f x‖ < δ := by
  have s : polys.SeparatesPoints := by
    intro x y he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact ⟨_, ⟨⟨_, (coord i).smooth.continuous⟩, ⟨1, coord i⟩, rfl⟩, hi⟩
  obtain ⟨g, ⟨n, m⟩, b⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      s ⟨f, hf⟩ hk hp
  exact ⟨n, g, m, b⟩

end Rung

/-! ## Vector-valued version (smearings) -/

structure Rows (n : ℕ) (ξ : Smearing) : Prop where
  time : Rung n (fun x => (ξ x).1)
  space (i : I3) : Rung n (fun x => (ξ x).2 i)

namespace Rows

variable {n k : ℕ} {ξ η : Smearing}

theorem zero : Rows n 0 := ⟨Rung.zero _, fun _ => Rung.zero _⟩

theorem mono (h : Rows n ξ) (l : n ≤ k) : Rows k ξ :=
  ⟨h.time.mono l, fun i => (h.space i).mono l⟩

theorem add (h : Rows n ξ) (j : Rows n η) : Rows n (ξ + η) :=
  ⟨h.time.add j.time, fun i => (h.space i).add (j.space i)⟩

theorem smul (h : Rows n ξ) (c : ℝ) : Rows n (c • ξ) :=
  ⟨h.time.times c, fun i => (h.space i).times c⟩

theorem domain (n : ℕ) : LinearDomain (Rows n) :=
  ⟨zero, fun c _ _ h j => (h.smul c).add j⟩

theorem var_smul (h : Rows n ξ) {f : X3 → ℝ} (t : Rung k f) :
    Rows (k+n) (fun x => f x • ξ x) :=
  ⟨t.mul h.time, fun i => t.mul (h.space i)⟩

theorem smooth (h : Rows n ξ) : ContDiff ℝ ∞ ξ :=
  h.time.smooth.prodMk (contDiff_pi.mpr fun i => (h.space i).smooth)

theorem eq_of_near (h : Rows n ξ) (j : Rows k η) {x : X3} (e : ξ =ᶠ[𝓝 x] η) : ξ = η := by
  funext y
  exact Prod.ext
    (congrFun (h.time.eq_of_near j.time (e.mono fun _ k => congrArg _ k)) y)
    (funext fun i => congrFun ((h.space i).eq_of_near (j.space i)
      (e.mono fun _ k => congrArg (fun t => t.2 i) k)) y)

theorem der (h : Rows (n+1) ξ) (i : I3) :
    Rows n (fun x => D ξ x i) := by
  have s := Stencil.of_global Set.univ h.smooth
  exact
    { time := by
        have t := h.time.der i
        simp only [s.fst.eval (Set.mem_univ _)] at t
        exact t
      space := fun j => by
        have t := (h.space j).der i
        simp only [(s.snd.get j).eval (Set.mem_univ _)] at t
        exact t }

theorem second (h : Rows (n+2) ξ) (i j : I3) :
    Rows n (fun x => D (D ξ) x i j) := by
  have t := (h.der j).der i
  simp only [((Stencil.of_global Set.univ h.smooth).der.get j).eval (Set.mem_univ _)] at t
  exact t

end Rows

def rows (n : ℕ) : Submodule ℝ Smearing := (Rows.domain n).submodule

theorem mem_rows {n : ℕ} {ξ} : ξ ∈ rows n ↔ Rows n ξ := Iff.rfl

instance (n : ℕ) : FiniteDimensional ℝ (rows n) := by
  let f : rows n →ₗ[ℝ] (ladder n × (I3 → ladder n)) :=
    { toFun := fun ξ =>
        (⟨_, (mem_rows.mp ξ.property).time⟩, fun i => ⟨_, (mem_rows.mp ξ.property).space i⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective f
  intro ξ η h
  exact Subtype.ext (funext fun x =>
    Prod.ext (congrArg (fun z => z.1.val x) h) (funext fun i => congrArg (fun z => (z.2 i).val x) h))

theorem Rows.approx {ξ : Smearing} (hf : Continuous ξ)
    {K : Set X3} (hk : IsCompact K) {δ : ℝ} (hp : 0 < δ) :
    ∃ n η, Rows n η ∧ ∀ x ∈ K, ‖η x - ξ x‖ < δ := by
  obtain ⟨n, f, m, b⟩ := Rung.approx hf.fst hk hp
  choose k g mk bk using fun i => Rung.approx (continuous_pi_iff.mp hf.snd i) hk hp
  refine ⟨max n (Finset.univ.sup k), fun x => (f x, fun i => g i x),
    ⟨m.mono (le_max_left _ _), fun i =>
      (mk i).mono (le_max_of_le_right (Finset.le_sup (f := k) (Finset.mem_univ i)))⟩, ?_⟩
  intro x hx
  rw [Prod.norm_def]
  exact max_lt (b x hx) ((pi_norm_lt_iff hp).mpr fun i => bk i x hx)

/-- If a subspace of trial functions is finite-dimensional,
an invariant linear equation with trivial kernel can be solved exactly there. -/
theorem solve_table {A : Type} [AddCommGroup A] [Module ℝ A]
    (T : Submodule ℝ A) [FiniteDimensional ℝ T] (F : A → A)
    (inv : ∀ ⦃x⦄, x ∈ T → F x ∈ T) (lin : Line (· ∈ T) F)
    (ker : ∀ ⦃x⦄, x ∈ T → F x = 0 → x = 0) {b : A} (hb : b ∈ T) :
    ∃ x ∈ T, F x = b := by
  let f : T →ₗ[ℝ] T :=
    { toFun := fun x => ⟨F x, inv x.property⟩
      map_add' := fun x y => Subtype.ext (lin.add x.property y.property)
      map_smul' := fun c x => Subtype.ext (lin.smul T.zero_mem c x.property) }
  have i : Function.Injective f := (injective_iff_map_eq_zero f).mpr
    fun x h => Subtype.ext (ker x.property (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := f.surjective_of_injective i ⟨b, hb⟩
  exact ⟨x, x.property, congrArg Subtype.val hx⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab
