module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PositivityCriterion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingHodgeSplitting

/-!
# Analytic reduction data and boundary estimates to be established
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

open Matrix FiberVariation Set
variable {n Y : Type} [DecidableEq n] [Fintype n] {C : FiberVariation n Y}

/-- Two waves with comparison primitive. -/
structure FormPair (C : FiberVariation n Y) where
  A : C.Wave
  R : C.Wave
  γ : Y → n → ℂ

/-- Decay on sufficiently large lift of an end (e.g. a sector making at least a full turn). -/
def Cold (C : FiberVariation n Y) (c : ℂ) (j : Filter ℂ) (γ β : Y → n → ℂ) : Prop :=
  ∃ l : Filter Y, j ≤ map C.z l ∧ Tendsto γ l (𝓝 0) ∧
    Tendsto (fun x => (C.z x - c) • β x) l (𝓝 0) ∧
    ∀ p, Tendsto (fun x => low C.B p (C.F x) (γ x)) l (𝓝 0)

namespace FormPair
variable (D : FormPair C)

def t (x : Y) := D.γ x - D.A.f x
def u (x : Y) := star (D.R.f x)
def res (x : Y) := D.t x + D.u x

structure Dry : Prop where
  near (c) : c ∉ range C.z → Cold C c (𝓝[≠] c) D.γ D.R.a
  far : Cold C 0 (cocompact ℂ) D.res (D.R.a - D.R.df)

structure Sound [TopologicalSpace Y] : Prop where
  left : D.A.Tuned
  right : D.R.Tuned
  agrees : C.Agrees D.γ
  d {y t} : Branch C.z y t →
    DifferentiableAt ℝ (D.γ ∘ y) t ∧
    ∀ v, fderiv ℝ (D.γ ∘ y) t v =
      v • D.A.a (y t) - star (v • D.R.a (y t))

end FormPair

variable [TopologicalSpace Y]

structure Bounds (C : FiberVariation n Y) : Prop where
  clean {D : FormPair C} : D.Sound → C.Clean → D.A.Logs → D.R.Logs → D.Dry
  short {D : FormPair C} : D.Sound → C.Bounded D.γ → D.R.a = 0 → D.Dry
  rigid {f} : C.Agrees f → (∀ y z, Branch C.z y z → HasDerivAt (f ∘ y) 0 z) →
    ∀ x, f x = 0

lemma local_z (h : C.Good) : IsLocalHomeomorph C.z :=
  fun x => h.cover.isLocalHomeomorphOn x (mem_range_self x)

lemma branch (h : C.Good) (x : Y) :
    ∃ y, Branch C.z y (C.z x) ∧ y (C.z x) = x := by
  obtain ⟨e, hx, he⟩ := local_z h x
  have ht := e.map_source hx
  rw [he]
  exact ⟨e.symm, ⟨e.symm.continuousAt ht, e.eventually_right_inverse ht⟩, e.left_inv hx⟩

lemma branch_near (h : C.Good) {y z} (hy : Branch C.z y z) :
    ∀ᶠ z in 𝓝 z, Branch C.z y z := by
  obtain ⟨e, hx, he⟩ := local_z h (y z)
  have hes := hy.1.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have eq : y =ᶠ[𝓝 z] e.symm := by
    filter_upwards [hes, hy.2] with s hs hys
    rw [he, Function.comp_apply, id_eq] at hys
    exact (e.left_inv hs).symm.trans (congrArg _ hys)

  have hz : z ∈ e.target := by
    have hs := hy.2.self_of_nhds
    rw [he, Function.comp_apply, id_eq] at hs
    rw [← hs]
    exact e.map_source hx
  filter_upwards [hy.2.eventuallyEq_nhds, e.open_target.mem_nhds hz, eq.eventuallyEq_nhds]
    with s hs ht eq
  exact ⟨(e.symm.continuousAt ht).congr eq.symm, hs⟩

lemma agree_star (h : C.Good) {f} (hf : C.Agrees f) : C.Agrees (fun x => star (f x)) := by
  intro x y e
  obtain ⟨M, hm⟩ := h.integral x y e
  beta_reduce
  rw [hf x y e, hm]
  funext i
  simp [mulVec, dotProduct]

omit [TopologicalSpace Y] in
lemma agree_sub {f g} (hf : C.Agrees f) (hg : C.Agrees g) : C.Agrees (f-g) := by
  intro x y e
  rw [Pi.sub_apply, hf x y e, hg x y e, Pi.sub_apply, mulVec_sub]

lemma desc_h (h : C.Good) {f g} (hf : C.Agrees f) (hg : C.Agrees g) {x y} (e : C.z x = C.z y) :
    C.B.h (f x) (g x) = C.B.h (f y) (g y) := by
  rw [hf x y e, hg x y e]
  exact ((h.isom x y e).dot _ _).symm

lemma FormPair.Sound.t {D : FormPair C} (d : D.Sound) : C.Agrees D.t :=
  agree_sub d.agrees d.left.agrees_f

lemma FormPair.Sound.u (h : C.Good) {D : FormPair C} (d : D.Sound) : C.Agrees D.u :=
  agree_star h d.right.agrees_f

lemma FormPair.Sound.res (h : C.Good) {D : FormPair C} (d : D.Sound) : C.Agrees D.res := by
  intro x y e
  rw [FormPair.res, d.t x y e, d.u h x y e, FormPair.res, mulVec_add]
