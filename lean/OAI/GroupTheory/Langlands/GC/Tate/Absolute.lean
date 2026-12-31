module

public import OAI.GroupTheory.Langlands.GC.Character
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence

/-!
# Tate vanishing – interface

For absolute Galois groups of number fields. Coefficients here are any
divisible abelian group with trivial action, taken discrete. We use locally
constant cocycles so one need not set up the topology.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

open NumberTheory.Langlands

section
variable {G A : Type} [Group G] [AddCommGroup A]

/-- Inhomogeneous cocycle law for trivial action. -/
def Cocycle (c : G → G → A) : Prop :=
  ∀ x y z, c x y + c (x * y) z = c y z + c x (y * z)

variable [TopologicalSpace G]

/-- Existence of a locally constant primitive. -/
def Boundary (c : G → G → A) : Prop :=
  ∃ b : G → A, IsLocallyConstant b ∧ ∀ x y, b x + b y = c x y + b (x * y)

/-- Tate vanishing for divisible coefficients. -/
def Vanishes (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (A : Type) [AddCommGroup A], Divisible A → ∀ c : G → G → A,
    IsLocallyConstant (Function.uncurry c) → Cocycle c → Boundary c

end

open Topology

/-- Tate vanishing theorem for absolute Galois groups of number fields. -/
def Absolute : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Vanishes (AbsGal K)

variable {H : Type} [Group H] [TopologicalSpace H]

private theorem transfer {G L : Type} [Group G] [TopologicalSpace G]
    [Group L] [TopologicalSpace L] (h : Vanishes L)
    (f : H →* G) (hf : IsEmbedding f) (g : L →* G) (hg : IsEmbedding g)
    (heq : g.range = f.range) : Vanishes H := by
  choose i hi using (show ∀ x, ∃ y, f y = g x from fun x =>
    (show g x ∈ f.range from heq ▸ ⟨x, rfl⟩))
  choose j hj using (show ∀ x, ∃ y, g y = f x from fun x =>
    (show f x ∈ g.range from heq.symm ▸ ⟨x, rfl⟩))
  have imul x y : i (x * y) = i x * i y := hf.injective (by rw [map_mul, hi, hi, hi, map_mul])
  have jmul x y : j (x * y) = j x * j y := hg.injective (by rw [map_mul, hj, hj, hj, map_mul])
  have ij x : i (j x) = x := hf.injective (by rw [hi, hj])
  have ci : Continuous i := hf.continuous_iff.mpr (by
    rw [show f ∘ i = g from funext hi]
    exact hg.continuous)
  have cj : Continuous j := hg.continuous_iff.mpr (by
    rw [show g ∘ j = f from funext hj]
    exact hf.continuous)
  intro A _ hA c lc hc
  let d (x y) := c (i x) (i y)
  have hd : Cocycle d := by
    intro x y z
    unfold d
    rw [imul, imul]
    exact hc _ _ _
  obtain ⟨b, hb, hb'⟩ := h A hA d (lc.comp_continuous (ci.prodMap ci)) hd
  exact ⟨b ∘ j, hb.comp_continuous cj, fun x y => by
    simpa only [d, ij, Function.comp_apply, jmul] using hb' (j x) (j y)⟩

theorem Absolute.openEmbedding (h : Absolute) {K : Type} [Field K] [NumberField K]
    (f : H →* AbsGal K) (hf : IsOpenEmbedding f) : Vanishes H := by
  obtain ⟨L, _, g, hg, hr⟩ := ClosureHom.exists_range
    (⟨f.range, hf.isOpen_range⟩ : OpenSubgroup (AbsGal K))
  have : NumberField L :=
    letI := g.base.toAlgebra
    haveI : Module.Finite K L := hg
    NumberField.of_module_finite K L
  apply transfer (h L) f hf.isEmbedding g.galMap.toMonoidHom _ hr
  exact (g.galMap.continuous.isClosedEmbedding (g.injective_galMap hg)).isEmbedding

end OAI.GroupTheory.Langlands.GC.Tate
