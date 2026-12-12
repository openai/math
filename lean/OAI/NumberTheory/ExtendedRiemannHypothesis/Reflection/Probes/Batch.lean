module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Basic

/-! Radial probe profiles and requests (ERH, Definition `t:probe-def`). -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {q : ℕ} {E : Type}

/-- Bounded nonnegative PL profile vanishing near zero. -/
structure IsProbe (f : PL) : Prop where
  nonneg : ∀ P, 0 ≤ f P
  bounded : ∃ c, ∀ P, f P ≤ c
  vanishes : ∀ᶠ P in 𝓝 0, f P = 0

theorem IsProbe.zero {f : PL} (hf : IsProbe f) : f 0 = 0 :=
  hf.vanishes.self_of_nhds

theorem IsProbe.smul {f : PL} (hf : IsProbe f) {r : ℝ} (hr : 0 ≤ r) : IsProbe (r • f) where
  nonneg P := mul_nonneg hr (hf.nonneg P)
  bounded := hf.bounded.elim fun c hc ↦
    ⟨r * c, fun P ↦ mul_le_mul_of_nonneg_left (hc P) hr⟩
  vanishes := hf.vanishes.mono fun _ h ↦ mul_eq_zero_of_right _ h

/-- Probe lists are represented as sets (finite for the purposes of cost).
The primitives use sets so that adding a probe twice is
the same request predicate up to set equality. -/
abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)

/-- Request that every component of vector signal `x` is probed at profile `f`. -/
def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)

theorem singleBand_mem {i : Type} (x : E → i → ZMod q) (f : PL) (a : i) :
    ((fun e ↦ x e a), f) ∈ singleBand x f := Set.mem_range_self a

/-- Batch of genuine probes. This is the hypothesis for costs to apply. -/
structure Good (X : Batch q E) : Prop where
  finite : X.Finite
  probes : ∀ z ∈ X, IsProbe z.2

namespace Good

theorem empty : Good (∅ : Batch q E) :=
  ⟨Set.finite_empty, by simp⟩

theorem insert {X : Batch q E} (hX : Good X) (z : (E → ZMod q) × PL)
    (hz : IsProbe z.2) : Good (insert z X) :=
  ⟨hX.finite.insert z, Set.forall_mem_insert.mpr ⟨hz, hX.probes⟩⟩

theorem union {X Y : Batch q E} (hX : Good X) (hY : Good Y) : Good (X ∪ Y) :=
  ⟨hX.finite.union hY.finite, fun z hz ↦ hz.elim (hX.probes z) (hY.probes z)⟩

theorem subset {X Y : Batch q E} (hX : Good X) (h : Y ⊆ X) : Good Y :=
  ⟨hX.finite.subset h, fun z hz ↦ hX.probes z (h hz)⟩

theorem singleBand {i : Type} [Finite i] (x : E → i → ZMod q)
    {f : PL} (hf : IsProbe f) : Good (singleBand x f) :=
  ⟨Set.finite_range _, by rintro _ ⟨a, rfl⟩; exact hf⟩

end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
