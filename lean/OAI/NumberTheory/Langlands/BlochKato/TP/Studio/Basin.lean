module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Frost

/-!
# Reflection theorem statement

The reflection theorem `Mirror` for hyper fabrics of a constant raw system.
Its input comprises a source, precise length formula, Stone and the seal criterion
for air; its outputs include alignment and strict guards on the *base* fabric.
The boosted version just transfers boosted inertia from the such hyper fabric.

Use it like this:
1. Check Basin.
2. Thus the guard criterion plus geometric paddling gives a loom on the base.
3. Now build looms for the raw systems of interest (possibly using their own
   bases in step 2); the corresponding air, portal and geometric paddling
   suffice. They come with boosted inertia.
4. Thus one gets back boosted inertia on the base as well (apply step 3
   to the constant setup and use reflection).

Carrier assumptions only at `High` twists. Vertical output is strict.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open scoped ENNReal
open Filter Scale
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

abbrev DewBatch (_ : ℕ) := Unit

abbrev Dew (E : Point) :=
  Point.Transfer (fun _ => E) uf.ultra (fun _ => 1) (fun _ => 0)

namespace Packets

open Lens DC

variable (P : Packets K) (b : ℕ → ℝ) {E : Point}
  {M : Type} [AddCommGroup M] [Module E.R M]
  (X : Paint K → Submodule E.R M) (c : ℝ)

/-- The constant system. -/
@[instance_reducible]
def dew (T : Dew E) : Raw P b T where
  M _ := M
  X _ := X
  c _ := c

structure Basin : Prop where
  pos : ∀ i, 0 < b i
  nonneg : 0 ≤ c
  source : (P.bar b).Source X
  length (d) : (P.bar b).High d →
    E.length (X d) = ENNReal.ofReal (c * Raw.vol P b d)
  stone (d) : (P.bar b).High d → E.Stone (X d)
  air (T : Dew E) : (P.dew b X c T).Air DewBatch

/-- Boostable when all constant hyper systems have loom and boost. -/
def DewLoom : Prop :=
  ∀ T : Dew E,
    ((P.dew b X c T).F DewBatch).Loom (P.hbed DewBatch b) (hRoad DewBatch K) ∧
    ((P.dew b X c T).F DewBatch).Boost (P.hbed DewBatch b) (hRoad DewBatch K)

/-- Reflection outputs for one source. -/
structure Glint : Prop where
  aligned : (P.paint b X).Aligned (P.bed b)
  polished : (P.paint b X).Polished
  guard {a r g} :
    0 ≤ a → (P.paint b X).Monic {a} r → 0 ≤ g → (P.bar b).Seal X a r g →
      (P.paint b X).Guard {a,r} g
  boost :
    (P.paint b X).Loom (P.bed b) (shortRoad K) →
    P.DewLoom b X c → (P.paint b X).Boost (P.bed b) (shortRoad K)

end Packets

/-- Short exact at a triple via restricted maps. -/
def Coat {R M N L : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (A : Submodule R M) (B : Submodule R N) (C : Submodule R L) : Prop :=
  ∃ hf : ∀ x, x ∈ A → f x ∈ B,
  ∃ hg : ∀ y, y ∈ B → g y ∈ C,
    SES (f.restrict hf) (g.restrict hg)

variable (K) in
/-- Reflection theorem. -/
class Mirror : Prop where
  glint
    {P : Packets K} {b : ℕ → ℝ} {E : Point}
    {M : Type} [AddCommGroup M] [Module E.R M]
    {X : Paint K → Submodule E.R M} {c : ℝ} :
    P.Basin b X c → P.Glint b X c
  vertical
    {P : Packets K} {b : ℕ → ℝ} {E : Point}
    {M N L : Type}
    [AddCommGroup M] [Module E.R M]
    [AddCommGroup N] [Module E.R N]
    [AddCommGroup L] [Module E.R L]
    {X : Paint K → Submodule E.R M}
    {Y : Paint K → Submodule E.R N}
    {Z : Paint K → Submodule E.R L}
    {c e u : ℝ}
    {f : M →ₗ[E.R] N} {g : N →ₗ[E.R] L} :
    P.Basin b X c → P.Basin b Y e → P.Basin b Z u →
    (∀ d, (P.bar b).High d → Coat f g (X d) (Y d) (Z d)) →
    (P.paint b X).Vertical (P.paint b Y) (P.paint b Z) (Lens.map f) (Lens.map g)

lemma dew_qBatch : QBatch DewBatch where
  finite _ := inferInstance
  qp := qp_std ((Nat.card Unit : ℕ) : ℝ)

lemma Packets.Basin.dew_ok
    {P : Packets K} {b : ℕ → ℝ} {E : Point}
    {M : Type} [AddCommGroup M] [Module E.R M]
    {X : Paint K → Submodule E.R M} {c : ℝ}
    (h : P.Basin b X c) (T : Dew E) : (P.dew b X c T).OK where
  pos := h.pos
  finite _ := ENNReal.one_ne_top
  nonneg _ := h.nonneg
  qp := qp_std ((1 : ℝ≥0∞).toReal * c)
  source _ := h.source
  length _ := h.length

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
