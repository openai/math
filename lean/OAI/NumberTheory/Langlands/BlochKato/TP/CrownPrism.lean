module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spectrum

import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Stone lamps

Even at the Zoom point itself, the source lamp is Stone. We will
use this to upgrade comparisons from length to actual isomorphism.

Argument: as in `Studio/Cadre/Vacuum`, the lamp identifies with the quotient
of the **whole** zoomed scalar by the range of a level endomorphism.
Thus it is a quotient of a Stone module by a compact submodule.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Function

namespace Scale

private theorem prism {E : Point} {V X : Type} [AddCommGroup V] [Module E.R V]
    [AddCommGroup X] [Module E.R X]
    {B : Ball E.R V} (W : Window B X)
    (S : Submodule E.R V)
    (hi : B.b topCut ⊔ S = ⊤) (lo : B.b topCut ⊓ S = B.b 1)
    (hv : E.Stone V) (hs : E.Compact (S : Set V)) : E.Stone X := by
  -- Present both X and V/S on the top ball with same kernel
  let f := S.mkQ.comp (B.b topCut).subtype
  have hf : Surjective f := by
    intro v
    obtain ⟨x, rfl⟩ := S.mkQ_surjective v
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ B.b topCut ⊔ S from hi.symm ▸ Submodule.mem_top)
    have h : S.mkQ z = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hz
    exact ⟨⟨y, hy⟩, by rw [map_add, h, add_zero]; rfl⟩
  have eq : W.π.ker = f.ker := by
    ext x
    change W.π x = 0 ↔ (Submodule.Quotient.mk x.val : V ⧸ S) = 0
    rw [W.eq_zero, ← lo, Submodule.mem_inf, and_iff_right x.property,
      Submodule.Quotient.mk_eq_zero]
  have e : Nonempty (X ≃ₗ[E.R] V ⧸ S) := by
    constructor
    refine (W.π.quotKerEquivOfSurjective W.surj).symm.trans
      (?_ : _ ≃ₗ[E.R] V ⧸ S)
    rw [eq]
    exact f.quotKerEquivOfSurjective hf
  obtain ⟨g⟩ := e
  exact (hv.module_quotient hs).of_bijective (E.equivar_linearMap g.toLinearMap) g.bijective

private theorem window_stone {E : Point} (T : Zoom E)
    {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module E.R (V i)]
    {X : Type} [AddCommGroup X] [Module T.target.R X]
    {P : ∀ i, ℝ → Set (V i)} (h : Gauge (fun _ ↦ E) P) (W : Window (h.ball T) X)
    (hf : ∀ n, Fits E (V n) (mg n) 1)
    (hV : ∀ n, E.length (V n) ≠ ⊤) :
    T.target.Stone X := by
  have hv := (T.thick (Eventually.of_forall hV)).stone
  have cl := T.clean _ (Eventually.of_forall fun n => (hf n).clear)
  have sh := T.short _ (v := fun _ => 1) (by growth)
    (Eventually.of_forall fun n => (hf n).cost)
  have hp : 1 < 2 := by decide
  exact prism W (T.hz V (Level 2)).range ((h.ball T).level_cover sh hp)
    ((h.level_ker T cl hp).trans (h.one_eq T sh).symm) hv (hv.linear_range _)

end Scale

namespace Studio.Aura.Lamp

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {A : Aura K} {R : Rates K}

public theorem stone (l : A.Lamp) (h : A.StageLights R) : A.Z.Stone l.X := by
  refine Scale.window_stone A.T _ l.scope ?_ ?_
  · exact fun _ ↦ A.D.fits_single 0 h.fixture.equipped.vertical zero_le_one
      (by simpa only [one_mul] using h.scalar)
  · exact fun _ ↦ (h.scalar _).trans_ne ENNReal.ofReal_ne_top

public theorem rack_stone (l : A.Lamp) (h : A.StageLights R)
    {d J : Type} (C : Choir K d J) : A.Z.Stone (l.Rack C) :=
  Point.Stone.pi fun _ ↦ Point.Stone.pi fun _ ↦ l.stone h

end Studio.Aura.Lamp
end OAI.NumberTheory.Langlands.BlochKato.TP
