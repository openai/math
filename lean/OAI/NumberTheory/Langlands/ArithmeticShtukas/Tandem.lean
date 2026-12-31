module

import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Here
public import OAI.NumberTheory.Langlands.LatticeModifications.PrismPalette

/-!
# Twinning palette endpoints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {W' : Type} {q : Fuel}
variable {H : Gov g W L} {d : District g W I}
    {H' : Gov g W' L} {e : District g W' J}

structure Tandem (g : Config F) (U : UFrame I) (V : UFrame J) where
  src : Palette g.clock U
  colors : J → Col → g.clock.Color

namespace Tandem

abbrev tgt (x : Tandem g U V) : Palette g.clock V :=
  ⟨⟨x.src.shape, x.colors⟩⟩

abbrev shape (x : Tandem g U V) := x.src.shape

/-- Along welded names. -/
structure Mated (d : District g W I) (e : District g W' J) (n : ℕ)
    (R : (I → g.clock.Color) → (J → g.clock.Color) → Prop) (x : Tandem g U V) : Prop where
  src : d.Pal n x.src
  tgt : e.Pal n x.tgt
  weld : Ramp.Weld R x.src.toRamp x.tgt.toRamp

variable {R : (I → g.clock.Color) → (J → g.clock.Color) → Prop}
    {n : ℕ} {x y : Tandem g U V}

abbrev patch (x y : Tandem g U V) : Tandem g U V :=
  ⟨x.src.patch y.src, (x.tgt.patch y.tgt).colors⟩

abbrev rename (x : Tandem g U V) (n : ℕ) : Tandem g U V :=
  ⟨x.src.rename n, (x.tgt.rename n).colors⟩

namespace Mated

lemma patch (hx : x.Mated d e n R) (hy : y.Mated d e n R) : (x.patch y).Mated d e n R :=
  ⟨hx.src.patch hy.src, hx.tgt.patch hy.tgt, hx.weld.patch hy.weld rfl⟩

lemma rename (hx : x.Mated d e n R) (k) : (x.rename k).Mated d e n R :=
  ⟨hx.src.rename k, hx.tgt.rename k, hx.weld.rename k⟩

lemma fresh (hx : x.Mated d e n R) (y : Tandem g U V) :
    ∃ z : Tandem g U V, z.Mated d e n R ∧ Disjoint x.shape z.shape ∧ Disjoint y.shape z.shape := by
  obtain ⟨k, hk⟩ := x.src.toRamp.rename_disjoint (x.shape ∪ y.shape)
  exact ⟨_, hx.rename k, (Disjoint.mono_right Finset.subset_union_left hk).symm,
    (Disjoint.mono_right Finset.subset_union_right hk).symm⟩

end Mated

lemma le_patch :
    x.src ≤ (x.patch y).src ∧ x.tgt ≤ (x.patch y).tgt :=
  ⟨Ramp.le_patch, Ramp.le_patch (x := x.tgt.toRamp) (y := y.tgt.toRamp)⟩

lemma le_patch_right (h : Disjoint x.shape y.shape) :
    y.src ≤ (x.patch y).src ∧ y.tgt ≤ (x.patch y).tgt :=
  ⟨Ramp.le_patch_right h,
    Ramp.le_patch_right (x := x.tgt.toRamp) (y := y.tgt.toRamp) h⟩

end Tandem
end OAI.NumberTheory.Langlands.ArithmeticShtukas
