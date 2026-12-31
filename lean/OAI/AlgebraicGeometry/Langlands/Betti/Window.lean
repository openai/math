module

public import OAI.AlgebraicGeometry.Langlands.Betti.Plot
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
Windows and patches for manifolds.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology TopologicalSpace

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y] [TopologicalSpace Z] [PlotSpace Z]

variable (X Y) in
/-- Open partial biholomorphism. Inherits `e.source`, `e.symm`, etc.
from OpenPartialHomeomorph. -/
structure Window extends OpenPartialHomeomorph X Y where
  holoAt : ∀ ⦃x⦄, x ∈ source → HoloAt toOpenPartialHomeomorph x
  holoAt_symm : ∀ ⦃y⦄, y ∈ target → HoloAt toOpenPartialHomeomorph.symm y

instance : CoeFun (Window X Y) (fun _ => X → Y) :=
  ⟨fun e => e.toOpenPartialHomeomorph⟩

namespace Window

variable (e : Window X Y) (g : Window Y Z)

def flip : Window Y X :=
  ⟨e.symm, e.holoAt_symm, e.holoAt⟩

@[simp] lemma flip_val : e.flip.toOpenPartialHomeomorph = e.symm := rfl

def trans : Window X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans g.toOpenPartialHomeomorph
  holoAt := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact (g.holoAt hx.2).comp (e.holoAt hx.1)
  holoAt_symm := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact (e.holoAt_symm hz.2).comp (g.holoAt_symm hz.1)

@[simp] lemma trans_val :
    (e.trans g).toOpenPartialHomeomorph =
    e.toOpenPartialHomeomorph.trans g.toOpenPartialHomeomorph := rfl

lemma trans_source : (e.trans g).source = e.source ∩ e ⁻¹' g.source :=
  OpenPartialHomeomorph.trans_source ..

lemma trans_target : (e.trans g).target = g.target ∩ g.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target ..

variable (X) in
def refl : Window X X :=
  ⟨OpenPartialHomeomorph.refl X, fun _ _ => holo_id.holoAt, fun _ _ => holo_id.holoAt⟩

@[simp] lemma refl_val : (refl X).toOpenPartialHomeomorph = OpenPartialHomeomorph.refl X := rfl

end Window

variable (X) in
/-- A coordinate patch, directed *from* coordinates to points. -/
abbrev Patch (n : ℕ) := Window (V n) X

lemma Window.plot {n} (e : Window (V n) X) {z} (hz : z ∈ e.source) : Plot e z :=
  plot_iff.mpr (e.holoAt hz)

variable (X) in
class PureDim (n : ℕ) : Prop where
  patch (x : X) : ∃ e : Patch X n, x ∈ e.target

variable (X) in
/-- A Hausdorff second-countable complex manifold (dimension not fixed). -/
class Nice : Prop extends T2Space X, SecondCountableTopology X where
  patch (x : X) : ∃ n, ∃ e : Patch X n, x ∈ e.target

attribute [instance 100] Nice.toT2Space Nice.toSecondCountableTopology

instance (n : ℕ) : PureDim (Fin n → ℂ) n where
  patch _ := ⟨Window.refl _, trivial⟩

lemma PureDim.nice (n : ℕ) [PureDim X n] [T2Space X] [SecondCountableTopology X] :
    Nice X where
  patch x := ⟨n, PureDim.patch x⟩

instance (n : ℕ) : Nice (Fin n → ℂ) := PureDim.nice n

/-- A map locally biholomorphic. -/
def LocalIso (f : X → Y) : Prop :=
  ∀ x, ∃ e : Window X Y, x ∈ e.source ∧ f =ᶠ[𝓝 x] e

namespace LocalIso

variable {f : X → Y}

lemma holo (hf : LocalIso f) : Holo f := by
  rw [holo_iff]
  intro x
  obtain ⟨e, hx, he⟩ := hf x
  exact (e.holoAt hx).congr he.symm

lemma map_nhds (hf : LocalIso f) (x : X) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, hx, he⟩ := hf x
  rw [map_congr he, he.self_of_nhds]
  exact e.map_nhds_eq hx

lemma isOpenMap (hf : LocalIso f) : IsOpenMap f :=
  .of_nhds_le fun x => (hf.map_nhds x).ge

lemma comp {g : Y → Z} (hg : LocalIso g) (hf : LocalIso f) :
    LocalIso (g ∘ f) := by
  intro x
  obtain ⟨e, hx, he⟩ := hf x
  obtain ⟨d, hd, h⟩ := hg (e x)
  refine ⟨e.trans d, ?_, ?_⟩
  · rw [Window.trans_source]
    exact ⟨hx, hd⟩
  exact (he.fun_comp g).trans ((e.holoAt hx).continuousAt.eventually h)

end LocalIso

/-- If y has a patch, so does any point mapping to y through
a partial biholomorphism. -/
lemma Window.patch (e : Window X Y) {x} (hx : x ∈ e.source) {n}
    (h : ∃ d : Patch Y n, e x ∈ d.target) :
    ∃ d : Patch X n, x ∈ d.target := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d.trans e.flip, ?_⟩
  rw [Window.trans_target]
  exact ⟨hx, hd⟩

lemma LocalIso.pureDim {f : X → Y} (hf : LocalIso f)
    (n : ℕ) [PureDim Y n] : PureDim X n where
  patch x := by
    obtain ⟨e, hx, -⟩ := hf x
    exact e.patch hx (PureDim.patch _)

lemma LocalIso.nice {f : X → Y} (hf : LocalIso f) [Nice Y] [T2Space X]
    [SecondCountableTopology X] : Nice X where
  patch x := by
    obtain ⟨e, hx, -⟩ := hf x
    obtain ⟨n, h⟩ := Nice.patch (e x)
    exact ⟨n, e.patch hx h⟩

end OAI.AlgebraicGeometry.Langlands.Betti
