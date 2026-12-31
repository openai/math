module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket.Free
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# A field of charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket

open Set Filter
open scoped Topology ENNReal

structure Field where
  I : Type
  E : I → Point
  κ : I → Cardinal.{0}
  u : Ultrafilter I
  s : I → ℝ≥0∞
  F : Flow (fun i => free (E i) (κ i)) u s

variable (W : Field)

abbrev Field.d (i : W.I) := D (W.E i) (W.κ i)

theorem over : Tendsto W.F.idx W.F.env W.u :=
  W.F.projection.le

def one (A : ∀ i, Set (W.d i)) : Set W.F.X :=
  {x | ∀ᶠ ω in W.F.env, W.F.rep x ω ∈ A (W.F.idx ω)}

def two (R : ∀ i, Set (W.d i × W.d i)) : Set (W.F.X × W.F.X) :=
  {p | ∀ᶠ ω in W.F.env, (W.F.rep p.1 ω, W.F.rep p.2 ω) ∈ R (W.F.idx ω)}

private def sample {X : Type} (f : Unit → X) := f ()

private theorem hs (E : Point) {X : Type} [MulAction E.M X] (A B : Set X) :
    E.h (sample ⁻¹' A) (sample ⁻¹' B) = E.h A B := by
  have e : E.Equivar (sample (X := X)) := fun _ _ => rfl
  rw [e.h_preimage,image_preimage_eq _ (fun x => ⟨fun _ => x,rfl⟩)]

private theorem co (E : Point) {X Y : Type} [MulAction E.M X] [MulAction E.M Y]
    (f : Y → X) (e : E.Equivar f) (s : Function.Surjective f)
    {A} (a : E.Compact (f ⁻¹' A)) : E.Compact A :=
  image_preimage_eq A s ▸ a.image e

variable {A B : ∀ i, Set (W.d i)}

private theorem st (a : ∀ᶠ i in W.u, (W.E i).Stable (A i)) :
    ∀ᶠ i in W.u, (W.E i).Stable (sample ⁻¹' A i) :=
  a.mono fun _ h => h.preimage (fun _ _ => rfl)

theorem one_compact (a : ∀ᶠ i in W.u, (W.E i).Stable (A i)) :
    W.F.target.Compact (one W A) :=
  co _ sample (fun _ _ => rfl) (fun x => ⟨fun _ => x,rfl⟩)
    (W.F.compact (fun i => sample ⁻¹' A i) (st W a))

theorem one_cost (a : ∀ᶠ i in W.u, (W.E i).Stable (A i))
    (b : ∀ᶠ i in W.u, (W.E i).Stable (B i)) :
    Tendsto (fun i => W.s i * (W.E i).h (A i) (B i)) W.u
      (𝓝 (W.F.target.h (one W A) (one W B))) := by
  rw [← hs]
  exact (W.F.cost (fun i => sample ⁻¹' A i) (fun i => sample ⁻¹' B i) (st W a) (st W b)).congr
    (fun i => congrArg (W.s i * ·) (hs ..))

private def both {X : Type} (f : Bool → X) := (f false,f true)

theorem two_compact {R : ∀ i, Set (W.d i × W.d i)}
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i)) :
    W.F.target.Compact (two W R) :=
  co _ both (fun _ _ => rfl) (fun x => ⟨Bool.rec x.1 x.2,rfl⟩)
    (W.F.compact (fun i => both ⁻¹' R i)
      (r.mono fun _ h m _ hp => h m hp))

/-- One output from a finite tuple. -/
theorem solve {α : Type} [Finite α] (R : ∀ i, Set ((α → W.d i) × W.d i))
    (r : ∀ᶠ i in W.u, (W.E i).Stable (R i)) (x : α → W.F.X)
    (h : ∀ᶠ ω in W.F.env, ∃ y, ((fun j => W.F.rep (x j) ω), y) ∈ R (W.F.idx ω)) :
    ∃ y, ∀ᶠ ω in W.F.env, ((fun j => W.F.rep (x j) ω), W.F.rep y ω) ∈ R (W.F.idx ω) := by
  obtain ⟨z,g⟩ := W.F.solve (fun i => {p | (p.1,sample p.2) ∈ R i})
    (r.mono fun _ t m _ hp => t m hp) x
    (h.mono (by rintro _ ⟨y,d⟩; exact ⟨fun _ => y,d⟩))
  exact ⟨sample z,g⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Thicket
