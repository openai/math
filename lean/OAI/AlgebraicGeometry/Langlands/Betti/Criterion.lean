module

public import OAI.AlgebraicGeometry.Langlands.Betti.Null

/-!
Input condition for constructing a conull Kähler locus by pullback
of cusp metrics from products of punctured lines.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set
variable {U X : Type} [TopologicalSpace U] [PlotSpace U]
  [TopologicalSpace X] [PlotSpace X]

/-- Uniform bound on #regular inverse images over a dense set. -/
def DegreeBound (f : U → X) : Prop :=
  ∃ m : ℕ, Dense {x | {u | f u = x ∧ IsoAt f u}.encard ≤ m}

lemma DegreeBound.of_total {f : U → X} (m : ℕ)
    (h : Dense {x | {u | f u = x}.encard ≤ m}) : DegreeBound f :=
  ⟨m, h.mono fun _ hx => le_trans (encard_mono (fun _ hu => hu.1)) hx⟩

/-- U open conull with finitely many holomorphic units g_i giving a
proper map to a torus such that we have local coordinates on X drawn
from g. Plus finiteness condition on fibers. -/
structure CuspData (n : ℕ) (f : U → X) {ι : Type} (g : ι → U → ℂ) : Prop where
  iso : LocalIso f
  injective : Function.Injective f
  null : PatchNull n (range f)ᶜ
  holo (i) : Holo (g i)
  ne (i u) : g i u ≠ 0
  proper : IsProperMap (fun u => (fun i => g i u, fun i => (g i u)⁻¹))
  coords (x : X) : ∃ p : X → V n, IsoAt p x ∧ ∃ k : Fin n → ι,
    ∀ᶠ y in 𝓝 x, ∀ u, f u = y → ∀ j, p y j = g (k j) u
  bound (k : Fin n → ι) : DegreeBound (fun u j => g (k j) u)

/-- Analytic cusp criterion. -/
def Cusp (X : Type) [TopologicalSpace X] [PlotSpace X] (n : ℕ) : Prop :=
  ∃ (U : Type) (_ : TopologicalSpace U) (_ : PlotSpace U)
    (f : U → X) (ι : Type) (_ : Finite ι) (g : ι → U → ℂ), CuspData n f g

lemma CuspData.cusp {n : ℕ} {f : U → X} {ι : Type} [Finite ι] {g : ι → U → ℂ}
    (h : CuspData n f g) : Cusp X n :=
  ⟨_, _, _, _, _, inferInstance, _, h⟩

end OAI.AlgebraicGeometry.Langlands.Betti
