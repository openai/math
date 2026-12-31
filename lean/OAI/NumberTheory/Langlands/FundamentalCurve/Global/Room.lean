module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Columns

/-!
# Recovery data

Interfaces for the argument for global sections in Paper 2,
fc:fm:global and fc:standard:gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Global

open CategoryTheory Forms Filter Topology Via

variable {k : Type} [Field k] [Points k] {R : CommAlgCat.{0} k}

abbrev Spectrum (R : CommAlgCat.{0} k) := PrimeSpectrum R
abbrev Step (R : CommAlgCat.{0} k) := ↥(Steps (Spectrum R))
abbrev Patch (d : Deco R) (f : R) := d.push (Sites.toAway R f)

def loc {S : CommAlgCat.{0} k} (f : R ⟶ S) : C(Spectrum S, Spectrum R) := Sites.spaceMap f.op

/-- Physical inputs on the chart and on full principal opens.
One common ambient Hilbert space P. -/
structure Room (d : Deco R) where
  P : Type
  [norm : NormedAddCommGroup P]
  [inner : InnerProductSpace ℂ P]
  [complete : CompleteSpace P]
  act : Step R →⋆ₐ[ℂ] P →L[ℂ] P
  D : Submodule ℂ P
  raw : D →ₗ[ℂ] d.O
  Full : R → Prop
  DL : (f : R) → Full f → Submodule ℂ P
  rawL : (f : R) → (h : Full f) → DL f h →ₗ[ℂ] (Patch d f).O

attribute [instance] Room.norm Room.inner Room.complete

namespace Room

variable {d : Deco R} (X : Room d)

variable {S : CommAlgCat.{0} k} {e : Deco S}

/-- Transport along a map of decorated rings. -/
structure Transfer (Y : Room e) where
  f : R ⟶ S
  good : d.Hom e f
  travel : X.P →L[ℂ] Y.P
  act (c x) : travel (X.act c x) = Y.act (Steps.map (loc f) c) (travel x)
  mem (x : X.D) : travel x ∈ Y.D
  raw (x : X.D) : Y.raw ⟨_,mem x⟩ = good.omap (X.raw x)
  full {r} : X.Full r → Y.Full (f r)
  memL (r h) (x : X.DL r h) : travel x ∈ Y.DL (f r) (full h)
  rawL (r h) (x : X.DL r h) :
    Y.rawL _ _ ⟨_,memL r h x⟩ = (good.away r).omap (X.rawL _ _ x)

/-- An isometric movement, e.g. row injection. -/
structure Move extends X.Transfer X where
  norm (x) : ‖travel x‖ = ‖x‖

/-- Steps preserving whole-chart raw inputs. -/
structure Regular (c : Step R) : Prop where
  mem (x : X.D) : X.act c x ∈ X.D
  raw (x : X.D) : X.raw ⟨_,mem x⟩ = d.act c.val (X.raw x)

/-- A contractive observation compatible with raw and steps. -/
structure Observer where
  M : Type
  [norm : NormedAddCommGroup M]
  [inner : InnerProductSpace ℂ M]
  [complete : CompleteSpace M]
  act : Step R →⋆ₐ[ℂ] M →L[ℂ] M
  μ : X.P →L[ℂ] M
  read : d.O →ₗ[ℂ] M
  readL : (r : R) → X.Full r → ((Patch d r).O →ₗ[ℂ] M)
  contract (x) : ‖μ x‖ ≤ ‖x‖
  μ_act (c x) : μ (X.act c x) = act c (μ x)
  read_act (c : Step R) (y) : read (d.act c.val y) = act c (read y)
  res (r h y) : readL r h (d.ores r y) = read y
  raw (x : X.D) : read (X.raw x) = μ x
  rawL (r h) (x : X.DL r h) : readL r h (X.rawL r h x) = μ x
  bound (r h) (x : X.DL r h) (c : Complexes (Sites.away R r)) : ‖c‖ ≤ 1 →
    ‖readL r h ((Patch d r).act c (X.rawL r h x))‖ ≤ ‖(x:X.P)‖
  small {s : ℕ → d.O} : d.Small s → Tendsto (fun n => read (s n)) atTop (𝓝 0)

attribute [instance] Observer.norm Observer.inner Observer.complete

end Room
end OAI.NumberTheory.Langlands.FundamentalCurve.Global
