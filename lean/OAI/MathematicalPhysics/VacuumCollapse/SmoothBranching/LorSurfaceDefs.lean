module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSecondDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Surface data in a spacetime
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Lor

variable {N : Mfd 4} {m : ℕ}

/-- First fundamental form. -/
def first (g : Lor N) (M : Mfd m) (f : M → N) : M → Mat m m :=
  M.pullback N f g.mat

/-- Second fundamental form, for a normal vector ν. -/
def second (g : Lor N) (M : Mfd m) (f : M → N) (x : M) (ν : V 4) : Mat m m :=
  Coord.second (N.inChart g.mat (N.chart (f x)))
    (inCharts M N f x (f x)) (M.chart x x) ν

/-- Future unit normal of a spacelike hypersurface. -/
def normal (g : Lor N) (M : Mfd 3) (f : M → N) (x : M) : V 4 :=
  (g.cone (f x)).normal (jac M N f x)

/-- Second fundamental form for the future unit normal of a spacelike hypersurface. -/
def dataK (g : Lor N) (M : Mfd 3) (f : M → N) (x : M) : Mat 3 3 :=
  g.second M f x (g.normal M f x)

end Lor
end

/-!
## Surface naturality and regularity

For proofs see `Lor.Surface.Assembly` and its imports.
-/

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Filter

class SurfaceAPI : Prop where
  -- Pointwise / germ facts
  first_congr {m : ℕ} {M : Mfd m} {N : Mfd 4} {g g' : Lor N} {f f' : M → N} {x : M}
      (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
      g.first M f x = g'.first M f' x
  second_congr {m : ℕ} {M : Mfd m} {N : Mfd 4} {g g' : Lor N} {f f' : M → N} {x : M}
      (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
      g.second M f x = g'.second M f' x
  normal_congr {M : Mfd 3} {N : Mfd 4} {g g' : Lor N} {f f' : M → N} {x : M}
      (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
      g.normal M f x = g'.normal M f' x
  dataK_congr {M : Mfd 3} {N : Mfd 4} {g g' : Lor N} {f f' : M → N} {x : M}
      (hg : g.cone =ᶠ[𝓝 (f x)] g'.cone) (hf : f =ᶠ[𝓝 x] f') :
      g.dataK M f x = g'.dataK M f' x
  second_symm {m : ℕ} {M : Mfd m} {N : Mfd 4} {g : Lor N} {U : Set N} {f : M → N} {x : M}
      (hg : g.Regular 1 U) (hf : CdAt M N 2 f x) (hx : f x ∈ U) (ν : V 4) :
      (g.second M f x ν).IsSymm
  reverse_normal {M : Mfd 3} {N : Mfd 4} {g : Lor N} {f : M → N} {x : M}
      (hg : (g.cone (f x)).Good) (hp : (g.first M f x).PosDef) :
      g.reverse.normal M f x = -g.normal M f x
  reverse_dataK {M : Mfd 3} {N : Mfd 4} {g : Lor N} {f : M → N} {x : M}
      (hg : (g.cone (f x)).Good) (hp : (g.first M f x).PosDef) :
      g.reverse.dataK M f x = -g.dataK M f x

  -- Reparametrization
  first_precomp {l m : ℕ} {L : Mfd l} {M : Mfd m} {N : Mfd 4}
      (g : Lor N) {e : L → M} {f : M → N} {x : L}
      (hf : CdAt M N 1 f (e x)) (he : CdAt L M 1 e x) :
      g.first L (f ∘ e) x = pull (g.first M f (e x)) (jac L M e x)
  second_precomp {l m : ℕ} {L : Mfd l} {M : Mfd m} {N : Mfd 4} {g : Lor N}
      {e : L → M} {f : M → N} {x : L} {ν : V 4} {U : Set N}
      (hg : g.Regular 1 U) (hf : CdAt M N 2 f (e x)) (he : CdAt L M 2 e x) (hx : f (e x) ∈ U)
      (hn : (jac M N f (e x))ᵀ *ᵥ (g.mat (f (e x)) *ᵥ ν) = 0) :
      g.second L (f ∘ e) x ν = pull (g.second M f (e x) ν) (jac L M e x)

  normal_precomp {L M : Mfd 3} {N : Mfd 4} {g : Lor N}
      {e : L → M} {f : M → N} {x : L} (hg : (g.cone (f (e x))).Good)
      (hf : CdAt M N 1 f (e x)) (he : CdAt L M 1 e x)
      (hp : (g.first M f (e x)).PosDef) (hd : (jac L M e x).det ≠ 0) :
      g.normal L (f ∘ e) x = g.normal M f (e x)
  dataK_precomp {L M : Mfd 3} {N : Mfd 4} {g : Lor N}
      {e : L → M} {f : M → N} {x : L} {U : Set N}
      (hg : g.Regular 1 U) (hf : CdAt M N 2 f (e x)) (he : CdAt L M 2 e x) (hx : f (e x) ∈ U)
      (hp : (g.first M f (e x)).PosDef) (hd : (jac L M e x).det ≠ 0) :
      g.dataK L (f ∘ e) x = pull (g.dataK M f (e x)) (jac L M e x)

  -- Naturality under time-oriented local isometries
  first_comp {m : ℕ} {M : Mfd m} {N P : Mfd 4} {g : Lor N} {g' : Lor P} {U : Set N} {W : Set P}
      {Φ : N → P} {k : ℕ∞ω} (hi : g.LocalIso g' k U W Φ) {f : M → N} {x : M}
      (hf : CdAt M N 1 f x) (hx : f x ∈ U) :
      g'.first M (Φ ∘ f) x = g.first M f x
  second_comp {m : ℕ} {M : Mfd m} {N P : Mfd 4} {g : Lor N} {g' : Lor P} {U : Set N} {W : Set P}
      {Φ : N → P} (hi : g.LocalIso g' 1 U W Φ) (hg' : g'.Regular 1 W) {f : M → N} {x : M}
      (hf : CdAt M N 2 f x) (hx : f x ∈ U) (ν : V 4) :
      g'.second M (Φ ∘ f) x (jac N P Φ (f x) *ᵥ ν) = g.second M f x ν
  normal_comp {M : Mfd 3} {N P : Mfd 4} {g : Lor N} {g' : Lor P} {U : Set N} {W : Set P}
      {Φ : N → P} {k : ℕ∞ω} (hi : g.LocalIso g' k U W Φ) {f : M → N} {x : M}
      (hg' : (g'.cone (Φ (f x))).Good) (hf : CdAt M N 1 f x)
      (hx : f x ∈ U) (hp : (g.first M f x).PosDef) :
      g'.normal M (Φ ∘ f) x = jac N P Φ (f x) *ᵥ g.normal M f x
  dataK_comp {M : Mfd 3} {N P : Mfd 4} {g : Lor N} {g' : Lor P} {U : Set N} {W : Set P}
      {Φ : N → P} (hi : g.LocalIso g' 1 U W Φ) (hg' : g'.Regular 1 W) {f : M → N} {x : M}
      (hf : CdAt M N 2 f x) (hx : f x ∈ U) (hp : (g.first M f x).PosDef) :
      g'.dataK M (Φ ∘ f) x = g.dataK M f x
  jac_eq_of_slice {M : Mfd 3} {N P : Mfd 4} {g : Lor N} {g' : Lor P}
      {U U' : Set N} {W W' : Set P} {Φ Ψ : N → P} {k k' : ℕ∞ω}
      (hi : g.LocalIso g' k U W Φ) (hi' : g.LocalIso g' k' U' W' Ψ)
      {f : M → N} {x : M} (hg' : (g'.cone (Φ (f x))).Good) (hf : CdAt M N 1 f x)
      (hx : f x ∈ U) (hx' : f x ∈ U') (hp : (g.first M f x).PosDef)
      (he : Φ ∘ f =ᶠ[𝓝 x] Ψ ∘ f) :
      jac N P Φ (f x) = jac N P Ψ (f x)

  -- Regularity of the data
  contDiffAt_first {m : ℕ} {N : Mfd 4} {g : Lor N} {U : Set N}
      {f : V m → N} {x : V m} {k : ℕ∞ω} (hg : g.Regular k U)
      (hf : CdAt (flat m) N (k + 1) f x) (hx : f x ∈ U) :
      ContDiffAt ℝ k (g.first (flat m) f) x
  contDiffAt_dataK {N : Mfd 4} {g : Lor N} {U : Set N}
      {f : V 3 → N} {x : V 3} {k : ℕ∞ω} (hg : g.Regular (k + 1) U)
      (hf : CdAt (flat 3) N (k + 1 + 1) f x) (hx : f x ∈ U)
      (hp : (g.first (flat 3) f x).PosDef) :
      ContDiffAt ℝ k (g.dataK (flat 3) f) x

  -- Coordinates
  flat_first {m : ℕ} (g : Lor (flat 4)) (f : V m → V 4) :
      g.first (flat m) f = Coord.pullback f g.mat
  flat_second {m : ℕ} (g : Lor (flat 4)) (f : V m → V 4) :
      g.second (flat m) f = Coord.second g.mat f
  ofSlice_normal_tx (g : V 4 → Mat 4 4) (t : ℝ) (x : V 3) (h : Sliced (g (tx t x))) :
      (Lor.ofSlice g).normal (flat 3) (tx t) x = sliceNormal (g (tx t x))

  /-- Vacuum constraint equations. -/
  constraints {N : Mfd 4} {g : Lor N} {U : Set N} {f : V 3 → N} {x : V 3}
      (hg : g.Regular 2 U) (hf : CdAt (flat 3) N 3 f x) (hx : f x ∈ U)
      (hp : (g.first (flat 3) f x).PosDef) (hR : N.ricci g.mat (f x) = 0) :
      Coord.ham (g.first (flat 3) f) (g.dataK (flat 3) f) x = 0 ∧
      Coord.mom (g.first (flat 3) f) (g.dataK (flat 3) f) x = 0

namespace Lor
export SurfaceAPI (first_congr second_congr normal_congr dataK_congr
  reverse_normal reverse_dataK first_precomp second_precomp normal_precomp dataK_precomp
  flat_first flat_second ofSlice_normal_tx)

namespace Regular
export SurfaceAPI (second_symm contDiffAt_first contDiffAt_dataK constraints)
end Regular

namespace LocalIso
export SurfaceAPI (first_comp second_comp normal_comp dataK_comp jac_eq_of_slice)
end LocalIso
end Lor

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
