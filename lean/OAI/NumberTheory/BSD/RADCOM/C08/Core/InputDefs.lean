module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.KernelDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.RotorDefs

/-!
# Kernel theorem input
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

variable {W : Coh} {G : QGroup}

namespace Rotor

/-- Interpolation of two tests between two scaled durations. At the longer
duration, intersect the specializations of the first two cuts, then project
to the shorter. This should lie inside the common specialization there
(intersection of specializations of the last two cuts), up to vanishing
scaled leakage at evaluations of the germ. -/
def Interp (R : Rotor W G) (g : R.rotation.Germ) (A : W.C.Ob) (B b : ℝ)
    (X : W.G.Cut) (y : ℝ → W.G.Cut) (X' : W.G.Cut) (y' : ℝ → W.G.Cut) : Prop :=
  Tendsto (fun i =>
    let p := i.2.1
    (R.eval p i.2.2).gap
      ((R.down p B b A).map (R.spec p B A X ⊓ R.spec p B A (y i.1)))
      (R.spec p b A X' ⊓ R.spec p b A (y' i.1))
      / pWeight p)
    g.u.toFilter (𝓝 0)

end Rotor

namespace Kernel

variable (T : Kernel W G) (R : Rotor W G)

/-- Superscript-free version for profile kernels. The low-side profiles
use high-side coordinates, translated by the germ. -/
def Fusion (g : R.rotation.Germ) (P Q D : Profile G) (B b : ℝ) : Prop :=
  R.Interp g T.obj B b
    (T.ker P) (fun n => T.ker (Q.rt (g.z⁻¹ * Z.tau (-n))))
    (T.ker D) (fun n => T.ker (D.rt (g.z⁻¹ * Z.tau (-n))))

def Interpolation : Prop :=
  ∀ (g : R.rotation.Germ) (M : ℝ), 0 < M →
  ∃ η : ℝ, 0 < η ∧
    ∀ (l h : ℝ), l < h → h - l < η →
    ∀ (V : Set (Z G)), MeasurableSet V → (∀ z ∈ V, z.t ∈ Set.Ioo l h) →
    ∀ (a t r B b : ℝ), a ∈ Set.Icc 0 M → t ∈ Set.Icc 0 M → r ∈ Set.Icc 0 M →
      0 < b → b ≤ B → Real.exp h * (a + t) ≤ B →
      r + b / Real.exp l ≤ a + t →
      T.Fusion R g (.step V a) (.step V t) (.step V r) B b

/-- Hypotheses on a tape for the kernel theorem, in addition to rotor and
category laws. -/
structure Input : Prop extends T.Basic where
  interpolation : T.Interpolation R
  cheap (P : Profile G) :
    W.Cheap T.obj atTop (fun n => T.ker (P.rt (Z.tau (-n))))
  dense : Dense {P : Profile G | P.Lsc ∧ W.Reg T.obj (T.ker P)}
  focus : 0 < T.width → ∀ (z : Z G) (ε : ℝ), 0 < ε →
    ∃ F : Profile G, F.Lsc ∧ F.ThinAt z ε ∧ 0 < F.mass ∧
      W.Reg T.obj (T.ker F) ∧
      -W.deg T.obj (T.ker F) ≤ T.ρ * (T.width * F.comass + ε * F.mass)

end Kernel

namespace Rotor

variable (R : Rotor W G)

/-- Kernel inputs at every width, normalized. -/
class HasTapes : Prop where
  exists_tape (w : ℝ) : 0 ≤ w → ∃ T : Kernel W G, T.Input R ∧ T.width = w ∧ T.ρ = 1

end Rotor
end OAI.NumberTheory.BSD.RADCOM
