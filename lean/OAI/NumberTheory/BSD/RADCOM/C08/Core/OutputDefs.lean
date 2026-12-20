module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Tape
public import OAI.NumberTheory.BSD.RADCOM.C03.Cyl.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs

/-!
# Predicates used in the core rules for the kernel theorem
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} {G : QGroup}

namespace Rotor
variable (R : Rotor W G)

/-- Collapse of a sequence into a fixed cut: specialization gap at
germs of trivial rotation is little-o of scaled duration as it tends
to zero. -/
structure Collapse (A : W.C.Ob) (x : ℝ → W.G.Cut) (Y : W.G.Cut) : Prop where
  visible (n) : W.Visible A (x n)
  target : W.Visible A Y
  leak (g : R.rotation.Germ) : g.z = 1 →
    Tendsto (fun b => R.leak g b A x (fun _ => Y) / b) (𝓝[>] 0) (𝓝 0)

/-- Mismatch bound for cumulative gain lemma. Potential profile F,
test profile P, initial target X versus low translates of core cut Y.
Leak bound when the high and low profiles overlap (after
transport by germ placement), sufficiently small duration. -/
structure Agree (A : W.C.Ob) (F P : Profile G) (X Y : W.G.Cut) (D : ℝ) : Prop where
  visible : W.Visible A X
  core : R.action.Core A Y
  nonneg : 0 ≤ D
  bound (g : R.rotation.Germ) (u : Z G) (b : ℝ) : 0 < P u → 0 < F (u * g.z) →
    0 < b → b < (u * g.z).R * (F (u * g.z) + P u) →
      R.leak g b A (fun _ => X) (fun n => R.action.tr A Y (Z.tau (-n))) ≤ b * D

/-- Lower bound on relaxed objective along a filter. -/
def Pays (W : Coh) (l : Filter ℝ) (A : W.C.Ob) (q : ℝ) (y : ℝ → W.G.Cut) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in l, ∃ Y, W.Reg A Y ∧ dist (y n) Y ≤ ε ∧ s ≤ W.deg A Y + q * len Y + ε

/-- Credit rule on subcuts of the cylinder sum for F, X: meeting with
a low translate of U preserves lower bounds on relaxed objective up to
loss comass(F)*L. -/
structure Gain (T : Kernel W G) (A : W.C.Ob) (F : Profile G) (X U : W.G.Cut)
    (L : ℝ) : Prop where
  core : R.action.Core (T.obj * A) U
  move (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) (y : ℝ → W.G.Cut)
    (hy : ∀ n, W.Visible (T.obj * A) (y n)) (hle : ∀ n, y n ≤ W.cyl T.obj A (T.ker F) X)
    (s : ℝ) (hs : Pays W u (T.obj * A) F.comass y s) :
      Pays W u (T.obj * A) F.comass
        (fun n => y n ⊓ R.action.tr (T.obj * A) U (Z.tau (-n))) (s - F.comass * L)

end Rotor

namespace Kernel

/-- Focus estimates, for normalized tapes. `M` a mask; full mask in
the unmasked case. -/
structure GoodFocus (T : Kernel W G) (F : Profile G) (z : Z G) (M : W.G.Cut) (ε : ℝ) : Prop where
  lsc : F.Lsc
  thin : F.ThinAt z ε
  mass_pos : 0 < F.mass
  mass_le : F.mass ≤ ε
  comass_pos : 0 < F.comass
  comass_le : F.comass ≤ ε * z.R
  comass_close : |F.comass - z.R * F.mass| ≤ ε * z.R * F.mass
  reg : W.Reg T.obj (T.ker F)
  mask : W.Reg T.obj M
  rank : len (M ⊓ T.ker F) = len M - F.mass
  cost : -W.deg T.obj M ≤ ε * z.R * F.mass
  objective : - (ε * z.R * F.mass) ≤
    W.deg T.obj (M ⊓ T.ker F) + F.comass * len (M ⊓ T.ker F)
  dev : (W.slope (W.cell T.obj (M ⊓ T.ker F) M)).dev (z.R * len M) ≤ ε * z.R * F.mass

end Kernel

end OAI.NumberTheory.BSD.RADCOM
