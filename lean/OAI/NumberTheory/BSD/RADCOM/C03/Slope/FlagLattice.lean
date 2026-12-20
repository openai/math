module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TransportFlag
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable (W : Coh) [W.Metric] {X : W.G.Ob}

/-- Rational finite flag. The generic fibre `X` of `A` is allowed
as an independent parameter to avoid casts (e.g. on products). -/
structure RFlag (A : W.C.Ob) (x : X.Flag) : Prop where
  bundle : W.Bundle A
  eta : W.η.ob A = X
  simple : Simple x
  reg (t : ℝ) : W.Reg A (x.atCut t)

variable {W}

/-- Integer and real scores are treated uniformly. For a flag x on A with
scores ≥ l this sums, over s ≥ l, the lattices given by the specialization
of the upper cut at s in the window [l,s]. -/
def Place.flagMod (v : W.Place) (A : W.C.Ob) (x : X.Flag) : W.C.Ob :=
  have : Nonempty W.C.Ob := ⟨A⟩
  Classical.epsilon fun B =>
    v.Lat A B ∧
    W.d B = W.d A + v.weight * len x ∧
    ∀ ⦃l s : ℝ⦄, anchor l ≤ x → l ≤ s →
      W.Below (v.latticeOf l s A (v.winSpec l s A (x.atCut s))) B

/-- API at one coherent category. -/
structure FlagLatticeAPI (W : Coh) [W.Metric] [W.Strict] : Prop where
  bound {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place)
    {l u : ℝ} (le : l ≤ u) (lo : anchor l ≤ x) (hi : x ≤ anchor u) :
    v.Bound l u A (v.flagMod A x)
  lattice {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) :
    v.Lat A (v.flagMod A x)
  d {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) :
    W.d (v.flagMod A x) = W.d A + v.weight * len x
  integral {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) (v : W.Place) {f} (hf : W.Integral A B f)
    (le : ∀ t, f.map (x.atCut t) ≤ y.atCut t) :
    W.Integral (v.flagMod A x) (v.flagMod B y) f
  mono {X : W.G.Ob} {A} {x y : X.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag A y) (v : W.Place) (le : x ≤ y) :
    W.Below (v.flagMod A x) (v.flagMod A y)
  rTensor {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) :
    W.RFlag (A * B) (X.tensorFlag Y x y)
  tensor {X Y : W.G.Ob} {A B} {x : X.Flag} {y : Y.Flag}
    (hx : W.RFlag A x) (hy : W.RFlag B y) (v : W.Place) :
    v.flagMod (A * B) (X.tensorFlag Y x y) = v.flagMod A x * v.flagMod B y
  rLine {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) {L} (hl : W.Line L) :
    W.RFlag (L * A) x
  line {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) {L} (hl : W.Line L) :
    v.flagMod (L * A) x = L * v.flagMod A x
  rDil {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) {t : ℝ} (ht : 0 ≤ t) :
    W.RFlag A (dil t x)
  rShift {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (t : ℝ) :
    W.RFlag A (shift x t)
  scoreShift {X : W.G.Ob} {A} {x : X.Flag} (h : W.RFlag A x) (v : W.Place) (t : ℝ) :
    v.flagMod A (shift x t) = v.shift t (v.flagMod A x)
  rInd {X : W.G.Ob} {A} (U : Set.Iic X.full) (h : W.Reg A (U : W.G.Cut))
    (e : W.η.ob A = X) : W.RFlag A (indic U)
  posInd {X : W.G.Ob} {A} (U : Set.Iic X.full) (h : W.Reg A (U : W.G.Cut))
    (e : W.η.ob A = X) (v : W.Place) {t : ℝ} (ht : 0 ≤ t) :
    v.flagMod A (dil t (indic U)) = v.shift t (v.modif t A (v.spec t A U))

class FlagLattice : Prop where
  api (W : Coh) [W.Metric] [W.Strict] : FlagLatticeAPI W

end OAI.NumberTheory.BSD.RADCOM.Coh
