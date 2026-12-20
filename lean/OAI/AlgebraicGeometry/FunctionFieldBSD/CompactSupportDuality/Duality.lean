module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Away
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Wild
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Trace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.UVSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.FrobSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.WildBr
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Versch
import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Construct
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.High

/-!
# Integral duality over the Laurent line

Here is the route in this directory. Everything uses ordinary étale
cohomology with compact support (relative to the two ends, on which we
use actual points, not inverse images). This is to play the role of
a chunk of flat duality in the arithmetic bridge.

The cap pairing (`Pair`) takes HC²(X) to characters of Y(global),
for dual abelian schemes. It's extension boundary followed by trace.
`Trace` constructs a calibrated such character on HC³(Gm): from
degree at the ends via geometric and Weil cohomology, normalizing
on cup operations. Calibration makes it rich at every prime ℓ
(including p): it detects the ℓ-torsion.

The goal `Theory` is that cap is onto with divisible kernel, and high
(≥3) HC vanishes for X. `Lock` reduces it to one step per prime:
the square of cap with multiplication by ℓ is weak cartesian; if cap onto,
ℓ is injective on high HC. `Away` gives such a step away from p using
only the top-degree case of finite lisse duality and AV scheme-theoretic
properties.

For p we compose steps of Frobenius and Verschiebung. Here's how we analyze
V on X, F on Y. `Steps` builds the two four-term Cartier sequences (or
pairs of short exact sequences) using universal vector extensions,
dlog, and pulse. Explicitly for X' Y' the Frobenius twists, L vector
columns, E the universal vector extension of X:

* X' → E → L (`pcLaw`); L → E → X
* Y → Y' → L (`uLaw`) → L (`cLaw`) split at the image K in L

All such diagrams are built from point operations on local rings,
via the generization-compatibility lemma (`Law`, `Gen`).

L has HC vanishing above degree one, and HC¹ dual to L(global) by dot product
followed by `signal`, a residue character (difference of constant terms
at the ends, then some nonzero character of the prime field). This
is defined via the Cartier four-term for Gm: double boundary then
trace. See `Residue` and `Column`. `Transpose` then places `cLaw` on HC
adjoint to global pc on the vector subgroup (AS operator).

Weak pullback needs, besides naturality:

1. The map from kernel to kernel (of vertical/F or V maps in the cap square)
   is onto.
   We exhibit classes as boundaries of HC¹(L) in V case, HC¹(K)
   in F case (where elements in HC¹(L) killed by `cLaw` come from
   HC¹(K)). Their cap evaluations are via the HC¹ residue pairing.
   Specifically:
   * In V case: evaluation at y in Y'(global) via u(y).
   * In F case: evaluation at image of x in E(global) via pc(x).

   These are two versions of the same calculation: `Grid` and `Loom`
   compare double boundaries with a sign (see `double_δ`). We rely
   on the pulse to fill in the diagram of short exact sequences,
   in `Weave`, `Shift`, `Whistle`, `Grids` (using local ring points and
   frame coordinates). The surjectivity claim then follows from
   duality on columns using global exactness; for the F case one also
   uses transposition. See `Wild`.

2. The map on cokernels is injective.
   This is immediate for V (already surjective on HC²). For F, if
   the image of y in HC²(Y') in HC²(K) is given by w in HC¹(L), and
   x in X'(global) killed by V is given by z in L(global), the cap
   evaluation at x on y is again the HC¹ residue pairing of w and z.
   See `Cotype`: this follows by a compatibility of Cartier four-term
   with the extension given by x, again using pulse. Thus a y pairing
   to zero with all such x has w annihilating the global AS kernel;
   by transposition w comes via `cLaw`, so y comes via F. Similarly,
   if the twisted cap is surjective, all classes in HC²(K) are
   accounted for already by HC²(Y'), giving injectivity of F on HC³.

The step is packaged in `Watch`; `watch_v`, `watch_f` put all this
together (also handling the remaining high injectivity via long
exact sequences). Here we use also the F step on X (by symmetry) and
compose with V, then do the all-primes assembly.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {B : Biext X Y} {tr : Trace p}

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

local notation "B'" => B.base c d

variable [DualTheory] [RigidTheory] [FVAdjunction] [PulseTheory]
  [Lift.UVExists] [RestrictedV] [Syn.Cartier] [QCEt] [Crystal.AS]


private lemma watch_both (h : Rich tr) (dual : DualPair X Y B.pic) :
    Watch tr B' B c.versch d.fr ∧ Watch tr B.flip (B').flip d.fr c.versch := by
  have := laurent_pid (ZMod p)
  obtain ⟨U⟩ := Lift.UVExists.nonempty dual.left
  obtain ⟨P⟩ := PulseTheory.exists_pulse B U dual p base_char
  obtain ⟨σ⟩ : Nonempty (SBend B' B c.versch d.fr) := by
    apply exists_bend (dual.left.of_cart c) dual.right
    rw [Biext.base_pic]
    exact FVAdjunction.versch dual.left dual.right dual.bi c d
  exact ⟨watch_v P h σ, watch_f P h σ (by rw [Biext.flip_pic]; exact dual.swap)⟩

private lemma test_char (h : Rich tr) (dual : DualPair X Y B.pic) :
    Test tr B p := by
  let a := X.cart (baseFr p)
  let b := Y.cart (baseFr p)
  have v := (watch_both a b h dual).1
  have f := (watch_both (B := B.flip) b a h (by rw [Biext.flip_pic]; exact dual.swap)).2
  rw [Biext.flip_base,Biext.flip_flip] at f
  have := dual.left.smooth
  have := dual.right.smooth
  have w := f.trans v
  rw [Cart.fr_comp_versch, Cart.fr_comp_versch,pow_one] at w
  exact w.test

variable [Elle.TopTheory] [Elle.TameTheory] [IsogenyTheory]
  [ExtensionCriteria] [RationalEt.{0}]

private lemma duality (h : Rich tr) : Duality tr := by
  intro X Y B dual fg
  have := Module.Finite.iff_addGroup_fg.mp fg
  have test (ℓ : ℕ) (hl : ℓ.Prime) : Test tr B ℓ := by
    have := Fact.mk hl
    by_cases eq : ℓ = p
    · subst ℓ; exact test_char h dual
    · exact Away.step eq h dual
  have split := Lock.assemble (fun ℓ hl => (test ℓ hl).1)
  refine ⟨fun i hi => ?_,cap tr B,split,cap_row tr B⟩
  exact vanish_torsion (compact_torsion X.pocket (by omega))
    (fun ℓ hl => (test ℓ hl).2 split.1 i hi)

public instance theory : Theory where
  dual p _ h := by
    obtain ⟨tr,c⟩ := trace_exists (wild_br p) h
    exact ⟨tr,c,duality c.rich⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
