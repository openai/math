module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.ConstraintAdj
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall

/-!
# Two-stage launch-data splice

Interface implementing the two supported constraint repairs described
in "Two supported corrections of the constraints". A limiting global
vacuum slice is given, smooth outside a compact set, along with smooth
approximate data on the inner disk ("prototype") converging locally to
that slice. We return genuinely smooth vacuum data on the whole slice.
These converge in fixed low/exterior norms. Crucially, on a slightly
smaller disk they also approximate the prototypes in *arbitrarily high*
norms if the constraint violations are small enough in terms of the
corresponding high norms of the prototypes (polynomial loss).

Here the witness condition is local absence of nonzero solutions to
a classical adjoint equation (cf. the Killing condition via KID; see
`Constraint.Adj`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch

set_option autoImplicit false

@[expose] public section

open Filter Set Constraint PDE
open scoped ContDiff Matrix.Norms.Elementwise

def protoCore : Set (V 3) := {x | rad x < 0.1323}

def launchCore : Set (V 3) := {x | rad x ≤ 0.1307}

/-- A witness in a prescribed annulus inside `protoCore`. -/
def SpliceWitness (d : Data) : Prop :=
  ∃ U : Set (V 3), U.Nonempty ∧ IsOpen U ∧
    (∀ x ∈ U, 0.131 < rad x ∧ rad x < 0.132) ∧
    ∀ y, AdjKernel 0 d y U → EqOn y 0 U

/-- Local, not necessarily vacuum; used to make the high-order estimate uniform. -/
structure SplicePatch (w : Data) : Prop where
  cd : ContDiffOn ℝ 48 w protoCore
  valid : ∀ x ∈ protoCore, w.ValidAt x
  witness : SpliceWitness w

/-- Limiting global datum. No asymptotic assumption is needed here
apart from eventual smoothness: the far tail is kept unchanged. -/
structure SpliceDeck (K : ℕ) (d : Data) : Prop where
  cd : ContDiff ℝ (↑(K + 60 : ℕ)) d
  vac : ∀ x, d.VacAt x
  tail : ∀ x, 0.25 < rad x → ContDiffAt ℝ ∞ d x
  witness : SpliceWitness d

structure SpliceConditions (K : ℕ) (d : Data) (proto : ℕ → Data) : Prop
    extends SpliceDeck K d where
  smooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (proto n) protoCore
  valid : ∀ᶠ n in atTop, ∀ x ∈ protoCore, (proto n).ValidAt x
  tends : TendsCOn (↑(K + 60 : ℕ)) atTop proto d protoCore

structure Spliced (K : ℕ) (d : Data) (proto c : ℕ → Data) (R : ℕ → Rate) : Prop where
  tail : ∀ᶠ n in atTop, (c n).SmoothVac ∧ ∀ x : V 3, 1 ≤ rad x → c n x = d x
  tends : ∀ x, TendsCAt K atTop c d x
  estimate : ∀ᶠ n in atTop, ∀ (j : ℕ) (p b : ℝ), b ≤ p →
    CBall (j + 8) protoCore (proto n) p →
    CBall (j + 8) protoCore (Res 0 (proto n)) b →
    CBall j launchCore (c n - proto n) (R j p * b)

/-- Uniform version: polynomial rate at each order can be fixed using
*local* data ("patch"). The same rates then work whenever the limiting
global data are sufficiently close to the patch on the initial disk.
This works because the first constraint solver can be frozen at the
patch; the second solver keeps the launch disk unchanged.

For the basic version without extra patch/nearby condition see
`SpliceConditions.splice`. -/
class SpliceLaw : Prop where
  uniform {w : Data} (hw : SplicePatch w) :
    ∃ δ > 0, ∃ R : ℕ → Rate, ∀ {K d proto},
      SpliceConditions K d proto → CBall 9 protoCore (d - w) δ →
        ∃ c, Spliced K d proto c R

lemma isOpen_protoCore : IsOpen protoCore := isOpen_lt continuous_rad continuous_const

lemma launchCore_subset_protoCore : launchCore ⊆ protoCore := fun x hx =>
  (show rad x ≤ 0.1307 from hx).trans_lt (c := 0.1323) (by norm_num)

variable {K : ℕ} {d : Data} {proto : ℕ → Data}

lemma SpliceDeck.patch (hd : SpliceDeck K d) : SplicePatch d :=
  ⟨(hd.cd.of_le (by exact_mod_cast (show 48 ≤ K + 60 by omega))).contDiffOn,
   fun x _ => (hd.vac x).toValidAt, hd.witness⟩

theorem SpliceConditions.splice [SpliceLaw] (sp : SpliceConditions K d proto) :
    ∃ R c, Spliced K d proto c R := by
  obtain ⟨δ, hδ, R, h⟩ := SpliceLaw.uniform sp.patch
  exact ⟨R, h sp (by rw [sub_self]; exact CBall.zero.mono hδ.le)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch
