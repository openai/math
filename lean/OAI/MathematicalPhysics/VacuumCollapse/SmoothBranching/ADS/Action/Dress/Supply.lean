module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolFit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIBuildK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIDispBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Dress.Recipe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra

/-!
# Supplying the dressed kit

This file assembles the dressed wave reduction (ADS xlocal.6–7).
The Hessian addition `R` is given by the action construction.
Neumann inversion dresses the regular term and gives a Schur complement
on the wave system. We normalize that system by a congruence and
incorporate just the needed error on a narrow cone; besides giving the
exact reduction this allows a drop of order on that error term.

Here we verify together:
* exact operator formulas and supports (using `Law`);
* sizes, orders, locality, symmetries and two-sided principal symbols
  (using `Tag`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Dress

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal helpers, with standing assumptions in this part.

set_option linter.unusedSectionVars false

noncomputable section

section
open scoped Extensions.Matrix
open RM Ultra Micro Matrix Filter
open scoped Matrix.Norms.Elementwise Topology FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped RM.Arrow

sb_fix_matrix

/-! ## Algebra -/

inductive Port
| W
| S

namespace Port

@[reducible] def idx : Port → Type
  | W => WaveIx
  | S => Ix.State

instance instFintype : (i : Port) → Fintype i.idx
  | W => inferInstanceAs (Fintype WaveIx)
  | S => inferInstanceAs (Fintype Ix.State)

instance instSwap : (i : Port) → Swap i.idx
  | W => inferInstanceAs (Swap WaveIx)
  | S => inferInstanceAs (Swap Ix.State)

instance instDecidableEq : (i : Port) → DecidableEq i.idx
  | W => inferInstanceAs (DecidableEq WaveIx)
  | S => inferInstanceAs (DecidableEq Ix.State)

def lane : Port → Lane
  | W => .F
  | S => .T

def flip : (i : Port) → Reflection → COp i.idx i.idx
  | W => reflectWave
  | S => reflectState

attribute [reducible] lane flip

end Port
open Port

abbrev Form (i j : Port) := COp i.idx j.idx
abbrev Art (i j : Port) := ASym i.idx j.idx

/-- An operator and completions for the two sides. -/
def Strand (i j : Port) := UIdx → Option Bool → Form i j

namespace Strand
variable {i j k : Port}

instance : AddCommGroup (Strand i j) :=
  inferInstanceAs (AddCommGroup (UIdx → Option Bool → Form i j))

def act (X : Strand i j) : Hy (Form i j) := fun [u : UIdx] => X u none
def side (X : Strand i j) : Hy (Bool → Form i j) := fun [u : UIdx] s => X u (some s)

def of (i j : Port) (X : Hy (Form i j)) (Y : Hy (Bool → Form i j)) :
    Strand i j :=
  fun u s => s.elim (@X u) (@Y u)

def fixed (i j : Port) (X : Hy (Form i j)) : Strand i j :=
  fun u _ => @X u

instance : One (Strand i i) := ⟨fixed i i 1⟩

def mul (Y : Strand j k) (X : Strand i j) : Strand i k :=
  fun u s => Y u s ⊚ X u s

def dag (X : Strand i j) : Strand j i :=
  fun u s => (X u s)†

end Strand

local infixl:70 " ⊚ₛ " => Strand.mul
local postfix:max "†ₛ" => Strand.dag

namespace Strand

variable {i j k : Port}
variable (Y Y' : Strand j k) (X X' : Strand i j)

lemma mul_one : X ⊚ₛ 1 = X := by
  funext u s; exact MatOp.mul_one _
lemma one_mul : 1 ⊚ₛ X = X := by
  funext u s; exact MatOp.one_mul _
lemma mul_zero : Y ⊚ₛ (0 : Strand i j) = 0 := by
  funext u s; exact MatOp.mul_zero _
lemma zero_mul : (0 : Strand j k) ⊚ₛ X = 0 := by
  funext u s; exact MatOp.zero_mul _
lemma dag_one : (1 : Strand i i)†ₛ = 1 := by
  funext u s; exact MatOp.dag_one
lemma mul_sub : Y ⊚ₛ (X - X') = Y ⊚ₛ X - Y ⊚ₛ X' := by
  funext u s; exact MatOp.mul_sub _ _ _
lemma sub_mul : (Y - Y') ⊚ₛ X = Y ⊚ₛ X - Y' ⊚ₛ X := by
  funext u s; exact MatOp.sub_mul _ _ _
lemma dag_sub : (X - X')†ₛ = X†ₛ - X'†ₛ := by
  funext u s; exact MatOp.dag_sub _ _

end Strand

section
variable {I J K : Type}

def paint [Fintype J] (b : ASym J K) (a : ASym I J) : ASym I K :=
  fun q e ζ => b q e ζ * a q e ζ

def turn (a : ASym I J) : ASym J I :=
  fun q e ζ => (a q e ζ)ᴴ

def Empty (a : ASym I J) : ASym I J :=
  fun q _ ζ => a q 1 ζ

def Same (a b : ASym I J) : Prop :=
  ∀ᶠ e in 𝓝 (1 : Mat 4 4), ∀ q ζ, ζ ≠ 0 → a q e ζ = b q e ζ

end

local infixl:70 " ⊚ₚ " => paint
local postfix:max "†ₚ" => turn

section Calculus

variable {i j k : Port}

section
variable {I J K : Type} [Fintype J] (b b' : ASym J K) (a a' : ASym I J)

lemma paint_one [DecidableEq J] : b ⊚ₚ 1 = b := by
  funext q e ζ; exact Matrix.mul_one _
lemma one_paint [DecidableEq J] : 1 ⊚ₚ a = a := by
  funext q e ζ; exact Matrix.one_mul _
lemma paint_zero : b ⊚ₚ (0 : ASym I J) = 0 := by
  funext q e ζ; exact Matrix.mul_zero _
lemma zero_paint : (0 : ASym J K) ⊚ₚ a = 0 := by
  funext q e ζ; exact Matrix.zero_mul _
lemma paint_sub : b ⊚ₚ (a - a') = b ⊚ₚ a - b ⊚ₚ a' := by
  funext q e ζ; exact Matrix.mul_sub _ _ _
lemma sub_paint : (b - b') ⊚ₚ a = b ⊚ₚ a - b' ⊚ₚ a := by
  funext q e ζ; exact Matrix.sub_mul _ _ _

omit [Fintype J] in
lemma turn_sub : (a - a')†ₚ = a†ₚ - a'†ₚ := by
  funext q e ζ; exact Matrix.conjTranspose_sub _ _
omit [Fintype J] in
lemma turn_one [DecidableEq J] : (1 : ASym J J)†ₚ = 1 := by
  funext q e ζ; exact Matrix.conjTranspose_one
omit [Fintype J] in
lemma turn_zero : (0 : ASym I J)†ₚ = 0 := by
  funext q e ζ; exact Matrix.conjTranspose_zero
end

variable [Request] [Design] [Scene] [Stage] [LiftAPI]
  [BaseAPI] [RoughAPI] [SeamAPI] [SymbolAPI] [GalaxyAPI] [MirrorOK]

abbrev venue (i : Port) : Venue :=
  ⟨CIdx × i.idx, i.lane.dom, Lane.dom.testDom _⟩

abbrev SetUp (i j : Port) (X : Hy (Form i j)) :=
  Ready (venue i).dom (venue j).dom X

lemma flip_dag (i : Port) (r : Reflection) : (i.flip r)† = i.flip r := by
  cases i
  · exact MirrorOK.wave.dag r
  · exact MirrorOK.state.dag r

lemma flip_set (i : Port) (r : Reflection) : SetUp i i (i.flip r) := by
  cases i
  · exact (MirrorOK.wave.shift r .F).ready
  · have h := MirrorOK.state
    have g := Ready.of_mmaps (.of_forall (h.mbd r).maps)
    exact ⟨Conorm.testDom, Conorm.testDom, h.conorm r, fun {y} hy =>
      Conorm.congr (h.conorm r hy) (.of_forall (congrArg (fun x : Form .S .S => x y) (flip_dag .S r).symm)),
      fun hx hy => g.law (Conorm.l2 hx) (Conorm.l2 hy)⟩

/-! ## Symmetries -/

structure Facet (i j : Port) (X : Hy (Form i j)) : Prop where
  bar : Ev (cbarMat X = X)
  reflect (r : Reflection) : Ev (X ⊚ i.flip r = j.flip r ⊚ X)

namespace Facet
variable {X X' : Hy (Form i j)} {Y : Hy (Form j k)}

lemma congr (h : Facet i j X) (he : Ev (X = X')) : Facet i j X' := by
  constructor
  · filter_upwards [he, h.bar] with _ e g
    rw [← e, g]
  · intro r; filter_upwards [he, h.reflect r] with _ e g
    rw [← e, g]

lemma zero : Facet i j 0 where
  bar := .of_forall (map_zero _)
  reflect _ := .of_forall (by intro; rw [MatOp.zero_mul, MatOp.mul_zero])

lemma one : Facet i i 1 where
  bar := .of_forall cbarMat_one
  reflect _ := .of_forall (by intro; rw [MatOp.one_mul, MatOp.mul_one])

lemma add (h : Facet i j X) (g : Facet i j X') : Facet i j (X + X') where
  bar := by
    filter_upwards [h.bar, g.bar] with _ a b
    rw [map_add, a, b]
  reflect r := by
    filter_upwards [h.reflect r, g.reflect r] with _ a b
    rw [MatOp.add_mul, MatOp.mul_add, a, b]

lemma neg (h : Facet i j X) : Facet i j (-X) where
  bar := by
    filter_upwards [h.bar] with _ a
    rw [map_neg, a]
  reflect r := by
    filter_upwards [h.reflect r] with _ a
    rw [MatOp.neg_mul, MatOp.mul_neg, a]

lemma sub (h : Facet i j X) (g : Facet i j X') : Facet i j (X - X') :=
  h.add g.neg

lemma dag (h : Facet i j X) : Facet j i X† where
  bar := by
    filter_upwards [h.bar] with _ a
    rw [← dag_cbarMat, a]
  reflect r := by
    filter_upwards [h.reflect r] with _ a
    simpa only [MatOp.dag_mul, flip_dag] using congrArg MatOp.dag a.symm

lemma mul (g : Facet j k Y) (h : Facet i j X) (ry : SetUp j k Y) (rx : SetUp i j X) :
    Facet i k (Y ⊚ X) where
  bar := by
    filter_upwards [g.bar, h.bar, ry.compOK rx (fun _ => Lane.dom.l2)] with _ b a c
    rw [cbarMat_mul c, b, a]
  reflect r := by
    filter_upwards [ry.mul_assoc rx (flip_set _ r), ry.mul_assoc (flip_set _ r) rx,
      (flip_set _ r).mul_assoc ry rx, g.reflect r, h.reflect r] with _ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, ← h₂, h₄, h₃]

lemma inv {A B : Hy (Form i i)} (g : Facet i i A) (l : Ev (B ⊚ A = 1))
    (r : Ev (A ⊚ B = 1)) (a : SetUp i i A) (b : SetUp i i B)
    (c : SetUp i i (cbarMat B)) : Facet i i B where
  bar := by
    filter_upwards [l, r, g.bar, a.compOK b (fun _ => Lane.dom.l2),
      b.mul_assoc a c] with _ L R P Q T
    have h := cbarMat_mul Q
    rw [R, cbarMat_one, P] at h
    rwa [L, MatOp.one_mul, ← h, MatOp.mul_one] at T
  reflect s := by
    have f := flip_set i s
    filter_upwards [l, r, g.reflect s, f.mul_assoc a b, a.mul_assoc f b,
      b.mul_assoc a (f.mul b)] with _ L R H I J K
    symm
    rwa [L, MatOp.one_mul, ← J, H, I, R, MatOp.mul_one] at K
end Facet

/-! ## Tags -/

/-- Operator structure besides symmetries. Here we leave lanes
variable (e.g., for cone sandwiches). -/
structure Paint (A : Hy ℝ) (m : ℝ) (l r : Lane)
    (X : Strand i j) (a : Art i j) : Prop
    extends Glazed .base A m l r 2 X.act X.side (splitSym a) where
  deep : Deep X.act
  bounded : A ≲[.base] 1

/-- Adding symmetries. -/
structure Tag (A : Hy ℝ) (m : ℝ) (X : Strand i j) (a : Art i j) : Prop
    extends Paint A m i.lane j.lane X a, Facet i j X.act

variable {A B : Hy ℝ} {m n : ℝ} {X X' : Strand i j} {a a' : Art i j}
  {Y : Strand j k} {b : Art j k}

lemma tiny : kitSize ≺[.base] 1 := Budget.strict_base.mpr kitSize_small
lemma boundedKit : kitSize ≲[.base] 1 := tiny.bound

lemma Same.ev {I J : Type} {a b : ASym I J}
    (h : Same a b) (s : Bool) :
    Ev (∀ q ζ, 1 < ‖ζ‖ → splitSym a s q ζ = splitSym b s q ζ) := by
  filter_upwards [lift_ev h] with _ g
  exact fun q ζ hζ => g s q q.2 ζ (norm_pos_iff.mp (zero_lt_one.trans hζ))

namespace Paint
variable {l r t : Lane}

lemma relabel (h : Paint A m l r X a) (e : Same a a') : Paint A m l r X a' :=
  ⟨⟨h.toSewn, fun s => (h.principal s).congr (.of_forall rfl) (e.ev s)⟩, h.deep, h.bounded⟩

lemma add (h : Paint A m l r X a) (g : Paint A m l r X' a') :
    Paint A m l r (X + X') (a + a') :=
  ⟨⟨h.toSewn.add g.toSewn, fun s => (h.principal s).add (g.principal s)⟩,
    h.deep.add g.deep, h.bounded⟩

lemma rough_coarse (h : Paint A m l r X a) : Rough coarse 1 m l r X.act :=
  (h.rough.mono h.bounded).mono_budget (Budget.base_le _)

lemma mul (g : Paint A m r t Y b) (h : Paint B n l r X a) :
    Paint (A * B) (m + n) l t (Y ⊚ₛ X) (b ⊚ₚ a) :=
  ⟨⟨g.toSewn.mul h.toSewn, fun s => (g.principal s).mul (h.principal s)⟩,
    g.deep.mul h.deep g.rough_coarse h.rough_coarse, by
      simpa only [mul_one] using g.bounded.mul h.bounded⟩
end Paint

namespace Tag

lemma setUp (h : Tag A m X a) : SetUp i j X.act := h.rough.ready

lemma zero (h : A ≲[.base] 1) : Tag A m (0 : Strand i j) 0 :=
  ⟨⟨⟨.zero, fun _ => .zero⟩, .zero, h⟩, .zero⟩

lemma one : Tag 1 0 (1 : Strand i i) 1 :=
  ⟨⟨⟨.one, fun _ => .one⟩, .one, .refl _⟩, .one⟩

lemma relabel (h : Tag A m X a) (e : Same a a') : Tag A m X a' :=
  ⟨h.toPaint.relabel e, h.toFacet⟩

lemma congr (h : Tag A m X a) (e : Ev (X.act = X'.act)) (g : Ev (X.side = X'.side)) :
    Tag A m X' a :=
  ⟨⟨⟨h.toSewn.congr e g, fun s =>
      (h.principal s).congr (g.mono fun p => congrFun p s) (.of_forall (fun _ _ _ => rfl))⟩,
    h.deep.congr e, h.bounded⟩, h.toFacet.congr e⟩

lemma large (h : Tag A m X a) : Tag 1 m X a :=
  ⟨⟨⟨h.toSewn.mono h.bounded, fun s => (h.principal s).adjust h.bounded le_rfl⟩,
    h.deep, .refl _⟩, h.toFacet⟩

lemma order (h : Tag A m X a) (e : m = n) : Tag A n X a := e ▸ h

lemma add (h : Tag A m X a) (g : Tag A m X' a') : Tag A m (X + X') (a + a') :=
  ⟨h.toPaint.add g.toPaint, h.toFacet.add g.toFacet⟩

lemma neg (h : Tag A m X a) : Tag A m (-X) (-a) :=
  ⟨⟨⟨h.toSewn.neg, fun s => (h.principal s).neg⟩, h.deep.neg, h.bounded⟩, h.toFacet.neg⟩

lemma sub (h : Tag A m X a) (g : Tag A m X' a') : Tag A m (X - X') (a - a') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add g.neg

lemma dag (h : Tag A m X a) : Tag A m X†ₛ a†ₚ :=
  ⟨⟨⟨h.toSewn.dag, fun s => (h.principal s).dag⟩,
    h.deep.dag (h.rough.shift.omb (le_refl (0 + m))).maps, h.bounded⟩, h.toFacet.dag⟩

lemma mul (g : Tag A m Y b) (h : Tag B n X a) :
    Tag (A * B) (m + n) (Y ⊚ₛ X) (b ⊚ₚ a) :=
  ⟨g.toPaint.mul h.toPaint, g.toFacet.mul h.toFacet g.setUp h.setUp⟩

lemma left (g : Tag A m Y b) (h : Tag B n X a) :
    Tag A (m + n) (Y ⊚ₛ X) (b ⊚ₚ a) := by
  simpa only [mul_one] using g.mul h.large

lemma right (g : Tag A m Y b) (h : Tag B n X a) :
    Tag B (m + n) (Y ⊚ₛ X) (b ⊚ₚ a) := by
  simpa only [one_mul] using g.large.mul h

end Tag

/-! ## Changes -/

/-- Passing also estimates of changes through the calculation. -/
structure Flux (m : ℝ) (X X₀ : Strand i j) (a a₀ : Art i j) : Prop where
  here : Tag 1 m X a
  base : Tag 1 m X₀ a₀
  diff : Tag kitSize m (X - X₀) (a - a₀)

lemma Tag.fixed (h : Tag 1 m X a) : Flux m X X a a := by
  refine ⟨h, h, ?_⟩
  rw [sub_self, sub_self]
  exact .zero boundedKit

lemma Tag.small (h : Tag kitSize m X a) : Flux m X 0 a 0 := by
  refine ⟨h.large, .zero (.refl _), ?_⟩
  rwa [sub_zero, sub_zero]

namespace Same
variable {I J : Type} {a a' b b' : ASym I J}

lemma refl (a : ASym I J) : Same a a :=
  .of_forall (fun _ _ _ _ => rfl)

lemma sub (h : Same a a') (g : Same b b') : Same (a - b) (a' - b') :=
  (Eventually.and h g).mono fun _ ⟨p, q⟩ _ _ r =>
    congrArg₂ (· - ·) (p _ _ r) (q _ _ r)
end Same

namespace Flux
variable {X₀ X₀' : Strand i j} {a₀ a₀' : Art i j}
  {Y₀ : Strand j k} {b₀ : Art j k}

lemma one : Flux 0 (1 : Strand i i) 1 1 1 := Tag.one.fixed

lemma small (h : Flux m X 0 a 0) : Tag kitSize m X a := by
  simpa only [sub_zero] using h.diff

lemma relabel (h : Flux m X X₀ a a₀) (p : Same a a') (q : Same a₀ a₀') :
    Flux m X X₀ a' a₀' :=
  ⟨h.here.relabel p, h.base.relabel q, h.diff.relabel (p.sub q)⟩

lemma label (h : Flux m X X₀ a a₀) (p : Same a a') : Flux m X X₀ a' a₀ :=
  h.relabel p (.refl _)

lemma order (h : Flux m X X₀ a a₀) (e : m = n) : Flux n X X₀ a a₀ := e ▸ h

lemma add (h : Flux m X X₀ a a₀) (g : Flux m X' X₀' a' a₀') :
    Flux m (X + X') (X₀ + X₀') (a + a') (a₀ + a₀') := by
  refine ⟨h.here.add g.here, h.base.add g.base, ?_⟩
  rw [add_sub_add_comm, add_sub_add_comm a]
  exact h.diff.add g.diff

lemma sub (h : Flux m X X₀ a a₀) (g : Flux m X' X₀' a' a₀') :
    Flux m (X - X') (X₀ - X₀') (a - a') (a₀ - a₀') := by
  refine ⟨h.here.sub g.here, h.base.sub g.base, ?_⟩
  rw [sub_sub_sub_comm, sub_sub_sub_comm a]
  exact h.diff.sub g.diff

lemma dag (h : Flux m X X₀ a a₀) : Flux m X†ₛ X₀†ₛ a†ₚ a₀†ₚ := by
  refine ⟨h.here.dag, h.base.dag, ?_⟩
  rw [← Strand.dag_sub, ← turn_sub]
  exact h.diff.dag

lemma mul (g : Flux m Y Y₀ b b₀) (h : Flux n X X₀ a a₀) :
    Flux (m + n) (Y ⊚ₛ X) (Y₀ ⊚ₛ X₀) (b ⊚ₚ a) (b₀ ⊚ₚ a₀) := by
  refine ⟨g.here.left h.here, g.base.left h.base, ?_⟩
  have w := (g.diff.left h.here).add (g.base.right h.diff)
  rwa [Strand.sub_mul, Strand.mul_sub, sub_paint, paint_sub,
    sub_add_sub_cancel, sub_add_sub_cancel] at w
end Flux

/-! ## Inversion -/

lemma little {I J : Type} {w : Hy (Wt I)} {z : Hy (Wt J)} {T : Hy (MatOp I J)}
    (h : OMB .base w z T kitSize) : RMB Budget.base.Little w z T 1 :=
  let ⟨c, f, g⟩ := h
  ⟨c, f, Or.inr fun e => tiny (e.trans g)⟩

private lemma principal_inv {I : Type} [Fintype I] [DecidableEq I]
    {X Y : Hy (COp I I)} {a f : Hy (FSym I I)}
    (h : Principal .base 1 0 X a)
    (g : Smooth .base 1 0 Y)
    (l : Ev (Y ⊚ X = 1))
    (hf : Symbol .base 1 0 f)
    (hr : Ev (∀ q ζ, 1 < ‖ζ‖ → a q ζ * f q ζ = 1)) :
    Principal .base 1 0 Y f := by
  -- Write Y as Y − (Y X) Z + Z, with Z the quantization.
  have hy := g.principal_extract
  have hz := hf.principal_leftOp
  have h₀ := (hy.mul h).mul hz
  simp only [mul_one, add_zero] at h₀
  refine ((hy.sub h₀).add hz).congr ?_ ?_
  · filter_upwards [l] with _ e
    rw [e, MatOp.one_mul, sub_add_cancel]
  · filter_upwards [hr] with _ e q ζ hζ
    simp only [Pi.add_apply, Pi.sub_apply, mul_assoc, e q ζ hζ, mul_one, sub_self, zero_add]

def dress (X : Strand i i) : Strand i i :=
  fun u s => MatOp.neumann (-X u s)

private lemma invs {I : Type} [Fintype I] {l} {T : Hy (COp I I)}
    (h : Shift .base kitSize 0 l l T) :
    Ev ((-T).neumann ⊚ (1 + T) = 1) ∧
    Ev ((1 + T) ⊚ (-T).neumann = 1) := by
  simpa only [sub_neg_eq_add] using And.intro (h.neg.neumann_mul tiny) (h.neg.mul_neumann tiny)

namespace Tag
variable {X : Strand i i} {a f : Art i i}

lemma inv_left (h : Tag kitSize 0 X a) :
    Ev ((dress X).act ⊚ (1 + X.act) = 1) :=
  (invs h.rough.shift).1

lemma inv_right (h : Tag kitSize 0 X a) :
    Ev ((1 + X.act) ⊚ (dress X).act = 1) :=
  (invs h.rough.shift).2

lemma dressed (h : Tag kitSize 0 X a) (hf : CompactSym 0 f)
    (hr : Same ((1 + a) ⊚ₚ f) 1) : Tag 1 0 (dress X) f := by
  have p := (Tag.one.add h.large)
  have w : Sewn .base 1 0 i.lane i.lane 2 (dress X).act (dress X).side :=
    h.neg.toSewn.neumann tiny
  exact ⟨⟨⟨w, fun s => principal_inv (p.principal s) (w.smooth s)
    (invs (h.smooth s).shift).1 (LiftAPI.splitSymbol hf s) (hr.ev s)⟩,
    h.neg.deep.neumann (little h.rough.shift.neg.l2).half, .refl _⟩,
    p.toFacet.inv h.inv_left h.inv_right p.setUp w.rough.ready w.cbar.rough.ready⟩

private lemma of_inv {I : Type} {x y : MatOp I I} (e : (1 + x) ⊚ y = 1) :
    -(x ⊚ y) = y - 1 := by
  rw [MatOp.add_mul, MatOp.one_mul] at e
  rw [← e, ← sub_sub, sub_self, zero_sub]

lemma dressing (h : Tag kitSize 0 X a) (hf : CompactSym 0 f)
    (hr : Same ((1 + a) ⊚ₚ f) 1) : Flux 0 (dress X) 1 f 1 := by
  have g := h.dressed hf hr
  refine ⟨g, Tag.one, ((((h.left g).neg.order (zero_add 0)).relabel ?_).congr
    (h.inv_right.mono fun e => of_inv e) ?_)⟩
  · filter_upwards [hr] with e r q ζ hζ
    have eq : (1 + a q e ζ) * f q e ζ = 1 := r q ζ hζ
    rw [add_mul, one_mul] at eq
    change -(a q e ζ * f q e ζ) = f q e ζ - 1
    rw [← eq, ← sub_sub, sub_self, zero_sub]
  · filter_upwards [(invs (h.smooth true).shift).2, (invs (h.smooth false).shift).2]
      with _ e g
    funext s
    cases s
    · exact of_inv g
    · exact of_inv e

end Tag

end Calculus

section WaveInputs
open scoped FilterAll

/-! ## Wave multipliers -/

section

abbrev Op := COp WaveIx WaveIx

variable [Period] [JointAPI]

lemma dag_wave : waveOp† = waveOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => map_natCast ..

lemma comm_wave : waveOp ⊚ projectTT = projectTT ⊚ waveOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _

lemma bar_wave : cbarMat waveOp = waveOp := by
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => map_natCast ..

lemma dag_d : opD† = opD := by
  rw [opD]
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => Complex.conj_ofReal _

lemma comm_d : opD ⊚ projectTT = projectTT ⊚ opD := by
  rw [opD]
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _

lemma bar_d : cbarMat opD = opD := by
  rw [opD]
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => by
    simp only [freeDisp, Sense.val_neg, tau_neg, abs_neg, neg_mul_neg, Complex.conj_ofReal]

lemma d_cone : opD ⊚ coneCut 0.8 = (senseTau - waveOp) ⊚ coneCut 0.8 := by
  rw [opD]
  joint_norm
  apply cjoint_congr
  intro s l m k _
  split
  · rename_i h
    rw [freeDisp_cone (le_trans h (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg _)))]
    push_cast
    rfl
  · rw [mul_zero, mul_zero]

/-- Hard cutoffs. We'll use each case for support. -/
def support (tt : Bool) (a : ℝ) : Op := if tt then projectTT else coneCut a

lemma n_dag (tt a) : (support tt a)† = support tt a := by
  unfold support
  split
  · exact dag_projectTT
  · exact dag_coneCut _

lemma n_sq (tt) {a b} (hab : a ≤ b) :
    support tt b ⊚ support tt a = support tt a := by
  unfold support
  split
  · exact projectTT_sq
  · exact coneCut_mul_coneCut hab

lemma n_col (tt a) : (support tt a).ColFin := by
  unfold support
  split
  · exact colFin_projectTT
  · exact colFin_coneCut _

lemma n_row (tt a) : (support tt a).RowFin := by
  rw [← n_dag]
  exact (n_col _ _).dag

lemma n_d (tt) :
    support tt 0.02 ⊚ (opD ⊚ support tt 0.01) = opD ⊚ support tt 0.01 := by
  have h : opD ⊚ support tt 0.01 = support tt 0.01 ⊚ opD := by
    unfold support
    split
    · exact comm_d
    · rw [opD]; joint_norm; exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _
  rw [h, ← (n_row _ _).mul_assoc, n_sq _ (by norm_num)]

def screen (a b : ℝ) : Op := projectTT ⊚ coneBump a b

lemma screen_dag (a b) : (screen a b)† = screen a b := by
  rw [screen, MatOp.dag_mul, dag_projectTT, dag_coneBump, coneBump]
  joint_norm
  exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _

lemma screen_left (tt) {a b} (hab : a < b) (hb : b ≤ 0.01) :
    support tt 0.01 ⊚ screen a b = screen a b := by
  unfold screen support
  split
  · rw [← rowFin_projectTT.mul_assoc, projectTT_sq]
  · have comm : coneCut 0.01 ⊚ projectTT = projectTT ⊚ coneCut 0.01 := by
      joint_norm; exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _
    rw [← (rowFin_coneCut _).mul_assoc, comm, rowFin_projectTT.mul_assoc,
      ← coneBump_outer hab, ← (rowFin_coneCut _).mul_assoc, coneCut_mul_coneCut hb]

lemma screen_right (tt) {a b} (hab : a < b) (hb : b ≤ 0.01) :
    screen a b ⊚ support tt 0.01 = screen a b := by
  simpa only [MatOp.dag_mul, n_dag, screen_dag] using
    congrArg MatOp.dag (screen_left tt hab hb)

lemma screen_inner {I : Type} {a b} (hab : a < b) {X : COp WaveIx I}
    (h : X ⊚ projectTT = X) (g : X ⊚ coneCut a = X) :
    X ⊚ screen a b = X := by
  have e : coneCut a ⊚ coneBump a b = coneCut a := by
    simpa only [MatOp.dag_mul, dag_coneCut, dag_coneBump] using
      congrArg MatOp.dag (coneBump_inner hab)
  rw [screen, ← (colFin_coneBump _ _).mul_assoc, h, ← g, (colFin_coneBump _ _).mul_assoc, e]

end

variable [Request] [Design] [Scene] [Stage] [LiftAPI]
  [BaseAPI] [RoughAPI] [SeamAPI] [SymbolAPI] [GalaxyAPI] [MirrorOK]
  [ConeAPI] [ConeDeep] [JointAPI] [DispersionAPI]
  [KitSym] [KitFit] [KitFitOK]
  [Harness.Chosen] [Harness.Steer] [Harness.Symmetrizer]
open Harness

lemma ready_hard (tt : Bool) (a : ℝ) : SetUp .W .W (support tt a) := by
  refine Shift.ready (m := 0) (A := 1) (b := .base) ⟨fun s => ?_⟩
  rw [add_zero]
  unfold support
  cases tt
  · exact .of_mbd (.of_forall (mbd_coneCut_full ..))
  · exact .of_mbd (.of_forall (mbd_projectTT_full ..))

abbrev WW := Strand .W .W

def d : WW := Strand.fixed .W .W opD
def scr (a b : ℝ) : WW := Strand.fixed .W .W (screen a b)
def ss (a b : ℝ) : Art .W .W := fun _ _ => ttConeDiag a b

lemma empty_pi : Empty symPi = (fun _ _ => freeDiag) := by
  funext q e ζ
  simp only [Empty, symPi, transpose_one, one_mul, mul_one, dPi_eta, freeDiag]

lemma tag_d : Tag 1 1 d (Empty symPi) := by
  rw [empty_pi]
  exact ⟨⟨⟨.smooth_ff principal_opD.smooth, fun _ => principal_opD⟩,
    deep_opD, .refl _⟩,
    ⟨.of_forall bar_d, fun r => .of_forall (reflectWave_mul_csp r _).symm⟩⟩

lemma scr_paint {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (l r : Lane) :
    Paint 1 0 l r (scr a b) (ss a b) := by
  have p := principal_ttCone ha hab hb
  exact ⟨⟨.same (rough_ttCone ha hab hb l r) p.smooth, fun _ => p⟩,
    deep_ttCone ha hab hb, .refl _⟩

lemma facet_cone (a b : ℝ) : Facet .W .W (coneBump a b) :=
  ⟨.of_forall (cbarMat_coneBump ..), fun r =>
    .of_forall (reflectWave_mul_coneBump a b r).symm⟩

lemma tag_scr {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Tag 1 0 (scr a b) (ss a b) := by
  have f : Facet .W .W projectTT :=
    ⟨.of_forall cbarMat_projectTT, fun r => .of_forall (reflectWave_mul_projectTT r).symm⟩
  exact ⟨scr_paint ha hab hb ..,
    f.mul (facet_cone a b) (ready_hard true 1) (rough_cone ha hab hb .F .F).ready⟩

/-! ## Wide shift -/

lemma facet_wide : Facet .W .W (wide Chosen.h) := by
  have h : Facet .W .W Chosen.h :=
    ⟨Steer.tension.regular.mono (fun p => p.bar),
      fun r => Steer.tension.regular.mono (fun p => p.reflect r)⟩
  have g : Facet .W .W waveOp :=
    ⟨.of_forall bar_wave, fun r => .of_forall (reflectWave_mul_csp r _).symm⟩
  have f := facet_cone 0.82 0.91
  have x : SetUp .W .W (coneBump 0.82 0.91) := by
    exact (rough_cone (a := 0.82) (b := 0.91) (by norm_num) (by norm_num) (by norm_num) .F .F).ready
  have y := Steer.tension.sub.ready
  exact f.mul ((h.sub g).mul f y x) x (y.mul x)

lemma dag_wide : Ev ((wide Chosen.h)† = wide Chosen.h) := by
  filter_upwards [Steer.tension.regular] with _ p
  rw [wide, wideCut, MatOp.dag_mul, MatOp.dag_mul, MatOp.dag_sub,
    p.dag, dag_wave, dag_coneBump, (rowFin_coneBump _ _).mul_assoc]

lemma comm_wide : Ev (wide Chosen.h ⊚ projectTT = projectTT ⊚ wide Chosen.h) := by
  filter_upwards [Steer.tension.regular] with _ p
  have c : coneBump 0.82 0.91 ⊚ projectTT = projectTT ⊚ coneBump 0.82 0.91 := by
    rw [coneBump]
    joint_norm
    exact cjoint_congr fun _ _ _ _ _ => mul_comm _ _
  have u : (Chosen.h - waveOp) ⊚ projectTT = projectTT ⊚ (Chosen.h - waveOp) := by
    rw [MatOp.sub_mul, p.tt, comm_wave, MatOp.mul_sub]
  rw [wide, wideCut, colFin_projectTT.mul_assoc, colFin_projectTT.mul_assoc, c,
    ← (colFin_coneBump _ _).mul_assoc, u, rowFin_projectTT.mul_assoc,
    ← (rowFin_coneBump _ _).mul_assoc, c, rowFin_projectTT.mul_assoc]

lemma support_wide (tt : Bool) :
    Ev (support tt 0.02 ⊚ (wide Chosen.h ⊚ support tt 0.01) =
      wide Chosen.h ⊚ support tt 0.01) := by
  filter_upwards [comm_wide, Steer.tension.wide_narrow] with _ c p
  unfold support
  split
  · rw [c, ← rowFin_projectTT.mul_assoc, projectTT_sq]
  · apply p.widen <;> norm_num

/-! ## Quantizing C

Use left quantization for the negative-side completion.
Correct for the positive side; the symbol difference contains
a wall power, so we can multiply by that power restricted
to the positive side. This first gives temporal-lane estimates;
sandwich with the cone screen to get the full-lane estimates.
-/

private abbrev WaveSym := FSym WaveIx WaveIx

private lemma deep_left {a : Hy WaveSym} (h : Symbol .base kitSize 0 a) : Deep (leftOp a) :=
  .range fun i j d => filter_all _ =>
    (¡(h.leftOp_range)) i j (¡(d.large 8)).le

private def splitWall (s : Bool) : Hy Op :=
  if s then wallOp ^ 2 else 0

private lemma wall_true : Principal .base 1 0 (splitWall true)
    (fun q _ => (ESU.z q)^2 • (1 : Matrix WaveIx WaveIx ℂ)) := by
  have p : Principal .base 1 0 (wallOp (I := WaveIx))
      (fun q _ => (ESU.z q : ℂ) • 1) :=
    coeff_z.ofReal.principal_scalarOp
  have g := p.mul p
  simp only [mul_one, add_zero] at g
  apply g.congr
  · exact .of_forall (MatOp.pow_two _).symm
  · apply Ev.of_forall
    intro _ q _ _
    rw [smul_mul_assoc, one_mul, smul_smul, ← Complex.coe_smul, Complex.ofReal_pow, sq]

lemma c_uncut : ∃ X : WW, Paint kitSize 0 .T .T X fitC := by
  obtain ⟨b, hb, e⟩ := LiftAPI.wallFactor KitFitOK.c
  let a : Hy WaveSym := subSym fitC false
  have ha := LiftAPI.subSymbol KitFitOK.c false
  have p₀ : Principal .base kitSize 0 (leftOp a) (splitSym fitC false) := by
    refine ha.principal_leftOp.congr (.of_forall rfl) (.of_forall ?_)
    intro _ q ζ hζ
    rw [subSym, Pi.sub_apply, Pi.sub_apply, emptySym,
      KitFitOK.c_one _ (norm_pos_iff.mp (zero_lt_one.trans hζ)), sub_zero]
  have sb : Sewn .base kitSize 0 .T .T 2 (leftOp b) (fun _ => leftOp b) :=
    .smooth_tt hb.principal_leftOp.smooth le_rfl
  have sw : Sewn .base 1 0 .T .T 2 (sidePower true 2) (fun s => splitWall s) :=
    .sidePower true 2
  have dw : Deep (sidePower (I := WaveIx) true 2) := by
    simp only [sidePower_eq]
    exact deep_scalarOp (.of_forall (memLp_sidePowerFn ..))
  let X : WW := Strand.of .W .W (leftOp a + sidePower true 2 ⊚ leftOp b)
    (fun s => leftOp a + splitWall s ⊚ leftOp b)
  have m := sw.mul sb
  simp only [one_mul, add_zero] at m
  refine ⟨X, ⟨⟨(.add (.smooth_tt p₀.smooth le_rfl) m), ?_⟩,
    (deep_left ha).add (dw.mul (deep_left hb)
      (sw.rough.mono_budget (Budget.base_le _))
      ((sb.rough.mono boundedKit).mono_budget (Budget.base_le _))), boundedKit⟩⟩
  intro s
  change Principal _ _ _ (leftOp a + splitWall s ⊚ leftOp b) _
  cases s
  · change Principal _ _ _ (leftOp a + 0 ⊚ leftOp b) _
    simp only [MatOp.zero_mul, add_zero]
    exact p₀
  · have g := wall_true.mul hb.principal_leftOp
    simp only [one_mul, add_zero] at g
    refine (p₀.add g).congr (.of_forall rfl) ?_
    filter_upwards [e] with _ r q ζ hζ
    rw [Pi.add_apply, Pi.add_apply, smul_mul_assoc, one_mul, ← r q ζ hζ, add_sub_cancel]

lemma sandwich_c :
    Same (ss 0.004 0.005 ⊚ₚ fitC ⊚ₚ ss 0.004 0.005) fitC := by
  filter_upwards [KitFitOK.fiber] with e h q ζ hζ
  rw [paint, paint, ss, ttConeDiag, (h q ζ hζ).c_left, (h q ζ hζ).c_right]

lemma exists_tag_c : ∃ c : WW, Tag kitSize 0 c fitC := by
  obtain ⟨X, p⟩ := c_uncut
  have g := scr_paint (a := 0.004) (b := 0.005) (by norm_num) (by norm_num) (by norm_num)
  have m := (((g .T .F).mul p).mul (g .F .T)).relabel sandwich_c
  simp only [one_mul, mul_one, add_zero] at m
  obtain ⟨Y, Z, gz, dy, bar, refl⟩ := Symmetrizer.symmetrize m.toGlazed
    KitFitOK.c KitFitOK.c_equiv m.deep
  exact ⟨Strand.of .W .W Y Z, ⟨⟨gz, dy, boundedKit⟩, ⟨bar, refl⟩⟩⟩

lemma exists_supported_c :
    ∃ c : WW, Tag kitSize 0 c fitC ∧
      (∀ tt, Ev (support tt 0.01 ⊚ c.act = c.act)) ∧
      (∀ tt, Ev (c.act ⊚ support tt 0.01 = c.act)) := by
  obtain ⟨X, p⟩ := exists_tag_c
  have g := tag_scr (a := 0.004) (b := 0.005) (by norm_num) (by norm_num) (by norm_num)
  let J := scr 0.004 0.005
  refine ⟨J ⊚ₛ X ⊚ₛ J,
    (((g.right p).left g).order (by norm_num)).relabel sandwich_c,
    fun tt => .of_forall ?_, fun tt => .of_forall ?_⟩
  · intro _
    change _ ⊚ ((screen 0.004 0.005 ⊚ X.act) ⊚ screen 0.004 0.005) =
      (screen 0.004 0.005 ⊚ X.act) ⊚ screen 0.004 0.005
    rw [← (n_row _ _).mul_assoc, ← (n_row _ _).mul_assoc,
      screen_left _ (by norm_num) (by norm_num)]
  · intro _
    change ((screen 0.004 0.005 ⊚ X.act) ⊚ screen 0.004 0.005) ⊚ _ =
      (screen 0.004 0.005 ⊚ X.act) ⊚ screen 0.004 0.005
    rw [(n_col _ _).mul_assoc, screen_right _ (by norm_num) (by norm_num)]

end WaveInputs

open Harness

variable [Request] [Design] [Scene] [Stage] [LiftAPI]
  [BaseAPI] [RoughAPI] [SeamAPI] [SymbolAPI] [GalaxyAPI] [MirrorOK]
  [ConeAPI] [ConeDeep] [JointAPI] [DispersionAPI]
  [KitSym] [KitFit] [KitFitOK]
  [Harness.Chosen] [Harness.Steer] [Harness.Symmetrizer]
  [RawKit] [Vac] [BuildK] [RawBasic] [VacBasic] [VacCost] [VacGloss]
  [PairAPI] [GlideAPI]

/-! ## The formulas -/

abbrev SS := Strand .S .S
abbrev WS := Strand .W .S

def z := scr 0.001 0.002
def k₀ : SS := Strand.fixed .S .S opEmpty
def e₀ : SS := Strand.fixed .S .S freeE
def u₀ : WS := Strand.fixed .W .S freeU
def v₀ : WS := Strand.fixed .W .S freeV

def r : SS := Strand.of .S .S kAdd kAddSide

def x := e₀ ⊚ₛ r
def f := dress x
def k := k₀ + r
def e := f ⊚ₛ e₀
def l := f ⊚ₛ u₀
def δ := u₀†ₛ ⊚ₛ r ⊚ₛ l

structure Choice where
  c : WW
  sideWide : Hy (Bool → Op)
  tag_c : Tag kitSize 0 c fitC
  c_left (tt) : Ev (support tt 0.01 ⊚ c.act = c.act)
  c_right (tt) : Ev (c.act ⊚ support tt 0.01 = c.act)
  glazed : Glazed .base kitSize 1 .F .F 2 (wide Chosen.h) sideWide (-subSym symPi)

lemma exists_choice : Nonempty Choice := by
  obtain ⟨c,h,l,r⟩ := exists_supported_c
  obtain ⟨Y,g⟩ := Steer.tension.wide_glazed
  exact ⟨⟨c,Y,h,l,r,g⟩⟩

variable (o : Choice)

namespace Choice

def w : WW := Strand.of .W .W (wide Chosen.h) o.sideWide
def s := 1 + o.c
def t := dress o.c

def u := l ⊚ₛ o.t
def v := v₀ ⊚ₛ o.s†ₛ

def a := d - o.w
def j := d + δ - o.s†ₛ ⊚ₛ o.a ⊚ₛ o.s
def y := o.j ⊚ₛ z
def q := o.y + o.y†ₛ - z ⊚ₛ o.y
def b := o.t†ₛ ⊚ₛ o.q ⊚ₛ o.t
def pi := o.a + o.b

end Choice

/-! ## Tags -/

def Rx : Art .S .S := symK - Empty symK

lemma tag_z : Tag 1 0 z (ss 0.001 0.002) :=
  tag_scr (by norm_num) (by norm_num) (by norm_num)

lemma tag_r : Tag kitSize 0 r Rx :=
  ⟨⟨⟨BuildK.fresco.sewn, BuildK.principal⟩, BuildK.deep, boundedKit⟩,
    ⟨BuildK.bar, BuildK.refl⟩⟩

lemma tag_k₀ : Tag 1 0 k₀ (Empty symK) :=
  ⟨⟨⟨.same VacCost.k VacCost.k_smooth, fun _ => VacGloss.k⟩,
    VacCost.k_deep, .refl _⟩,
    ⟨.of_forall RawBasic.k_bar, fun r => .of_forall (RawBasic.k_reflect r)⟩⟩

lemma tag_e₀ : Tag 1 0 e₀ (Empty symE) :=
  ⟨⟨⟨.same VacCost.e VacCost.e_smooth, fun _ => VacGloss.e⟩,
    VacCost.e_deep, .refl _⟩,
    ⟨.of_forall VacBasic.e_bar, fun r => .of_forall (VacBasic.e_reflect r)⟩⟩

lemma tag_u₀ : Tag 1 0.5 u₀ (Empty symU) :=
  ⟨⟨⟨.same VacCost.u VacCost.u_smooth, fun _ => VacGloss.u⟩,
    VacCost.u_deep, .refl _⟩,
    ⟨.of_forall VacBasic.u_bar, fun r => .of_forall (VacBasic.u_reflect r)⟩⟩

lemma tag_v₀ : Tag 1 (-0.5) v₀ (Empty symV) :=
  ⟨⟨⟨.same VacCost.v VacCost.v_smooth, fun _ => VacGloss.v⟩,
    VacCost.v_deep, .refl _⟩,
    ⟨.of_forall VacBasic.v_bar, fun r => .of_forall (VacBasic.v_reflect r)⟩⟩

lemma flux_k : Flux 0 k k₀ symK (Empty symK) := by
  have h := tag_k₀.fixed.add tag_r.small
  rwa [add_zero, add_zero, Rx, add_sub_cancel] at h

lemma tag_x : Tag kitSize 0 x (Empty symE ⊚ₚ Rx) :=
  (tag_e₀.right tag_r).order (zero_add _)

lemma flux_f : Flux 0 f 1 fitF 1 :=
  tag_x.dressing KitFitOK.f
    (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).f_right)

lemma flux_e : Flux 0 e e₀ symE (Empty symE) := by
  have g := flux_f.mul tag_e₀.fixed
  rw [Strand.one_mul, one_paint, zero_add] at g
  exact g.label (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).e_eq.symm)

def Lx := fitF ⊚ₚ Empty symU

lemma flux_l : Flux 0.5 l u₀ Lx (Empty symU) := by
  have g := flux_f.mul tag_u₀.fixed
  rwa [Strand.one_mul, one_paint, zero_add] at g

def Δx := (Empty symU)†ₚ ⊚ₚ Rx ⊚ₚ Lx

lemma tag_δ : Tag kitSize 1 δ Δx :=
  ((tag_u₀.dag.right tag_r).left flux_l.here).order (by norm_num)

def Sx : Art .W .W := 1 + fitC

namespace Choice

lemma tag_w : Tag kitSize 1 o.w (-(symPi - Empty symPi)) :=
  ⟨⟨o.glazed, Steer.tension.wide_deep, boundedKit⟩, facet_wide⟩

lemma flux_a : Flux 1 o.a d symPi (Empty symPi) := by
  have h := tag_d.fixed.sub o.tag_w.small
  rwa [sub_zero, sub_zero, sub_neg_eq_add, add_sub_cancel] at h

lemma flux_s : Flux 0 o.s 1 Sx 1 := by
  have h := Flux.one.add o.tag_c.small
  rwa [add_zero, add_zero] at h

lemma flux_t : Flux 0 o.t 1 fitT 1 :=
  o.tag_c.dressing KitFitOK.t
    (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).t_right)

lemma flux_u : Flux 0.5 o.u u₀ symU (Empty symU) := by
  have g := flux_l.mul o.flux_t
  rw [Strand.mul_one, paint_one, add_zero] at g
  exact g.label (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).u_eq.symm)

lemma flux_v : Flux (-0.5) o.v v₀ symV (Empty symV) := by
  have g := tag_v₀.fixed.mul o.flux_s.dag
  rw [Strand.dag_one, Strand.mul_one, turn_one, paint_one, add_zero] at g
  exact g.label (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).v_eq.symm)

lemma tag_j : Tag kitSize 1 o.j
    (Empty symPi + Δx - Sx†ₚ ⊚ₚ symPi ⊚ₚ Sx) := by
  have g := (o.flux_s.dag.mul o.flux_a).mul o.flux_s
  rw [Strand.dag_one, Strand.one_mul, Strand.mul_one,
    turn_one, one_paint, paint_one, zero_add, add_zero] at g
  have h := (tag_d.fixed.add tag_δ.small).sub g
  rw [add_zero, add_zero, sub_self, sub_self] at h
  exact h.small

lemma tag_y : Tag kitSize 1 o.y 0 :=
  ((o.tag_j.left tag_z).order (add_zero _)).relabel
    (KitFitOK.fiber.mono fun _ h q ζ w => (h q ζ w).normalize)

lemma tag_q : Tag kitSize 1 o.q 0 := by
  have h := o.tag_y
  have g := (h.add h.dag).sub ((tag_z.right h).order (zero_add _))
  rwa [turn_zero, paint_zero, add_zero, sub_zero] at g

lemma tag_b : Tag kitSize 1 o.b 0 := by
  have h := o.flux_t.here
  have g := (h.dag.right o.tag_q).left h
  rwa [paint_zero, zero_paint, zero_add, add_zero] at g

lemma low_b : Sewn .base kitSize 0 .F .F 1 o.b.act o.b.side := by
  have h := o.tag_b.toSewn.drop_ff (by decide) (fun s =>
    (o.tag_b.principal s).lower Principal.zero.symbol)
  rwa [sub_self] at h

lemma flux_pi : Flux 1 o.pi d symPi (Empty symPi) := by
  have g := o.flux_a.add o.tag_b.small
  rwa [add_zero, add_zero, add_zero] at g

end Choice

/-! ## Borderline full derivative -/

abbrev Border {i j} (X : Strand i j) (s : ℝ) :=
  OMB .base (full s) (full 1) X.act 1

lemma fresco_k : Fresco .base 1 k.act k.side :=
  .add (.smooth VacCost.k_smooth) (BuildK.fresco.mono boundedKit)

lemma border_k : Border k 1 := fresco_k.omb_one

lemma border_e₀ : Border e₀ 1 :=
  VacCost.e_smooth.shift.omb (add_zero (1 : ℝ)).le

lemma border_f : Border f 1 := by
  have h := (border_e₀.mul BuildK.fresco.omb_one).neg
  simp only [one_mul] at h
  exact (little h).neumann

lemma border_e : Border e 1 := by
  simpa only [mul_one] using! border_f.mul border_e₀

lemma border_l : Border l 1.5 := by
  have g : Border u₀ 1.5 :=
    VacCost.u_smooth.shift.omb (show (1 : ℝ) + 0.5 ≤ 1.5 by norm_num)
  simpa only [mul_one] using! border_f.mul g

lemma Choice.border_u : Border o.u 1.5 := by
  have g := o.flux_t.here.rough.shift.omb (add_zero 1.5).le
  simpa only [mul_one] using! border_l.mul g

lemma Choice.border_v : Border o.v 0.5 := by
  have h : Border v₀ 0.5 :=
    VacCost.v_smooth.shift.omb (show (1 : ℝ) + -0.5 ≤ 0.5 by norm_num)
  have g := o.flux_s.here.rough.dag.shift.omb (add_zero 0.5).le
  simpa only [mul_one] using! h.mul g

/-! ## Exact algebra

Represent arrows in `Recipe` by our concrete matrices. Two uses
(`tt`): for cone support and for TT support.
-/

lemma Choice.dag_a : Ev (o.a.act† = o.a.act) := by
  filter_upwards [dag_wide] with _ h
  change (opD - wide Chosen.h)† = opD - wide Chosen.h
  rw [MatOp.dag_sub, dag_d, h]

open RM.Arrow
abbrev Recipes := Recipe (venue .W) (venue .S)

structure Mimic (tt : Bool) (p : Recipes) : Prop where
  rk₀ : p.k₀.Rep k₀.act
  ru₀ : p.u₀.Rep u₀.act
  rv₀ : p.v₀.Rep v₀.act
  re₀ : p.e₀.Rep e₀.act
  rd : p.d.Rep d.act
  rr : p.r.Rep r.act
  rf : p.f.Rep f.act
  ra : p.a.Rep o.a.act
  rc : p.c.Rep o.c.act
  rt : p.t.Rep o.t.act
  rz : p.z.Rep z.act
  rn : p.n.Rep (support tt 0.01)
  rm : p.m.Rep (support tt 0.02)

lemma Choice.mimic (tt : Bool) : ∃ p : Recipes, Mimic o tt p :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩,
    ⟨.of_rep tag_k₀.setUp,
     .of_rep tag_u₀.setUp,
     .of_rep tag_v₀.setUp,
     .of_rep tag_e₀.setUp,
     .of_rep tag_d.setUp,
     .of_rep tag_r.setUp,
     .of_rep flux_f.here.setUp,
     .of_rep o.flux_a.here.setUp,
     .of_rep o.tag_c.setUp,
     .of_rep o.flux_t.here.setUp,
     .of_rep tag_z.setUp,
     .of_rep (ready_hard tt 0.01),
     .of_rep (ready_hard tt 0.02)⟩⟩

namespace Mimic

variable {o} {tt} {p} (h : Mimic o tt p)
include h

lemma rs : p.s.Rep o.s.act := Rep.one.add h.rc
lemma rk : p.k.Rep k.act := h.rk₀.add h.rr
lemma re : p.e.Rep e.act := h.rf.mul h.re₀
lemma rl : p.L.Rep l.act := h.rf.mul h.ru₀
lemma ru : p.u.Rep o.u.act := h.rl.mul h.rt
lemma rv : p.v.Rep o.v.act := h.rv₀.mul h.rs.dag
lemma rδ : p.δ.Rep δ.act := (h.ru₀.dag.mul h.rr).mul h.rl
lemma rj : p.j.Rep o.j.act :=
  (h.rd.add h.rδ).sub ((h.rs.dag.mul h.ra).mul h.rs)
lemma ry : p.y.Rep o.y.act := h.rj.mul h.rz
lemma rq : p.q.Rep o.q.act := (h.ry.add h.ry.dag).sub (h.rz.mul h.ry)
lemma rb : p.b.Rep o.b.act := (h.rt.dag.mul h.rq).mul h.rt
lemma rpi : (p.a + p.b).Rep o.pi.act := h.ra.add h.rb

lemma law : p.Law where
  dag_k₀ := (h.rk₀.dag.eq_iff h.rk₀).mpr (.of_forall RawBasic.k_dag)
  dag_e₀ := (h.re₀.dag.eq_iff h.re₀).mpr (.of_forall VacBasic.e_dag)
  k₀_u₀ := ((h.rk₀.mul h.ru₀).eq_iff (h.rv₀.mul h.rd)).mpr (.of_forall VacBasic.reduction)
  recover := (((h.ru₀.mul h.rv₀.dag).add (h.re₀.mul h.rk₀)).eq_iff Rep.one).mpr
    (.of_forall VacBasic.reconstruction)
  dag_d := (h.rd.dag.eq_iff h.rd).mpr (.of_forall Dress.dag_d)
  dag_r := (h.rr.dag.eq_iff h.rr).mpr BuildK.dag
  mul_f := (((Rep.one.add (h.re₀.mul h.rr)).mul h.rf).eq_iff .one).mpr tag_x.inv_right
  f_mul := ((h.rf.mul (Rep.one.add (h.re₀.mul h.rr))).eq_iff .one).mpr tag_x.inv_left
  dag_a := (h.ra.dag.eq_iff h.ra).mpr o.dag_a
  s_t := ((h.rs.mul h.rt).eq_iff .one).mpr o.tag_c.inv_right
  t_s := ((h.rt.mul h.rs).eq_iff .one).mpr o.tag_c.inv_left
  dag_z := (h.rz.dag.eq_iff h.rz).mpr (.of_forall (screen_dag 0.001 0.002))
  u₀_z := ((h.ru₀.mul h.rz).eq_iff h.ru₀).mpr (.of_forall
    (screen_inner (b := 0.002) (by norm_num) VacBasic.u_tt VacBasic.u_cone))
  v₀_z := ((h.rv₀.mul h.rz).eq_iff h.rv₀).mpr (.of_forall
    (screen_inner (b := 0.002) (by norm_num) VacBasic.v_tt VacBasic.v_cone))
  dag_n := (h.rn.dag.eq_iff h.rn).mpr (.of_forall (n_dag ..))
  dag_m := (h.rm.dag.eq_iff h.rm).mpr (.of_forall (n_dag ..))
  m_n := ((h.rm.mul h.rn).eq_iff h.rn).mpr (.of_forall (n_sq tt (by norm_num)))
  z_n := ((h.rz.mul h.rn).eq_iff h.rz).mpr (.of_forall (screen_right tt
    (a := 0.001) (b := 0.002) (by norm_num) (by norm_num)))
  n_c := ((h.rn.mul h.rc).eq_iff h.rc).mpr (o.c_left tt)
  c_n := ((h.rc.mul h.rn).eq_iff h.rc).mpr (o.c_right tt)
  m_d_n := ((h.rm.mul (h.rd.mul h.rn)).eq_iff (h.rd.mul h.rn)).mpr (.of_forall (n_d tt))
  m_a_n := by
    apply ((h.rm.mul (h.ra.mul h.rn)).eq_iff (h.ra.mul h.rn)).mpr
    filter_upwards [support_wide tt] with _ w
    change _ ⊚ ((opD - wide Chosen.h) ⊚ _) = (opD - wide Chosen.h) ⊚ _
    rw [MatOp.sub_mul, MatOp.mul_sub, n_d, w]

end Mimic

/-! ## Dressed kit -/

namespace Choice

@[instance_reducible] def kit : Kit where
  pt := {
    opK := k.act
    injectU := o.u.act
    injectV := o.v.act
    regularE := e.act
    opPi := o.pi.act
    opH := Chosen.h
    sliceH := Chosen.slice
    opB := o.b.act
  }

@[instance_reducible] def gloss : Gloss where
  pt := {
    sideK := k.side
    sideU := o.u.side
    sideV := o.v.side
    sideE := e.side
    sideB := o.b.side
    sideWide := o.sideWide
  }

lemma reduction : Ev (k.act ⊚ o.u.act = o.v.act ⊚ o.pi.act) := by
  obtain ⟨_, h⟩ := o.mimic true
  exact ((h.rk.mul h.ru).eq_iff (h.rv.mul h.rpi)).mp h.law.reduction

lemma reconstruction : Ev (o.u.act ⊚ o.v.act† + e.act ⊚ k.act = 1) := by
  obtain ⟨_, h⟩ := o.mimic true
  exact (((h.ru.mul h.rv.dag).add (h.re.mul h.rk)).eq_iff .one).mp h.law.reconstruction

include o in
lemma dag_e : Ev (e.act† = e.act) := by
  obtain ⟨_, h⟩ := o.mimic true
  exact (h.re.dag.eq_iff h.re).mp h.law.dag_e

lemma dag_k : Ev (k.act† = k.act) := by
  filter_upwards [BuildK.dag] with _ r
  change (opEmpty + kAdd)† = opEmpty + kAdd
  rw [MatOp.dag_add, RawBasic.k_dag, r]

lemma dag_b : Ev (o.b.act† = o.b.act) := by
  obtain ⟨_, h⟩ := o.mimic true
  exact (h.rb.dag.eq_iff h.rb).mp h.law.dag_b

lemma dag_pi : Ev (o.pi.act† = o.pi.act) := by
  filter_upwards [o.dag_a, o.dag_b] with _ a b
  change (o.a.act + o.b.act)† = o.a.act + o.b.act
  rw [MatOp.dag_add, a, b]

lemma support_u (tt) : Ev (o.u.act ⊚ support tt 0.01 = o.u.act) := by
  obtain ⟨_, h⟩ := o.mimic tt
  exact ((h.ru.mul h.rn).eq_iff h.ru).mp h.law.u_n

lemma support_v (tt) : Ev (o.v.act ⊚ support tt 0.01 = o.v.act) := by
  obtain ⟨_, h⟩ := o.mimic tt
  exact ((h.rv.mul h.rn).eq_iff h.rv).mp h.law.v_n

lemma support_b (tt) : Ev (o.b.act ⊚ support tt 0.02 = o.b.act) := by
  obtain ⟨_, h⟩ := o.mimic tt
  exact ((h.rb.mul h.rm).eq_iff h.rb).mp h.law.b_m

lemma tt_pi : Ev (o.pi.act ⊚ projectTT = projectTT ⊚ o.pi.act) := by
  filter_upwards [o.support_b true, o.dag_b, comm_wide] with _ b d w
  change o.b.act ⊚ projectTT = o.b.act at b
  have g := congrArg MatOp.dag b
  rw [MatOp.dag_mul, d, dag_projectTT] at g
  change (opD - wide Chosen.h + o.b.act) ⊚ projectTT =
    projectTT ⊚ (opD - wide Chosen.h + o.b.act)
  rw [MatOp.add_mul, MatOp.mul_add, MatOp.sub_mul, MatOp.mul_sub, comm_d, w, b, g]

lemma pi_cone :
    Ev (o.pi.act ⊚ coneCut 0.8 = (senseTau - Chosen.h + o.b.act) ⊚ coneCut 0.8) := by
  filter_upwards [Steer.tension.wide_eq] with _ h
  change (opD - wide Chosen.h + o.b.act) ⊚ _ = _
  rw [MatOp.add_mul, MatOp.add_mul, MatOp.sub_mul, d_cone, h,
    ← MatOp.sub_mul, sub_sub_sub_cancel_right]

lemma basic : @KitBasic _ _ _ o.kit := by
  let := o.kit
  exact {
    reduction := o.reduction
    reconstruction := o.reconstruction
    pi_eq := .of_forall rfl
    pi_cone := o.pi_cone
    k_dag := dag_k
    e_dag := o.dag_e
    pi_dag := o.dag_pi
    h_dag := Steer.tension.regular.mono (fun p => p.dag)
    b_dag := o.dag_b
    u_cone := o.support_u false
    v_cone := o.support_v false
    b_cone := o.support_b false
    u_tt := o.support_u true
    v_tt := o.support_v true
    b_tt := o.support_b true
    pi_tt := o.tt_pi
    h_tt := Steer.tension.regular.mono (fun p => p.tt)
    h_sense s := Steer.tension.regular.mono (fun p => p.sense s)
    k_bar := flux_k.here.bar
    u_bar := o.flux_u.here.bar
    v_bar := o.flux_v.here.bar
    e_bar := flux_e.here.bar
    pi_bar := o.flux_pi.here.bar
    h_bar := Steer.tension.regular.mono (fun p => p.bar)
    b_bar := o.tag_b.bar
    k_reflect := flux_k.here.reflect
    u_reflect := o.flux_u.here.reflect
    v_reflect := o.flux_v.here.reflect
    e_reflect := flux_e.here.reflect
    pi_reflect := o.flux_pi.here.reflect
    h_reflect r := Steer.tension.regular.mono (fun p => p.reflect r)
    b_reflect := o.tag_b.reflect
  }

lemma cost : @KitCost _ _ _ o.kit := by
  let := o.kit
  exact {
    k := flux_k.here.rough
    u := o.flux_u.here.rough
    v := o.flux_v.here.rough
    e := flux_e.here.rough
    pi := o.flux_pi.here.rough
    pi_sub := o.flux_pi.diff.rough
    b := o.low_b.rough
    wide := o.tag_w.rough
    k_deep := flux_k.here.deep
    u_deep := o.flux_u.here.deep
    v_deep := o.flux_v.here.deep
    e_deep := flux_e.here.deep
    pi_deep := o.flux_pi.here.deep
    b_deep := o.tag_b.deep
    h_deep := Steer.tension.deep
    wide_deep := o.tag_w.deep
    k_one := border_k
    u_one := o.border_u
    v_one := o.border_v
    e_one := border_e
  }

lemma changeKit : @KitChange _ _ _ _ _ o.kit := by
  let := o.kit
  exact {
    k := flux_k.diff.rough
    u := o.flux_u.diff.rough
    v := o.flux_v.diff.rough
    e := flux_e.diff.rough
  }

lemma glaze : @KitGloss _ _ _ _ _ o.kit o.gloss := by
  let := o.kit
  let := o.gloss
  exact {
    k := flux_k.here.toGlazed
    u := o.flux_u.here.toGlazed
    v := o.flux_v.here.toGlazed
    e := flux_e.here.toGlazed
    pi := o.flux_pi.here.toGlazed
    pi_sub := o.flux_pi.diff.toGlazed
    wide := o.glazed
    b := o.low_b
  }

lemma changeGloss : @GlossChange _ _ _ _ _ _ _ o.kit o.gloss := by
  let := o.kit
  let := o.gloss
  exact {
    k := flux_k.diff.toGlazed
    u := o.flux_u.diff.toGlazed
    v := o.flux_v.diff.toGlazed
    e := flux_e.diff.toGlazed
  }

lemma cook : @KitCook _ _ _ _ _ o.kit := by
  let := o.kit
  exact {
    k_eq := .of_forall rfl
  }

lemma fresco : @KitFresco _ _ _ _ o.kit o.gloss := by
  let := o.kit
  let := o.gloss
  exact {
    k := fresco_k
    k_sub := by
      change Fresco .base kitSize (opEmpty + kAdd - opEmpty)
        (fun s => opEmpty + kAddSide s - opEmpty)
      simp only [add_sub_cancel_left]
      exact BuildK.fresco
  }

lemma path : @Harness.Path _ _ _ _ o.kit := by
  let := o.kit
  exact {
    tension := Steer.tension
  }

end Choice

def chosen : Choice := Classical.choice exists_choice

/-! ## Providers -/

public def supply : Kit × Gloss := (chosen.kit, chosen.gloss)

@[instance_reducible, expose] public def makeKit : Kit := supply.1
@[instance_reducible, expose] public def makeGloss : Gloss := supply.2

public theorem basic : @KitBasic _ _ _ makeKit :=
  chosen.basic

public theorem cost : @KitCost _ _ _ makeKit :=
  chosen.cost

public theorem changeKit : @KitChange _ _ _ _ _ makeKit :=
  chosen.changeKit

public theorem glaze : @KitGloss _ _ _ _ _ makeKit makeGloss :=
  chosen.glaze

public theorem changeGloss : @GlossChange _ _ _ _ _ _ _ makeKit makeGloss :=
  chosen.changeGloss

public theorem cook : @KitCook _ _ _ _ _ makeKit :=
  chosen.cook

public theorem fresco : @KitFresco _ _ _ _ makeKit makeGloss :=
  chosen.fresco

public theorem path : @Harness.Path _ _ _ _ makeKit :=
  chosen.path

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Dress.makeKit
  SmoothBranching.ADS.Action.Dress.makeGloss
  SmoothBranching.ADS.Action.Dress.basic
  SmoothBranching.ADS.Action.Dress.cost
  SmoothBranching.ADS.Action.Dress.changeKit
  SmoothBranching.ADS.Action.Dress.glaze
  SmoothBranching.ADS.Action.Dress.changeGloss
  SmoothBranching.ADS.Action.Dress.cook
  SmoothBranching.ADS.Action.Dress.fresco
  SmoothBranching.ADS.Action.Dress.path

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Dress
