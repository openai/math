module

public import OAI.AlgebraicTopology.PathDescent.Subdivision
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

namespace OAI

@[expose] public section

/-!
# Van Kampen via path transport

Square operators give a convenient way to lift to geometric fundamental groupoid morphisms.
-/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent
open Set unitInterval
open MulOpposite
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- Fundamental group *in path order*. -/
abbrev LoopGroup (X : Type*) [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ
/-- Read and paste arrows of the fundamental groupoid. -/
abbrev PathClass {X : Type*} [TopologicalSpace X] (x y : X) := Path.Homotopic.Quotient x y

open Path.Homotopic.Quotient

/-- The structure here will descend over open covers just like the usual formulation of the van
Kampen theorem by groupoid maps. No simple-connectedness hypotheses on the patches or gluing
regions. -/
@[ext] structure Transport (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] where
  read : Curve X → G
  const : ∀ x : X, read (.const I x) = 1
  split : ∀ (γ : Curve X) (t : I), read γ = read (part γ 0 t) * read (part γ t 1)
  square : ∀ H : ParamSquare X,
    read (row H 0) * read (col H 1) = read (col H 0) * read (row H 1)

noncomputable section

namespace Transport

variable (T : Transport X G)

lemma sub_split (γ : Curve X) {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    T.read (part γ a c) = T.read (part γ a b) * T.read (part γ b c) := by
  obtain ⟨u, hu⟩ := subparam hab hbc
  simpa only [part_part, hu, Icc.convexComb_zero, Icc.convexComb_one] using T.split (part γ a c) u

/-- Transport on Paths is invariant under ordinary homotopies relative endpoints. -/
theorem lift_eq {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    T.read p.toContinuousMap = T.read q.toContinuousMap := by
  obtain ⟨H⟩ := h
  let K : ParamSquare X := ⟨H, H.continuous⟩
  have H₀ : row K 0 = p.toContinuousMap := by ext t; exact H.map_zero_left t
  have H₁ : row K 1 = q.toContinuousMap := by ext t; exact H.map_one_left t
  have C₀ : col K 0 = .const I x := by ext t; exact H.source t
  have C₁ : col K 1 = .const I y := by ext t; exact H.target t
  simpa only [H₀, H₁, C₀, C₁, T.const, mul_one, one_mul] using T.square K

/-- Transport on fundamental groupoid arrows. -/
def eval {x y : X} : PathClass x y → G :=
  Quotient.lift (s := Path.Homotopic.setoid x y) (fun p => T.read p.toContinuousMap)
    (fun _ _ h ↦ T.lift_eq h)

@[simp] lemma eval_mk {x y : X} (p : Path x y) : T.eval (Path.Homotopic.Quotient.mk p) = T.read p.toContinuousMap := rfl

@[simp] lemma eval_refl (x : X) : T.eval (refl x) = 1 := T.const x

lemma eval_trans {x y z : X} (a : PathClass x y) (b : PathClass y z) : T.eval
    (a.trans b) = T.eval a * T.eval b := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  change T.read (a.trans b).toContinuousMap = _ * _
  rw [T.split _ halfI, trans_left, trans_right]; rfl

lemma eval_symm {x y : X} (a : PathClass x y) : T.eval a.symm = (T.eval a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← eval_trans]; simp

lemma eval_cast {x y x' y' : X} (a : PathClass x y) (h : x' = x) (h' : y' = y) :
    T.eval (a.cast h h') = T.eval a := by subst x'; subst y'; simp

/-- Homomorphism out of the geometric fundamental group. -/
def rep (x : X) : LoopGroup X x →* G where
  toFun a := T.eval a.unop
  map_one' := T.eval_refl x
  map_mul' _ _ := T.eval_trans _ _

@[simp] lemma rep_apply (x : X) (a : LoopGroup X x) : T.rep x a = T.eval a.unop := rfl

/-- The elementary transport from a trivialization, useful when only the underlying graph should
be read. The `v` can be an arbitrary function. -/
def coboundary (v : X → G) : Transport X G where
  read γ := (v (γ 0))⁻¹ * v (γ 1)
  const _ := inv_mul_cancel _
  split := by intros; simp
  square := by intros; simp

/-- Conversely, construct `Transport` from its paths (the image of a groupoid morphism). -/
def ofEval (E : ∀ {x y : X}, PathClass x y → G)
    (idE : ∀ x : X, E (refl x) = 1)
    (transE : ∀ {x y z : X} (a : PathClass x y) (b : PathClass y z), E (a.trans b) = E a * E b) :
    Transport X G where
  read γ := E (Path.Homotopic.Quotient.mk (asPath γ))
  const := idE
  split γ t := by
    let V {x y : X} (p : Path x y) := E (Path.Homotopic.Quotient.mk p)
    have comp {x y x' y' : X} {p : Path x y} {q : Path x' y'} (h : ∀ s, p s = q s) : V p = V q := by
      have h₁ := p.source.symm.trans ((h 0).trans q.source)
      have h₂ := p.target.symm.trans ((h 1).trans q.target)
      subst x'; subst y'; rw [DFunLike.ext p q h]
    let g := asPath γ
    have L : V (asPath (part γ 0 t)) = V (g.subpath 0 t) := comp fun _ => rfl
    have R : V (asPath (part γ t 1)) = V (g.subpath t 1) := comp fun _ => rfl
    change V g = V _ * V _
    rw [L, R]; dsimp only [V]; rw [← transE, ← Path.Homotopic.Quotient.mk_trans]
    rw [(Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath g 0 t 1⟩)]
    change V g = V _
    exact comp (by intro; simp [Path.subpath])
  square H := by
    let ab : Path (((0 : I), (0 : I))) (0, 1) := asPath (row (ContinuousMap.id _) 0)
    let bd : Path (((0 : I), (1 : I))) (1, 1) := asPath (col (ContinuousMap.id _) 1)
    let ac : Path (((0 : I), (0 : I))) (1, 0) := asPath (col (ContinuousMap.id _) 0)
    let cd : Path (((1 : I), (0 : I))) (1, 1) := asPath (row (ContinuousMap.id _) 1)
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace (by simp)
    have e := (SimplyConnectedSpace.paths_homotopic (ab.trans bd) (ac.trans cd)).map H
    rw [Path.map_trans, Path.map_trans] at e
    have e' := Path.Homotopic.Quotient.eq.mpr e
    let V {x y : X} (p : Path x y) := E (Path.Homotopic.Quotient.mk p)
    change V (ab.map H.continuous) * V (bd.map H.continuous) =
      V (ac.map H.continuous) * V (cd.map H.continuous)
    dsimp only [V]; rw [← transE, ← transE, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, e']

lemma ofEval_eval (E : ∀ {x y : X}, PathClass x y → G)
    (id tr) {x y : X} (a : PathClass x y) : (ofEval E id tr).eval a = E a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  rw [eval_mk]
  have eq_of {x y x' y' : X} {p : Path x y} {q : Path x' y'} (h : ∀ s, p s = q s) :
      E (Path.Homotopic.Quotient.mk p) = E (Path.Homotopic.Quotient.mk q) := by
    have h₁ := p.source.symm.trans ((h 0).trans q.source)
    have h₂ := p.target.symm.trans ((h 1).trans q.target)
    subst x'; subst y'; rw [DFunLike.ext p q h]
  exact eq_of (p := asPath _) fun _ => rfl

/-- Pull back along a continuous map. -/
def pull (T : Transport Y G) (f : C(X, Y)) : Transport X G where
  read γ := T.read (f.comp γ)
  const x := T.const (f x)
  split γ t := T.split (f.comp γ) t
  square H := T.square (f.comp H)

lemma pull_eval (T : Transport Y G) (f : C(X, Y)) {x y : X} (a : PathClass x y) :
    (T.pull f).eval a = T.eval (a.map f) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

end Transport
end
end AlgebraicTopology.PathDescent

end

end OAI
