import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Group
import Mathlib.Topology.Subpath

/-!
Path transport respects subdivision and homotopy through squares. Loop multiplication follows the
order of path traversal by using the opposite of Mathlib's fundamental group.
-/

/-! ## Intervals and squares for van Kampen -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open scoped unitInterval
open Set unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable section

/-- Path with endpoints read off instead of imposed. -/
abbrev Curve (X : Type*) [TopologicalSpace X] := C(I, X)

abbrev ParamSquare (X : Type*) [TopologicalSpace X] := C(I × I, X)

/-- Path read over `[a,b]` (reversal allowed). -/
def part (γ : Curve X) (a b : I) : Curve X := γ.comp ⟨Icc.convexComb a b, by fun_prop⟩

@[simp] lemma part_apply (γ : Curve X) (a b t : I) : part γ a b t = γ (Icc.convexComb a b t) := rfl

@[simp] lemma part_self (γ : Curve X) (a : I) : part γ a a = .const _ (γ a) := by ext; simp

@[simp] lemma part_zero_one (γ : Curve X) : part γ 0 1 = γ := by ext; simp

lemma convex_nest (a b s t u : I) :
    Icc.convexComb a b (Icc.convexComb s t u) =
      Icc.convexComb (Icc.convexComb a b s) (Icc.convexComb a b t) u := by
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

lemma part_part (γ : Curve X) (a b s t : I) :
    part (part γ a b) s t = part γ (Icc.convexComb a b s) (Icc.convexComb a b t) := by
  ext; simp only [part_apply, convex_nest]

@[simp]
lemma part_map (f : C(X, Y)) (γ : Curve X) (a b : I) :
    part (f.comp γ) a b = f.comp (part γ a b) := rfl

lemma part_range (γ : Curve X) {a b : I} (h : a ≤ b) : range (part γ a b) = γ '' Icc a b := by
  change range (γ ∘ Icc.convexComb a b) = _
  rw [range_comp, Path.range_subpathAux, uIcc_of_le h]

lemma convex_mono {a b : I} (h : a ≤ b) : Monotone (Icc.convexComb a b) := by
  intro x y xy
  rw [← Subtype.coe_le_coe] at h xy ⊢
  simp only [Icc.coe_convexComb]
  nlinarith

theorem subparam {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : ∃ t, Icc.convexComb a c t = b := by
  rw [← Set.mem_range, Path.range_subpathAux, uIcc_of_le (hab.trans hbc)]
  exact ⟨hab, hbc⟩

def asPath (γ : Curve X) : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩

def row (H : ParamSquare X) (t : I) : Curve X := ⟨fun u => H (t, u), by fun_prop⟩

def col (H : ParamSquare X) (u : I) : Curve X := ⟨fun t => H (t, u), by fun_prop⟩

@[simp] lemma row_apply (H : ParamSquare X) (t s : I) : row H t s = H (t, s) := rfl

@[simp] lemma col_apply (H : ParamSquare X) (s t : I) : col H s t = H (t, s) := rfl

def rect (H : ParamSquare X) (a b c d : I) : ParamSquare X :=
  ⟨fun p => H (Icc.convexComb a b p.1, Icc.convexComb c d p.2), by fun_prop⟩

@[simp] lemma row_map (f : C(X, Y)) (H : ParamSquare X) (t : I) : row (f.comp H) t =
    f.comp (row H t) := rfl

@[simp] lemma col_map (f : C(X, Y)) (H : ParamSquare X) (t : I) : col (f.comp H) t =
    f.comp (col H t) := rfl

lemma row_rect (H : ParamSquare X) (a b c d t : I) :
    row (rect H a b c d) t = part (row H (Icc.convexComb a b t)) c d := rfl

lemma col_rect (H : ParamSquare X) (a b c d t : I) :
    col (rect H a b c d) t = part (col H (Icc.convexComb c d t)) a b := rfl

-- Rectangle parameter path operations.

def halfI : I := ⟨1 / 2, by norm_num⟩

lemma trans_left {x y z : X} (p : Path x y) (q : Path y z) :
    part (p.trans q).toContinuousMap 0 halfI = p.toContinuousMap := by
  ext t
  let u := Icc.convexComb 0 halfI t
  have h : u ≤ halfI := Icc.convexComb_le (a := 0) (b := 1) bot_le t
  change p.trans q u = p t
  rw [← Path.extend_extends', Path.extend_trans_of_le_half p q (show (u : ℝ) ≤ 1/2 from h)]
  have e : 2 * (u : ℝ) = t := by
    dsimp only [u, halfI, Icc.convexComb]
    rw [show ((0 : I) : ℝ) = 0 from rfl]
    ring
  rw [e, Path.extend_extends']

lemma trans_right {x y z : X} (p : Path x y) (q : Path y z) :
    part (p.trans q).toContinuousMap halfI 1 = q.toContinuousMap := by
  ext t
  let u := Icc.convexComb halfI 1 t
  have h : halfI ≤ u := Icc.le_convexComb (a := 0) (b := 1) le_top t
  change p.trans q u = q t
  rw [← Path.extend_extends', Path.extend_trans_of_half_le p q (show 1/2 ≤ (u : ℝ) from h)]
  have e : 2 * (u : ℝ) - 1 = t := by
    dsimp only [u, halfI, Icc.convexComb]
    rw [show ((1 : I) : ℝ) = 1 from rfl]
    ring
  rw [e, Path.extend_extends']

end

end OAI.AlgebraicTopology.GroupoidVanKampen

/-!
## Van Kampen via path transport

Square operators give a convenient way to lift to geometric fundamental groupoid morphisms.
-/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open MulOpposite
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- Fundamental group *in path order*. -/
abbrev LoopGroup (X : Type*) [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ
/-- Read and paste arrows of the fundamental groupoid. -/
abbrev PathClass {X : Type*} [TopologicalSpace X] (x y : X) := Path.Homotopic.Quotient x y

open Path.Homotopic.Quotient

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

@[simp] lemma eval_mk {x y : X} (p : Path x y) :
    T.eval (Path.Homotopic.Quotient.mk p) = T.read p.toContinuousMap := rfl

@[simp] lemma eval_refl (x : X) : T.eval (refl x) = 1 := T.const x

lemma eval_trans {x y z : X} (a : PathClass x y) (b : PathClass y z) :
    T.eval (a.trans b) = T.eval a * T.eval b := by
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

end OAI.AlgebraicTopology.GroupoidVanKampen

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open MulOpposite
open Path.Homotopic.Quotient

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z w : X}

scoped[PathOrder] infixl:70 " ◇> " => Path.Homotopic.Quotient.trans
open scoped PathOrder

noncomputable section

@[simp] theorem pathClass_trans_symm (a : PathClass x y) (b : PathClass y z) :
    (a ◇> b).symm = b.symm ◇> a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b => simp [←Path.trans_symm, ←mk_symm, ←mk_trans]

@[simp] theorem pathClass_symm_symm (a : PathClass x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => simp [←mk_symm]

@[simp] theorem pathClass_symm_refl (x : X) : (refl x).symm = refl x := rfl

@[simp] theorem pathClass_map_trans (a : PathClass x y) (b : PathClass y z) (f : C(X, Y)) :
    (a ◇> b).map f = a.map f ◇> b.map f := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
    simp only [←mk_trans, ←mk_map, Path.map_trans]

@[simp] theorem pathClass_map_symm (a : PathClass x y) (f : C(X, Y)) :
    (a.map f).symm = a.symm.map f := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

@[simp] theorem pathClass_map_refl (x : X) (f : C(X, Y)) : (refl x).map f = refl (f x) := rfl

@[simp] theorem pathClass_map_id (a : PathClass x y) : a.map (ContinuousMap.id X) = a := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

@[simp] theorem pathClass_cancel_left (a : PathClass x y) (b : PathClass x z) :
    a ◇> (a.symm ◇> b) = b := by
  rw [← trans_assoc, trans_symm, refl_trans]

@[simp] theorem pathClass_symm_cancel_left (a : PathClass x y) (b : PathClass y z) :
    a.symm ◇> (a ◇> b) = b := by
  rw [← trans_assoc, symm_trans, refl_trans]

def closePath {o : X} (a : PathClass o x) (b : PathClass o y) (p : PathClass x y) : LoopGroup X o :=
  op (FundamentalGroup.fromPath (a ◇> p ◇> b.symm))

namespace LoopGroup
/-- Turn an element of the path-order group into an arrow. -/
def pathClass (g : LoopGroup X x) : PathClass x x := FundamentalGroup.toPath g.unop
/-- Turn an arrow into an element of the group. -/
def mk (g : PathClass x x) : LoopGroup X x := op (FundamentalGroup.fromPath g)

@[simp] theorem pathClass_one (x : X) : pathClass (1 : LoopGroup X x) = refl x := rfl

@[simp] theorem pathClass_mk (p : PathClass x x) : pathClass (mk p) = p := rfl

@[ext] theorem ext {g h : LoopGroup X x} (e : pathClass g = pathClass h) : g = h := congrArg mk e

@[simp] theorem pathClass_mul (g h : LoopGroup X x) :
    pathClass (g * h) = pathClass g ◇> pathClass h := rfl

@[simp] theorem pathClass_inv (g : LoopGroup X x) : pathClass g⁻¹ = (pathClass g).symm := rfl

end LoopGroup

@[simp] theorem pathClass_observe {o : X} (a : PathClass o x) (b : PathClass o y)
    (p : PathClass x y) :
    LoopGroup.pathClass (closePath a b p) = a ◇> p ◇> b.symm := rfl

@[simp] theorem closePath_refl (p : PathClass x y) : closePath p p (refl y) = 1 := by
  apply LoopGroup.ext; simp

lemma closePath_trans {o : X} (a : PathClass o x) (b : PathClass o y) (c : PathClass o z)
    (p : PathClass x y) (q : PathClass y z) :
    closePath a c (p ◇> q) = closePath a b p * closePath b c q := by apply LoopGroup.ext; simp

@[simp] theorem closePath_symm {o : X} (a : PathClass o x) (b : PathClass o y) (p : PathClass x y) :
    closePath b a p.symm = (closePath a b p)⁻¹ := by apply LoopGroup.ext; simp

lemma closePath_change_basePaths {o : X} (a a' : PathClass o x) (b b' : PathClass o y)
    (p : PathClass x y) :
    closePath a b p = closePath a a' (refl x) * closePath a' b' p * closePath b' b (refl y) := by apply LoopGroup.ext; simp

/-- Map of fundamental groups, opposite convention (encoded using actual opposite group). -/
def loopsMap (f : C(X, Y)) (x : X) : LoopGroup X x →* LoopGroup Y (f x) :=
  MonoidHom.op (FundamentalGroup.map f x)

@[simp] lemma pathClass_loopsMap (f : C(X, Y)) (p : LoopGroup X x) :
    LoopGroup.pathClass (loopsMap f x p) =
    (LoopGroup.pathClass p).map f := rfl

/-- Change base **backwards** along an arrow `x → y` in the fundamental groupoid. -/
def baseChange (p : PathClass x y) : LoopGroup X y ≃* LoopGroup X x where
  toFun a := closePath p p (LoopGroup.pathClass a)
  invFun a := closePath p.symm p.symm (LoopGroup.pathClass a)
  left_inv a := by apply LoopGroup.ext; simp
  right_inv a := by apply LoopGroup.ext; simp
  map_mul' a b := closePath_trans p p p _ _

lemma baseChange_surjective (p : PathClass x y) : Function.Surjective (baseChange p) :=
  (baseChange p).surjective

/-- Include a based loop using the indicated basepoints and path. -/
def basedLoopMap (f : C(X, Y)) {b : Y} (a : X) (p : PathClass b (f a)) :
    LoopGroup X a →* LoopGroup Y b :=
  (baseChange p).toMonoidHom.comp (loopsMap f a)

end

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! ## Basepoints and maps -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open scoped PathOrder
open Path.Homotopic.Quotient
open Set
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x y z : X}
noncomputable section

lemma pathClass_map_eq {f g : C(X, Y)} (h : ∀ x, f x = g x) (p : PathClass x y) :
    p.map f = (p.map g).cast (h _) (h _) := by
  replace h' : f = g := ContinuousMap.ext h
  subst h'; simp

lemma pathClass_two_paths_eq {f : C(W, X)} {g : C(W, Y)} {r : C(X, Z)} {s : C(Y, Z)}
    (h : ∀ x, r (f x) = s (g x)) {a b} (p : PathClass a b) :
    (p.map f).map r = ((p.map g).map s).cast (h a) (h b) := by
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  exact pathClass_map_eq (f := r.comp f) (g := s.comp g) h p

abbrev homeoMap (f : X ≃ₜ Y) : C(X, Y) := ⟨f, f.continuous⟩

lemma pathClass_homeo_inv (f : X ≃ₜ Y) (p : PathClass x y) :
    (p.map (homeoMap f)).map (homeoMap f.symm) = p.cast (f.symm_apply_apply _)
      (f.symm_apply_apply _) := by
  rw [← Path.Homotopic.Quotient.map_comp,
      pathClass_map_eq (g := ContinuousMap.id X) (h := f.symm_apply_apply)]; simp

def pathClassEquiv (f : X ≃ₜ Y) (x y : X) : PathClass x y ≃ PathClass (f x) (f y) where
  toFun p := p.map (homeoMap f)
  invFun p := (p.map (homeoMap f.symm)).cast (f.symm_apply_apply _).symm (f.symm_apply_apply _).symm
  left_inv p := by
    dsimp only
    rw [pathClass_homeo_inv]; exact (Path.Homotopic.Quotient.cast_cast ..).trans (cast_rfl_rfl _)
  right_inv p := by
    dsimp only
    rw [Path.Homotopic.Quotient.map_cast,
        (show (p.map (homeoMap f.symm)).map (homeoMap f) = _ from pathClass_homeo_inv f.symm p)];
      exact (Path.Homotopic.Quotient.cast_cast ..).trans (cast_rfl_rfl _)

theorem loopsMap_bijective_of_homeomorph (f : X ≃ₜ Y) (x : X) :
    Function.Bijective (loopsMap (homeoMap f) x) := by
  constructor
  · intro a b h; apply LoopGroup.ext
    apply (pathClassEquiv f x x).injective
    exact congrArg LoopGroup.pathClass h
  · intro p; refine ⟨LoopGroup.mk ((pathClassEquiv f x x).symm (LoopGroup.pathClass p)), ?_⟩
    apply LoopGroup.ext; rw [pathClass_loopsMap, LoopGroup.pathClass_mk]; exact (pathClassEquiv f x x).apply_symm_apply _

/-- Kill commutes with a change of basepoint for a loop map. -/
lemma loopsMap_closePath (f : C(X, Y)) {b y z : X} (a : PathClass b y) (d : PathClass b z)
    (p : PathClass y z) :
    loopsMap f b (closePath a d p) = closePath (a.map f) (d.map f) (p.map f) := by
  apply LoopGroup.ext; rw [pathClass_loopsMap]; simp

end

end OAI.AlgebraicTopology.GroupoidVanKampen
