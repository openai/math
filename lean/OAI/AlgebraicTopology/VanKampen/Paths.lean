module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Tactic.Group

namespace OAI

@[expose] public section

/-!
# Path order conventions

A variant of the group presented by Mathlib's `FundamentalGroup`. We multiply loops in traversal
order: read `p*q` as first `p`, then `q`. Thus `Loops X x` is the *opposite group*, on the same
path classes.

In the following files we will use the group version of the path groupoid gluing argument. Here
is the formalism of group-valued functions on paths for doing that. All of it applies for *any
group*, not just abelian. The gauge compares transports and need only be a function of points, no
topology or continuity on the group.
-/
namespace AlgebraicTopology.VanKampen

noncomputable section
open MulOpposite (op unop)
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x y z w : X} {u : Y}
variable {G : Type*} [Group G]

/-- The opposite of Mathlib's fundamental group: traversal order. -/
abbrev Loops (X : Type*) [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ

abbrev Arrow (x y : X) := Path.Homotopic.Quotient x y

abbrev toLoop (p : Arrow x x) : Loops X x := op p
abbrev toPathClass (p : Loops X x) : Arrow x x := unop p

scoped infixr:64 " ▷ " => Path.Homotopic.Quotient.trans

/-- Cancellation through the middle of a string. -/
@[simp] theorem right_cancelled (p : Arrow x y) (q : Arrow x z) : p ▷ p.symm ▷ q = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

@[simp] theorem left_cancelled (p : Arrow x y) (q : Arrow y z) : p.symm ▷ p ▷ q = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc]; simp

@[simp] theorem rev_trans (p : Arrow x y) (q : Arrow y z) : (p ▷ q).symm = q.symm ▷ p.symm := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    Path.trans_symm]

@[simp] theorem rev_rev (p : Arrow x y) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind; simp [← Path.Homotopic.Quotient.mk_symm]

@[simp] theorem rev_refl (x : X) : (Path.Homotopic.Quotient.refl x).symm = .refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm]; simp

@[simp] lemma map_refl (f : C(X, Y)) (x : X) : (Path.Homotopic.Quotient.refl x).map f =
    .refl (f x) := rfl

@[simp] lemma map_trans (f : C(X, Y)) (p : Arrow x y) (q : Arrow y z) :
    (p ▷ q).map f = p.map f ▷ q.map f := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]

@[simp] lemma map_rev (f : C(X, Y)) (p : Arrow x y) : p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind
  simp [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm]

@[simp] lemma toPathClass_toLoop (p : Arrow x x) : toPathClass (toLoop p) = p := rfl
@[simp] lemma toLoop_toPathClass (p : Loops X x) : toLoop (toPathClass p) = p := rfl
@[simp] lemma toPathClass_one : toPathClass (1 : Loops X x) = .refl x := rfl
@[simp] lemma toLoop_refl : toLoop (.refl x) = 1 := rfl
@[simp] lemma toPathClass_mul (p q : Loops X x) : toPathClass (p*q) = toPathClass p ▷ toPathClass q := rfl
lemma toLoop_trans (p q : Arrow x x) : toLoop (p ▷ q) = toLoop p * toLoop q := rfl
@[simp] lemma toPathClass_inv (p : Loops X x) : toPathClass (p⁻¹) = (toPathClass p).symm := rfl
lemma toLoop_symm (p : Arrow x x) : toLoop p.symm = (toLoop p)⁻¹ := rfl
lemma toPathClass_injective (x : X) : Function.Injective (@toPathClass X _ x) := fun _ _ h => congrArg toLoop h

/-- Map loops along a continuous map with choice of base change. -/
def mapBasedLoops (f : C(X, Y)) (a : Arrow u (f x)) : Loops X x →* Loops Y u where
  toFun p := toLoop (a ▷ (toPathClass p).map f ▷ a.symm)
  map_one' := by rw [toPathClass_one]; simp
  map_mul' _ _ := by apply toPathClass_injective u; rw [toPathClass_mul]; simp only [toPathClass_mul, toPathClass_toLoop, map_trans]; simp

@[simp] lemma toPathClass_mapBasedLoops (f : C(X, Y)) (a : Arrow u (f x)) (p : Loops X x) :
    toPathClass (mapBasedLoops f a p) = a ▷ (toPathClass p).map f ▷ a.symm := rfl

/-- Functor from path classes to the one-object groupoid on `G` (same traversal convention). -/
structure Transport (X : Type*) (G : Type*) [TopologicalSpace X] [Group G] where
  val : {x y : X} → Arrow x y → G
  val_id (x : X) : val (.refl x) = 1
  val_trans {x y z : X} (p : Arrow x y) (q : Arrow y z) : val (p ▷ q) = val p * val q

namespace Transport
attribute [simp] val_id val_trans
variable (T S : Transport X G)

@[ext]
theorem ext (h : ∀ x y (p : Arrow x y), T.val p = S.val p) : T = S := by
  cases T; cases S; congr; funext; exact h _ _ _

@[simp] theorem val_symm (p : Arrow x y) : T.val p.symm = (T.val p)⁻¹ := by
  apply mul_left_cancel (a := T.val p)
  simp [← val_trans]

/-- Value on a specific path representative. -/
def path (p : Path x y) : G := T.val (Path.Homotopic.Quotient.mk p)

@[simp] theorem path_refl (x : X) : T.path (Path.refl x) = 1 := by simp [path]

@[simp] theorem path_trans (p : Path x y) (q : Path y z) : T.path (p.trans q) =
    T.path p * T.path q := by simp [path]

@[simp] theorem path_symm (p : Path x y) : T.path p.symm = (T.path p)⁻¹ := by simp [path]

theorem path_homotopic {p q : Path x y} (h : p.Homotopic q) : T.path p = T.path q :=
  congrArg (fun (p : Arrow x y) => T.val p) (Path.Homotopic.Quotient.eq.mpr h)

/-- Convenient with subtypes and/or endpoint casts. -/
theorem path_congr {p : Path x y} {q : Path z w} (h : ∀ t, p t = q t) : T.path p = T.path q := by
  obtain rfl : x = z := by simpa using h 0
  obtain rfl : y = w := by simpa using h 1
  congr
  ext; apply h

theorem ext_path (h : ∀ x y (p : Path x y), T.path p = S.path p) : T = S := by
  apply ext; intro _ _ p; induction p using Path.Homotopic.Quotient.ind; apply h

def pull (f : C(Y, X)) : Transport Y G where
  val p := T.val (p.map f)
  val_id _ := by simp
  val_trans _ _ := by simp

@[simp] lemma val_pull (f : C(Y, X)) {u v : Y} (p : Arrow u v) :
    (T.pull f).val p = T.val (p.map f) := rfl

lemma pull_comp (f : C(Y, X)) (g : C(Z, Y)) : T.pull (f.comp g) = (T.pull f).pull g := by
  apply ext; intros; rw [val_pull, Path.Homotopic.Quotient.map_comp]; rfl

lemma path_pull (f : C(Y, X)) {u v : Y} (p : Path u v) : (T.pull f).path p =
    T.path (p.map f.continuous) := rfl

/-- Specialize to a basepoint. -/
def loops (x : X) : Loops X x →* G where
  toFun p := T.val (toPathClass p)
  map_mul' _ _ := by rw [toPathClass_mul]; simp
  map_one' := by rw [toPathClass_one]; simp

@[simp] lemma loops_apply (p : Loops X x) : T.loops x p = T.val (toPathClass p) := rfl

/-- Given a path function respecting homotopy, constants and concatenation, pass to transport. -/
def mkPath (v : ∀ {x y : X}, Path x y → G)
    (h0 : ∀ (x : X), v (Path.refl x) = 1)
    (hc : ∀ {x y z : X} (p : Path x y) (q : Path y z), v (p.trans q) = v p * v q)
    (ht : ∀ {x y : X} (p q : Path x y), p.Homotopic q → v p = v q) : Transport X G where
  val := fun {x y} => Quotient.lift v (@ht x y)
  val_id := h0
  val_trans p q := by induction p using Path.Homotopic.Quotient.ind; induction q using Path.Homotopic.Quotient.ind; apply hc

@[simp] theorem path_mkPath (v : ∀ {x y : X}, Path x y → G) (h0 hc ht)
    (p : Path x y) : (mkPath (@v) h0 @hc @ht).path p = v p := rfl

/-- Change coordinates independently at each point. -/
def gauge (k : X → G) : Transport X G where
  val {x y} p := k x * T.val p * (k y)⁻¹
  val_id _ := by simp
  val_trans _ _ := by simp; group

@[simp] lemma gauge_val (k : X → G) (p : Arrow x y) :
    (T.gauge k).val p = k x * T.val p * (k y)⁻¹ := rfl
@[simp] lemma gauge_path (k : X → G) (p : Path x y) :
    (T.gauge k).path p = k x * T.path p * (k y)⁻¹ := rfl
lemma pull_gauge (k : X → G) (f : C(Y, X)) : (T.gauge k).pull f = (T.pull f).gauge (k ∘ f) := rfl

section
variable [PathConnectedSpace X]

/-- Choose path classes to every point, normalized at basepoint. -/
def normalizedPathClass (x y : X) : Arrow x y := by
  classical exact if h : y = x then (Path.Homotopic.Quotient.refl x).cast rfl h
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)

@[simp] lemma normalizedPathClass_self (x : X) : normalizedPathClass x x = .refl x := by simp [normalizedPathClass]

def ofLoops (u : Loops X x →* G) : Transport X G where
  val {y z} p := u (toLoop (normalizedPathClass x y ▷ p ▷ (normalizedPathClass x z).symm))
  val_id _ := by simp
  val_trans p q := by rw [← map_mul u, ← toLoop_trans]; simp

@[simp] lemma loops_ofLoops (u : Loops X x →* G) : (ofLoops u).loops x = u := by
  ext p; simp [ofLoops]

/-- Gauge existence given loop agreement (up to one element `b`). -/
lemma exists_gauge (x : X) (b : G)
    (h : ∀ p : Arrow x x, S.val p = b * T.val p * b⁻¹) :
    ∃ k : X → G, S = T.gauge k ∧ k x = b := by
  let k (y : X) := (S.val (normalizedPathClass x y))⁻¹ * b * T.val (normalizedPathClass x y)
  refine ⟨k, ?_, by simp [k]⟩
  apply ext
  intro y z p
  have hv := h (normalizedPathClass x y ▷ p ▷ (normalizedPathClass x z).symm)
  simp only [val_trans, val_symm] at hv
  simp only [gauge_val, k]
  calc
    S.val p = (S.val (normalizedPathClass x y))⁻¹ * (S.val (normalizedPathClass x y) * (S.val p * (S.val (normalizedPathClass x z))⁻¹)) *
        S.val (normalizedPathClass x z) := by group
    _ = _ := by rw [hv]; group

lemma gauge_unique (x : X) {k k' : X → G} (e : k x = k' x) (h : T.gauge k = T.gauge k') : k = k' := by
  funext y
  have hv := congrArg (fun (S : Transport X G) => S.val (normalizedPathClass y x)) h
  simp only [gauge_val, e] at hv
  exact mul_right_cancel (mul_right_cancel hv)
end

end Transport
end
end AlgebraicTopology.VanKampen

end

end OAI
