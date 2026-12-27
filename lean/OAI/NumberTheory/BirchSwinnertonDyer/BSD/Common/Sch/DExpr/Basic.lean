module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineDifferential
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Differential expressions: pullback, base change, constant coefficients, vanishing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.DExpr

open CategoryTheory AlgebraicGeometry

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R} {n : ℕ}

/-- Pullback. -/
def pull (e : Y.DExpr n) (u : X ⟶ Y) : X.DExpr n :=
  e.map fun p => (u.pullFun p.1, fun i => u.pullFun (p.2 i))

/-- Base change. -/
def bc (e : X.DExpr n) (a : R →+* S) : (X.bc a).DExpr n :=
  e.map fun p => (X.funcBc a p.1, fun i => X.funcBc a (p.2 i))

/-- Multiply by base constant. -/
def coef (e : X.DExpr n) (t : R) : X.DExpr n :=
  e.scale (algebraMap R X.Func t)

/-- Wedge product by concatenation. See `QP.ink_wedge` on smooth forms. -/
def wedge {m : ℕ} (e : X.DExpr n) (g : X.DExpr m) : X.DExpr (n+m) :=
  e.flatMap fun p => g.map fun q => (p.1 * q.1, Fin.append p.2 q.2)

/-- Degree-0 expression. -/
def ofFunc (f : X.Func) : X.DExpr 0 := [(f, Fin.elim0)]

lemma alt_ofFunc (f : X.Func) {a : R →+* S} (x : X.pt a) (v) :
    (ofFunc f).alt x v = X.eval x f := by
  simp [ofFunc, alt_cons]

section pull
variable (e : Y.DExpr n) (u : X ⟶ Y)

@[simp] theorem pull_nil : pull ([] : Y.DExpr n) u = [] := rfl
theorem pull_cons (p) :
    pull (p :: e) u = (u.pullFun p.1, fun i => u.pullFun (p.2 i)) :: e.pull u := rfl

@[simp] theorem pull_id : e.pull (𝟙 Y) = e := by
  simp [pull]

theorem pull_comp (v : Z ⟶ X) :
    e.pull (v ≫ u) = (e.pull u).pull v := by
  simp [pull, pullFun_comp, Function.comp_def]

theorem pull_append (e' : Y.DExpr n) :
    pull (e ++ e') u = e.pull u ++ e'.pull u := List.map_append

theorem pull_scale (f : Y.Func) :
    (e.scale f).pull u = (e.pull u).scale (u.pullFun f) := by
  simp [pull, scale, Function.comp_def]

theorem pull_coef (t : R) :
    (e.coef t).pull u = (e.pull u).coef t := by
  simp [coef, pull_scale]

theorem d_pull :
    (e.pull u).d = e.d.pull u := by
  simp only [d, pull, List.map_map, Function.comp_def, map_one]
  apply List.map_congr_left
  intro p _
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem alt_pull {a : R →+* S} (x : X.pt a) (v) :
    (e.pull u).alt x v = e.alt (u.app a x) (fun i => u.tangent x (v i)) := by
  induction e with
  | nil => simp
  | cons p e ih =>
    rw [pull_cons, alt_cons, alt_cons, ih, eval_pullFun]
    simp only [deval_pullFun]
end pull

variable (e : X.DExpr n)
section bc
variable (a : R →+* S)

theorem funcBc_id (f : X.Func) :
    X.funcBc (RingHom.id R) f = f :=
  func_ext fun x => eval_funcBc _ x f

theorem funcBc_comp (b : S →+* T) (f : X.Func) :
    X.funcBc (b.comp a) f = (X.bc a).funcBc b (X.funcBc a f) :=
  func_ext fun x => (eval_funcBc _ x f).trans
    ((eval_funcBc _ _ _).trans (eval_funcBc _ _ _)).symm

theorem funcBc_pullFun (u : Y ⟶ X) (f : X.Func) :
    Y.funcBc a (u.pullFun f) = (u.bc a).pullFun (X.funcBc a f) :=
  func_ext fun _ => by
    rw [eval_funcBc, eval_pullFun, eval_pullFun, eval_funcBc]; rfl

@[simp] theorem bc_nil : bc ([] : X.DExpr n) a = [] := rfl

theorem bc_cons (p) :
    bc (p :: e) a = (X.funcBc a p.1, fun i => X.funcBc a (p.2 i)) :: e.bc a := rfl

theorem bc_id : e.bc (RingHom.id R) = e := by
  simp [bc, funcBc_id]

theorem bc_comp (b : S →+* T) :
    e.bc (b.comp a) = (e.bc a).bc b := by
  simp [bc, funcBc_comp, Function.comp_def]

theorem bc_pull (u : Y ⟶ X) :
    (e.pull u).bc a = (e.bc a).pull (u.bc a) := by
  simp [pull, bc, funcBc_pullFun, Function.comp_def]

theorem bc_append (e' : X.DExpr n) :
    bc (e ++ e') a = e.bc a ++ e'.bc a := List.map_append

theorem bc_scale (f : X.Func) :
    (e.scale f).bc a = (e.bc a).scale (X.funcBc a f) := by
  simp [bc, scale, Function.comp_def]

theorem bc_coef (t : R) :
    (e.coef t).bc a = (e.bc a).coef (a t) := by
  simp [coef, bc_scale]

theorem d_bc :
    (e.bc a).d = e.d.bc a := by
  simp only [d, bc, List.map_map, Function.comp_def, map_one]
  apply List.map_congr_left
  intro p _
  congr 1
  funext i
  cases i using Fin.cases <;> simp

theorem alt_bc {b : S →+* T} (x : (X.bc a).pt b) :
    (e.bc a).alt x = e.alt (a := b.comp a) x := by
  induction e with
  | nil => simp
  | cons p e ih =>
    ext v
    refine Eq.trans ?_ (alt_cons (a := b.comp a) x p e v).symm
    rw [bc_cons, alt_cons, eval_funcBc, ih]
    simp only [deval_funcBc]
    rfl
end bc

variable {a : R →+* S}

theorem alt_map {b : R →+* T} {x : X.pt a} {y : X.pt b}
    (i : S →+* T) (hi : i.comp a = b) (h : X.map i hi x = y) (v : Fin n → X.Tangent x) :
    e.alt y (fun j => X.tangentMap i hi h (v j)) = i (e.alt x v) := by
  subst y
  induction e with
  | nil => simp
  | cons p e ih =>
    simp only [alt_cons, eval_map_apply, deval_map, ih, map_add, map_mul, RingHom.map_det]
    rfl

@[simp] theorem d_nil : d ([] : X.DExpr n) = [] := rfl
theorem d_cons (p) : d (p :: e) = (1, Fin.cons p.1 p.2) :: e.d := rfl
theorem d_append (e' : X.DExpr n) : d (e ++ e') = e.d ++ e'.d := List.map_append

theorem alt_d_d (x : X.pt a) : e.d.d.alt x = 0 := by
  induction e with
  | nil => simp
  | cons p e ih =>
    ext v
    rw [d_cons, d_cons, alt_cons, ih,
      Matrix.det_eq_zero_of_column_eq_zero 0 (by simp)]
    simp

theorem alt_coef (t : R) (x : X.pt a) :
    (e.coef t).alt x = a t • e.alt x := by
  rw [coef, alt_scale, eval_algebraMap]

private theorem det_first
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) S) (s : S)
    (h : ∀ i, A i 0 = s * B i 0)
    (h' : ∀ i j, A i (Fin.succ j) = B i (Fin.succ j)) :
    A.det = s * B.det := by
  have : A = B.updateCol 0 (s • fun i => B i 0) := by
    ext i j
    cases j using Fin.cases <;> simp [h, h']
  rw [this, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]

theorem alt_d_coef (t : R) (x : X.pt a) :
    (e.coef t).d.alt x = a t • e.d.alt x := by
  induction e with
  | nil => simp [coef, scale]
  | cons p e ih =>
    have he : coef (p :: e) t = (t • p.1, p.2) :: coef e t := by
      rw [Algebra.smul_def]; rfl
    ext v
    simp only [he, d_cons, alt_cons, ih, AlternatingMap.smul_apply,
      map_one, one_mul, smul_eq_mul, mul_add]
    apply congrArg (· + _)
    apply det_first
    · simp [deval_smul]
    · simp

/-! ### Vanishing and closedness

Plate works complex-evaluation-wise; the tests intentionally use complex
points only (even if the base has nilpotents). -/

/-- Zero at all complex points. -/
def Vanish : Prop :=
  ∀ (r : R →+* ℂ) (x : X.pt r), e.alt x = 0

/-- Closed (its differential vanishes). -/
def Closed : Prop := e.d.Vanish

@[simp] theorem vanish_nil : Vanish ([] : X.DExpr n) :=
  fun _ x => alt_nil x

@[simp] theorem closed_nil : Closed ([] : X.DExpr n) :=
  vanish_nil

theorem closed_d : e.d.Closed := fun _ x => e.alt_d_d x

variable {e} {e' : X.DExpr n}

theorem Vanish.append (h : e.Vanish) (h' : e'.Vanish) :
    Vanish (e ++ e') := by
  intro r x
  rw [alt_append, h r x, h' r x, add_zero]

theorem Closed.append (h : e.Closed) (h' : e'.Closed) :
    Closed (e ++ e') := by
  rw [Closed, d_append]; exact Vanish.append h h'

theorem Vanish.scale (h : e.Vanish) (f : X.Func) :
    (e.scale f).Vanish := by
  intro r x
  rw [alt_scale, h r x, smul_zero]

theorem Vanish.coef (h : e.Vanish) (t : R) :
    (e.coef t).Vanish := h.scale _

theorem Closed.coef (h : e.Closed) (t : R) :
    (e.coef t).Closed := by
  intro r x
  rw [alt_d_coef, h r x, smul_zero]

theorem Vanish.bc (h : e.Vanish) (a : R →+* S) :
    (e.bc a).Vanish := by
  intro r x
  rw [alt_bc, h]

theorem Closed.bc (h : e.Closed) (a : R →+* S) :
    (e.bc a).Closed := by
  rw [Closed, d_bc]; exact Vanish.bc h a

theorem Vanish.pull (h : e.Vanish) (u : Y ⟶ X) :
    (e.pull u).Vanish := by
  intro r x
  ext v
  rw [alt_pull, h]
  rfl

theorem Closed.pull (h : e.Closed) (u : Y ⟶ X) :
    (e.pull u).Closed := by
  rw [Closed, d_pull]; exact Vanish.pull h u

variable (e)

/-- Automatic vanishing above top degree. -/
theorem vanish_gt (d : ℕ) [SmoothOfRelativeDimension d X.scheme.hom] (h : d < n) :
    e.Vanish := by
  intro r x
  have := SmoothOfRelativeDimension.smooth d X.scheme.hom
  have := X.tangent_finite_local x
  ext v
  apply AlternatingMap.map_linearDependent
  intro hli
  have hv := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, X.finrank_tangent d] at hv
  exact not_le.mpr h hv

/-- Closedness in top degree. -/
theorem closed_top [SmoothOfRelativeDimension n X.scheme.hom] :
    e.Closed := e.d.vanish_gt n n.lt_succ_self

variable {K : Type} [Field K] {X : Sch K} [X.Aff] [Smooth X.scheme.hom]

/-- Test vanishing at one embedding. -/
theorem vanish_iff (r : K →+* ℂ) (e : X.DExpr n) :
    e.Vanish ↔ ∀ x : X.pt r, e.alt x = 0 := by
  refine ⟨fun h => h r, fun h s x => ?_⟩
  rw [alt_algClosed_ext r e [] h, alt_nil]

theorem closed_iff (r : K →+* ℂ) (e : X.DExpr n) :
    e.Closed ↔ ∀ x : X.pt r, e.d.alt x = 0 :=
  vanish_iff r _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.DExpr
