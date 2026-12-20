module
public import OAI.NumberTheory.BSD.AG.Curve.Defs

/-!
# The unary division tower

`DT E` represents compatible divisions on the elliptic curve `E` at
all denominators. We use additive homomorphisms from ℚ into the curve
group, so no indexing of denominators is needed on points.

`cell E d` chooses the curve (`d = false`) or its tower (`d = true`).
This will be one factor of a marked stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits.EC (Geo)

variable {E : Geo} {X : Space} {R : LR}

private def extendDT (x : ℚ →+ Curve E R) :
    Family (fun S => ℚ →+ Curve E S) R := fun S i => {
  toFun q := (Curve E).through (x q) S i
  map_zero' := by
    rw [map_zero]
    have h : (Curve E).through (0 : Curve E R) = 0 :=
      ((Curve E).through_point _).unique
        ⟨(Curve E).plot_through _, (Curve E).through_id _⟩ ⟨AddSpace.plot_zero, rfl⟩
    rw [h]
    rfl
  map_add' p q := by
    rw [map_add]
    have h : (Curve E).through (x p + x q) =
        (Curve E).through (x p) + (Curve E).through (x q) :=
      ((Curve E).through_point _).unique
        ⟨(Curve E).plot_through _, (Curve E).through_id _⟩
        ⟨AddSpace.plot_add ((Curve E).plot_through _) ((Curve E).plot_through _),
          by simp⟩
    rw [h]
    rfl
}

@[implicit_reducible]
def DT (E : Geo) : Space where
  pt R := ℚ →+ Curve E R
  plot x := ∀ q, (Curve E).plot (fun R i => x R i q)
  plot_res h f q := (Curve E).plot_res (h q) f
  locality h q := (Curve E).locality fun R i => by
    obtain ⟨s, hs, h⟩ := h R i
    exact ⟨s, hs, fun f hf => h f hf q⟩
  through_point {R} x := by
    refine ⟨extendDT x, ⟨fun q => (Curve E).plot_through _, ?_⟩, ?_⟩
    · exact AddMonoidHom.ext fun q => (Curve E).through_id _
    · rintro y ⟨hy, hy0⟩
      funext S i
      apply AddMonoidHom.ext
      intro q
      have h : (fun T j => y T j q) = (Curve E).through (x q) :=
        ((Curve E).through_point _).unique
          ⟨hy q, by rw [hy0]⟩ ⟨(Curve E).plot_through _, (Curve E).through_id _⟩
      exact congrFun (congrFun h S) i

namespace DT

instance : AddSpace (DT E) where
  group _ := inferInstanceAs (AddCommGroup (ℚ →+ Curve E _))
  plot_zero _ := AddSpace.plot_zero
  plot_add hx hy q := AddSpace.plot_add (hx q) (hy q)
  plot_neg hx q := AddSpace.plot_neg (hx q)

def eval (E : Geo) (q : ℚ) : Hom (DT E) (Curve E) where
  app x := (show ℚ →+ _ from x) q
  plot h := h q

theorem ext {x y : DT E R}
    (h : ∀ q, eval E q x = eval E q y) : x = y := AddMonoidHom.ext h

def lift (f : ℚ →+ Hom X (Curve E)) : Hom X (DT E) where
  app x := (Hom.evalAdd x).comp f
  plot h q := (f q).plot h

@[simp] theorem eval_lift (f : ℚ →+ Hom X (Curve E)) (q : ℚ) :
    (eval E q).comp (lift f) = f q := rfl

end DT

/-- The curve, or its tower if `d`. -/
@[implicit_reducible]
def cell (E : Geo) : Bool → Space
  | false => Curve E
  | true => DT E

namespace cell

variable {d : Bool}

instance : ∀ {d}, AddSpace (cell E d)
  | false => inferInstanceAs (AddSpace (Curve E))
  | true => inferInstanceAs (AddSpace (DT E))

/-- Evaluate at q; on the ordinary curve use a multiple instead
(relevant case: q integral). -/
def evalQ (E : Geo) (d : Bool) (q : ℚ) : Hom (cell E d) (Curve E) :=
  match d with
  | false => ⌊q⌋ • Hom.id (Curve E)
  | true => DT.eval E q

@[simp] theorem evalQ_false_apply (q : ℚ) (x : Curve E R) :
    evalQ E false q x = ⌊q⌋ • x := rfl

@[simp] theorem evalQ_one_false (x : Curve E R) : evalQ E false 1 x = x := by simp

theorem ext {x y : cell E d R}
    (h : ∀ q, evalQ E d q x = evalQ E d q y) : x = y := by
  cases d
  · simpa using h 1
  · exact DT.ext h

@[simp] theorem evalQ_zero (E : Geo) (d : Bool) (q : ℚ) :
    evalQ E d q (0 : cell E d R) = 0 := by
  cases d
  · change ⌊q⌋ • (0 : Curve E R) = _
    rw [smul_zero]
  · rfl

@[simp] theorem evalQ_add (q : ℚ) (x y : cell E d R) :
    evalQ E d q (x+y) = evalQ E d q x + evalQ E d q y := by
  cases d
  · exact smul_add ⌊q⌋ (show Curve E R from x) y
  · rfl

open Classical in
/-- Build a map to the cell given a candidate family of evaluations.
If ordinary only the entry at 1 matters; otherwise this works when
the family is additive. -/
def lift (d : Bool) (f : ℚ → Hom X (Curve E)) : Hom X (cell E d) :=
  match d with
  | false => f 1
  | true =>
    if h : ∀ p q, f (p+q) = f p + f q then
      DT.lift {
        toFun := f
        map_zero' := by simpa using (h 0 0).symm
        map_add' := h }
    else 0

theorem lift_false (f : ℚ → Hom X (Curve E)) : lift false f = f 1 := rfl

theorem evalQ_lift_true {f : ℚ → Hom X (Curve E)}
    (h : ∀ p q, f (p+q) = f p + f q) (q : ℚ) :
    (evalQ E true q).comp (lift true f) = f q := by
  rw [lift, dite_eq_left h]
  rfl

end cell

end OAI.NumberTheory.BSD.AG
