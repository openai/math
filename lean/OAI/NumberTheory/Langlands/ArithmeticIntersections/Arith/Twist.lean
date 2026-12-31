module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Twists

Core API for invertible line twists, budgeting generic arrows of bundles,
and the splitting predicate at places.
-/

@[expose] public section
noncomputable section

/-!
## The ordered abelian group of twists

A twist here is any invertible form on the generic unit. The order
corresponds to integrality of the generic identity. We use positive twists
(`0 ≤ D`) to define a class of bounded arrows in generic fibres.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith}

structure Twist (R : Arith) where
  form : R.UnitForm
  anti : R.UnitForm
  cancel : form + anti = 0

namespace Twist

variable (D E F : R.Twist)

@[ext] theorem ext {D E : R.Twist} (h : D.form = E.form) : D = E := by
  obtain ⟨d, d', hd⟩ := D
  obtain ⟨e, e', he⟩ := E
  cases (show d = e from h)
  congr
  calc
    _ = d' + (d + e') := by rw [he, add_zero]
    _ = e' := by rw [← add_assoc, add_comm d', hd, zero_add]

instance : Zero R.Twist :=
  ⟨⟨0, 0, add_zero _⟩⟩

instance : Add R.Twist :=
  ⟨fun D E => ⟨D.form + E.form, E.anti + D.anti, by
    rw [add_assoc, ← add_assoc E.form, E.cancel, zero_add, D.cancel]⟩⟩

instance : Neg R.Twist :=
  ⟨fun D => ⟨D.anti, D.form, (add_comm ..).trans D.cancel⟩⟩

instance : AddCommGroup R.Twist where
  add_zero _ := ext (add_zero _)
  zero_add _ := ext (zero_add _)
  add_comm _ _ := ext (add_comm ..)
  add_assoc _ _ _ := ext (add_assoc ..)
  neg_add_cancel D := ext (-D).cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : PartialOrder R.Twist := PartialOrder.lift form (fun _ _ => ext)

instance : IsOrderedAddMonoid R.Twist where
  add_le_add_left U V h X := add_le_add_left (show U.form ≤ V.form from h) X.form

@[simp] theorem form_zero : (0 : R.Twist).form = 0 := rfl

@[simp] theorem form_add : (D + E).form = D.form + E.form := rfl

def deg : ℝ := D.form.deg

end Twist

@[instance_reducible]
def Bundle.twist (A : R.Bundle) (D : R.Twist) : R.Bundle :=
  (A.tensor D.form.rep).reframe (tRUnit _)

/-- Arrow into target twisted by D. -/
def Bundle.Budget (A B : R.Bundle) (f : Mor A.gen B.gen) (D : R.Twist) : Prop :=
  A.Integral (B.twist D) f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-!
## Budget calculus
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} {A B C H : R.Bundle} {D E : R.Twist} {f g : Mor A.gen B.gen}

theorem form_twist (A : R.Bundle) (D : R.Twist) :
    (A.twist D).form = D.form +ᵥ A.form := by
  rw [Form.vadd_def']
  unfold twist
  rw [← reframe_form, ← tensor_form, Form.form_rep]

theorem Integral.twist (h : A.Integral B f) (D : R.Twist) :
    (A.twist D).Integral (B.twist D) f := by
  rw [← integral_form] at h ⊢
  rw [form_twist, form_twist]
  exact h.vadd le_rfl

@[simp] theorem integral_twist_iff :
    (A.twist D).Integral (B.twist D) f ↔ A.Integral B f := by
  refine ⟨fun h => ?_, fun h => h.twist D⟩
  simpa only [← integral_form, form_twist, ← add_vadd, ← Twist.form_add,
    neg_add_cancel, Twist.form_zero, zero_vadd] using h.twist (-D)

theorem budget_form_iff : A.Budget B f D ↔ A.form.Integral (D.form +ᵥ B.form) f := by
  rw [Budget, ← integral_form, form_twist]

@[simp] theorem budget_zero : A.Budget B f 0 ↔ A.Integral B f := by
  rw [budget_form_iff, Twist.form_zero, zero_vadd, integral_form]

theorem Integral.budget (h : A.Integral B f) : A.Budget B f 0 :=
  budget_zero.2 h

/-- Transport any budget to a source twist. -/
theorem Budget.move (h : A.Budget B f D) (E : R.Twist) :
    (A.twist E).Integral (B.twist (D + E)) f := by
  rw [budget_form_iff] at h
  rw [← integral_form, form_twist, form_twist, Twist.form_add, add_comm D.form, add_vadd]
  exact h.vadd le_rfl

theorem budget_twist_right :
    A.Budget (B.twist D) f E ↔ A.Budget B f (E + D) := by
  rw [budget_form_iff, budget_form_iff, form_twist, Twist.form_add, add_vadd]

theorem budget_twist_left :
    (A.twist D).Budget B f E ↔ A.Budget B f (E - D) := by
  rw [Budget, Budget, ← integral_twist_iff (D := D) (A := A) (B := B.twist (E - D))]
  rw [← integral_form, ← integral_form, form_twist, form_twist, form_twist, form_twist,
    ← add_vadd, ← Twist.form_add, add_sub_cancel]

theorem to_twist (A : R.Bundle) (D : R.Twist) :
    A.Budget (A.twist D) (aid _) (-D) := by
  rw [budget_twist_right, neg_add_cancel, budget_zero]
  exact A.integral_aid

theorem from_twist (A : R.Bundle) (D : R.Twist) :
    (A.twist D).Budget A (aid _) D :=
  integral_aid _

theorem Budget.seq {g : Mor B.gen C.gen} (h : A.Budget B f D) (k : B.Budget C g E) :
    A.Budget C (f ≫ₐ g) (D + E) := by
  rw [add_comm]
  exact Integral.seq (B := B.twist D) h (k.move D)

theorem Budget.tensor {g : Mor C.gen H.gen} (h : A.Budget B f D) (k : C.Budget H g E) :
    (A.tensor C).Budget (B.tensor H) (f ⊗ₐ g) (D + E) := by
  rw [budget_form_iff] at h k ⊢
  rw [← tensor_form, ← tensor_form, Twist.form_add, add_vadd,
    ← Form.tensor_vadd, ← Form.vadd_tensor]
  exact h.tensor k

theorem budget_bot : A.Budget B 0 D := Bundle.integral_zero ..

theorem Budget.add (h : A.Budget B f D) (k : A.Budget B g D) :
    A.Budget B (f + g) D := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := k
  exact ⟨f + g, map_add ..⟩

theorem integral_twist_mono (A : R.Bundle) (h : D ≤ E) :
    (A.twist D).Integral (A.twist E) (aid A.gen) := by
  rw [← integral_form, form_twist, form_twist]
  apply (Form.le_iff ..).mp
  exact Form.vadd_mono h le_rfl

theorem Budget.mono (h : A.Budget B f D) (k : D ≤ E) : A.Budget B f E := by
  have h' : A.Integral (B.twist E) (f ≫ₐ aid _) :=
    Integral.seq (B := B.twist D) h (integral_twist_mono B k)
  simpa only [Mor.seq_aid, Budget] using h'

theorem integral_twist (A : R.Bundle) (h : 0 ≤ D) :
    A.Integral (A.twist D) (aid _) :=
  A.integral_aid.budget.mono h

/-- Transition into effective twist. -/
def grow (A : R.Bundle) {D : R.Twist} (h : 0 ≤ D) : Mor A.obj (A.twist D).obj :=
  (A.integral_twist h).lift

@[simp] theorem map_grow (A : R.Bundle) {D : R.Twist} (h : 0 ≤ D) :
    A.map (A.twist D) (A.grow h) = aid _ :=
  Integral.map_lift _

/-- Arrow under a budget. -/
def Budget.lift (h : A.Budget B f D) : Mor A.obj (B.twist D).obj :=
  Integral.lift h

@[simp] theorem Budget.map_lift (h : A.Budget B f D) :
    A.map (B.twist D) h.lift = f :=
  Integral.map_lift (B := B.twist D) h

theorem grow_zero (A : R.Bundle) : (A.grow le_rfl).IsIso := by
  suffices h : (A.twist 0).Integral A ((IsoA.refl _).inv) from
    ((A.integral_twist le_rfl).liftIso (A := A) (B := A.twist 0) (e := .refl _) h).hom_isIso
  simp only [← Bundle.integral_form, Bundle.form_twist, Twist.form_zero, zero_vadd]
  exact Form.integral_aid _

theorem grow_add (A : R.Bundle) {D E : R.Twist} (d : 0 ≤ D) (e : 0 ≤ E) :
    ∃ i : IsoA ((A.twist D).twist E).obj (A.twist (D + E)).obj,
      A.grow (add_nonneg d e) = A.grow d ≫ₐ (A.twist D).grow e ≫ₐ i.hom := by
  let B := A.twist D
  let C := B.twist E
  let H := A.twist (D + E)
  have hc : C.form = H.form := by
    simp only [B, C, H, Bundle.form_twist, ← add_vadd, Twist.form_add, add_comm E.form]
  have hi : C.Integral H (IsoA.refl _).hom := by
    rw [← Bundle.integral_form, hc]
    exact Form.integral_aid _
  have hj : H.Integral C (IsoA.refl _).inv := by
    rw [← Bundle.integral_form, hc]
    exact Form.integral_aid _
  let i := hi.liftIso hj
  refine ⟨i, ?_⟩
  apply A.map_injective
  rw [Bundle.map_grow, Bundle.map_seq _ B, Bundle.map_seq _ C, Bundle.map_grow]
  rw [Bundle.map_grow, hi.map_liftIso_hom]
  rw [Mor.aid_seq, Mor.aid_seq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

/-!
## Splitting twists at a place
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable {R : Arith}

namespace Place

variable (v : Place R)

private theorem path_add' (a b : ℝ) :
    v.path (a + b) = v.path a + v.path b := by
  rw [path_add]
  rfl

def twist (a : ℝ) : R.Twist where
  form := v.path a
  anti := v.path (-a)
  cancel := by rw [← path_add', add_neg_cancel, path_zero]; rfl

@[simp] theorem twist_zero : v.twist 0 = 0 := Twist.ext v.path_zero

theorem twist_add (a b : ℝ) : v.twist (a + b) = v.twist a + v.twist b :=
  Twist.ext (v.path_add' a b)

@[simp] theorem twist_neg (a : ℝ) : v.twist (-a) = -v.twist a :=
  Twist.ext rfl

theorem twist_mono : Monotone v.twist :=
  v.path_mono

theorem twist_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ v.twist a :=
  v.twist_zero ▸ v.twist_mono ha

end Place

namespace Twist

variable {v : R.Place}

/-- Nonnegative twist whose transition is an iso on all windows. -/
structure Away (D : R.Twist) (v : R.Place) : Prop where
  nonneg : 0 ≤ D
  iso (A : R.Bundle) (a b : ℝ) : ((v.reduce a b).map (A.grow nonneg)).IsIso

/-- Locally a shift, up to away factors. -/
def Split (D : R.Twist) (v : R.Place) (a : ℝ) : Prop :=
  ∃ E F, Away E v ∧ Away F v ∧ D + F = v.twist a + E

theorem away_zero : Away 0 v := by
  refine ⟨le_rfl, fun A _ _ => AF.map_isIso _ ?_⟩
  exact A.grow_zero

theorem Away.add {D E : R.Twist} (d : Away D v) (e : Away E v) :
    Away (D + E) v := by
  refine ⟨add_nonneg d.nonneg e.nonneg, fun A a b => ?_⟩
  obtain ⟨i, p⟩ := A.grow_add d.nonneg e.nonneg
  rw [p, AF.map_seq, AF.map_seq]
  exact (d.iso ..).seq ((e.iso ..).seq ((v.reduce a b).map_isIso i.hom_isIso))

theorem split_path (a : ℝ) : Split (v.twist a) v a :=
  ⟨0, 0, away_zero, away_zero, rfl⟩

theorem Away.split {D : R.Twist} (d : Away D v) :
    Split D v 0 :=
  ⟨D, 0, d, away_zero, by rw [add_zero, Place.twist_zero, zero_add]⟩

theorem split_zero : Split 0 v 0 := away_zero.split

theorem Split.add {D E : R.Twist} {a b : ℝ} (d : Split D v a) (e : Split E v b) :
    Split (D + E) v (a + b) := by
  obtain ⟨D₁, D₂, x, y, h⟩ := d
  obtain ⟨E₁, E₂, x', y', h'⟩ := e
  refine ⟨_, _, x.add x', y.add y', ?_⟩
  rw [add_add_add_comm, h, h', Place.twist_add, add_add_add_comm]

theorem Split.cover {D : R.Twist} {a : ℝ} (d : Split D v a) :
    ∃ E, Away E v ∧ D ≤ v.twist a + E := by
  obtain ⟨E, F, x, y, h⟩ := d
  exact ⟨_, x, h ▸ le_add_of_nonneg_right y.nonneg⟩

theorem Split.neg {D : R.Twist} {a : ℝ} (d : Split D v a) :
    Split (-D) v (-a) := by
  obtain ⟨E, F, x, y, h⟩ := d
  refine ⟨_, _, y, x, ?_⟩
  rw [Place.twist_neg]
  apply add_left_cancel (a := D)
  rw [add_neg_cancel_left, add_left_comm D, h, neg_add_cancel_left]

end Twist
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
