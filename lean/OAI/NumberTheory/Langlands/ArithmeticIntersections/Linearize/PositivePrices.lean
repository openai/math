module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RowSym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.UpgradeAPI
public import OAI.NumberTheory.Langlands.DegreeAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RowCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Extending price input to all wires

The generic LMS supplies degrees only at positive rows. We also derive
the edge degree from the rectangle and complementary stripe rules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Elim
open scoped Ac

section

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

/-- If the degree supermodularity relation on x,y is saturated and y
rational, y can be replaced by anything between x∧y and y. -/
theorem edge_sandwich (D : Degree L) {x y z : L} (hy : D y ≠ ⊥)
    (ex : D (x ⊓ y) + D (x ⊔ y) = D x + D y)
    (h₁ : x ⊓ y ≤ z) (h₂ : z ≤ y) :
    D (z ⊔ x) + D (x ⊓ y) = D z + D x := by
  refine le_antisymm ?_ ?_
  · have c : AddLECancellable (D y) := by
      rw [← EReal.coe_toReal (D.ne_top _) hy]
      apply EReal.addLECancellable_coe
    apply c.add_le_add_iff_right.mp
    have h := D.supermod (z ⊔ x) y
    rw [sup_inf_assoc_of_le x h₂, sup_eq_left.mpr h₁, sup_comm z, sup_assoc,
      sup_eq_right.mpr h₂, sup_comm x z] at h
    calc
      _ = (D (z ⊔ x) + D y) + D (x ⊓ y) := add_right_comm ..
      _ ≤ (D (x ⊔ y) + D z) + D (x ⊓ y) := add_le_add h le_rfl
      _ = _ := by rw [add_assoc (D z), ← ex]; ac_rfl
  · have m : z ⊓ x = x ⊓ y :=
      le_antisymm (le_inf inf_le_right (inf_le_left.trans h₂)) (le_inf h₁ inf_le_left)
    rw [← m]
    exact D.supermod ..

end

variable {C : Ac.{0}} [Tensor C] {W : WireSys C} {X Y : C}

/-- Rectangle and complementary stripe. -/
def GridLaw (D : Degree (W.pred X)) (E : Degree (W.pred Y))
    (F : Degree (W.pred (X ⊗ₒ Y))) : Prop :=
  ∀ ⦃p q⦄, D p ≠ ⊥ → E q ≠ ⊥ →
    F (W.ten.rect p q) = ↑((D p).toReal * rk q + rk p * (E q).toReal) ∧
    F (W.ten.rect p q) + F (W.ten.cyl Y p ⊔ W.ten.lcyl X q) =
      F (W.ten.cyl Y p) + F (W.ten.lcyl X q)

namespace GridLaw

variable {D : Degree (W.pred X)} {E : Degree (W.pred Y)}
  {F : Degree (W.pred (X ⊗ₒ Y))} (g : GridLaw D E F)
  {p p' : W.pred X} {q : W.pred Y}

include g

theorem cyl (hp : D p ≠ ⊥) :
    F (W.ten.cyl Y p) = ↑((D p).toReal * W.mass Y + rk p * E.total) := by
  rw [← TensorPP.rect_top]
  exact (g hp E.top_ne_bot).1

theorem lcyl (hq : E q ≠ ⊥) :
    F (W.ten.lcyl X q) = ↑(D.total * rk q + W.mass X * (E q).toReal) := by
  rw [← TensorPP.top_rect]
  exact (g D.top_ne_bot hq).1

theorem total : F.total = D.total * W.mass Y + W.mass X * E.total := by
  apply EReal.coe_eq_coe_iff.mp
  rw [Degree.coe_total, ← W.ten.cyl_top Y]
  exact g.cyl D.top_ne_bot

theorem edge (h : p ≤ p') (hp : D p ≠ ⊥) (hp' : D p' ≠ ⊥) (hq : E q ≠ ⊥) :
    F (W.ten.edge p p' q) =
      ↑((W.mass Y - rk q) * (D p).toReal + rk q * (D p').toReal +
        (rk p * E.total + (rk p' - rk p) * (E q).toReal)) := by
  have h₀ : F (W.ten.lcyl X q) ≠ ⊥ := by rw [g.lcyl hq]; exact EReal.coe_ne_bot _
  have eq : F (W.ten.edge p p' q) + F (W.ten.rect p q) =
      F (W.ten.rect p' q) + F (W.ten.cyl Y p) :=
    edge_sandwich F h₀ (g hp hq).2 (W.ten.rect_mono h le_rfl) inf_le_right
  rw [(g hp hq).1, (g hp' hq).1, g.cyl hp] at eq
  rw [← @EReal.add_sub_cancel_right (F (W.ten.edge p p' q))
      ((D p).toReal * rk q + rk p * (E q).toReal), eq, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  ring

end GridLaw

variable [Rows C]

/-- Initial pricing only at positive rows. -/
structure RowPrices (S : RowSym C) (W : WireSys C) [W.Complete] where
  d {A} : S.Pt A → Degree (W.pred A.obj)
  same_rat {A} (x y : S.Pt A) (p) : d x p ≠ ⊥ → d y p ≠ ⊥
  dense {A} (x : S.Pt A) : Dense {p | d x p ≠ ⊥}
  act {A B} (e : Row.Iso A B) (x : S.Pt A) (p) :
    d (S.act e x) (W.map e.hom p) = d x p
  sum {A B} (h : Row.Same A B) (x : S.Pt A) (y : S.Pt B) (p q) :
    d (S.sum h x y) (W.prod p q) = d x p + d y q
  grid {A B} (x : S.Pt A) (y : S.Pt B) : GridLaw (d x) (d y) (d (S.mul x y))
  N {A} : S.Pt A → Prop
  N_neutral {A} {x : S.Pt A} : N x → (d x).Neutral
  N_exists (A) : ∃ x : S.Pt A, N x
  N_mul {A B} {x : S.Pt A} {y : S.Pt B} : N x → N y → N (S.mul x y)
  K {A} : S.Pt A → S.Pt A → ℝ
  lip {A B} (x : S.Pt A) (y z : S.Pt B) {p q}
      (hp : d (S.mul x y) p ≠ ⊥) (hq : d (S.mul x y) q ≠ ⊥) :
    (d (S.mul x z) p).toReal - (d (S.mul x y) p).toReal ≤
      (d (S.mul x z) q).toReal - (d (S.mul x y) q).toReal + K y z * dist p q

namespace RowPrices

variable [Rows.Regular C] [W.Complete] {S : RowSym C} (R : RowPrices S W)

def degree : S.symbols.sym X → Degree (W.pred X) :=
  wireCases X (fun _ _ _ => 0) fun A x => R.d ((S.lab A).symm x)

def neutral : S.symbols.sym X → Prop :=
  wireCases X (fun _ _ _ => True) fun A x => R.N ((S.lab A).symm x)

def cost : S.symbols.sym X → S.symbols.sym X → ℝ :=
  wireCases X (fun _ _ _ _ => 0) fun A x y => R.K ((S.lab A).symm x) ((S.lab A).symm y)

theorem degree_lab {A} (x : S.Pt A) :
    R.degree (S.lab A x) = R.d x := by simp [degree]

theorem neutral_lab {A} (x : S.Pt A) : R.neutral (S.lab A x) ↔ R.N x := by simp [neutral]

theorem degree_zero (h : IsZeroA X) (x : S.symbols.sym X) :
    R.degree x = 0 := by rw [degree, wireCases_zero _ _ h]

theorem neutral_zero (h : IsZeroA X) (x : S.symbols.sym X) :
    R.neutral x := by rw [neutral, wireCases_zero _ _ h]; trivial

theorem degree_match {x : S.symbols.sym X} {y : S.symbols.sym Y} {e : IsoA X Y}
    (h : S.symbols.Match e x y) (p) :
    R.degree y (W.map e.hom p) = R.degree x p := by
  cases X using wireCases with
  | zero _ k => rw [R.degree_zero k, R.degree_zero (k.of_iso e.symm)]; rfl
  | row A =>
    cases Y using wireCases with
    | zero _ k => exact (A.not_isZero (k.of_iso e)).elim
    | row B =>
      obtain ⟨x, rfl⟩ := (S.lab A).surjective x
      obtain ⟨y, rfl⟩ := (S.lab B).surjective y
      obtain rfl := (S.lab_match (RowSym.rowiso A B e) x y).mp h
      rw [degree_lab, degree_lab]
      exact R.act ..

theorem grid_degree (x : S.symbols.sym X) (y : S.symbols.sym Y) :
    GridLaw (R.degree x) (R.degree y) (R.degree (S.symbols.tensor x y)) := by
  cases X using wireCases
  · rename_i h
    rw [R.degree_zero h, R.degree_zero (zeroTensor h _)]
    intro p q _ _
    rw [RowCyl.pred_unique W.toPP h p ⊥]
    simp
  cases Y using wireCases
  · rename_i h
    rw [R.degree_zero h, R.degree_zero (tensorZero _ h)]
    intro p q _ _
    rw [RowCyl.pred_unique W.toPP h q ⊥]
    simp
  rename_i A B
  obtain ⟨x, rfl⟩ := (S.lab A).surjective x
  obtain ⟨y, rfl⟩ := (S.lab B).surjective y
  erw [← S.lab_mul, degree_lab, degree_lab, degree_lab]
  exact R.grid x y

def pricing : Pricing S.symbols W where
  degree := R.degree
  same_rat {X} x y p := by
    cases X using wireCases with
    | zero _ h => rw [R.degree_zero h, R.degree_zero h]; exact id
    | row A =>
      rw [degree, wireCases_obj]
      exact R.same_rat _ _ _
  degree_prod {X Y} x y p q := by
    cases X using wireCases
    · rename_i h
      rw [RowCyl.pred_unique W.toPP h p ⊥, PP.bot_prod, Degree.bot, zero_add]
      exact R.degree_match (S.match_inr h x y) q
    cases Y using wireCases
    · rename_i h
      rw [RowCyl.pred_unique W.toPP h q ⊥, PP.prod_bot, Degree.bot, add_zero]
      exact R.degree_match (S.match_inl h x y) p
    rename_i A B
    obtain ⟨x, rfl⟩ := (S.lab A).surjective x
    obtain ⟨y, rfl⟩ := (S.lab B).surjective y
    erw [← S.lab_sum (A.same B), degree_lab, degree_lab, degree_lab]
    exact R.sum ..
  degree_match := R.degree_match
  le_cyl x y p h := by
    rw [(R.grid_degree x y).cyl h, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
      EReal.coe_toReal ((R.degree x).ne_top p) h, Degree.coe_total, mul_comm ((R.degree y) ⊤)]

theorem total_unit : (R.degree (S.symbols.base (tUnit C))).total = 0 := by
  let x := S.symbols.base (tUnit C)
  have h := R.degree_match (S.symbols.match_tLUnit x) ⊤
  rw [PP.map_hom_top, ← Degree.coe_total, ← Degree.coe_total, EReal.coe_eq_coe_iff] at h
  change (R.degree x).total = (R.degree (S.symbols.tensor x x)).total at h
  rw [(R.grid_degree x x).total, W.mass_unit] at h
  change (R.degree x).total = 0
  linarith

theorem lip_degree (x : S.symbols.sym X) (y z : S.symbols.sym Y) {p q}
    (hp : R.degree (S.symbols.tensor x y) p ≠ ⊥)
    (hq : R.degree (S.symbols.tensor x y) q ≠ ⊥) :
    (R.degree (S.symbols.tensor x z) p).toReal - (R.degree (S.symbols.tensor x y) p).toReal ≤
      (R.degree (S.symbols.tensor x z) q).toReal - (R.degree (S.symbols.tensor x y) q).toReal +
        R.cost y z * dist p q := by
  cases X using wireCases
  · rw [RowCyl.pred_unique W.toPP (zeroTensor ‹_› _) p q, dist_self, mul_zero, add_zero]
  cases Y using wireCases
  · rw [RowCyl.pred_unique W.toPP (tensorZero _ ‹_›) p q, dist_self, mul_zero, add_zero]
  rename_i A B
  obtain ⟨x, rfl⟩ := (S.lab A).surjective x
  obtain ⟨y, rfl⟩ := (S.lab B).surjective y
  obtain ⟨z, rfl⟩ := (S.lab B).surjective z
  revert hp hq
  erw [← S.lab_mul, ← S.lab_mul, degree_lab, degree_lab]
  rw [cost, wireCases_obj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact R.lip x y z

def initial [W.Independent] : Initial S.symbols W where
  P := R.pricing
  independent := inferInstance
  complete := inferInstance
  denseRat X := by
    change Dense {p | R.degree (S.symbols.base X) p ≠ ⊥}
    cases X using wireCases with
    | zero _ h =>
      rw [R.degree_zero h]
      simp
    | row A =>
      rw [degree, wireCases_obj]
      exact R.dense _
  N := R.neutral
  N_neutral {X} {x} h := by
    change (R.degree x).Neutral
    cases X using wireCases with
    | zero _ k => rw [R.degree_zero k]; exact ⟨fun _ => le_rfl, rfl⟩
    | row A =>
      obtain ⟨x, rfl⟩ := (S.lab A).surjective x
      rw [degree_lab]
      exact R.N_neutral ((R.neutral_lab x).mp h)
  N_exists X := by
    cases X using wireCases with
    | zero _ h => exact ⟨S.symbols.base _, R.neutral_zero h _⟩
    | row A =>
      obtain ⟨x, hx⟩ := R.N_exists A
      exact ⟨_, (R.neutral_lab x).mpr hx⟩
  N_tensor {X Y} {x y} hx hy := by
    cases X using wireCases
    · exact R.neutral_zero (zeroTensor ‹_› _) _
    cases Y using wireCases
    · exact R.neutral_zero (tensorZero _ ‹_›) _
    rename_i A B
    obtain ⟨x, rfl⟩ := (S.lab A).surjective x
    obtain ⟨y, rfl⟩ := (S.lab B).surjective y
    erw [← S.lab_mul, neutral_lab]
    exact R.N_mul ((R.neutral_lab x).mp hx) ((R.neutral_lab y).mp hy)
  total_unit := R.total_unit
  total_tensor x y := (R.grid_degree x y).total
  edge x y _ _ _ h hp hp' hq :=
    (R.grid_degree x y).edge h (hp.ne_bot x) (hp'.ne_bot x) (hq.ne_bot y)
  K := R.cost
  lip x y z _ _ hp hq :=
    R.lip_degree x y z (hp.ne_bot _) (hq.ne_bot _)

theorem initial_degree [W.Independent] {A} (x : S.Pt A) :
    R.initial.P.degree (S.lab A x) = R.d x := R.degree_lab x

theorem initial_N [W.Independent] {A} (x : S.Pt A) :
    R.initial.N (S.lab A x) ↔ R.N x := R.neutral_lab x

end RowPrices
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
