module
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.C05.Mark.Alg
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C04.Herm.CastAdd

/-!
# Marker actions

Action of the entire algebra on the designated axes. For a single-axis action
use `Unit` for `κ`, with `inc` corresponding to the chosen axis.
Linearity over scalar structure, commutation with walls and cover are separate predicates.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open scoped GOp

variable {κ : Type} [Finite κ] {C : Stage} {I : Type*} [AddCommGroup I]

/-- Action by markers. -/
@[ext] structure MarkerAct (M : MarkAlg) (inc : Herm κ ℚ →+ I) (X : I → C.Obj) where
  op : M.Lbl κ → GOp X X
  deg (a) : (op a).deg = inc a.wt
  one : op 1 = 1
  mul (a b) : op (a * b) = op a * op b
  add {a b c : M.Lbl κ} (h : a.AddRel b c) (i j) :
    (op c).run i j = (op a).run i j + (op b).run i j

attribute [simp] MarkerAct.deg MarkerAct.one

namespace MarkerAct

variable {M : MarkAlg} {inc : Herm κ ℚ →+ I} {X Y Z : I → C.Obj}
variable (m : MarkerAct M inc X)

instance : CoeFun (MarkerAct M inc X) (fun _ => M.Lbl κ → GOp X X) := ⟨op⟩

theorem commute (a b) : Commute (m a) (m b) := by
  rw [Commute, SemiconjBy, ← m.mul, ← m.mul, mul_comm]

def hom : M.Lbl κ →* GOp X X := ⟨⟨m, m.one⟩, m.mul⟩

@[simp] theorem hom_apply (a) : m.hom a = m a := rfl
theorem pow (a) (n : ℕ) : m (a^n) = m a ^ n := map_pow m.hom a n

theorem zero_val {a : M.Lbl κ} (h : a.val = 0) (i j) : (m a).run i j = 0 :=
  (left_eq_add.mp (m.add (a := a) (b := a) (c := a) ⟨rfl, rfl, by simp [h]⟩ i j))

@[simp] theorem zero (W : Herm κ ℚ) (i j) : (m (M.zero W)).run i j = 0 := m.zero_val rfl i j

theorem neg (a) (i j) : (m (-a)).run i j = -(m a).run i j :=
  eq_neg_of_add_eq_zero_left ((m.add (a := -a) (b := a) (c := M.zero a.wt) ⟨rfl, rfl, by simp⟩ i j).symm.trans
    (m.zero _ i j))

/-- Linearity over base-field scalars. -/
def Linear (K : C.Scalars Kalg) : Prop :=
  ∀ r i, (m (M.scalar κ r)).run i i = K.map (X i) r

variable {m} in
theorem Linear.smul {K : C.Scalars Kalg} (h : m.Linear K)
    (r : Kalg) (a) (i j) :
    (m (r • a)).run i j = K.act r ((m a).run i j) := by
  have hx : r • a = M.scalar κ r * a :=
    MarkAlg.Lbl.ext (by simp) (by simp [Algebra.smul_def])
  rw [hx, m.mul, GOp.run_mul_left _ _ _ (show j + _ = j from by simp), h]
  rfl

/-- Intertwine marker actions. -/
def Intertwine (m' : MarkerAct M inc Y) (f : GOp X Y) : Prop :=
  ∀ a, f ∘g m a = m' a ∘g f

theorem intertwine (a) : m.Intertwine m (m a) := fun b => m.commute a b

theorem intertwine_one : m.Intertwine m 1 := by simpa using m.intertwine 1

section
variable {m} {m' : MarkerAct M inc Y} {f : GOp X Y}

theorem Intertwine.comp {m'' : MarkerAct M inc Z} {g : GOp Y Z} (hg : m'.Intertwine m'' g)
    (hf : m.Intertwine m' f) : m.Intertwine m'' (g ∘g f) := by
  intro p
  rw [GOp.assoc, hf, ← GOp.assoc, hg, GOp.assoc]

theorem Intertwine.inv (hf : m.Intertwine m' f) (hi : f.Iso) : m'.Intertwine m hi.inv := by
  intro p
  apply hi.1.cancel
  rw [← GOp.assoc, hi.comp_inv, ← GOp.assoc, hf, GOp.assoc, hi.comp_inv,
    GOp.one_comp, GOp.comp_one]

theorem intertwine_lift {r : ∀ i, X i ⟶ₒ Y i} :
    m.Intertwine m' (GOp.lift r) ↔
      ∀ a i j, r j ∘ₒ (m a).run i j = (m' a).run i j ∘ₒ r i := by
  constructor
  · intro h p i j
    simpa using congrArg (fun g => g.run i j) (h p)
  · intro h p
    exact GOp.ext (by simp) (by funext i j; simp [h])

end

variable {ι R : Type*}

/-- Commute with wall action. -/
def Commutes [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} (D : WallAct w X) : Prop :=
  ∀ a p, Commute (m a) (D p)

variable [Ring R] [StarRing R] [PartialOrder R]
variable {inc' : Herm κ ℚ →+ Herm ι R} {X' : Herm ι R → C.Obj}

/-- Cover condition (in ordinary matrix widths). -/
def Cover (m : MarkerAct M inc' X') : Prop :=
  ∀ ⦃a b : M.Lbl κ⦄, a.Pencil b →
    ∀ A, (A - inc' a.wt - inc' b.wt).PD → (m a).Cover (m b) A

end MarkerAct
end OAI.NumberTheory.BSD
