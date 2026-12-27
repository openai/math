module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice

/-!
# Caps and viewed places

Family poles of Wide systems with the linear-budget control.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

instance : Controls (Wide.Pole (Place ℚ)) where
  controlled := Wide.PoleCtrl
  const := Wide.PoleCtrl.const
  add := Wide.PoleCtrl.add
  neg := Wide.PoleCtrl.neg
  ite p _ ha hb := ha.ite p hb
  reindex r hr ha := (ha.comp r).mono hr

instance : ControlsLattice (Wide.Pole (Place ℚ)) where
  sup := Wide.PoleCtrl.sup
  inf := Wide.PoleCtrl.inf

instance : ControlsSMul (Wide.Pole (Place ℚ)) where
  smul_control hc ha := Wide.PoleCtrl.smul ha hc

variable {I J : Type}

/-- Bundle of a controlled family of caps (pole vectors). -/
abbrev Caps (u : I → ℝ) := Ctrl u (Wide.Pole (Place ℚ))

end BSD.P4
namespace BSD.P2.Ctrl
open P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} (a b : Caps u)

theorem poleCtrl : Wide.PoleCtrl u a := a.controlled

def deg : Ctrl u ℝ := ⟨_,a.poleCtrl.degree⟩

@[simp] theorem deg_apply (i) : a.deg i = Wide.deg (a i) := rfl

@[simp] theorem deg_zero : (0 : Caps u).deg = 0 := by ext; simp

@[simp] theorem deg_add : (a+b).deg = a.deg + b.deg := by ext; simp

@[simp] theorem deg_neg : (-a).deg = -a.deg := by ext; simp

@[simp] theorem deg_sub : (a-b).deg = a.deg - b.deg := by ext; simp


theorem deg_mono : Monotone (fun a : Caps u => a.deg) :=
  fun _ _ h i => Wide.deg_mono (h i)

def uniform : Ctrl u Pole := ⟨_,a.poleCtrl.uniform⟩

@[simp] theorem uniform_apply (i) : a.uniform i = Pole.uniform (a i) := rfl

@[simp] theorem uniform_zero : (0 : Caps u).uniform = 0 :=
  Ctrl.ext (funext fun _ => Pole.uniform_zero)

@[simp] theorem uniform_add : (a+b).uniform = a.uniform + b.uniform :=
  Ctrl.ext (funext fun _ => Pole.uniform_add ..)

@[simp] theorem uniform_neg : (-a).uniform = -a.uniform :=
  Ctrl.ext (funext fun _ => Pole.uniform_neg ..)

@[simp] theorem uniform_sub : (a-b).uniform = a.uniform - b.uniform :=
  Ctrl.ext (funext fun _ => Pole.uniform_sub ..)

@[simp] theorem uniform_smul (c : Ctrl u ℝ) : (c • a).uniform = c • a.uniform :=
  Ctrl.ext (funext fun _ => Pole.uniform_smul ..)

@[simp] theorem uniform_le_uniform : a.uniform ≤ b.uniform ↔ a ≤ b :=
  forall_congr' fun _ => Pole.uniform_le

@[simp] theorem mass_uniform : mass a.uniform = a.deg :=
  Ctrl.ext (funext fun _ => Pole.width_uniform _)

end BSD.P2.Ctrl

namespace BSD.P4

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I J : Type}

/-- Family of places of controlled size. -/
@[ext] structure Places (u : I → ℝ) where
  val : I → Place ℚ
  ctrl : ExpLin u (fun i => (val i).sizeR)

namespace Places
variable {u : I → ℝ} {u' : J → ℝ} (v : Places u)

instance : CoeFun (Places u) (fun _ => I → Place ℚ) := ⟨val⟩

@[simp] theorem mk_apply (v : I → Place ℚ) (h i) :
    (mk v h : Places u) i = v i := rfl


def const (u : I → ℝ) (v : Place ℚ) : Places u := ⟨fun _ => v,.const ..⟩

@[simp] theorem const_apply (v i) : const u v i = v := rfl

instance : Nonempty (Places u) := ⟨const _ .two⟩

def reindex (r : J → I) (hr : Lin u' (u ∘ r)) : Places u' :=
  ⟨fun j => v (r j),(v.ctrl.comp r).mono hr⟩

@[simp] theorem reindex_apply (r : J → I) (hr : Lin u' (u ∘ r)) (j) :
    v.reindex r hr j = v (r j) := rfl

def spare : Places u :=
  ⟨fun i => (v i).spare,(ExpLin.const u 3).of_le' fun i => by
    simp only [Place.sizeR, Nat.abs_cast]
    exact_mod_cast Place.size_spare _⟩

@[simp] theorem spare_apply (i) : v.spare i = (v i).spare := rfl

def atBase : Ctrl u Pole :=
  ⟨_,Controlled.pole_atBase v.ctrl⟩

@[simp] theorem atBase_apply (i) : v.atBase i = Pole.atBase (v i) := rfl

variable (a b : Caps u) (x y : Ctrl u ℝ)

def single : Caps u :=
  ⟨_,Wide.PoleCtrl.single v.ctrl x.expLin⟩

@[simp] theorem single_apply (i) : v.single x i = Finsupp.single (v i) (x i) := rfl

@[simp] theorem deg_single : (v.single x).deg = x := by ext; simp

@[simp] theorem uniform_single : (v.single x).uniform = x • v.atBase :=
  Ctrl.ext (funext fun _ => Pole.uniform_single ..)


@[simp] theorem single_zero : v.single 0 = 0 := by ext; simp

@[simp] theorem single_add : v.single (x+y) = v.single x + v.single y := by ext; simp

@[simp] theorem single_neg : v.single (-x) = -v.single x := by ext; simp

@[simp] theorem single_sub : v.single (x-y) = v.single x - v.single y := by
  simp [sub_eq_add_neg]


@[simp] theorem single_nonneg : 0 ≤ v.single x ↔ 0 ≤ x :=
  forall_congr' fun _ => Finsupp.single_nonneg

@[simp] theorem single_le_single : v.single x ≤ v.single y ↔ x ≤ y := by
  rw [← sub_nonneg, ← single_sub,single_nonneg,sub_nonneg]


def get : Ctrl u ℝ := ⟨_,a.poleCtrl.eval v⟩

@[simp] theorem get_apply (i) : v.get a i = a i (v i) := rfl

@[simp] theorem get_zero : v.get 0 = 0 := rfl
@[simp] theorem get_add : v.get (a+b) = v.get a + v.get b := rfl
@[simp] theorem get_neg : v.get (-a) = -v.get a := rfl
@[simp] theorem get_sub : v.get (a-b) = v.get a - v.get b := rfl
@[simp] theorem get_sup : v.get (a ⊔ b) = v.get a ⊔ v.get b := rfl
@[simp] theorem get_inf : v.get (a ⊓ b) = v.get a ⊓ v.get b := rfl

theorem get_mono : Monotone v.get := fun _ _ h i => h i _

@[simp] theorem get_single : v.get (v.single x) = x := by ext; simp


theorem get_single_of_ne (w : Places u) (h : ∀ i, v i ≠ w i) :
    v.get (w.single x) = 0 := by ext; simp [h]

@[simp] theorem get_spare_single : v.get (v.spare.single x) = 0 :=
  v.get_single_of_ne _ _ (fun _ => (Place.spare_ne _).symm)


/-- Set a cap at the viewed place. -/
def set : Caps u := ⟨_,a.poleCtrl.update v.ctrl x.expLin⟩

@[simp] theorem set_apply (i) : v.set a x i = (a i).update (v i) (x i) := rfl

@[simp] theorem deg_set : (v.set a x).deg = a.deg + (x - v.get a) := by ext; simp

@[simp] theorem get_set : v.get (v.set a x) = x := by ext; simp [Wide.update_self_apply]

theorem set_eq : v.set a x = a + v.single (x - v.get a) := by
  ext i w; by_cases h : w = v i
  · simp [h,Wide.update_self_apply]
  · simp [Wide.update_of_ne _ _ h,h]

@[simp] theorem set_zero : v.set 0 x = v.single x := by simp [set_eq]

@[simp] theorem set_single : v.set (v.single x) y = v.single y := by
  rw [set_eq,get_single,single_sub,add_sub_cancel]

@[simp] theorem set_set : v.set (v.set a x) y = v.set a y := by
  simp [set_eq]; abel

@[simp] theorem set_get : v.set a (v.get a) = a := by simp [set_eq]


variable {a b x y} in
theorem set_mono (h : a ≤ b) (e : x ≤ y) : v.set a x ≤ v.set b y :=
  fun i => Wide.update_le_update (h i) _ (e i)

theorem decomp : a = v.single (v.get a) + v.set a 0 := by
  simp [set_eq]

theorem le_iff : a ≤ b ↔ v.get a ≤ v.get b ∧ v.set a 0 ≤ v.set b 0 :=
  ⟨fun h => ⟨v.get_mono h, v.set_mono h le_rfl⟩, fun h => by
    rw [v.decomp a,v.decomp b]
    exact add_le_add ((single_le_single ..).mpr h.1) h.2⟩

@[simp] theorem set_le_set : v.set a x ≤ v.set a y ↔ x ≤ y := by rw [v.le_iff]; simp


/-- Raise the total cap via this place. -/
def bump : Caps u :=
  a + v.single (max (x - a.deg) 0)

@[simp] theorem deg_bump : (v.bump a x).deg = max x a.deg := by
  simp [bump,add_sup]

theorem high_bump : x ≤ (v.bump a x).deg := by simp

theorem le_bump : a ≤ v.bump a x := by simp [bump]

@[simp] theorem get_spare_bump : v.get (v.spare.bump a x) = v.get a := by simp [bump]


/-- Put in a viewed cap, then raise away to a total threshold. -/
def high : Caps u :=
  v.spare.bump (v.single x) y

@[simp] theorem get_high : v.get (v.high x y) = x := by simp [high]

theorem high_high : y ≤ (v.high x y).deg := high_bump v.spare _ _

theorem le_high : v.single x ≤ v.high x y := le_bump v.spare _ _

end Places


namespace Caps

variable {u : I → ℝ} {a b : Caps u}

/-- Uniform placewise comparison suffices for controlled-place families;
in fact constants suffice. -/
theorem le_iff_get : a ≤ b ↔ ∀ v : Places u, v.get a ≤ v.get b :=
  ⟨fun h v => v.get_mono h, fun h i v => h (.const _ v) i⟩

theorem eq_of_get (h : ∀ v : Places u, v.get a = v.get b) : a = b :=
  le_antisymm (le_iff_get.mpr fun v => (h v).le) (le_iff_get.mpr fun v => (h v).ge)

end Caps
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
