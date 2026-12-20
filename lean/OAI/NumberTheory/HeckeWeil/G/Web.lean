module
public import OAI.NumberTheory.HeckeWeil.G.Frame
public import OAI.NumberTheory.HeckeWeil.AR.Present

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR

/-- A system of pointed metric spaces with separately isometric tensor.
The unit space need not be trivial! -/
structure Web (F : Frame) where
  Pt : F → Type 1
  [zero : ∀ A, Zero (Pt A)]
  [metric : ∀ A, MetricSpace (Pt A)]
  act : ∀ {A B}, (A ⟶ᵍ B) → Pt A → Pt B
  ten : ∀ {A B}, Pt A → Pt B → Pt (A ▣ B)
  act_id {A} (x : Pt A) : act (F.id A) x = x
  act_seq {A B C : F} (g : A ⟶ᵍ B) (h : B ⟶ᵍ C) (x : Pt A) :
    act (g ≫ᵍ h) x = act h (act g x)
  act_par {A B C D : F} (g : A ⟶ᵍ B) (h : C ⟶ᵍ D) (x : Pt A) (y : Pt C) :
    act (g ⊠ᵍ h) (ten x y) = ten (act g x) (act h y)
  act_swap {A B} (x : Pt A) (y : Pt B) : act (F.swap A B) (ten x y) = ten y x
  act_assoc {A B C} (x : Pt A) (y : Pt B) (z : Pt C) :
    act (F.assoc A B C) (ten (ten x y) z) = ten x (ten y z)
  act_unitor {A} (x : Pt A) : act (F.unitor A) (ten x 0) = x
  act_zero {A B : F} (g : A ⟶ᵍ B) : act g 0 = 0
  dist_act {A B : F} (g : A ⟶ᵍ B) (x y : Pt A) :
    dist (act g x) (act g y) = dist x y
  ten_zero (A B) : ten (0 : Pt A) (0 : Pt B) = 0
  dist_ten_r {A B} (x x' : Pt A) (y : Pt B) :
    dist (ten x y) (ten x' y) = dist x x'

attribute [instance] Web.zero Web.metric

variable {F : Frame}

instance : CoeFun (Web F) (fun _ => F → Type 1) := ⟨Web.Pt⟩

scoped infixr:72 " ⊗ᵍ " => Web.ten _
scoped infixr:73 " ▷ᵍ " => Web.act _

variable {A B : F} {W : Web F}

/-- Origin with register specified. -/
abbrev Web.o (W : Web F) (A : F) : W A := 0

def Center (x : W A) : Prop := size (x ⊗ᵍ x) ^ 2 = 2 * size x ^ 2

/-- Isometric embedding in some complete CAT space. -/
class Curved (W : Web F) : Prop where
  ambient (A : F) : ∃ (X : Type 1) (_ : Cat X) (f : W A → X), Isometry f

class CompleteCat (W : Web F) : Prop where
  comparison (A : F) : OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (W A)
  complete (A : F) : CompleteSpace (W A)

instance [CompleteCat W] : Cat (W A) where
  comparison := CompleteCat.comparison A
  complete := CompleteCat.complete A

instance [CompleteCat W] : Curved W where
  ambient _ := ⟨_, inferInstance, id, isometry_id⟩

/-- WBT extension of specified Cat. -/
structure LatKit (X : Type*) (c : Cat X) where
  data : WBT X
  eq : data.toCat = c

abbrev LatKit.of (X : Type*) [w : WBT X] : LatKit X inferInstance := ⟨w, rfl⟩

/-- Reassemble WBT structure definitionally agreeing with `c`. -/
abbrev LatKit.wbt {X : Type*} {c : Cat X} (k : LatKit X c) : WBT X :=
  { k.data with
    toCat := c
    len_zero := by obtain ⟨w, rfl⟩ := k; exact w.len_zero
    dist_sq_shift := by obtain ⟨w, rfl⟩ := k; exact w.dist_sq_shift
    dist_sq_sort := by obtain ⟨w, rfl⟩ := k; exact w.dist_sq_sort }

/-- WBT structures on a web. -/
class LatData (W : Web F) extends CompleteCat W where
  kit (A : F) : LatKit (W A) inferInstance

instance [LatData W] : WBT (W A) := (LatData.kit A).wbt

/-- WBT-compatible tensoring and gates. -/
class Lat (W : Web F) extends LatData W where
  rate_one (A : F) : Axis.rate (W A) = 1
  act_inf {A B : F} (g : A ⟶ᵍ B) (x y : W A) : g ▷ᵍ (x ⊓ y) = g ▷ᵍ x ⊓ g ▷ᵍ y
  act_shift {A B : F} (g : A ⟶ᵍ B) (x : W A) (s) :
    g ▷ᵍ shift x s = shift (g ▷ᵍ x) s
  inf_ten {A B : F} (x y : W A) (z : W B) : (x ⊓ y) ⊗ᵍ z = x ⊗ᵍ z ⊓ y ⊗ᵍ z
  sup_ten {A B : F} (x y : W A) (z : W B) : (x ⊔ y) ⊗ᵍ z = x ⊗ᵍ z ⊔ y ⊗ᵍ z
  shift_ten {A B : F} (x : W A) (s) (y : W B) :
    shift x s ⊗ᵍ y = shift (x ⊗ᵍ y) s

/-- WBTCone extension of specified WBT. -/
structure ConeKit (X : Type*) (w : WBT X) where
  data : WBTCone X
  eq : data.toWBT = w

abbrev ConeKit.of (X : Type*) [c : WBTCone X] : ConeKit X inferInstance := ⟨c, rfl⟩

abbrev ConeKit.cone {X : Type*} {w : WBT X} (k : ConeKit X w) : WBTCone X :=
  { k.data with
    toWBT := w
    dil_nonpos := by obtain ⟨c, rfl⟩ := k; exact c.dil_nonpos
    dist_dil := by obtain ⟨c, rfl⟩ := k; exact c.dist_dil
    dist_dil_self := by obtain ⟨c, rfl⟩ := k; exact c.dist_dil_self
    dil_mono := by obtain ⟨c, rfl⟩ := k; exact c.dil_mono }

/-- Cone structure. -/
class Conic (W : Web F) [Lat W] where
  cone (A : F) : ConeKit (W A) inferInstance

instance [Lat W] [Conic W] : WBTCone (W A) := (Conic.cone A).cone

class AllTight (W : Web F) [Lat W] : Prop where
  tight {A : F} (x : W A) : Tight x

instance [Lat W] [AllTight W] : BT (W A) where
  tight := AllTight.tight

instance [Lat W] [AllTight W] [Conic W] : BTCone (W A) where

instance [Lat W] [AllTight W] [Conic W] [RecognitionAPI.{1}] : Flags (W A) :=
  recognized _

class TrivialCenter (W : Web F) [Lat W] : Prop where
  center {A : F} (x : W A) (h : len x = 0) : Center x

attribute [simp] Web.act_id Web.act_seq Web.act_par Web.act_swap Web.act_assoc
  Web.act_unitor Web.act_zero Web.dist_act Web.ten_zero Web.dist_ten_r

/-- Restricting the register frame of a web. -/
@[implicit_reducible] def Web.pull {E : Frame} (W : Web F) (r : Recode E F) : Web E where
  Pt A := W (r A)
  act g x := (r.map g) ▷ᵍ x
  ten {A B} x y := r.zip A B ▷ᵍ (x ⊗ᵍ y)
  act_id := by intros; rw [r.map_id, act_id]
  act_seq := by intros; rw [r.map_seq, act_seq]
  act_par := by intros; rw [← act_seq, r.zip_par, act_seq, act_par]
  act_swap := by intros; rw [← act_seq, r.zip_swap, act_seq, act_swap]
  act_assoc := by
    intro A B C x y z
    simpa using congrArg (fun g => g ▷ᵍ ((x ⊗ᵍ y) ⊗ᵍ z)) (r.zip_assoc A B C)
  act_unitor := by
    intro A x
    simpa using congrArg (fun g => g ▷ᵍ (x ⊗ᵍ W.o F.unit)) (r.zip_unitor A)
  act_zero := by intros; rw [act_zero]
  dist_act := by intros; rw [dist_act]
  ten_zero := by intros; rw [ten_zero, act_zero]
  dist_ten_r := by intros; rw [dist_act, dist_ten_r]

@[simp] theorem Web.inv_act (g : A ⟶ᵍ B) (x : W A) : g⁻¹ᵍ ▷ᵍ g ▷ᵍ x = x := by
  rw [← act_seq, F.seq_inv, act_id]

@[simp] theorem Web.act_inv (g : A ⟶ᵍ B) (x : W B) : g ▷ᵍ g⁻¹ᵍ ▷ᵍ x = x := by
  rw [← act_seq, F.inv_seq_self, act_id]

def Web.ord [Lat W] (g : A ⟶ᵍ B) : W A ≃o W B where
  toFun x := g ▷ᵍ x
  invFun y := g⁻¹ᵍ ▷ᵍ y
  left_inv := inv_act _
  right_inv := act_inv _
  map_rel_iff' := by
    intro x y
    change g ▷ᵍ x ≤ g ▷ᵍ y ↔ _
    rw [← inf_eq_left, ← Lat.act_inf, ← inf_eq_left (a := x)]
    exact (Function.LeftInverse.injective (inv_act (W := W) g)).eq_iff

theorem Lat.act_sup [Lat W] (g : A ⟶ᵍ B) (x y : W A) :
    g ▷ᵍ (x ⊔ y) = g ▷ᵍ x ⊔ g ▷ᵍ y :=
  map_sup (Web.ord g) x y

variable {E : Frame} (W) (r : Recode E F)

instance [Curved W] : Curved (W.pull r) where
  ambient A := Curved.ambient (W := W) (r A)

instance [CompleteCat W] : CompleteCat (W.pull r) where
  comparison A := CompleteCat.comparison (W := W) (r A)
  complete A := CompleteCat.complete (W := W) (r A)

instance [Lat W] : Lat (W.pull r) where
  kit A := LatKit.of (W (r A))
  rate_one A := Lat.rate_one (W := W) (r A)
  act_inf g := Lat.act_inf (r.map g)
  act_shift g := Lat.act_shift (r.map g)
  inf_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.inf_ten (W := W) x y z)).trans (Lat.act_inf ..)
  sup_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.sup_ten (W := W) x y z)).trans (Lat.act_sup ..)
  shift_ten := by
    intro A B x y z
    exact (congrArg (W.act _) (Lat.shift_ten (W := W) x y z)).trans (Lat.act_shift ..)

instance [Lat W] [Conic W] : Conic (W.pull r) where
  cone A := ConeKit.of (W (r A))

instance [Lat W] [AllTight W] : AllTight (W.pull r) where
  tight x := AllTight.tight (W := W) x

@[simp] theorem Web.size_act (g : A ⟶ᵍ B) (x : W A) : size (g ▷ᵍ x) = size x := by
  unfold size
  rw [← W.act_zero g, dist_act]

theorem center_pull {A : E} (x : W.pull r A) : Center x ↔ Center (W := W) x := by
  change size (r.zip A A ▷ᵍ (W.ten x x)) ^ 2 = _ ↔ _
  rw [Web.size_act]
  rfl

instance [Lat W] [TrivialCenter W] : TrivialCenter (W.pull r) where
  center x hx := (center_pull W r x).mpr (TrivialCenter.center _ hx)

end OAI.NumberTheory.HeckeWeil.G
