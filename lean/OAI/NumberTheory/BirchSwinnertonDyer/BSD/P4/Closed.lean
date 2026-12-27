module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β γ : Type}

/-- A controlled family of legs. For budget reasons they are allowed only in light
plots. This matches the same restriction for coefficient words, and permits the
full twist monoid to treat heavy plots uniformly. -/
@[ext]
structure ClosedLeg (b : Budget α) where
  val : α → Leg
  controlled : Controlled b.u val
  light : ¬ b.Light → ∀ i, val i = 0

namespace ClosedLeg
variable {b : Budget α} {c : Budget β} {d : Budget γ}

instance : CoeFun (ClosedLeg b) (fun _ => α → Leg) := ⟨val⟩

theorem val_injective : Function.Injective (val (b := b)) := fun _ _ h => ClosedLeg.ext h

@[simp]
theorem mk_apply (f : α → Leg) (hf hf') (i : α) : mk (b := b) f hf hf' i = f i := rfl

instance : Zero (ClosedLeg b) := ⟨⟨0, Controlled.const _ _, fun _ _ => rfl⟩⟩

instance : Add (ClosedLeg b) := ⟨fun f g => ⟨_, f.controlled.add g.controlled,
  fun h i => by simp [f.light h i, g.light h i]⟩⟩

instance : Neg (ClosedLeg b) := ⟨fun f => ⟨_, f.controlled.neg,
  fun h i => by simp [f.light h i]⟩⟩

instance : Sub (ClosedLeg b) := ⟨fun f g => ⟨_, f.controlled.sub g.controlled,
  fun h i => by simp [f.light h i, g.light h i]⟩⟩

instance : SMul ℕ (ClosedLeg b) :=
  ⟨fun n f => ⟨n • f.val, (n • Ctrl.mk f.val f.controlled).controlled, fun h i => by simp [f.light h i]⟩⟩

instance : SMul ℤ (ClosedLeg b) :=
  ⟨fun n f => ⟨n • f.val, (n • Ctrl.mk f.val f.controlled).controlled, fun h i => by simp [f.light h i]⟩⟩

instance : AddCommGroup (ClosedLeg b) := val_injective.addCommGroup val rfl
  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : PartialOrder (ClosedLeg b) := .lift val val_injective

theorem le_def (f g : ClosedLeg b) : f ≤ g ↔ ∀ i, f i ≤ g i := Iff.rfl

instance : IsOrderedAddMonoid (ClosedLeg b) where
  add_le_add_left _ _ h f i := add_le_add_left (h i) (f i)

section
variable (f g : ClosedLeg b) (i : α)

@[simp] theorem zero_apply : (0 : ClosedLeg b) i = 0 := rfl
@[simp] theorem add_apply : (f+g) i = f i + g i := rfl
@[simp] theorem neg_apply : (-f) i = -f i := rfl
@[simp] theorem sub_apply : (f-g) i = f i - g i := rfl
@[simp] theorem nsmul_apply (n : ℕ) : (n • f) i = n • f i := rfl
@[simp] theorem zsmul_apply (n : ℤ) : (n • f) i = n • f i := rfl

end

def eval (b : Budget α) (i : α) : ClosedLeg b →+o Leg where
  toFun f := f i
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h i

@[simp] theorem eval_apply (f : ClosedLeg b) (i : α) : eval b i f = f i := rfl

@[simp] theorem sum_apply {κ : Type*} (s : Finset κ) (f : κ → ClosedLeg b) (i : α) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (eval b i) f s

def toCtrl : ClosedLeg b →+o Ctrl b.u Leg where
  toFun f := ⟨_,f.controlled⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h

def ofCtrl (hb : b.Light) : Ctrl b.u Leg →+o ClosedLeg b where
  toFun f := ⟨_,f.controlled, fun h => (h hb).elim⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h => h

@[simp] theorem toCtrl_apply (f : ClosedLeg b) (i : α) : toCtrl f i = f i := rfl
@[simp] theorem ofCtrl_apply (hb : b.Light) (f : Ctrl b.u Leg) (i : α) :
    ofCtrl hb f i = f i := rfl

theorem heavy (h : ¬ b.Light) (f : ClosedLeg b) : f = 0 := ClosedLeg.ext (funext (f.light h))

def const (hb : b.Light) : Leg →+o ClosedLeg b where
  toFun f := ofCtrl hb (Ctrl.const b.u f)
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h _ => h

@[simp] theorem const_apply (hb : b.Light) (f : Leg) (i : α) : const hb f i = f := rfl

def band (hb : b.Light) {s t : α → ℝ} (hs : Lin b.u s) (ht : Lin b.u t) : ClosedLeg b :=
  ofCtrl hb (Leg.cband hs ht)

@[simp] theorem band_apply (hb : b.Light) {s t : α → ℝ} (hs : Lin b.u s) (ht : Lin b.u t)
    (i : α) : band hb hs ht i = Leg.band (s i) (t i) := rfl

def reindex (r : β → α) (hr : (b.comp r).LinLe c) : ClosedLeg b →+o ClosedLeg c where
  toFun f := ⟨_,f.controlled.reindex r hr.lin,
    fun h i => f.light (fun hb => h (hb.reindex hr.le)) (r i)⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' := fun _ _ h i => h (r i)

@[simp] theorem reindex_apply (r : β → α) (hr : (b.comp r).LinLe c)
    (f : ClosedLeg b) (i : β) : reindex r hr f i = f (r i) := rfl

instance : Mass (ClosedLeg b) (Ctrl b.u ℝ) where
  mass := mass.comp toCtrl

@[simp] theorem mass_apply (f : ClosedLeg b) (i : α) : mass f i = mass (f i) := rfl

def ite (p : α → Prop) [DecidablePred p] (f g : ClosedLeg b) : ClosedLeg b :=
  ⟨_, f.controlled.ite g.controlled p, fun h i => by simp [f.light h, g.light h]⟩

@[simp] theorem ite_apply (p : α → Prop) [DecidablePred p] (f g : ClosedLeg b) (i : α) :
    ite p f g i = if p i then f i else g i := rfl

end ClosedLeg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
