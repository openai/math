module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.BudgetLight

/-!
## Valid families of words
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan

open P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {α β I J L : Type}

def Accepts (M : ModelPlan) (x : WW L) : Prop :=
  x.All (fun a _ => a ∈ M.alphabet)

/-- Data qualify for modeling. -/
structure Valid (M : ModelPlan) (b : Budget α) (B : α → AxBlock ℝ I)
    (w : α → Wrd I) : Prop where
  allows : ∀ i, M.Allows (B i)
  ctrl : WrdCtrl b.u w
  accepts : ∀ i, M.Accepts (w i)
  weight : b.Light ∨ (∀ i, (w i).length = 0)

variable (M : ModelPlan)

@[simp] theorem accepts_base (s : Shape) : M.Accepts (WW.base s : WW L) := by simp [Accepts]

@[simp] theorem accepts_one : M.Accepts (1 : WW L) := by simp [Accepts]

@[simp] theorem accepts_ins (a : Letter) (i : I) (c : ℝ) :
    M.Accepts (Wrd.ins a i c) ↔ a ∈ M.alphabet := by simp [Accepts]

@[simp] theorem accepts_mul (x y : WW L) :
    M.Accepts (x * y) ↔ M.Accepts x ∧ M.Accepts y := by simp [Accepts]

@[simp] theorem accepts_reaxis (x : Wrd I) (f : I → J) :
    M.Accepts (x.reaxis f) ↔ M.Accepts x := by simp [Accepts]

@[simp] theorem accepts_focus (x : WW L) (i : I) (c : ℝ) :
    M.Accepts (x.focus i c) ↔ M.Accepts x := by simp [Accepts]

@[simp] theorem accepts_map (x : WW L) (f : L → J) :
    M.Accepts (x.map f) ↔ M.Accepts x := by simp [Accepts]

namespace Valid

variable {M} {b : Budget α} {B : α → AxBlock ℝ I} {w z : α → Wrd I}

theorem base (b : Budget α) (hB : ∀ i, M.Allows (B i)) (s : Shape) :
    M.Valid b B (fun _ => .base s) :=
  ⟨hB, .const .., fun _ => M.accepts_base _, .inr fun _ => rfl⟩

theorem one (b : Budget α) (hB : ∀ i, M.Allows (B i)) :
    M.Valid b B (fun _ => 1) :=
  base b hB _

theorem ins (hb : b.Light) (hB : ∀ i, M.Allows (B i)) {a : Letter} (ha : a ∈ M.alphabet)
    (j : α → I) {c : α → ℝ} (hc : Lin b.u c) :
    M.Valid b B (fun i => Wrd.ins a (j i) (c i)) :=
  ⟨hB, .ins _ _ hc, by simpa using fun _ : α => ha, .inl hb⟩

theorem focus (hb : b.Light) (hB : ∀ i, M.Allows (B i)) {x : WW L} (hx : M.Accepts x)
    (j : α → I) {c : α → ℝ} (hc : Lin b.u c) :
    M.Valid b B (fun i => x.focus (j i) (c i)) :=
  ⟨hB, .focus _ _ hc, fun _ => (M.accepts_focus ..).mpr hx, .inl hb⟩

theorem length_eq_zero (h : M.Valid b B w) (hb : ¬b.Light) : ∀ i, (w i).length = 0 :=
  h.weight.resolve_left hb

theorem mul (h : M.Valid b B w) (k : M.Valid b B z) :
    M.Valid b B (fun i => w i * z i) := by
  refine ⟨h.allows, h.ctrl.mul k.ctrl, fun i =>
    (M.accepts_mul ..).mpr ⟨h.accepts i, k.accepts i⟩, or_iff_not_imp_left.mpr fun hb i => ?_⟩
  rw [WW.length_mul, h.length_eq_zero hb, k.length_eq_zero hb, add_zero]

theorem reindex (h : M.Valid b B w) (r : β → α) {c : Budget β} (hr : (b.comp r).LinLe c) :
    M.Valid c (fun i => B (r i)) (fun i => w (r i)) :=
  ⟨fun _ => h.allows _, (h.ctrl.comp r).mono hr.lin, fun _ => h.accepts _,
    h.weight.imp (fun hb => hb.reindex hr.le) (fun hℓ _ => hℓ _)⟩

theorem comp (h : M.Valid b B w) (r : β → α) :
    M.Valid (b.comp r) (fun i => B (r i)) (fun i => w (r i)) :=
  h.reindex r .rfl

theorem replace_block (h : M.Valid b B w) {C : α → AxBlock ℝ I}
    (hC : ∀ i, M.Allows (C i)) : M.Valid b C w :=
  ⟨hC, h.ctrl, h.accepts, h.weight⟩

theorem reaxis (h : M.Valid b B w) {C : α → AxBlock ℝ J}
    (hC : ∀ i, M.Allows (C i)) (f : α → I → J) :
    M.Valid b C (fun i => (w i).reaxis (f i)) :=
  ⟨hC, h.ctrl.reaxis _, fun _ => (M.accepts_reaxis ..).mpr (h.accepts _), by simpa using h.weight⟩

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan
