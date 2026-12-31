module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.StatAPI

/-!
# One-sided compactness of support

We use two separate notions. Silence at the right means vanishing outside a
large ball; hush at the left means vanishing in a ball around the puncture,
including the value on the puncture itself (useful even for fields naturally
defined to vanish there).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open Render Render.High Filter
open scoped FastInstances

section

variable {n : ℕ} {E : Type*}

/-- Vanishing at large radii. -/
def Silent [Zero E] (f : V n → E) : Prop :=
  ∃ R, ∀ x, R ≤ rad x → f x = 0

/-- Vanishing at small radii and the puncture. -/
def Hush [Zero E] (f : V n → E) : Prop :=
  ∃ R, 0 < R ∧ ∀ x, rad x ≤ R → f x = 0

lemma Silent.zero [Zero E] : Silent (0 : V n → E) := ⟨0, fun _ _ => rfl⟩
lemma Hush.zero [Zero E] : Hush (0 : V n → E) := ⟨1, zero_lt_one, fun _ _ => rfl⟩

variable {f g : V n → E}

lemma Silent.of_zero [Zero E] (hf : Silent f) {F : Type*} [Zero F]
    {g : V n → F} (h : ∀ x, f x = 0 → g x = 0) : Silent g := by
  obtain ⟨R, hf⟩ := hf
  exact ⟨R, fun x hx => h x (hf x hx)⟩

lemma Silent.add [AddZeroClass E] (hf : Silent f) (hg : Silent g) : Silent (f + g) := by
  obtain ⟨R, hf⟩ := hf
  obtain ⟨T, hg⟩ := hg
  refine ⟨max R T, fun x hx => ?_⟩
  obtain ⟨a, t⟩ := max_le_iff.mp hx
  rw [Pi.add_apply, hf x a, hg x t, add_zero]

lemma Silent.neg [AddGroup E] (hf : Silent f) : Silent (-f) :=
  hf.of_zero fun x hx => by rw [Pi.neg_apply, hx, neg_zero]

lemma Silent.sub [AddGroup E] (hf : Silent f) (hg : Silent g) : Silent (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Silent.smul [Zero E] (hf : Silent f) {M : Type*} [SMulZeroClass M E]
    (c : M) : Silent (c • f) :=
  hf.of_zero fun x hx => by rw [Pi.smul_apply, hx, smul_zero]

lemma Hush.of_zero [Zero E] (hf : Hush f) {F : Type*} [Zero F]
    {g : V n → F} (h : ∀ x, f x = 0 → g x = 0) : Hush g := by
  obtain ⟨R, p, hf⟩ := hf
  exact ⟨R, p, fun x hx => h x (hf x hx)⟩

lemma Hush.add [AddZeroClass E] (hf : Hush f) (hg : Hush g) : Hush (f + g) := by
  obtain ⟨R, p, hf⟩ := hf
  obtain ⟨T, q, hg⟩ := hg
  refine ⟨min R T, lt_min p q, fun x hx => ?_⟩
  obtain ⟨a, t⟩ := le_min_iff.mp hx
  rw [Pi.add_apply, hf x a, hg x t, add_zero]

lemma Hush.neg [AddGroup E] (hf : Hush f) : Hush (-f) :=
  hf.of_zero fun x hx => by rw [Pi.neg_apply, hx, neg_zero]

lemma Hush.sub [AddGroup E] (hf : Hush f) (hg : Hush g) : Hush (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Hush.smul [Zero E] (hf : Hush f) {M : Type*} [SMulZeroClass M E]
    (c : M) : Hush (c • f) :=
  hf.of_zero fun x hx => by rw [Pi.smul_apply, hx, smul_zero]

end

structure SilentForce (x : Force) : Prop where
  stress : Silent x.1
  divert : Silent x.2

namespace SilentForce

variable {x y : Force}

lemma zero : SilentForce 0 := ⟨.zero, .zero⟩

lemma add (a : SilentForce x) (b : SilentForce y) : SilentForce (x + y) :=
  ⟨a.stress.add b.stress, a.divert.add b.divert⟩

lemma neg (a : SilentForce x) : SilentForce (-x) :=
  ⟨a.stress.neg, a.divert.neg⟩

lemma sub (a : SilentForce x) (b : SilentForce y) : SilentForce (x - y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma smul (a : SilentForce x) (c : ℝ) : SilentForce (c • x) :=
  ⟨a.stress.smul c, a.divert.smul c⟩

end SilentForce

structure SilentCtrl (x : Ctrl) : Prop where
  h : Silent x.1.1
  launch : Silent x.1.2
  cap : Silent x.2.1
  gauge : Silent x.2.2

namespace SilentCtrl

variable {x y : Ctrl}

lemma zero : SilentCtrl 0 := ⟨.zero, .zero, .zero, .zero⟩

lemma add (a : SilentCtrl x) (b : SilentCtrl y) : SilentCtrl (x + y) :=
  ⟨a.h.add b.h, a.launch.add b.launch, a.cap.add b.cap, a.gauge.add b.gauge⟩

lemma neg (a : SilentCtrl x) : SilentCtrl (-x) :=
  ⟨a.h.neg, a.launch.neg, a.cap.neg, a.gauge.neg⟩

lemma sub (a : SilentCtrl x) (b : SilentCtrl y) : SilentCtrl (x - y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma smul (a : SilentCtrl x) (c : ℝ) : SilentCtrl (c • x) :=
  ⟨a.h.smul c, a.launch.smul c, a.cap.smul c, a.gauge.smul c⟩

end SilentCtrl

structure HushForce (x : Force) : Prop where
  stress : Hush x.1
  divert : Hush x.2

namespace HushForce

variable {x y : Force}

lemma zero : HushForce 0 := ⟨.zero, .zero⟩

lemma add (a : HushForce x) (b : HushForce y) : HushForce (x + y) :=
  ⟨a.stress.add b.stress, a.divert.add b.divert⟩

lemma neg (a : HushForce x) : HushForce (-x) :=
  ⟨a.stress.neg, a.divert.neg⟩

lemma sub (a : HushForce x) (b : HushForce y) : HushForce (x - y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma smul (a : HushForce x) (c : ℝ) : HushForce (c • x) :=
  ⟨a.stress.smul c, a.divert.smul c⟩

end HushForce

structure HushCtrl (x : Ctrl) : Prop where
  h : Hush x.1.1
  launch : Hush x.1.2
  cap : Hush x.2.1
  gauge : Hush x.2.2

namespace HushCtrl

variable {x y : Ctrl}

lemma zero : HushCtrl 0 := ⟨.zero, .zero, .zero, .zero⟩

lemma add (a : HushCtrl x) (b : HushCtrl y) : HushCtrl (x + y) :=
  ⟨a.h.add b.h, a.launch.add b.launch, a.cap.add b.cap, a.gauge.add b.gauge⟩

lemma neg (a : HushCtrl x) : HushCtrl (-x) :=
  ⟨a.h.neg, a.launch.neg, a.cap.neg, a.gauge.neg⟩

lemma sub (a : HushCtrl x) (b : HushCtrl y) : HushCtrl (x - y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma smul (a : HushCtrl x) (c : ℝ) : HushCtrl (c • x) :=
  ⟨a.h.smul c, a.launch.smul c, a.cap.smul c, a.gauge.smul c⟩

end HushCtrl

/-- Separate silence for the finite-column response and the high fragments. -/
structure SilentKit (d : Data) (Q : Kit) : Prop where
  low (f : Tensor) (hf : Silent f) : SilentCtrl (Q.low d (f, 0))
  high (Δ) (f : Tensor) (hf : Silent f) :
    ∀ᶠ j in atTop, Q.z d Δ (f, 0) j = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
