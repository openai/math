module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Valid
public import Mathlib.Data.ENat.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan

open P2 Log

variable {α β I J : Type}

@[instance_reducible]
def OK (M : ModelPlan) (n : ℕ∞) (b : Budget α) (B : α → AxBlock ℝ I)
    (w : α → Wrd I) : Prop :=
  @Option.rec ℕ (fun _ => Prop)
    (M.Valid b B w) (fun k => M.Valid b B w ∧ ∀ i, (w i).length ≤ k) n

variable {M : ModelPlan} {m n : ℕ∞} {b : Budget α} {B : α → AxBlock ℝ I}
  {w z : α → Wrd I}

@[simp] theorem ok_top : M.OK ⊤ b B w ↔ M.Valid b B w := Iff.rfl

@[simp] theorem ok_coe (k : ℕ) : M.OK k b B w ↔ M.Valid b B w ∧ ∀ i, (w i).length ≤ k :=
  Iff.rfl

theorem ok_iff : M.OK n b B w ↔ M.Valid b B w ∧ ∀ i, ↑(w i).length ≤ n := by
  induction n <;> simp

theorem Valid.ok (h : M.Valid b B w) (hk : ∀ i, ↑(w i).length ≤ n) :
    M.OK n b B w := ok_iff.mpr ⟨h, hk⟩

theorem Valid.ok_short (h : M.Valid b B w) (hz : ∀ i, (w i).length = 0) :
    M.OK n b B w := h.ok (by simp [hz])

theorem Valid.exists_ok (h : M.Valid b B w) : ∃ k : ℕ, M.OK k b B w :=
  h.ctrl.length_le.imp fun k hk => (ok_coe k).mpr ⟨h, hk⟩

namespace OK

theorem valid (h : M.OK n b B w) : M.Valid b B w := (ok_iff.mp h).1

theorem allows (h : M.OK n b B w) : ∀ i, M.Allows (B i) := h.valid.allows

theorem ctrl (h : M.OK n b B w) : WrdCtrl b.u w := h.valid.ctrl

theorem accepts (h : M.OK n b B w) : ∀ i, M.Accepts (w i) := h.valid.accepts

theorem length (h : M.OK n b B w) (i : α) : ↑(w i).length ≤ n :=
  (ok_iff.mp h).2 i

theorem mono (h : M.OK m b B w) (le : m ≤ n) : M.OK n b B w :=
  h.valid.ok fun i => (h.length i).trans le

theorem base (b : Budget α) (hB : ∀ i, M.Allows (B i)) (s : Shape) :
    M.OK n b B (fun _ => .base s) :=
  (Valid.base b hB s).ok_short fun _ => rfl

theorem one (b : Budget α) (hB : ∀ i, M.Allows (B i)) :
    M.OK n b B (fun _ => 1) := base b hB _

theorem mul (h : M.OK m b B w) (k : M.OK n b B z) :
    M.OK (m+n) b B (fun i => w i * z i) :=
  (h.valid.mul k.valid).ok fun i => by
    simpa using add_le_add (h.length i) (k.length i)

theorem base_mul (h : M.OK n b B w) (s : Shape) :
    M.OK n b B (fun i => .base s * w i) :=
  ((base (n := 0) b h.allows s).mul h).mono (zero_add n).le

theorem mul_base (h : M.OK n b B w) (s : Shape) :
    M.OK n b B (fun i => w i * .base s) :=
  (h.mul (base (n := 0) b h.allows s)).mono (add_zero n).le

theorem reindex (h : M.OK n b B w) (r : β → α) {c : Budget β} (hr : (b.comp r).LinLe c) :
    M.OK n c (fun i => B (r i)) (fun i => w (r i)) :=
  (h.valid.reindex r hr).ok fun i => h.length (r i)

theorem comp (h : M.OK n b B w) (r : β → α) :
    M.OK n (b.comp r) (fun i => B (r i)) (fun i => w (r i)) :=
  h.reindex r .rfl

theorem replace_block (h : M.OK n b B w) {C : α → AxBlock ℝ I}
    (hC : ∀ i, M.Allows (C i)) : M.OK n b C w :=
  (h.valid.replace_block hC).ok h.length

theorem reaxis (h : M.OK n b B w) {C : α → AxBlock ℝ J}
    (hC : ∀ i, M.Allows (C i)) (f : α → I → J) :
    M.OK n b C (fun i => (w i).reaxis (f i)) :=
  (h.valid.reaxis hC f).ok fun i => by simpa using h.length i

end OK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan
