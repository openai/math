module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Linear

/-!
# Bigraded vector spaces with homogeneous basis

`Grade` puts a rank and degree on each basis element (both in ℤ to make arithmetic easy even when
using only the first quadrant). `Over` bounds support; `Grade.Pure` states homogeneity at a specified
bidegree.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

/-! ## Support -/

variable {α β γ : Type}

/-- Vector supported on the indicated subset of the basis. -/
def Over (P : α → Prop) (x : Free α) : Prop := ∀ a, x a ≠ 0 → P a

namespace Over

variable {P : α → Prop} {x y : Free α}

theorem eq_zero (hx : Over P x) (h : ∀ a, P a → False) : x = 0 :=
  Finsupp.ext fun a => not_ne_iff.mp fun w => h a (hx a w)

theorem mono (hx : Over P x) ⦃Q : α → Prop⦄ (h : ∀ a, P a → Q a) : Over Q x :=
  fun a ha => h a (hx a ha)

theorem and {Q : α → Prop} (hp : Over P x) (hq : Over Q x) : Over (fun a => P a ∧ Q a) x :=
  fun a ha => ⟨hp a ha, hq a ha⟩

@[simp] theorem zero : Over P 0 :=
  fun _ h => (h rfl).elim

theorem add (hx : Over P x) (hy : Over P y) : Over P (x + y) := by
  intro a h
  by_cases h' : x a = 0
  · exact hy a (by simpa [h'] using h)
  · exact hx a h'

theorem neg (hx : Over P x) : Over P (-x) :=
  fun a h => hx a (by simpa using h)

theorem sub (hx : Over P x) (hy : Over P y) : Over P (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem smul (hx : Over P x) (c : ℚ) : Over P (c • x) :=
  fun a h => hx a (fun hz => h (by simp [hz]))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Free α}
    (hf : ∀ i ∈ s, Over P (f i)) : Over P (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero hf

end Over

@[simp] theorem over_dot {P : α → Prop} {a : α} : Over P (dot a) ↔ P a := by
  classical
  refine ⟨fun h => h a (by simp [dot]), ?_⟩
  intro ha b hb
  by_cases e : a = b
  · exact e ▸ ha
  · have : dot a b = 0 := by simp [dot, e]
    contradiction

namespace Over

variable {P : α → Prop} {x : Free α}

theorem atom {a : α} (ha : P a) : Over P (dot a) := over_dot.mpr ha

@[elab_as_elim]
theorem ind {motive : ∀ z, Over P z → Prop} (hx : Over P x)
    (atom : ∀ a (ha : P a), motive (dot a) (.atom ha))
    (zero : motive 0 .zero)
    (add : ∀ y z hy hz, motive y hy → motive z hz → motive (y + z) (hy.add hz))
    (smul : ∀ (c : ℚ) y hy, motive y hy → motive (c • y) (hy.smul c)) :
    motive x hx := by
  obtain ⟨_, h⟩ := Free.supportInd (motive := fun z => ∃ hz, motive z hz) x
    ⟨.zero, zero⟩
    (by rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩; exact ⟨_, add y z _ _ hy' hz'⟩)
    (by rintro c y ⟨hy, hy'⟩; exact ⟨_, smul c y _ hy'⟩)
    (fun a ha => ⟨_, atom a (hx a (Finsupp.mem_support_iff.mp ha))⟩)
  exact h

theorem map {f : Free α →ₗ[ℚ] Free β} (hx : Over P x) ⦃Q : β → Prop⦄
    (hf : ∀ a, P a → Over Q (f (dot a))) :
    Over Q (f x) := by
  induction hx using Over.ind with
  | atom => exact hf _ ‹_›
  | zero => rw [map_zero]; exact .zero
  | add _ _ _ _ hv hw => rw [map_add]; exact hv.add hw
  | smul _ _ _ hv => rw [map_smul]; exact hv.smul _

theorem map₂ {f : Free α →ₗ[ℚ] Free β →ₗ[ℚ] Free γ}
    {Q : β → Prop} {y : Free β}
    (hx : Over P x) (hy : Over Q y) ⦃R : γ → Prop⦄
    (hf : ∀ a, P a → ∀ b, Q b → Over R (f (dot a) (dot b))) :
    Over R (f x y) :=
  hx.map (f := f.flip y) fun a ha =>
    hy.map (f := f (dot a)) (hf a ha)

end Over

theorem over_support (x : Free α) : Over (fun a => x a ≠ 0) x :=
  fun _ h => h

theorem of_coeff_ne {f : Free α →ₗ[ℚ] Free β} {x : Free α}
    {b : β} (hb : f x b ≠ 0) :
    ∃ a, x a ≠ 0 ∧ f (dot a) b ≠ 0 :=
  (over_support x).map (f := f) (Q := fun b => ∃ a, x a ≠ 0 ∧ f (dot a) b ≠ 0)
    (fun a ha _ h => ⟨a, ha, h⟩) b hb

/-! ## Bigrading -/

structure Grade (α : Type) where
  rk : α → ℤ
  deg : α → ℤ

namespace Grade

variable (g : Grade α)

/-- Homogeneous of rank `r`, degree `d`. -/
abbrev Pure (x : Free α) (r d : ℤ) : Prop :=
  Over (fun a => g.rk a = r ∧ g.deg a = d) x

theorem pure_dot (a : α) : g.Pure (dot a) (g.rk a) (g.deg a) :=
  .atom ⟨rfl, rfl⟩

namespace Pure

variable {g} {x y : Free α} {r d : ℤ}

theorem change {r' d'} (hx : g.Pure x r d)
    (hr : r = r') (hd : d = d') : g.Pure x r' d' :=
  hd ▸ hr ▸ hx

theorem add (hx : g.Pure x r d) (hy : g.Pure y r d) : g.Pure (x + y) r d :=
  Over.add hx hy

theorem neg (hx : g.Pure x r d) : g.Pure (-x) r d :=
  Over.neg hx

theorem sub (hx : g.Pure x r d) (hy : g.Pure y r d) : g.Pure (x - y) r d :=
  Over.sub hx hy

theorem smul (hx : g.Pure x r d) (c : ℚ) : g.Pure (c • x) r d :=
  Over.smul hx c

end Pure

/-- Sum grading (tensor product). -/
def pair (h : Grade β) : Grade (α × β) where
  rk i := g.rk i.1 + h.rk i.2
  deg i := g.deg i.1 + h.deg i.2

@[simp] theorem pair_rk (h : Grade β) (i) :
    (g.pair h).rk i = g.rk i.1 + h.rk i.2 := rfl

@[simp] theorem pair_deg (h : Grade β) (i) :
    (g.pair h).deg i = g.deg i.1 + h.deg i.2 := rfl

end Grade

/-! ## Signs -/

def phase (d : ℤ) : ℚ := (-1) ^ d

@[simp] theorem phase_zero : phase 0 = 1 := zpow_zero _
@[simp] theorem phase_one : phase 1 = -1 := zpow_one _
theorem phase_add (d e : ℤ) : phase (d + e) = phase d * phase e := zpow_add₀ (by simp) ..

@[simp] theorem phase_self (d : ℤ) : phase d * phase d = 1 := by
  rw [phase, ← mul_zpow]
  simp

@[simp] theorem phase_two_mul (d : ℤ) : phase (2 * d) = 1 := by
  rw [two_mul, phase_add, phase_self]

@[simp] theorem phase_neg (d : ℤ) : phase (-d) = phase d := by
  calc
    _ = phase (-d) * phase d * phase d := by rw [mul_assoc, phase_self, mul_one]
    _ = phase d := by rw [← phase_add, neg_add_cancel, phase_zero, one_mul]

theorem phase_sub (d e : ℤ) : phase (d - e) = phase d * phase e := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

@[simp] theorem phase_add_one (d : ℤ) : phase (d + 1) = -phase d := by simp [phase_add]
@[simp] theorem phase_sub_one (d : ℤ) : phase (d - 1) = -phase d := by simp [phase_sub]

namespace Grade

variable (g : Grade α)

/-- Alternating sign in degree. -/
def sign : Free α →ₗ[ℚ] Free α :=
  Free.lift fun a => phase (g.deg a) • dot a

theorem sign_dot (a) : g.sign (dot a) = phase (g.deg a) • dot a :=
  Free.lift_dot ..

@[simp] theorem sign_apply (x : Free α) (a : α) :
    g.sign x a = phase (g.deg a) * x a := by
  induction x using Free.ind with
  | atom b =>
    classical
    by_cases e : b = a <;> rw [sign_dot] <;> simp [dot, e]
  | zero => simp
  | add _ _ hv hw => simp [hv, hw, mul_add]
  | smul c _ hv => simp [hv, mul_left_comm c]

@[simp] theorem sign_sign (x) : g.sign (g.sign x) = x :=
  Finsupp.ext fun a => by rw [sign_apply, sign_apply, ← mul_assoc, phase_self, one_mul]

theorem sign_eq {d : ℤ} {x : Free α} (hx : Over (fun a => g.deg a = d) x) :
    g.sign x = phase d • x := by
  refine Finsupp.ext fun a => ?_
  by_cases h : x a = 0
  · simp [h]
  · have e : g.deg a = d := hx a h
    simp [e]

theorem sign_over {x P} (hx : Over P x) : Over P (g.sign x) :=
  fun a h => hx a (fun e => h (by simp [e]))

variable {g}

theorem Pure.sign_eq {x r d} (hx : g.Pure x r d) :
    g.sign x = phase d • x :=
  g.sign_eq (hx.mono fun _ => And.right)

theorem Pure.sign {x r d} (hx : g.Pure x r d) : g.Pure (g.sign x) r d :=
  g.sign_over hx

variable (g)

theorem sign_map (h : Grade β) (f : Free α →ₗ[ℚ] Free β)
    (hf : ∀ a, Over (fun b => h.deg b = g.deg a) (f (dot a))) (x) :
    h.sign (f x) = f (g.sign x) := by
  induction x using Free.ind with
  | atom a => rw [h.sign_eq (hf a), sign_dot, map_smul]
  | zero => simp
  | add _ _ hv hw => simp only [map_add, hv, hw]
  | smul _ _ hv => simp only [map_smul, hv]

theorem sign_map₂ (h : Grade β) (k : Grade γ)
    (f : Free α →ₗ[ℚ] Free β →ₗ[ℚ] Free γ)
    (hf : ∀ a b, Over (fun c => k.deg c = g.deg a + h.deg b) (f (dot a) (dot b))) (x y) :
    k.sign (f x y) = f (g.sign x) (h.sign y) := by
  induction x using Free.ind with
  | atom a =>
    induction y using Free.ind with
    | atom b =>
      rw [k.sign_eq (hf a b), phase_add, g.sign_dot, h.sign_dot]
      simp [mul_smul, smul_comm (phase (g.deg a))]
    | zero => simp
    | add _ _ hv hw => simp [hv, hw]
    | smul _ _ hv => simp [hv]
  | zero => simp
  | add _ _ hv hw => simp [hv, hw]
  | smul _ _ hv => simp [hv]

end Grade
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
