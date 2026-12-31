module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.Combinatorics.Langlands.RankFn
import Mathlib.Tactic.Linarith

/-!
# A local metric system before quotienting

Construction used for revaluation and for valuations on PP expressions in P1
realization:Q:recover. We keep shifts as data before quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

open MeasureTheory
universe u

/-- A non-strict BT structure in probability units. -/
structure PreBT (X : Type*) [Lattice X] where
  rk : RankFn X
  sh : X → ℝ → X
  sh_zero (x : X) : sh x 0 = x
  sh_sh (x : X) (s t : ℝ) : sh (sh x s) t = sh x (s + t)
  sh_mono {x y} {s t} : x ≤ y → s ≤ t → sh x s ≤ sh y t
  rk_sh (x : X) (t : ℝ) : rk (sh x t) = rk x + t
  integrable_gap (x y : X) :
    IntegrableOn (fun t => rk y - rk (y ⊓ sh x t)) (Set.Ici 0)

namespace PreBT

variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]

/-- Strict quotient. -/
def Q (P : PreBT X) := P.rk.Quot

variable (P : PreBT X) (R : PreBT Y) (S : PreBT Z)

instance : Lattice P.Q := inferInstanceAs (Lattice P.rk.Quot)
instance : Ranked P.Q := inferInstanceAs (Ranked P.rk.Quot)

def q (x : X) : P.Q := P.rk.mk x

theorem q_surjective : Function.Surjective P.q := P.rk.mk_surjective

theorem q_monotone : Monotone P.q := P.rk.monotone_mk

@[simp] theorem rk_q (x : X) : Ranked.rk (P.q x) = P.rk x := rfl
@[simp] theorem q_sup (x y : X) : P.q (x ⊔ y) = P.q x ⊔ P.q y := rfl
@[simp] theorem q_inf (x y : X) : P.q (x ⊓ y) = P.q x ⊓ P.q y := rfl

/-- A monotone map taking collapsed intervals to collapsed ones preserves the quotient order. -/
theorem map_le (f : X → Y) (mono : Monotone f)
    (congr : ∀ x y, P.rk x = P.rk y → R.rk (f x) = R.rk (f y))
    {x y} (h : P.q x ≤ P.q y) : R.q (f x) ≤ R.q (f y) := by
  rw [← show R.q (f (x ⊓ y)) = R.q (f x) from
    eq_of_le_of_rk_ge (R.q_monotone (mono inf_le_left)) (congr _ _ (P.rk.mk_le_mk.mp h)).ge]
  exact R.q_monotone (mono inf_le_right)

def map (f : X → Y)
    (mono : ∀ {x y}, P.q x ≤ P.q y → R.q (f x) ≤ R.q (f y)) : P.Q → R.Q :=
  Quotient.lift (fun x => R.q (f x)) fun _ _ h =>
    le_antisymm (mono h.1) (mono h.2)

def map₂ (f : X → Y → Z)
    (mono₁ : ∀ {x x'} (y), P.q x ≤ P.q x' → S.q (f x y) ≤ S.q (f x' y))
    (mono₂ : ∀ x {y y'}, R.q y ≤ R.q y' → S.q (f x y) ≤ S.q (f x y')) :
    P.Q → R.Q → S.Q :=
  Quotient.lift₂ (fun x y => S.q (f x y)) fun _ _ _ _ h k =>
    le_antisymm ((mono₁ _ h.1).trans (mono₂ _ k.1))
      ((mono₁ _ h.2).trans (mono₂ _ k.2))

theorem sh_le (t : ℝ) {x y} (h : P.q x ≤ P.q y) :
    P.q (P.sh x t) ≤ P.q (P.sh y t) :=
  P.map_le P (P.sh · t) (fun _ _ h => P.sh_mono h le_rfl)
    (by intros; rw [rk_sh, rk_sh]; congr 1) h

instance : BT P.Q where
  mass := 1
  mass_nonneg := zero_le_one
  shift x t := P.map P (P.sh · t) (P.sh_le t) x
  shift_zero x := by
    obtain ⟨x, rfl⟩ := P.q_surjective x
    exact congrArg P.q (P.sh_zero x)
  shift_shift x s t := by
    obtain ⟨x, rfl⟩ := P.q_surjective x
    exact congrArg P.q (P.sh_sh x s t)
  shift_mono {x y s t} h k := by
    obtain ⟨x, rfl⟩ := P.q_surjective x
    obtain ⟨y, rfl⟩ := P.q_surjective y
    exact (P.sh_le s h).trans (P.q_monotone (P.sh_mono le_rfl k))
  rk_shift x t := by
    obtain ⟨x, rfl⟩ := P.q_surjective x
    rw [one_mul]
    exact P.rk_sh x t
  integrable_gap x y := by
    obtain ⟨x, rfl⟩ := P.q_surjective x
    obtain ⟨y, rfl⟩ := P.q_surjective y
    exact P.integrable_gap x y

@[simp] theorem mass : BT.mass P.Q = 1 := rfl
@[simp] theorem q_sh (x : X) (t : ℝ) : P.q (P.sh x t) = shift (P.q x) t := rfl

instance [Zero X] : Zero P.Q := ⟨P.q 0⟩
@[simp] theorem q_zero [Zero X] : P.q 0 = 0 := rfl

end PreBT

/-- Like `LMS` with rank non-strict and no metric data yet.
For ordered tensors only require commutativity modulo collapsed intervals;
we take preservation of joins in the second argument. -/
structure PreLMS (C : Ac.{u}) [Tensor C] [Rows C] where
  Pt : Row C → Type u
  [zero {A} : Zero (Pt A)]
  [lattice {A} : Lattice (Pt A)]
  val (A) : PreBT (Pt A)
  rk_zero (A) : (val A).rk 0 = 0
  act {A B} : Row.Iso A B → Pt A → Pt B
  sum {A B} (h : Row.Same A B) : Pt A → Pt B → Pt h.sum
  mul {A B} : Pt A → Pt B → Pt (A * B)
  -- Coherence
  act_refl {A} (x : Pt A) : act (.refl A) x = x
  act_trans {A B D} (e : Row.Iso A B) (f : B.Iso D) (x : Pt A) :
    act (e.trans f) x = act f (act e x)
  act_zero {A B} (e : Row.Iso A B) : act e 0 = 0
  act_sum {A B D E} (e : Row.Iso A D) (f : Row.Iso B E) (h : A.Same B)
      (x : Pt A) (y : Pt B) :
    act (e.sum f h) (sum h x y) = sum (h.via e f) (act e x) (act f y)
  act_sumAssoc {A B D} (h : Row.Same A B) (k : B.Same D)
      (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumAssoc h k) (sum (h.sumLeft k) (sum h x y) z) =
      sum (h.sumRight k) x (sum k y z)
  act_sumComm {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) :
    act (.sumComm h) (sum h x y) = sum h.symm y x
  sum_zero_zero {A B} (h : Row.Same A B) : sum h 0 0 = 0
  act_mul {A B D E} (e : Row.Iso A D) (f : Row.Iso B E)
      (x : Pt A) (y : Pt B) :
    act (e.mul f) (mul x y) = mul (act e x) (act f y)
  act_mulAssoc {A B D} (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulAssoc ..) (mul (mul x y) z) = mul x (mul y z)
  act_mulComm {A B} (x : Pt A) (y : Pt B) :
    (val _).q (act (.mulComm ..) (mul x y)) = (val _).q (mul y x)
  act_oneMul {A} (x : Pt A) : act (.oneMul A) (mul 0 x) = x
  act_mulOne {A} (x : Pt A) : act (.mulOne A) (mul x 0) = x
  act_sumMul {A B D} (h : Row.Same A B) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumMul h D) (mul (sum h x y) z) = sum (h.mul .rfl) (mul x z) (mul y z)
  act_mulSum {A B D} (h : Row.Same B D) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulSum A h) (mul x (sum h y z)) =
      sum ((Row.Same.refl A).mul h) (mul x y) (mul x z)
  mul_zero_zero (A B) : mul (0 : Pt A) (0 : Pt B) = 0
  -- BT compatibility
  rk_act {A B} (e : Row.Iso A B) (x : Pt A) : (val _).rk (act e x) = (val _).rk x
  act_shift {A B} (e : Row.Iso A B) (x : Pt A) (t : ℝ) :
    act e ((val _).sh x t) = (val _).sh (act e x) t
  act_mono {A B} (e : Row.Iso A B) : Monotone (act e)
  rk_sum {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) :
    h.sum.dim * (val _).rk (sum h x y) = A.dim * (val _).rk x + B.dim * (val _).rk y
  sum_shift {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) (t : ℝ) :
    sum h ((val _).sh x t) ((val _).sh y t) = (val _).sh (sum h x y) t
  sum_sup {A B} (h : Row.Same A B) (x x' : Pt A) (y y' : Pt B) :
    sum h (x ⊔ x') (y ⊔ y') = sum h x y ⊔ sum h x' y'
  rk_mul {A B} (x : Pt A) (y : Pt B) :
    (val _).rk (mul x y) = (val _).rk x + (val _).rk y
  shift_mul {A B} (x : Pt A) (y : Pt B) (t : ℝ) :
    mul ((val _).sh x t) y = (val _).sh (mul x y) t
  mul_mono {A B} {x x' : Pt A} {y y' : Pt B} : x ≤ x' → y ≤ y' → mul x y ≤ mul x' y'
  mul_sup_right {A B} (x : Pt A) (y y' : Pt B) :
    mul x (y ⊔ y') = mul x y ⊔ mul x y'
  -- Window axioms
  sum_interval {A B} (h : Row.Same A B) {x x' : Pt A} {y : Pt B} {z} :
    sum h x y ≤ z → z ≤ sum h x' y → ∃ t, z = sum h t y
  inf_shear {A} (x y : Pt A) :
    act (.shear (.refl A) (aid _)) (sum .rfl x y) ⊓ sum .rfl x y = sum .rfl (x ⊓ y) y

namespace PreLMS

attribute [instance] zero lattice

variable {C : Ac} [Tensor C] [Rows C] (S : PreLMS C) {A B : Row C}

theorem act_le (e : A.Iso B) {x y} (h : (S.val A).q x ≤ (S.val A).q y) :
    (S.val B).q (S.act e x) ≤ (S.val B).q (S.act e y) :=
  PreBT.map_le _ _ _ (S.act_mono e) (by simp [rk_act]) h

def actQ (e : A.Iso B) := (S.val A).map _ _ (S.act_le e)

theorem sum_mono (h : A.Same B) {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    S.sum h x y ≤ S.sum h x' y' := by
  rw [← sup_eq_right, ← sum_sup, sup_eq_right.mpr hx, sup_eq_right.mpr hy]

theorem sum_congr (h : A.Same B) {x x' y y'}
    (hx : (S.val A).rk x = (S.val A).rk x') (hy : (S.val B).rk y = (S.val B).rk y') :
    (S.val _).rk (S.sum h x y) = (S.val _).rk (S.sum h x' y') := by
  apply mul_left_cancel₀ h.sum.dim_pos.ne'
  rw [rk_sum, rk_sum, hx, hy]

def sumQ (h : A.Same B) :=
  (S.val A).map₂ (S.val B) (S.val _) (S.sum h)
    (fun y => PreBT.map_le _ _ (S.sum h · y) (fun _ _ hx => S.sum_mono h hx le_rfl)
        (fun _ _ hx => S.sum_congr h hx rfl))
    (fun x => PreBT.map_le _ _ (S.sum h x) (fun _ _ hy => S.sum_mono h le_rfl hy)
        (fun _ _ hy => S.sum_congr h rfl hy))

def mulQ :=
  (S.val A).map₂ (S.val B) (S.val _) S.mul
    (fun y => PreBT.map_le _ _ (S.mul · y) (fun _ _ hx => S.mul_mono hx le_rfl)
        (by simp [rk_mul]))
    (fun x => PreBT.map_le _ _ (S.mul x) (fun _ _ hy => S.mul_mono le_rfl hy)
        (by simp [rk_mul]))

private theorem act_sup (e : A.Iso B) (x y : S.Pt A) :
    S.act e (x ⊔ y) = S.act e x ⊔ S.act e y := by
  have l : Function.LeftInverse (S.act e.symm) (S.act e) := by
    intro; rw [← act_trans, Row.Iso.self_trans_symm, act_refl]
  have r : Function.RightInverse (S.act e.symm) (S.act e) := by
    intro; rw [← act_trans, Row.Iso.symm_trans_self, act_refl]
  let i : S.Pt A ≃o S.Pt B :=
    { toFun := S.act e
      invFun := S.act e.symm
      left_inv := l
      right_inv := r
      map_rel_iff' := by
        exact ⟨fun h => (l _).symm.le.trans ((S.act_mono e.symm h).trans (l _).le),
          fun h => S.act_mono e h⟩ }
  exact i.map_sup x y

theorem mul_sup_left (x x' : S.Pt A) (y : S.Pt B) :
    (S.val _).q (S.mul (x ⊔ x') y) = (S.val _).q (S.mul x y) ⊔ (S.val _).q (S.mul x' y) := by
  rw [← act_mulComm, mul_sup_right, act_sup, PreBT.q_sup, act_mulComm, act_mulComm]

theorem rk_sum_self (x y : S.Pt A) :
    2 * (S.val _).rk (S.sum .rfl x y) = (S.val A).rk x + (S.val A).rk y := by
  apply mul_left_cancel₀ A.dim_pos.ne'
  rw [← mul_assoc, mul_two, mul_add, ← S.rk_sum .rfl]
  rw [Row.dim_sum]

theorem gap_shearQ (x y : S.Pt A) :
    2 * gap ((S.val _).q (S.act (.shear (.refl A) (aid _)) (S.sum .rfl x y)))
      ((S.val _).q (S.sum .rfl x y)) =
    gap ((S.val A).q x) ((S.val A).q y) := by
  simp only [gap, ← PreBT.q_inf, inf_shear, PreBT.rk_q, rk_act]
  rw [mul_sub, rk_sum_self, rk_sum_self, add_sub_add_right_eq_sub]

@[elab_as_elim] theorem q_induction {motive : (S.val A).Q → Prop} (q : (S.val A).Q)
    (qmk : ∀ x, motive ((S.val A).q x)) : motive q := by
  obtain ⟨x, rfl⟩ := (S.val A).q_surjective q
  exact qmk x

theorem sum_intervalQ (h : A.Same B) {x x' : (S.val A).Q} {y : (S.val B).Q} {z} :
    S.sumQ h x y ≤ z → z ≤ S.sumQ h x' y → ∃ t, z = S.sumQ h t y := by
  induction x using q_induction
  induction x' using q_induction
  induction y using q_induction
  induction z using q_induction
  rename_i x x' y z
  let V := S.val h.sum
  change V.q (S.sum h x y) ≤ V.q z → V.q z ≤ V.q (S.sum h x' y) → _
  intro hl hr
  let l := S.sum h x y
  let r := S.sum h (x ⊔ x') y
  have lr : l ≤ r := S.sum_mono h le_sup_left le_rfl
  have vr : V.q z ≤ V.q r := hr.trans (V.q_monotone (S.sum_mono h le_sup_right le_rfl))
  obtain ⟨t, ht⟩ := S.sum_interval h (le_inf le_sup_left lr) (inf_le_right (a := l ⊔ z))
  refine ⟨(S.val _).q t, ?_⟩
  change V.q z = V.q (S.sum h t y)
  rw [← ht, PreBT.q_inf, PreBT.q_sup, sup_eq_right.mpr hl, inf_eq_left.mpr vr]

/-- Pass to a (not necessarily complete) local metric system. -/
def quot [∀ A, MetricSpace (S.val A).Q] [∀ A, BTMetric (S.val A).Q] : LMS C false where
  Pt A := (S.val A).Q
  complete := by simp
  cat := by simp
  mass A := (S.val A).mass
  rk_zero := S.rk_zero
  act := S.actQ
  sum := S.sumQ
  mul := S.mulQ
  sum_interval := S.sum_intervalQ
  act_zero e := congrArg (S.val _).q (S.act_zero e)
  act_refl x := q_induction S x (fun x => congrArg (S.val _).q (S.act_refl x))
  act_trans e f x := S.q_induction x fun x => congrArg (S.val _).q (S.act_trans e f x)
  act_sum e f h x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      congrArg (S.val _).q (S.act_sum e f h x y)
  act_sumAssoc h k x y z :=
    S.q_induction x fun x => S.q_induction y fun y => S.q_induction z fun z =>
      congrArg (S.val _).q (S.act_sumAssoc h k x y z)
  act_sumComm h x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      congrArg (S.val _).q (S.act_sumComm h x y)
  sum_zero_zero h := congrArg (S.val _).q (S.sum_zero_zero h)
  act_mul e f x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      congrArg (S.val _).q (S.act_mul e f x y)
  act_mulAssoc x y z :=
    S.q_induction x fun x => S.q_induction y fun y => S.q_induction z fun z =>
      congrArg (S.val _).q (S.act_mulAssoc x y z)
  act_mulComm x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      S.act_mulComm x y
  act_oneMul x := S.q_induction x fun x => congrArg (S.val _).q (S.act_oneMul x)
  act_mulOne x := S.q_induction x fun x => congrArg (S.val _).q (S.act_mulOne x)
  act_sumMul h x y z :=
    S.q_induction x fun x => S.q_induction y fun y => S.q_induction z fun z =>
      congrArg (S.val _).q (S.act_sumMul h x y z)
  act_mulSum h x y z :=
    S.q_induction x fun x => S.q_induction y fun y => S.q_induction z fun z =>
      congrArg (S.val _).q (S.act_mulSum h x y z)
  mul_zero_zero A B := congrArg (S.val _).q (S.mul_zero_zero A B)
  rk_act e x := S.q_induction x fun x => S.rk_act e x
  act_shift e x t := S.q_induction x fun x => congrArg (S.val _).q (S.act_shift e x t)
  rk_sum h x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      S.rk_sum h x y
  sum_shift h x y t :=
    S.q_induction x fun x => S.q_induction y fun y =>
      congrArg (S.val _).q (S.sum_shift h x y t)
  sum_sup h x x' y y' :=
    S.q_induction x fun x => S.q_induction x' fun x' => S.q_induction y fun y =>
      S.q_induction y' fun y' =>
      congrArg (S.val _).q (S.sum_sup h x x' y y')
  rk_mul x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      S.rk_mul x y
  shift_mul x y t :=
    S.q_induction x fun x => S.q_induction y fun y =>
      congrArg (S.val _).q (S.shift_mul x y t)
  mul_sup_left x x' y :=
    S.q_induction x fun x => S.q_induction x' fun x' => S.q_induction y fun y =>
      S.mul_sup_left x x' y
  gap_shear x y :=
    S.q_induction x fun x => S.q_induction y fun y =>
      S.gap_shearQ x y
  act_mono e := by
    intro x y
    induction x using q_induction
    induction y using q_induction
    exact S.act_le e

end PreLMS
end OAI.ArithmeticGeometry.Langlands
