module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Engine
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Tensor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Ray
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Rank growth on homogeneous axes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet

/-- Multiply one coordinate. -/
def stretch (c : Widths) (i : ℕ) (t : ℚ) : Widths :=
  fun j => if j = i then t * c j else c j

lemma stretch_step (c i t) : stretch c i t = step c i (t * c i - c i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [stretch]
  · simp [stretch, step, h]

@[simp] lemma stretch_self (c i t) : stretch c i t i = t * c i := ite_eq_left rfl
lemma stretch_ne (c : Widths) {i j} (hne : j ≠ i) (t) :
    stretch c i t j = c j := ite_eq_right hne

lemma Above.stretch {c} (hc : Above 0 c) (i) {t} (ht : 0 < t) : Above 0 (stretch c i t) := by
  intro j
  by_cases h : j = i
  · subst j; rw [stretch_self]; exact mul_pos ht (hc i)
  · rw [stretch_ne _ h]; exact hc j

/-- Proportionality in a single width. -/
def Scales (i : ℕ) (f : Widths → ℝ) : Prop :=
  ∀ ⦃c⦄, Above 0 c → ∀ ⦃t⦄, 0 < t → f (stretch c i t) = t * f c

variable {S U : Finset ℕ} {i : ℕ} {c : Widths}

lemma diag_stretch (hi : i ∈ S) (c : Widths) (t : ℚ) :
    diag S (stretch c i t) =
      (diag S c - c i • HMat.diagId {i}) + t • (c i • HMat.diagId {i}) := by
  rw [stretch_step, diag_step hi, sub_smul, mul_smul, sub_add_eq_add_sub, add_sub_assoc]

namespace Cable

variable {T : Tower} {C : Sheet} {ℓ : C.LocLen}

def Grows (X : Cable T C) (ℓ : C.LocLen) (i : ℕ) : Prop :=
  ∀ ⦃c⦄, Above 0 c → ∀ ⦃t⦄, 0 < t → ℓ.obj (X.obj (stretch c i t)) = t * ℓ.obj (X.obj c)

variable [C.Linear KB] {X Y : Cable T C} {F : Pen T C}

private lemma Grows.zeroRay (h : X.Grows ℓ i) (hi : i ∈ S)
    (hf : X.Rep S 0 F) (hc : Above 0 c) :
    F.ZeroRay ℓ (diag S c - c i • HMat.diagId {i}) (c i • HMat.diagId {i}) where
  step := (HMat.Step.axis i).rat_smul (hc i).le
  mem ht := by rw [← diag_stretch hi]; exact hf.mem (hc.stretch i ht)
  rank ht := by
    rw [sub_add_cancel, ← diag_stretch hi, hf.obj hc, hf.obj (hc.stretch i ht)]
    exact h hc ht

lemma Sound.obj_stretch_of_notMem {P} (h : X.Sound P S 0) (hi : i ∉ S)
    (hc : Above 0 c) {t} (ht : 0 < t) : X.obj (stretch c i t) = X.obj c := by
  rw [← h.rep_pen.obj (hc.stretch i ht), stretch_step, diag_step' hi, h.rep_pen.obj hc]

theorem Hom.scales [T.Laws] [Pen.Laws] [C.Ab] {f} (h : X.Hom Y 0 f)
    (hk : Pen.KClosed (fun A => ℓ.Local A.full))
    {P} (hp : ∀ ⦃A⦄, P A → ℓ.Local A.full)
    (hx : X.Sound P S 0) (hy : Y.Sound P S 0)
    (hi : i ∈ S) (gx : X.Grows ℓ i) (gy : Y.Grows ℓ i) :
    Scales i (fun c => ℓ.arr (f c)) := by
  intro c hc t ht
  obtain ⟨a, ha, e⟩ := h.extend hx.rep_pen hy.rep_pen hc
  rw [Pen.Hom, pen_dom Y, ← pen_dom X, Set.inter_self] at ha
  have r := ha.image_ray hx.rep_pen.ex hy.rep_pen.lex
    (hx.pen_sound hx.rep_pen hk hp).all (hy.pen_sound hy.rep_pen hk hp).all le_rfl
    (gx.zeroRay hi hx.rep_pen hc) (gy.zeroRay hi hy.rep_pen hc) ht
  have eq : Braid.diagLift S c (diag S (stretch c i t)) = stretch c i t := by
    rw [stretch_step, diag_step hi, diagLift_step (hc.mem_grid S) hi, diagLift_self]
  rwa [sub_add_cancel, ← diag_stretch hi, e _ (hc.mem_grid S), diagLift_self,
    e _ ((hc.stretch i ht).mem_grid S), eq] at r

end Cable

namespace Cable.Grows

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB]
    {v : W.Place} {d : ℝ} {ω : v.Ev} {X Y : Cable T W.C}

theorem mul_right (gx : X.Grows ω.len i)
    (hx : X.Sound (v.Flat d) S 0) (hy : Y.Sound (v.Flat d) U 0) (hi : i ∉ U) :
    (X*Y).Grows ω.len i := by
  intro c hc t ht
  rw [obj_mul, obj_mul, hy.obj_stretch_of_notMem hi hc ht,
    (hx.all (hc.stretch i ht)).len_mul (hy.all hc).killed,
    (hx.all hc).len_mul (hy.all hc).killed, gx hc ht, mul_assoc, mul_div_assoc]

theorem mul_left (gy : Y.Grows ω.len i)
    (hx : X.Sound (v.Flat d) S 0) (hy : Y.Sound (v.Flat d) U 0) (hi : i ∉ S) :
    (X*Y).Grows ω.len i := by
  intro c hc t ht
  rw [obj_mul, obj_mul, hx.obj_stretch_of_notMem hi hc ht,
    (hx.all hc).len_mul (hy.all (hc.stretch i ht)).killed,
    (hx.all hc).len_mul (hy.all hc).killed, gy hc ht, mul_left_comm, mul_div_assoc]

end Cable.Grows

lemma stretch_at (hc : Above 0 c) (i : ℕ) (z : ℚ) :
    stretch c i (z / c i) i = z := by rw [stretch_self, div_mul_cancel₀ _ (hc i).ne']

lemma Scales.step {f} (hi : Scales i f) (hc : Above 0 c) {z : ℚ} (hz : 0 < z) :
    f (step c i (z-c i)) = (z / (c i : ℝ)) * f c := by
  have h := hi hc (div_pos hz (hc i))
  rwa [stretch_step, div_mul_cancel₀ _ (hc i).ne', Rat.cast_div] at h

lemma Scales.positive {j} (hne : i ≠ j) {f} (hi : Scales i f) (hj : Scales j f)
    {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (atSpot : ∀ c, Above 0 c → c i = a → c j = b → 0 < f c)
    (hc : Above 0 c) : 0 < f c := by
  have h1 := div_pos ha (hc i)
  have hc' := hc.stretch i h1
  have h2 := div_pos hb (hc' j)
  have h := atSpot _ (hc'.stretch j h2)
    (by rw [stretch_ne _ hne, stretch_at hc]) (stretch_at hc' ..)
  rw [hj hc' h2, hi hc h1] at h
  exact (pos_of_mul_pos_right
    (pos_of_mul_pos_right h (by exact_mod_cast h2.le)) (by exact_mod_cast h1.le))

end OAI.NumberTheory.BSD.RADCOM.Braid
