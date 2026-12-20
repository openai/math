module

public import OAI.NumberTheory.BSD.C04.WallExp
public import OAI.NumberTheory.BSD.C05.QEmb.Lift

/-!
# Transport of wall exponents
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD

variable {ι κ σ R : Type*} [Finite ι] [Finite κ] [Finite σ] [Field R]

lemma Wall.ratio_cast_pos [LinearOrder R] [IsStrictOrderedRing R]
    (w : Wall ι) (e : QEmb ι κ) :
    0 < (w.ratio e : R) := Rat.cast_pos.mpr (w.ratio_pos e)

namespace WallExp

def lift (e : QEmb ι κ) : WallExp ι R →+ WallExp κ R :=
  Finsupp.weight fun w => Finsupp.single (w.push e) (w.ratio e)

@[simp] lemma lift_single (e : QEmb ι κ) (w : Wall ι) (s : R) :
    lift e (Finsupp.single w s) = Finsupp.single (w.push e) (s * w.ratio e) := by
  rw [lift, Finsupp.weight_single, Finsupp.smul_single, smul_eq_mul]

@[simp] lemma lift_apply (e : QEmb ι κ) (x : WallExp ι R) (w : Wall ι) :
    lift e x (w.push e) = x w * w.ratio e := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul]
  | single v s =>
    classical
    by_cases h : v = w
      <;> simp [h]

lemma lift_of_notMem {e : QEmb ι κ} (x : WallExp ι R) {v : Wall κ}
    (h : v ∉ Set.range (Wall.pushEmb e)) : lift e x v = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w s =>
    have he : w.push e ≠ v := fun he => h ⟨w,he⟩
    simp [he]

lemma lift_smul (e : QEmb ι κ) (a : R) (x : WallExp ι R) :
    lift e (a • x) = a • lift e x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, smul_add]
  | single w s => rw [Finsupp.smul_single, lift_single, lift_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma lift_pad (f : ι ↪ κ) (x : WallExp ι R) :
    lift (.pad f) x = pad f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single => simp [Wall.push_pad]

@[simp] lemma lift_id (x : WallExp ι R) : lift (.id ι) x = x := by
  simp [QEmb.id, lift_pad]

lemma lift_lift [CharZero R] (e : QEmb κ σ) (d : QEmb ι κ) (x : WallExp ι R) :
    lift e (lift d x) = lift (e.comp d) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single => simp [Wall.push_push, Wall.ratio_comp, mul_assoc]

lemma weight_lift [StarRing R] [TrivialStar R] [CharZero R] (e : QEmb ι κ) (x : WallExp ι R) :
    weight (lift e x) = (weight x).lift e := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Herm.lift_add]
  | single => simp [Herm.lift_smul, Wall.lift_sq, mul_smul]

lemma lift_injective [CharZero R] (e : QEmb ι κ) :
    Function.Injective (lift (R := R) e) := by
  intro x y h
  ext w
  have hp : (w.ratio e : R) ≠ 0 := Rat.cast_ne_zero.mpr (w.ratio_pos e).ne'
  exact mul_right_cancel₀ hp (by rw [← lift_apply, ← lift_apply, h])

lemma support_lift [CharZero R] (e : QEmb ι κ) (x : WallExp ι R) :
    (lift e x).support = x.support.map (Wall.pushEmb e) := by
  ext v
  by_cases h : v ∈ Set.range (Wall.pushEmb e)
  · obtain ⟨w,rfl⟩ := h
    simp [(w.ratio_pos e).ne']
  have h' (w) : Wall.push w e ≠ v := fun he => h ⟨w,he⟩
  simp [lift_of_notMem _ h, h']

variable [LinearOrder R] [IsStrictOrderedRing R]

@[simp] lemma lift_le_lift (e : QEmb ι κ) (x y : WallExp ι R) :
    lift e x ≤ lift e y ↔ x ≤ y := by
  have hh (w : Wall ι) :
      lift e x (w.push e) ≤ lift e y (w.push e) ↔ x w ≤ y w := by
    rw [lift_apply, lift_apply, mul_le_mul_iff_left₀ (w.ratio_cast_pos e)]
  constructor
  · exact fun h w => (hh w).mp (h _)
  · intro h v
    by_cases he : v ∈ Set.range (Wall.pushEmb e)
    · obtain ⟨w,rfl⟩ := he
      exact (hh w).mpr (h w)
    · simp [lift_of_notMem _ he]

@[simp] lemma lift_nonneg (e : QEmb ι κ) (x : WallExp ι R) :
    0 ≤ lift e x ↔ 0 ≤ x := by simpa using lift_le_lift e 0 x

lemma lift_sup (e : QEmb ι κ) (x y : WallExp ι R) :
    lift e (x ⊔ y) = lift e x ⊔ lift e y := by
  ext v
  rw [Finsupp.sup_apply]
  by_cases he : v ∈ Set.range (Wall.pushEmb e)
  · obtain ⟨w,rfl⟩ := he
    rw [Wall.pushEmb_apply, lift_apply, lift_apply, lift_apply, Finsupp.sup_apply]
    have h : Monotone (fun r : R => r * (w.ratio e : R)) :=
      fun _ _ he => mul_le_mul_of_nonneg_right he (w.ratio_cast_pos e).le
    exact h.map_sup _ _
  simp [lift_of_notMem _ he]

lemma lift_inf (e : QEmb ι κ) (x y : WallExp ι R) :
    lift e (x ⊓ y) = lift e x ⊓ lift e y := by
  ext v
  rw [Finsupp.inf_apply]
  by_cases he : v ∈ Set.range (Wall.pushEmb e)
  · obtain ⟨w,rfl⟩ := he
    rw [Wall.pushEmb_apply, lift_apply, lift_apply, lift_apply, Finsupp.inf_apply]
    have h : Monotone (fun r : R => r * (w.ratio e : R)) :=
      fun _ _ he => mul_le_mul_of_nonneg_right he (w.ratio_cast_pos e).le
    exact h.map_inf _ _
  simp [lift_of_notMem _ he]

end WallExp

namespace WallPos

variable [LinearOrder R] [IsStrictOrderedRing R]

def lift (e : QEmb ι κ) : WallPos ι R →+ WallPos κ R where
  toFun x := ⟨WallExp.lift e x.val, (WallExp.lift_nonneg ..).mpr x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

@[simp] lemma lift_val (e : QEmb ι κ) (x : WallPos ι R) :
    (lift e x).val = WallExp.lift e x.val := rfl

@[simp] lemma lift_single (e : QEmb ι κ) (w : Wall ι) (s : {s : R // 0 ≤ s}) :
    lift e (single w s) = single (w.push e) ⟨s.val * w.ratio e,
      mul_nonneg s.property (w.ratio_cast_pos e).le⟩ :=
  Subtype.ext (WallExp.lift_single ..)

lemma lift_pad (f : ι ↪ κ) (x : WallPos ι R) :
    lift (.pad f) x = pad f x :=
  Subtype.ext (WallExp.lift_pad ..)

@[simp] lemma lift_id (x : WallPos ι R) : lift (.id ι) x = x :=
  Subtype.ext (WallExp.lift_id _)

lemma lift_lift (e : QEmb κ σ) (d : QEmb ι κ) (x : WallPos ι R) :
    lift e (lift d x) = lift (e.comp d) x :=
  Subtype.ext (WallExp.lift_lift ..)

lemma weight_lift [StarRing R] [TrivialStar R] (e : QEmb ι κ) (x : WallPos ι R) :
    weight (lift e x) = (weight x).lift e :=
  WallExp.weight_lift ..

lemma lift_injective (e : QEmb ι κ) :
    Function.Injective (lift (R := R) e) :=
  fun _ _ h => Subtype.ext (WallExp.lift_injective e (congrArg Subtype.val h))

@[simp] lemma lift_le_lift (e : QEmb ι κ) (x y : WallPos ι R) :
    lift e x ≤ lift e y ↔ x ≤ y :=
  WallExp.lift_le_lift ..

lemma lift_sup (e : QEmb ι κ) (x y : WallPos ι R) :
    lift e (x ⊔ y) = lift e x ⊔ lift e y :=
  Subtype.ext (WallExp.lift_sup ..)

lemma lift_inf (e : QEmb ι κ) (x y : WallPos ι R) :
    lift e (x ⊓ y) = lift e x ⊓ lift e y :=
  Subtype.ext (WallExp.lift_inf ..)

end WallPos

end OAI.NumberTheory.BSD
