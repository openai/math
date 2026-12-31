module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector
public import OAI.NumberTheory.Langlands.EN.Motion
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Motions induced by spare-axis flips

To act on a register within an arbitrary state, apply the spare-axis
flip on that register to the family representing the state. This preserves
consistency so defines an operation on the selected states. We check
the motion axioms by evaluating the family at one time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open Lab Filter EN

variable {K L : LabelKit} {A B C D : Lab K}

namespace Grid

variable (R : Grid K L) (i j : Axis) (t : Time)

theorem flip_gate (e : Gate A B) (x) :
    R.flip i t B ((R.part t).gate e x) =
      (R.part t).gate e (R.flip i t A x) := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (R.combine (.half i t) A).surjective x
  erw [R.combine_gate (.half i t), R.flip_spec, R.flip_spec, R.combine_gate (.half i t)]

theorem flip_mul (x : R.part t A) (y : R.part t B) :
    R.flip i t _ ((R.part t).mul A B (x, y)) =
      (R.part t).mul A B (R.flip i t A x, R.flip i t B y) := by
  obtain ⟨⟨x, x'⟩, rfl⟩ := (R.combine (.half i t) A).surjective x
  obtain ⟨⟨y, y'⟩, rfl⟩ := (R.combine (.half i t) B).surjective y
  erw [← R.combine_pair (.half i t), R.flip_spec, R.combine_pair, R.flip_spec, R.flip_spec]

theorem flip_sq (x : R.part t A) :
    R.flip i t A (R.flip i t A x) = x := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (R.combine (.half i t) A).surjective x
  rw [R.flip_spec, R.flip_spec]

theorem flip_comm (x : R.part t A) :
    R.flip i t A (R.flip j t A x) = R.flip j t A (R.flip i t A x) := by
  by_cases h : i = j
  · subst j; rfl
  have h' : (Slice.half i t).axis ≠ some j := fun e => h (Option.some.inj e)
  obtain ⟨⟨x, y⟩, rfl⟩ := (R.combine (.half i t) A).surjective x
  erw [R.flip_spec, R.flip_combine j _ h', R.flip_spec, R.flip_combine j _ h']

/-- The spare-axis flip applied on the first register. -/
def flipLeft (A B : Lab K) :
    Gate (R.part t (A.prod B)) (R.part t (A.prod B)) :=
  ((R.part t).mul A B).symm.trans
    (((R.flip i t A).prod (.refl _)).trans ((R.part t).mul A B))

theorem flipLeft_mul (x : R.part t A) (y : R.part t B) :
    R.flipLeft i t A B ((R.part t).mul A B (x, y)) =
      (R.part t).mul A B (R.flip i t A x, y) := by
  rw [flipLeft, Gate.trans_apply, Gate.symm_apply_apply]
  rfl

theorem flipLeft_combine (d : Slice) (hd : d.axis ≠ some i)
    (x : R.part d.lhs (A.prod B)) (y : R.part d.rhs (A.prod B)) :
    R.flipLeft i d.total A B (R.combine d _ (x, y)) =
      R.combine d _ (R.flipLeft i _ A B x, R.flipLeft i _ A B y) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part d.lhs).mul A B).surjective x
  obtain ⟨⟨c, e⟩, rfl⟩ := ((R.part d.rhs).mul A B).surjective y
  rw [R.combine_pair, R.flipLeft_mul, R.flipLeft_mul, R.flipLeft_mul, R.combine_pair,
    R.flip_combine i d hd]

end Grid

private theorem same {A B : Lab K} {G : Geo K}
    {e f : Gate A B} {x : State G A} (h : ∀ a, e a = f a) :
    push e x = push f x := by rw [Gate.ext h]

namespace Selector

variable {R : Grid K L} {G : Geo L} {H : Geo K}
  (S : Selector R G H) (i j : Axis)

theorem exists_motion_left (x : State H (A.prod B)) :
    ∃ y : State H (A.prod B), ∀ t, S.rep t y = push (R.flipLeft i t A B) (S.rep t x) := by
  apply S.stable x (fun t => R.flipLeft i t A B)
  filter_upwards [Slice.tests_avoid i, S.consistent x] with d hd hx
  rw [← hx, ← push_prod, ← push_trans, ← push_trans]
  refine same fun z => ?_
  rcases z with ⟨a, b⟩
  exact (R.flipLeft_combine i d hd a b).symm

/-- Spare-axis motion on selected states. -/
def motion : Motion H := ⟨fun x => (S.exists_motion_left i x).choose⟩

theorem rep_left (t : Time) (x : State H (A.prod B)) :
    S.rep t ((S.motion i).left x) = push (R.flipLeft i t A B) (S.rep t x) :=
  (S.exists_motion_left i x).choose_spec t

theorem rep_whole (t : Time) (x : State H A) :
    S.rep t ((S.motion i).whole x) = push (R.flip i t A) (S.rep t x) := by
  rw [Motion.whole, S.rep_push, S.rep_left, S.rep_push, ← push_trans, ← push_trans]
  apply same
  intro a
  rw [Gate.trans_apply, Gate.trans_apply]
  obtain ⟨⟨x, y⟩, e⟩ := ((R.part t).mul A K.unit).surjective
    ((R.part t).gate (Gate.prodUnit A).symm a)
  have hx : x = a := (R.part t).read_ext fun c => by
    have h := congrArg (fun z : R.part t (A.prod K.unit) => ((R.part t).read c z).1) e
    simpa using h
  subst x
  rw [← e, R.flipLeft_mul]
  exact (R.part t).read_ext fun _ => by simp

private theorem gatePair (F : KitFun K L) (e : Gate A C) (f : Gate B D)
    (x : F A) (y : F B) :
    F.gate (e.prod f) (F.mul A B (x, y)) = F.mul C D (F.gate e x, F.gate f y) :=
  F.read_ext fun _ => by simp

private theorem gateAssoc (F : KitFun K L) (x : F A) (y : F B) (z : F C) :
    F.gate (.assoc A B C) (F.mul _ _ (F.mul A B (x, y), z)) =
      F.mul _ _ (x, F.mul B C (y, z)) :=
  F.read_ext fun _ => by simp

private theorem gateSwap (F : KitFun K L) (x : F A) (y : F B) (z : F C) :
    F.gate (.swap12 A B C) (F.mul _ _ (x, F.mul B C (y, z))) =
      F.mul _ _ (y, F.mul A C (x, z)) :=
  F.read_ext fun _ => by simp

private def one : Time := ⟨1, one_pos⟩

private theorem rep_dist (x y : State H A) :
    dist (S.rep one x) (S.rep one y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  exact (S.dist_sq ..).trans (one_mul _)

theorem lawful : (S.motion i).Lawful where
  left_zero _ _ := by
    apply S.injective one
    rw [S.rep_left, S.rep_zero, push_zero]
  dist_left x y := by
    rw [← S.rep_dist, S.rep_left, S.rep_left, dist_push, S.rep_dist]
  left_warm x t := by
    apply S.injective one
    rw [S.rep_left, S.rep_warm, S.rep_warm, S.rep_left, push_warm]
  natural {A B C D} e f x := by
    apply S.injective one
    simp only [S.rep_push, S.rep_left, ← push_trans]
    apply same
    intro v
    obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part one).mul A B).surjective v
    simp only [Gate.trans_apply, gatePair, R.flipLeft_mul, R.flip_gate]
  spectator {A B C} x z := by
    apply S.injective one
    simp only [S.rep_push, S.rep_left, S.rep_tens]
    have h := push_prod (R.flipLeft i one A B) (.refl _) (S.rep one x) (S.rep one z)
    rw [push_refl] at h
    rw [← h]
    simp only [← push_trans]
    apply same
    rintro ⟨v, c⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part one).mul A B).surjective v
    simp only [Gate.trans_apply, Gate.prod_apply, Gate.refl_apply, gateAssoc, R.flipLeft_mul]
  diagonal {A B C} x := by
    apply S.injective one
    simp only [Motion.second, S.rep_push, S.rep_left, ← push_trans]
    apply same
    intro v
    obtain ⟨⟨w, c⟩, rfl⟩ := ((R.part one).mul _ C).surjective v
    obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part one).mul A B).surjective w
    simp only [Gate.trans_apply, KitFun.gate_trans, gateSwap, gateAssoc,
      R.flipLeft_mul, R.flip_mul]

theorem compatible : (S.motion i).Compatible (S.motion j) := by
  intro A B C x
  apply S.injective one
  simp only [Motion.second, S.rep_push, S.rep_left, ← push_trans]
  apply same
  intro v
  obtain ⟨⟨a, w⟩, rfl⟩ := ((R.part one).mul A _).surjective v
  obtain ⟨⟨b, c⟩, rfl⟩ := ((R.part one).mul B C).surjective w
  simp only [Gate.trans_apply, gateSwap, R.flipLeft_mul]

private theorem extMotion {m n : Motion H}
    (h : ∀ {A B : Lab K} (x : State H (A.prod B)), m.left x = n.left x) :
    m = n := by
  cases m; cases n
  congr
  funext A B x
  exact h x

theorem motion_sq : S.motion i * S.motion i = 1 := by
  apply extMotion
  intro A B x
  change (S.motion i).left ((S.motion i).left x) = x
  apply S.injective one
  rw [S.rep_left, S.rep_left, ← push_trans]
  refine Eq.trans (same ?_) (push_refl _)
  intro v
  obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part one).mul A B).surjective v
  rw [Gate.trans_apply, R.flipLeft_mul, R.flipLeft_mul, R.flip_sq]
  rfl

theorem motion_comm : S.motion i * S.motion j = S.motion j * S.motion i := by
  apply extMotion
  intro A B x
  change (S.motion i).left ((S.motion j).left x) =
    (S.motion j).left ((S.motion i).left x)
  apply S.injective one
  simp only [S.rep_left, ← push_trans]
  apply same
  intro v
  obtain ⟨⟨a, b⟩, rfl⟩ := ((R.part one).mul A B).surjective v
  simp only [Gate.trans_apply, R.flipLeft_mul]
  rw [R.flip_comm]

theorem eventually_whole (x : State H A) :
    ∀ᶠ i in cocountable, (S.motion i).whole x = x := by
  filter_upwards [Slice.tests_half (S.consistent x)] with i hi
  apply S.injective one
  rw [S.rep_whole]
  erw [← hi one, ← push_trans]
  let y := S.rep one.half x
  let e := R.combine (.half i one) A
  calc
    _ = push ((Gate.swap ..).trans e) (y ⊗ₑ y) :=
      same fun (a, b) => R.flip_spec i one A a b
    _ = push e (y ⊗ₑ y) := by rw [push_trans, push_swap]

end Selector

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
