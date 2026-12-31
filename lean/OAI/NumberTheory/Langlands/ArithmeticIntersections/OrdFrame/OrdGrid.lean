module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SelectionProto
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slot.SlotJoin
public import OAI.NumberTheory.Langlands.KitFun.Powers
public import OAI.NumberTheory.Langlands.KitFun.UltraFunctor
public import OAI.NumberTheory.Langlands.Lab.Gate.UltraGate
import OAI.NumberTheory.Langlands.LabelFamily.UltraGerm

/-!
# Ordinary label grid

The repetitions into the proto-frame, wired as in `Selection.Slot.SlotJoin`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Lab Selection Filter Topology

variable (F : OrdFrame)

theorem tendsto_slot (t : Time) (A : Lab F.kit) :
    Tendsto (fun n => logCard (Slot t n → A.seq n) / F.proto.R n)
      F.U.f (𝓝 (t.val * F.labScale.rate A)) := by
  apply (((Slot.tendsto_card t).mono_left F.free).mul (F.labScale.tendsto_rate A)).congr
  intro n
  rw [logCard, logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow,
    Nat.card_eq_fintype_card (α := Slot t n), div_mul_div_comm, proto_R,
    mul_comm (F.R n)]

theorem slot_ok (t : Time) (A : ℕ → Lab finiteKit) (h : F.labScale.family.ok A) :
    F.proto.labScale.family.ok (fun n => KitFun.power (Slot t n) (A n)) :=
  LabScale.regular_of_tendsto (s := F.proto.labScale)
    (F.tendsto_slot t (F.labScale.family.germ A h))

/-- Power indexed by extra slots. -/
def part (t : Time) : KitFun F.kit F.proto.kit :=
  KitFun.ultra _ _ rfl (fun n => KitFun.power (Slot t n)) (F.slot_ok t)

theorem rate_part (t : Time) (A : Lab F.kit) :
    F.proto.labScale.rate (F.part t A) = t.val * F.labScale.rate A :=
  tendsto_nhds_unique (F.proto.labScale.tendsto_rate _) (F.tendsto_slot t A)

theorem reps_part_gate (t : Time) {A B : Lab F.kit} (e : Gate A B)
    {g : ∀ n, A.seq n → B.seq n} (hg : A.Reps B e g) :
    (F.part t A).Reps (F.part t B) ((F.part t).gate e)
      (fun n (x : Slot t n → A.seq n) i => g n (x i)) :=
  KitFun.ultra_gate_map (F := F.labScale.family) (G := F.proto.labScale.family)
    rfl (F.slot_ok t) (v := fun n => ⟨g n, trivial⟩) hg

theorem reps_part_mul (t : Time) (A B : Lab F.kit) :
    ((F.part t A).prod (F.part t B)).Reps (F.part t (A.prod B)) ((F.part t).mul A B)
      (fun n (p : (Slot t n → A.seq n) × (Slot t n → B.seq n)) i => (p.1 i, p.2 i)) :=
  fun _ => rfl

def slotCombine (d : Slice) (A : Lab F.kit) :
    Gate ((F.part d.lhs A).prod (F.part d.rhs A)) (F.part d.total A) :=
  .ultraMap _ _ (fun _ => ⟨fun x => Slot.join d x.1 x.2, trivial⟩) (by
    filter_upwards [d.eventually_OK.filter_mono F.free] with n ok
    exact (Slot.joinEquiv d ok (A := A.seq n)).bijective)

theorem reps_slotCombine (d : Slice) (A : Lab F.kit) :
    ((F.part d.lhs A).prod (F.part d.rhs A)).Reps (F.part d.total A) (F.slotCombine d A)
      (fun _ x => Slot.join d x.1 x.2) :=
  Gate.reps_ultraMap _ _ _ _

def slotFlip (i : Axis) (t : Time) (A : Lab F.kit) :
    Gate (F.part t A) (F.part t A) :=
  .ultraMap _ _ (fun _ => ⟨Slot.flipArr i t, trivial⟩)
    (.of_forall fun _ => Function.Involutive.bijective (Slot.flipArr_flipArr i t))

theorem reps_slotFlip (i : Axis) (t : Time) (A : Lab F.kit) :
    (F.part t A).Reps (F.part t A) (F.slotFlip i t A)
      (fun _ => Slot.flipArr i t) :=
  Gate.reps_ultraMap _ _ _ _

/-- Alias to `Lab.cls` making the slot coordinates explicit. -/
def slotCls (t : Time) (A : Lab F.kit) (x : ∀ n, Slot t n → A.seq n) : F.part t A :=
  (F.part t A).cls x

theorem slotCls_surj (t) (A : Lab F.kit) : Function.Surjective (F.slotCls t A) :=
  (F.part t A).surjective_cls

theorem slotCls_eq (t) (A : Lab F.kit) {x y} :
    F.slotCls t A x = F.slotCls t A y ↔ ∀ᶠ n in F.U.f, x n = y n :=
  (F.part t A).cls_eq_iff

theorem gate_slotCls (t) {A B : Lab F.kit} (e : Gate A B)
    {g : ∀ n, A.seq n → B.seq n} (hg : A.Reps B e g) (x) :
    (F.part t).gate e (F.slotCls t A x) = F.slotCls t B (fun n i => g n (x n i)) :=
  F.reps_part_gate t e hg x

theorem mul_slotCls (t) (A B : Lab F.kit) (x y) :
    (F.part t).mul A B (F.slotCls t A x, F.slotCls t B y) =
      F.slotCls t (A.prod B) (fun n i => (x n i, y n i)) := rfl

theorem combine_slotCls (d : Slice) (A : Lab F.kit) (x y) :
    F.slotCombine d A (F.slotCls d.lhs A x, F.slotCls d.rhs A y) =
      F.slotCls d.total A (fun n => Slot.join d (x n) (y n)) :=
  F.reps_slotCombine d A (fun n => (x n, y n))

theorem flip_slotCls (i : Axis) (t : Time) (A : Lab F.kit) (x) :
    F.slotFlip i t A (F.slotCls t A x) =
      F.slotCls t A (fun n => Slot.flipArr i t (x n)) :=
  F.reps_slotFlip i t A x

/-- Grid of repetitions into the proto-frame. -/
@[instance_reducible]
def grid : Grid F.kit F.proto.kit where
  part := F.part
  combine := F.slotCombine
  combine_gate d _ _ e x y := by
    obtain ⟨x,rfl⟩ := F.slotCls_surj _ _ x
    obtain ⟨y,rfl⟩ := F.slotCls_surj _ _ y
    have hr := e.toMap.reps_seq
    simp only [combine_slotCls, F.gate_slotCls _ e hr]
    exact congrArg _ (funext fun n => Slot.join_map ..)
  combine_pair d _ _ x y z w := by
    obtain ⟨x,rfl⟩ := F.slotCls_surj _ _ x
    obtain ⟨y,rfl⟩ := F.slotCls_surj _ _ y
    obtain ⟨z,rfl⟩ := F.slotCls_surj _ _ z
    obtain ⟨w,rfl⟩ := F.slotCls_surj _ _ w
    simp only [mul_slotCls, combine_slotCls]
    exact congrArg _ (funext fun n => Slot.join_pair ..)
  flip := F.slotFlip
  flip_spec i t A x y := by
    obtain ⟨x,rfl⟩ := F.slotCls_surj _ _ x
    obtain ⟨y,rfl⟩ := F.slotCls_surj _ _ y
    rw [combine_slotCls, combine_slotCls, flip_slotCls]
    apply (F.slotCls_eq t A).mpr
    filter_upwards [(Slice.half i t).eventually_OK.filter_mono F.free] with n ok
    exact Slot.flipArr_half i t ok _ _
  flip_combine i d h A x y := by
    obtain ⟨x,rfl⟩ := F.slotCls_surj _ _ x
    obtain ⟨y,rfl⟩ := F.slotCls_surj _ _ y
    simp only [combine_slotCls, flip_slotCls]
    apply (F.slotCls_eq _ _).mpr
    filter_upwards [(Slot.flipArr_join i d h).filter_mono F.free] with n hn
    exact hn (A.seq n) _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
