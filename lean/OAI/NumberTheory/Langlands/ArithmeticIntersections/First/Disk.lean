module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Rated.Dynamo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryModel.Valid.OrdinaryEmit
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Emitting ordinary digits into windows

Local setting for solving on each prime sector (`Disk`). For each ordinary
digit shell in a bounded [0,b-a] box the model emits a subobject in the
[a,b] window. Also shear tests for maps; in particular intersecting with
the kernel of an induced map is read by an explicit sum of shells.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Filter Meters Digit EN Arrows Arrows.Scene

/-- Base imports for working with disks. -/
class Fire : Prop extends EmAtlasTheorem, AtlasTheorem, Digit.API

variable [Fire]

structure Disk (o : OrdFrame) (p : Nat.Primes) where
  G : Geo o.kit
  [control : Control G]
  [split : Split G]
  hr : RatesOK G o.plan.N
  W : (emScene G o.plan hr).Windows
  M : OrdinaryModel o p G

namespace Disk
attribute [instance] control split

variable {o : OrdFrame} {p : Nat.Primes} (L : Disk o p)

abbrev Valid : Prop := L.M.Valid 1

abbrev seg (a b : ℝ) := L.W.win.seq (Win.eval _ a b)

variable {a b : ℝ} {A B : ALab o.kit}
variable (w : o.plan.Wire A)

def mark (x : Sb (L.seg a b w.row)) : Em L.G A :=
  BT.shift ((L.W.lens a b).readWire w x) (-a)

variable {x y : Sb (L.seg a b w.row)}

lemma mark_le : L.mark w x ≤ L.mark w y ↔ x ≤ y :=
  shift_le_shift_iff.trans ((L.W.lens a b).readWire_le_readWire w)

lemma mark_inj : Function.Injective (L.mark (a := a) (b := b) w) :=
  fun _ _ e => le_antisymm ((L.mark_le w).mp e.le) ((L.mark_le w).mp e.ge)

lemma mark_bot : L.mark (a := a) (b := b) w ⊥ = 0 := by
  rw [mark, Lens.readWire_bot, Em.shift_eq, Em.translate_c, add_neg_cancel, Em.c_zero]

lemma mark_inf : L.mark w (x ⊓ y) = L.mark w x ⊓ L.mark w y := by
  rw [mark, Lens.readWire_inf, shift_inf]; rfl

lemma rk_mark : rk (L.mark w x) = rk x := by
  rw [mark, rk_shift, Em.mass_eq, Lens.rk_readWire, mul_neg, mul_comm a, add_neg_cancel_right]
  rfl

lemma test (v : o.plan.Wire B) (f : ALab.Approx o.plan.N A B)
    (u : Sb (L.seg a b v.row)) (x : Sb (L.seg a b w.row)) :
    ((L.seg a b).map (w.dual v f)).push u ≤ x ↔
      Emit B f.toMap (L.mark w x).state (L.mark v u).state := by
  rw [mark, mark, Em.state_shift, Em.state_shift, emit_warm_iff]
  exact (L.W.lens a b).test_dual w v f u x

lemma onto_mark (hab : a ≤ b) (z : Em L.G A) (hz : Caps A z.state 0 (b-a)) :
    ∃ x, L.mark (a := a) (b := b) w x = z := by
  have lo := shift_le_shift_iff (t := a) |>.mpr (show Em.c L.G A 0 ≤ z from hz.low)
  have hi := shift_le_shift_iff (t := a) |>.mpr (show z ≤ Em.c L.G A (b-a) from hz.high)
  rw [Em.shift_eq, Em.translate_c, zero_add] at lo
  rw [Em.shift_eq (Em.c ..), Em.translate_c, sub_add_cancel] at hi
  obtain ⟨x,hx⟩ : BT.shift z a ∈ Set.range ((L.W.lens a b).readWire w) := by
    rw [L.W.range_readWire, max_eq_right hab]
    exact ⟨lo,hi⟩
  exact ⟨x, by rw [mark, hx, shift_shift, add_neg_cancel, shift_zero]⟩

lemma mark_move (x : Sb (L.seg a b w.row)) (t : ℝ) :
    L.mark w ((L.W.clock w.row).move t x) = L.mark w x := by
  rw [mark, L.W.readWire_move, shift_shift, show t + -(a+t) = -a by abel, mark]

variable {c d : ℝ}

lemma mark_ch (h : a ≤ c) (k : b ≤ d) (x : Sb (L.seg a b w.row)) :
    L.mark w (((L.W.win w.row).ch a b c d).push x) =
      BT.shift (L.mark w x) (a-c) ⊔ 0 := by
  rw [mark, L.W.readWire_ch_push w h k, shift_sup, mark, shift_shift,
    show -a + (a-c) = -c by abel, Em.shift_eq (Em.c ..), Em.translate_c,
    add_neg_cancel, Em.c_zero]

variable (D : o.replica)
local notation "wD" => o.wire D.obj
local notation "segD" => L.seg a b (ALab.Plan.Wire.row wD)
local notation "shellD" => OShell p (fun i => D.seq i)
local notation "g" => o.digit p D

/-- Representing a shell. The shell is based at zero; the segment need not be. -/
structure Tag (x : Sb segD) (U : shellD) : Prop where
  ready : L.Valid
  power : ∀ i, PPower p (D.seq i)
  valid : o.digitScale.Valid U
  state : (L.mark wD x).state = L.M.read D U

/-- Pick the subobject representing the shell, if possible. -/
def load (U : shellD) (a b : ℝ) : Sb (L.seg a b (o.wire D.obj).row) :=
  Classical.epsilon fun x => L.Tag D x U

lemma tag_load (h : L.Valid) (hp : ∀ i, PPower p (D.seq i))
    {U} (hab : a ≤ b) (hu : (g).Window 0 (b - a) U) :
    L.Tag D (L.load D U a b) U := by
  refine Classical.epsilon_spec (p := fun x => L.Tag D (a:=a) (b:=b) x U) ?_
  let R := h.emulates D
  obtain ⟨x,hx⟩ := L.onto_mark wD hab (R.em hu.valid)
    ((R.caps hu.valid ..).mpr ⟨sub_nonneg.mpr hab,hu⟩)
  exact ⟨x,h,hp,hu.valid,by rw [hx, Emulates.state_em]⟩

lemma tag_bot (h : L.Valid) (hp : ∀ i, PPower p (D.seq i)) :
    L.Tag D (⊥ : Sb segD) (g).std :=
  ⟨h,hp,(g).valid_std,by rw [mark_bot, (h.laws D).std]; rfl⟩

variable {L D}

namespace Tag

variable {U V : OShell p (fun i => D.seq i)} {z z' : Sb (L.seg a b (o.wire D.obj).row)} (h : L.Tag D z U)

include h

lemma unique (h' : L.Tag D z' U) : z = z' :=
  L.mark_inj _ (Em.ext (h.state.trans h'.state.symm))

lemma em [∀ i, PPower p (D.seq i)] : L.mark wD z = (h.ready.emulates D).em h.valid :=
  Em.ext h.state

lemma le_iff (h' : L.Tag D z' V) : z ≤ z' ↔ (g).gap V U = 0 := by
  have := h.power
  rw [← L.mark_le wD, h.em, h'.em, Emulates.em_le]

lemma rank : rk z = (g).gap (g).std U := by
  have := h.power
  have e := ((L.tag_bot D h.ready h.power).le_iff h).mp bot_le
  rw [← L.rk_mark wD, Em.rk_eq, h.state, (h.ready.laws D).lon h.valid, one_mul, Geometry.cost,
    e, sub_zero]

lemma sup (h' : L.Tag D z' V) : L.Tag D (z ⊓ z') (U ⊔ V) := by
  have := h.power
  refine ⟨h.ready,h.power,h.valid.sup h'.valid,?_⟩
  rw [mark_inf, h.em, h'.em, ← Emulates.em_sup, Emulates.state_em]

lemma move (t : ℝ) : L.Tag D ((L.W.clock _).move t z) U :=
  ⟨h.ready,h.power,h.valid,by rw [mark_move,h.state]⟩

lemma lc (hac : a ≤ c) (kbd : b ≤ d) {t : Sb (L.seg c d (o.wire D.obj).row)}
    (h' : L.Tag D t V) :
    ((L.W.win _).ch a b c d).push z ≤ t ↔ (g).gap (o.digitScale.rounded (c-a) V) U = 0 := by
  have := h.power
  have hl : 0 ≤ L.mark wD t := by rw [← L.mark_bot wD (a:=c) (b:=d), L.mark_le]; exact bot_le
  rw [← L.mark_le wD, L.mark_ch wD hac kbd, sup_le_iff, and_iff_left hl,
    ← shift_le_shift_iff (t := c-a), shift_shift, show a-c+(c-a) = 0 by abel, shift_zero,
    h.em, h'.em, Em.shift_eq, ← Emulates.em_delta, Emulates.em_le,
    Scale.gap_rounded h'.valid h.valid]
  rfl

lemma short (hac : a ≤ c) (hcb : c ≤ b) :
    L.Tag D (((L.W.win _).ch a c a b).pull z)
      (U ⊔ o.digitScale.rounded (c-a) (g).std) := by
  have := h.power
  have vs : o.digitScale.Valid (g).std := (g).valid_std
  have vr := vs.rounded (c-a)
  refine ⟨h.ready,h.power,h.valid.sup vr,?_⟩
  let R := h.ready.emulates D
  have r : R.em vr = Em.c L.G D.obj (c-a) :=
    Em.ext (((R.eq_iff vr (vs.delta (c-a))).mpr
      (Scale.rank_rounded vs _)).trans (R.anchor (c-a)))
  rw [mark, L.W.readWire_ch_pull wD le_rfl hcb, max_eq_right hac, shift_inf,
    Em.shift_eq (Em.c ..), Em.translate_c, ← sub_eq_add_neg, ← r, ← mark, h.em]
  exact congrArg Em.state (R.em_sup h.valid vr).symm

lemma congr (hv : o.digitScale.Valid V)
    (e : ∀ᶠ i in o.U.f, ∀ u ∈ slit p, U i u = V i u) : L.Tag D z V := by
  have := h.power
  refine ⟨h.ready,h.power,hv,h.state.trans ?_⟩
  rw [(h.ready.emulates D).eq_iff h.valid hv, (g).rank_eq_zero_iff h.valid hv]
  exact ⟨Scale.gap_zero_of_le h.valid hv (e.mono fun _ k u hu => (k u hu).le),
    Scale.gap_zero_of_le hv h.valid (e.mono fun _ k u hu => (k u hu).ge)⟩

end Tag
end Disk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
