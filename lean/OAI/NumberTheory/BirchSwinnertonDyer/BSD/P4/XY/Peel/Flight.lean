module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel.Dock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HardUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Away
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Units
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 Log Bead Scroll _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat

variable {C : Context} {S : Scroll C}
variable {P Q : Width} {s : Spec} {V : Primary} {h : ℝ}

/-! ## Split on increasing width -/

abbrev textGo (S : Scroll C) (hp : Low C s V P) (le : P ≤ Q) :
    textVP S s V P ⟶ textVP S s V Q :=
  S.useHub.map ((primaryBook C s V).go hp le)

private lemma go_mono (S : Scroll C) (w : Wrd Unit) (le : P ≤ Q) :
    Mono ((Γ (S.room w)).go (S.twist_mono le)) := by
  let c : Cut S.W.T := LegTwist.pinCut () (S.interval le)
  let T : S.W.Tray := ⟨fun _ => w,[c]⟩
  have h : T.Solid := (S.W.loose_ord _).solid (S.valid w) (S.pin_forest _)
  have r : QSlot.Reg (S.room w) c := h.blank.regular.head
  have aux (p : S.W.T) (l : p ≤ S.twist Q) (eq : p = S.twist Q - c.val) :
      Mono ((Γ (S.room w)).go l) := by
    subst p
    have := r (S.twist Q)
    change Mono ((sections _ _).map (QSlot.inc (S.room w) c (S.twist Q)))
    infer_instance
  exact aux _ _ (by rw [show c.val = _ from S.twist_sub Q P, sub_sub_cancel])

lemma textGo_split (S : Scroll C) (hp : Low C s V P) (le : P ≤ Q) :
    IsSplitMono (textGo S hp le) := by
  have := ((primaryBook C s V).rel_go hp le).mono.mp (go_mono _ _ le)
  unfold textGo; infer_instance

/-! ## General widths -/

section

/-- Expense at the low cutoff. -/
def expense (C : Context) (s : Spec) (V : Primary) :=
  C.model.cost (.plus V) * Real.exp s.lo

lemma charge_expense (S : Scroll C) (i : S.α) :
    S.charge (plus V s.lo) 0 i = expense C s V := by
  simp [charge,WX.margins,plus,expense]

variable (p : S.W.P) (w : Wrd Unit)

lemma page_conc (h : ∀ i, S.charge w 0 i ≤ (p i).width) :
    Concentrated (S.room w) (S.W.dial.axis p) :=
  (S.W.frameG (.clear _) (S.valid w) 0).toInertia.inZero (D := Twist.unary () p)
    ((Twist.Null.unary _ _).wideWith_iff.mpr (by
      rintro ⟨⟩; rw [Twist.width_unary, ite_eq_left rfl]; exact h))

lemma page_van (h : ∀ i, (p i).width ≤ - S.charge w 0 i) :
    Limits.IsZero ((Γ (S.room w)).obj (S.W.dial.axis p)) := by
  have hv : ((RΓ (S.room w)).obj (S.W.dial.axis p)).IsGE 1 :=
    (S.W.frameG (.clear _) (S.valid w) 0).toInertia.ge_one_of_width
      (D := Twist.unary () p) (i := ()) (by rw [Twist.width_unary, ite_eq_left rfl]; exact h)
  exact (CochainComplex.isZero_of_isGE _ 1 0).of_iso (Γzero ..).symm

variable (wide : ∀ i, expense C s V ≤ (p i).width)
include wide

lemma tall_frame :
    ∃ X : S.W.vp, X.IsConcrete ∧ Nonempty (Frame V s.lo (S.W.dial.axis p) X) :=
  Forge.has_concrete_rep ((S.sheetSolid (plus V s.lo)).scan.pm.repr
    (page_conc p _ (fun i => (charge_expense S i).le.trans (wide i))))

lemma detect (n : S.Run) (long : ∀ i, 2 * (p i).width ≤ n.j i) :
    Sees V s.lo n (S.W.dial.axis p) := by
  refine ((n.paneSolid _).blank.regular.head.mono_sections ?_)
  have t : S.W.dial.axis p - n.z.val = S.W.dial.axis (p - n.H.val) := (map_sub ..).symm
  rw [t]
  refine page_van _ _ (fun i => ?_)
  rw [charge_expense]
  change (p i - (n.j i : ℝ) • Pole.H).width ≤ _
  rw [Pole.width_sub, Pole.width_smul, Pole.width_H, mul_one]
  linarith [wide i,long i]

end

/-! ## Width choices -/

theorem dock_of_finite (hp : nominal C ≤ P) (f : Cut S.W.P)
    (pin : ∀ i, (f.val i).IsPin) (away : ∀ i, apart (f.val i) Pole.H) :
    Dock P (S.W.dial.axis (S.pole P + f.val)) := by
  let a := S.W.dial.axis (S.pole P + f.val)
  let tax : Cut S.W.T := LegTwist.pinCut () f
  have diff : tax.val = a - S.twist P := eq_sub_of_add_eq' (map_add S.W.dial.axis _ _).symm
  have le : S.twist P ≤ a := sub_nonneg.mp (diff ▸ tax.prop)
  have k : Reach (S.twist P) := .fixed hp
  refine ⟨⟨k.le.trans le,?_⟩,hp,le,?_⟩
  · intro s w
    have h := S.W.unpinned_finite (S.W.beadFibre S.light s) f pin away
    have := k.iso s w
    have : IsIso ((S.bandΓ s w 1).go le) :=
      slotGo_iso _ tax (h.pin S.W.loose_rat (S.valid w) ()) le diff
    rw [← CategoryTheory.Functor.go_go _ k.le le]
    infer_instance
  · intro n w
    have disjoint : apart f.val n.H.val := by
      intro i z
      rcases away i z with l|r
      · exact .inl l
      · right
        change _ * Pole.H z = 0; rw [r,mul_zero]
    have i := (n.paneSolid w).blank.iso_pin (i := ()) (p := n.H)
      (List.mem_singleton_self n.z) f disjoint
    exact slotGo_iso _ tax (QSlot.UnitCut.iff_inc.mpr i) le diff

namespace High

abbrev fee (n : ℕ) : ℝ := g n / (d n : ℝ)

lemma fee_one (n) : 1 ≤ fee n := by
  rw [fee, one_le_div (by exact_mod_cast d_pos n)]
  exact_mod_cast d_le_g n

lemma fee_bound (n) : fee n ≤ g n :=
  div_le_self (by positivity) (by exact_mod_cast d_pos n)

variable (B : Bead C)

def size : Ctrl (season B).b.u ℝ :=
  ⟨fee, (long B).ctrl.of_le' fun n => by
    rw [abs_of_nonneg (zero_le_one.trans (fee_one n))]
    exact fee_bound n⟩

def cost : Cut (season B).W.P :=
  ⟨size B • Ctrl.const _ (Pole.atBase atTwo), fun n =>
    smul_nonneg (zero_le_one.trans (fee_one n)) (Pole.atBase_nonneg _)⟩

lemma cost_apply (n) : (cost B).val n = totalPole (yFee n) :=
  (Pole.uniform_single ..).symm

abbrev pole (P : Width) : (season B).W.P :=
  (season B).pole P + (cost B).val

abbrev width (P : Width) : (season B).W.T :=
  (season B).W.dial.axis (pole B P)

lemma dock (hp : nominal C ≤ P) : Dock P (width B P) :=
  dock_of_finite hp (cost B)
    (fun n => by rw [cost_apply]; exact Pole.isPin_uniform _)
    (fun n => by rw [cost_apply]; exact Pole.apart_uniform_H (yFee_inf _))

lemma pole_apply (P : Width) (n) :
    pole B P n = totalPole (P + yFee n) := by
  change totalPole P + (cost B).val n = _
  rw [cost_apply]
  exact (map_add uniform ..).symm

lemma gauge (P : Width) (n) : (pole B P n).width = span P + fee n := by
  rw [pole_apply, ← span_width, map_add, yFee, span_single]

lemma finds (P : Width) (n) : Finds (width B P) n (P + yFee n) := by
  let f := (season B).pick n
  have eq : f.step.ctrl (cost B).val = f.dst.pole (yFee n) := Ctrl.ext (funext fun _ => cost_apply ..)
  have w : (season B).twist P + LegTwist.unary () (cost B).val = width B P :=
    (map_add (season B).W.dial.axis ..).symm
  rw [Finds, ← w, TMap.add, step_twist, WX.Step.tm_unary, eq]
  exact (map_add f.dst.twistMap ..).symm

def duration (P : Width) (n : ℕ) : ℕ :=
  ⌈2 * (span P + fee n)⌉₊

lemma duration_bound (P : Width) (n) :
    (duration P n : ℝ) ≤ (2 * |span P| + 3) * fee n := by
  calc
    _ ≤ (⌈2 * (|span P| + fee n)⌉₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.ceil_mono (by linarith [le_abs_self (span P)]))
    _ ≤ _ :=
      (Nat.ceil_lt_add_one (by linarith [fee_one n, abs_nonneg (span P)])).le.trans (by
        nlinarith [fee_one n, abs_nonneg (span P)])

theorem page (large : expense C s V ≤ span P) :
    (∃ X : (season B).W.vp, X.IsConcrete ∧ Nonempty (Frame V s.lo (width B P) X)) ∧
    ∃ D : (season B).Run, Brief D.j ∧ Sees V s.lo D (width B P) := by
  have wide (n) : expense C s V ≤ (pole B P n).width := by
    rw [gauge]
    linarith [fee_one n]
  have ctrl : ExpLin (season B).b.u (fun n => duration P n) :=
    ((ExpLin.const _ (2 * |span P| + 3)).mul (size B).controlled).of_le'
      (fun n => by rw [abs_of_nonneg (by positivity)]; exact duration_bound P n)
  refine ⟨tall_frame _ wide, ⟨_,ctrl⟩, .of_le (duration_bound P), detect _ wide _ ?_⟩
  intro n
  rw [gauge]
  exact Nat.le_ceil _

end High

theorem low_detect (B : Bead C) (large : expense C s V ≤ span P) :
    ∃ D : (season B).Run, Brief D.j ∧
      Poly P5.Lie.pc (fun n => (D.j n : ℝ)) ∧
      Sees V s.lo D ((season B).twist P) := by
  let k := ⌈2 * span P⌉₊
  refine ⟨(season B).days k,
    Brief.of_le (c := k) (fun n => le_mul_of_one_le_right (Nat.cast_nonneg _) (High.fee_one n)),
    .const _ (k : ℝ),?_⟩
  exact detect ((season B).pole P) (fun _ => large) _ (fun _ => Nat.le_ceil _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Peel
