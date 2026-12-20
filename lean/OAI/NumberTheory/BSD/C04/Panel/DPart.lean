module
public import OAI.NumberTheory.BSD.C04.Panel.Rect
public import OAI.NumberTheory.BSD.Cat.Exhaust
public import OAI.NumberTheory.BSD.C14.DCut

/-!
# Panels and subquotients

Dual wrappers for subquotient cut operations. If both endpoint cuts
are stable for a panel, packets pass to the subquotient, as do stable
cuts. The commutation property between panels then passes too, giving
the same length rules in the subquotient without recalculation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

variable {C : Stage} {X Y : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

variable (q : X.Subquot Y)

def dpull (U : Y.DCut) : X.DCut := toDual (q.pull (ofDual U))
def dpart (U : X.DCut) : Y.DCut := toDual (q.part (ofDual U))

theorem dpull_mono : Monotone q.dpull := fun _ _ h => q.pull_mono h
theorem dpart_mono : Monotone q.dpart := fun _ _ h => q.part_mono h

@[simp] theorem dpart_dpull (U) : q.dpart (q.dpull U) = U := ofDual.injective (q.part_pull _)
@[simp] theorem dpart_bot : q.dpart ⊥ = ⊥ := ofDual.injective q.part_top
@[simp] theorem dpart_top : q.dpart ⊤ = ⊤ := ofDual.injective q.part_bot

@[simp] theorem dpull_le_dpull {U V} : q.dpull U ≤ q.dpull V ↔ U ≤ V := q.pull_le_pull

theorem dpull_injective : Function.Injective q.dpull :=
  Function.LeftInverse.injective q.dpart_dpull

theorem dpull_inf (U V) : q.dpull (U ⊓ V) = q.dpull U ⊓ q.dpull V :=
  ofDual.injective (q.pull_sup ..)
theorem dpull_sup (U V) : q.dpull (U ⊔ V) = q.dpull U ⊔ q.dpull V :=
  ofDual.injective (q.pull_inf ..)

theorem dpull_dpart [C.Strict] (U) : q.dpull (q.dpart U) = q.dpull ⊥ ⊔ (q.dpull ⊤ ⊓ U) := by
  rw [sup_comm, inf_sup_assoc_of_le _ (q.dpull_mono bot_le), sup_comm]
  exact ofDual.injective (q.pull_part _)

theorem dpart_le [C.Strict] {U V} : q.dpart U ≤ V ↔ q.dpull ⊤ ⊓ U ≤ q.dpull V := by
  rw [← q.dpull_le_dpull, q.dpull_dpart, sup_le_iff, and_iff_right (q.dpull_mono bot_le)]

@[simp] theorem gap_dpull (U V) : gap (q.dpull U) (q.dpull V) = gap U V := by
  rw [DCut.gap_def, DCut.gap_def]
  exact q.gap_pull ..

theorem len_dpull (U) : len (q.dpull U) - len (q.dpull ⊥) = len U := by
  rw [← gap_of_ge (q.dpull_mono bot_le), gap_dpull, gap_eq, inf_bot_eq, DCut.len_bot, sub_zero]

theorem len_dpart [C.Strict] (U) :
    len (q.dpart U) = len (q.dpull ⊤ ⊓ U) - len (q.dpull ⊥ ⊓ U) := by
  rw [← q.len_dpull, q.dpull_dpart]
  have h := len_val (q.dpull ⊥) (q.dpull ⊤ ⊓ U)
  rw [← inf_assoc, inf_eq_left.mpr (q.dpull_mono bot_le)] at h
  linarith

section
variable {ι : Type*} [LinearOrder ι] [Fintype ι] {Z : ι → C.Obj} {e : ∀ i, X.Subquot (Z i)}

theorem Exhaust.sum_len_dpart (h : Exhaust e) (U : X.DCut) :
    ∑ i, len ((e i).dpart U) = len U := by
  simp_rw [DCut.len_def]
  rw [Finset.sum_sub_distrib, h.sum_vol]
  exact congrArg _ (h.sum_len_part _)

theorem Exhaust.sum_gap_dpart_le (h : Exhaust e) (U V : X.DCut) :
    ∑ i, gap ((e i).dpart U) ((e i).dpart V) ≤ gap U V := by
  simp_rw [DCut.gap_def]
  exact h.sum_gap_part_le ..

end
end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

namespace OAI.NumberTheory.BSD.Panel

variable [C.Full] {G H : Type*}

/-- Both endpoints are stable. -/
structure StableOn (P : Panel X.DCut G) (q : X.Subquot Y) : Prop where
  bot : P.Stable (q.dpull ⊥)
  top : P.Stable (q.dpull ⊤)

namespace StableOn

variable [Infinite G] {P : Panel X.DCut G} {q : X.Subquot Y}
    (h : P.StableOn q)

include h

theorem span (s : Finset G) (d : G → ℝ) :
    q.dpart (s.sup fun g => P.pkt g (d g)) =
      s.sup fun g => q.dpart (P.pkt g (d g)) := by
  apply eq_of_forall_ge_iff
  intro V
  rw [q.dpart_le, h.top.inf_span, Finset.sup_le_iff, Finset.sup_le_iff]
  simp only [q.dpart_le]

/-- Induced panel. -/
def panel (h : P.StableOn q) : Panel Y.DCut G where
  width := P.width
  pos := P.pos
  pkt g d := q.dpart (P.pkt g d)
  mono g := q.dpart_mono.comp (P.mono g)
  law s d := by
    rw [← h.span, q.len_dpart, h.top.len_inf_span, h.bot.len_inf_span, ← sub_mul, q.len_dpull]

@[simp] theorem width : h.panel.width = P.width := rfl

@[simp] theorem pkt (g : G) (d : ℝ) : h.panel.pkt g d = q.dpart (P.pkt g d) := rfl

variable {U : X.DCut}

theorem len_inf (hu : P.Stable U) (g : G) (d : ℝ) :
    len (q.dpart (U ⊓ P.pkt g d)) =
      len (q.dpart U) * min 1 (max d 0 / P.width) := by
  rw [q.len_dpart, q.len_dpart, ← inf_assoc, ← inf_assoc,
    (h.top.inf hu).len_inf_pkt, (h.bot.inf hu).len_inf_pkt, sub_mul]

theorem stable (hu : P.Stable U) : h.panel.Stable (q.dpart U) := by
  refine stable_of_le fun g d => ?_
  rw [width, ← h.len_inf hu]
  exact len_mono (le_inf (q.dpart_mono inf_le_left) (q.dpart_mono inf_le_right))

theorem inf_pkt (hu : P.Stable U) (g : G) (d : ℝ) :
    q.dpart (U ⊓ P.pkt g d) = q.dpart U ⊓ h.panel.pkt g d :=
  eq_of_len_eq (le_inf (q.dpart_mono inf_le_left) (q.dpart_mono inf_le_right))
    ((h.len_inf hu ..).trans ((h.stable hu).len_inf_pkt ..).symm)

theorem comm [Infinite H] {Q : Panel X.DCut H} (k : Q.StableOn q) (hc : P.Comm Q) :
    h.panel.Comm k.panel :=
  fun g d => h.stable (hc g d)

omit h in
theorem dpart_rect {ι : Type*} [Fintype ι] {P : ι → Panel X.DCut G}
    (hs : ∀ i, (P i).StableOn q)
    (hc : Pairwise fun i j => (P i).Comm (P j)) (g d) :
    q.dpart (rect P g d) = rect (fun i => (hs i).panel) g d := by
  apply eq_of_len_eq
  · exact le_iInf fun i => q.dpart_mono (rect_le P g d i)
  rw [q.len_dpart, len_inf_rect hc (fun i => (hs i).top),
    len_inf_rect hc (fun i => (hs i).bot), ← sub_mul, q.len_dpull,
    len_rect (fun i j e => (hs i).comm _ (hc e)), ← HeckeWeil.AR.len_top]
  rfl

end StableOn
end OAI.NumberTheory.BSD.Panel
