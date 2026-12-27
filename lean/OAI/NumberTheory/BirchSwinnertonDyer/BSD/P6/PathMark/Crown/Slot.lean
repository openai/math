module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Diff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Curtain

/-!
# The last-letter resolution

Resolve the augmentation module ℚ[u]. Semi-free generators are the peg
and a suspended slot per letter. Use the contracting homotopy H on
the augmentation ideal, moving the last letter to the slot with sign.

Here—and for the restriction operators—the grading shift of a slot is
built into total degree (Koszul sign for the coefficient on the left).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

namespace Font

variable (F : Font)

abbrev Θ := Option F.X
abbrev Tape := Free (F.Mn × F.Θ)

/-- None is the peg. -/
def tg : Grade F.Θ where
  rk i := Option.elim i 0 F.rk
  deg i := Option.elim i 0 (fun x => F.deg x + 1)

abbrev total := F.g.pair F.tg

@[simp] theorem rk_none : F.tg.rk none = 0 := rfl
@[simp] theorem deg_none : F.tg.deg none = 0 := rfl
@[simp] theorem rk_some (x) : F.tg.rk (some x) = F.rk x := rfl
@[simp] theorem deg_some (x) : F.tg.deg (some x) = F.deg x + 1 := rfl

def H : F.Page →ₗ[ℚ] F.Tape :=
  Free.lift fun
    | (_, []) => 0
    | (n, x::L) => slot (some x) (F.g.sign (dot (n, L)))

@[simp] theorem H_u (n) : F.H (F.u n) = 0 := Free.lift_dot ..

theorem H_cons (n x L) :
    F.H (dot (n, x::L)) = slot (some x) (F.g.sign (dot (n, L))) :=
  Free.lift_dot ..

theorem H_more (a x) :
    F.H (F.mul a (F.letter x)) = slot (some x) (F.g.sign a) := by
  induction a using Free.ind with
  | atom => simp [letter, mul_dot, cat, H_cons]
  | _ => simp_all

@[simp] theorem H_none (a) : coord none (F.H a) = 0 := by
  induction a using F.ind with
  | unit => simp
  | more => rw [H_more, coord_slot_ne (by simp)]
  | _ => simp_all

theorem coeff_H (a n L x) :
    F.H a ((n, L), some x) = phase (F.g.deg (n, L)) * a (n, x::L) := by
  classical
  induction a using Free.ind with
  | atom w =>
    rcases w with ⟨m, _|⟨y, K⟩⟩
    · rw [show F.H (dot _) = 0 from F.H_u m]
      simp [dot]
    · rw [H_cons, ← coord_apply, coord_slot]
      by_cases h : x = y
      · subst y
        rw [_root_.ite_eq_left rfl, Grade.sign_apply]
        simp [dot, Finsupp.single_apply]
      · simp [dot, h]
  | zero => simp
  | add _ _ ha hb => simp [ha, hb, mul_add]
  | smul c _ ha => simp [ha, mul_left_comm c]

theorem over_H {a : F.Page} {P : F.Mn × F.Θ → Prop}
    (h : ∀ n x L, a (n, x::L) ≠ 0 → P ((n, L), some x)) :
    Over P (F.H a) := by
  rintro ⟨⟨n, L⟩, _ | x⟩ hw
  · exact (hw (by rw [← coord_apply, H_none]; rfl)).elim
  · exact h _ _ _ (fun e => hw (by rw [coeff_H, e, mul_zero]))

theorem H_pure {a r d} (ha : F.g.Pure a r d) :
    F.total.Pure (F.H a) r (d + 1) := by
  refine F.over_H ?_
  intro n x L hw
  obtain ⟨rfl, rfl⟩ := ha _ hw
  simp [total, add_assoc]

theorem peg_pure {a r d} (ha : F.g.Pure a r d) :
    F.total.Pure (slot none a) r d :=
  (ha.slot F.tg _).change (by simp) (by simp)

theorem pos_in {a r d} (ha : F.g.Pure a r d) (hd : d ≠ 0) :
    F.InI a := by
  rintro ⟨n, L⟩ hw (h : L = [])
  subst L
  exact hd ((ha _ hw).2.symm.trans (F.deg_nil _))

def latch (T : Set F.X) (i : F.Θ) : Prop := i.elim True (· ∈ T)

@[simp] theorem latch_none (T) : F.latch T none := trivial

theorem latch_H {a T} (ha : F.On T a) : Along (F.latch T) (F.H a) :=
  F.over_H fun _ _ _ hw => ha _ hw _ List.mem_cons_self

theorem on_H {a T} (ha : F.On T a) (x : F.X) :
    F.On T (coord (some x) (F.H a)) := by
  rintro ⟨n, L⟩ hw y hy
  have h : a (n, x::L) ≠ 0 := fun e => hw (by rw [coord_apply, coeff_H, e, mul_zero])
  exact ha _ h _ (List.mem_cons_of_mem _ hy)

end Font

open Font

namespace Sheet

variable {F : Font} (S : Sheet F)

theorem H_mul (a) {b} (hb : F.InI b) :
    F.H (F.mul a b) = S.P.reg.ink (F.g.sign a) (F.H b) := by
  induction hb using Over.ind with
  | atom w hw =>
    rcases w with ⟨n, _|⟨x, L⟩⟩
    · exact (hw rfl).elim
    · rw [dot_cons, ← assoc, H_more, H_more, sign_mul, Action.ink_slot]
      rfl
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

def C : Curtain S.P F.Θ where
  toGrade := F.tg
  pitch
    | none => 0
    | some x => slot none (F.letter x) - F.H (S.flaw x)

abbrev δ : F.Tape →ₗ[ℚ] F.Tape := S.C.δ S.P.reg

@[simp] theorem pitch_none : S.C.pitch none = 0 := rfl

theorem pitch_some (x) :
    S.C.pitch (some x) = slot none (F.letter x) - F.H (S.flaw x) := rfl

@[simp] theorem δ_peg (a) :
    S.δ (slot none a) = slot none (S.d a) := by simp [δ, Curtain.δ_slot]

theorem contract_peg {b} (hb : F.InI b) :
    S.δ (F.H b) + F.H (S.d b) = slot none b := by
  have h (a x) :
      S.δ (F.H (F.mul a (F.letter x))) + F.H (S.d (F.mul a (F.letter x))) =
      slot none (F.mul a (F.letter x)) := by
    rw [H_more, S.more, map_add, H_more, S.H_mul _ (S.flaw_in x)]
    simp [δ, Curtain.δ_slot, pitch_some, S.d_sign]
    abel
  induction hb using Over.ind with
  | atom w hw =>
    rcases w with ⟨n, _|⟨x, L⟩⟩
    · exact (hw rfl).elim
    · rw [dot_cons]; exact h _ _
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb, map_add]
  | smul _ _ _ ha => rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, ha, map_smul]

theorem fill_peg {b} (hb : F.InI b) (hb' : S.d b = 0) :
    S.δ (F.H b) = slot none b := by simpa [hb'] using S.contract_peg hb

theorem full : S.C.Full where
  pitch_pure := by
    rintro (_|x)
    · rw [pitch_none]; exact .zero
    · change F.total.Pure _ (F.rk x) (F.deg x + 1 - 1)
      rw [pitch_some, add_sub_cancel_right]
      exact (F.peg_pure (F.letter_pure x)).sub
        ((F.H_pure (S.pure x)).change rfl (sub_add_cancel ..))
  δ_pitch := by
    rintro (_|x)
    · rw [pitch_none, map_zero]
    · change S.δ _ = 0
      rw [pitch_some, map_sub, δ_peg, S.fill_peg (S.flaw_in x) (S.square x), Ink.d_letter, sub_self]
  rk_nonneg := by
    rintro (_|x)
    · exact le_rfl
    · exact (F.rp x).le
  drop := by
    rintro (_|x)
    · rw [pitch_none]; exact .zero
    · rw [pitch_some]
      exact Along.sub (.slot (F.rp x))
        (F.over_H fun _ _ _ hw => (S.minimal x _ hw).2 _ List.mem_cons_self)

theorem latch_pitch {T} (ht : S.Closed T) (i) (hi : F.latch T i) :
    Along (F.latch T) (S.C.pitch i) := by
  rcases i with _|x
  · rw [pitch_none]; exact .zero
  · rw [pitch_some]
    exact Along.sub (.slot trivial) (F.latch_H (ht x hi))

theorem contract {z : F.Tape} (hz : F.InI (coord none z)) :
    S.δ (F.H (coord none z)) + F.H (coord none (S.δ z)) = z := by
  have hz' : Over (fun p => p.2 = none → p.1.2 ≠ []) z := by
    rintro ⟨w, i⟩ hw (rfl : i = _)
    exact hz _ hw
  clear hz
  induction hz' using Over.ind with
  | atom p hp =>
    rcases p with ⟨w, _|x⟩
    · rw [← slot_dot, coord_slot_self, δ_peg, coord_slot_self]
      exact S.contract_peg (.atom (hp rfl))
    · have e : (none : F.Θ) ≠ some x := by simp
      rw [← slot_dot]
      simp [coord_slot_ne e, δ, Curtain.δ_slot, pitch_some, H_more]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add]; rw [add_add_add_comm, ha, hb]
  | smul _ _ _ ha => simp only [map_smul]; rw [← smul_add, ha]

theorem fill {z : F.Tape} (hz : F.InI (coord none z)) (hz' : S.δ z = 0) :
    S.δ (F.H (coord none z)) = z := by simpa [hz'] using S.contract hz

theorem resolve (n : ℕ) {z d} (hz : F.total.Pure z n d) (hz' : S.δ z = 0) :
    ∃ y, ∃ a : ℚ, F.total.Pure y n (d + 1) ∧
      S.δ y = z - a • slot none (F.u n) := by
  have h : F.g.Pure (coord none z) n d := (hz.coord none).change (by simp) (by simp)
  obtain ⟨a, ha⟩ : ∃ a : ℚ, F.InI (coord none z - a • F.u n) := by
    by_cases hd : d = 0
    · subst d
      obtain ⟨a, ha⟩ := S.tip.span h
      exact ⟨a, by rw [ha, P_u, sub_self]; exact .zero⟩
    · exact ⟨0, by simpa using F.pos_in h hd⟩
  refine ⟨F.H (coord none z), a, F.H_pure h, ?_⟩
  have h' : F.InI (coord none (z - a • slot none (F.u n))) := by simpa using ha
  simpa using S.fill h' (by simp [hz'])

end Sheet

/-!
# Restriction at a critical letter

Lift projection at a critical slot to a left-module chain map. As
peg coefficient of the desired map should be the input coefficient
at that slot, the homotopy applied to the map is known in advance!
Thus no recursion needed for the definition; rank induction remains
in checking the chain identity.

Also fill the image, via that map, of the nullhomotopy of a given
cycle. Identify leading coefficients in both constructions as
**coefficients of quadratic words**, with signs as specified.
-/


namespace Font

variable (F : Font)

/-- All letters at or above the critical line. -/
def Bound : Prop := ∀ x, 2 * F.rk x ≤ F.deg x + 1

def Crit (x : F.X) : Prop := F.deg x + 1 = 2 * F.rk x

theorem crit_sign {x} (hx : F.Crit x) : phase (F.deg x) = -1 := by
  unfold Crit at hx
  rw [show F.deg x = 2 * F.rk x - 1 by omega, phase_sub_one, phase_two_mul]

/-- Move the last **two** letters; the last one must be y.
The penultimate becomes the slot. -/
def turn (a : F.Page) (y : F.X) : F.Tape :=
  F.H (coord (some y) (F.H a))

theorem turn_pure {a r d y} (ha : F.g.Pure a r d) (hy : F.Crit y) :
    F.total.Pure (F.turn a y) (r - F.rk y) (d + 2 - 2 * F.rk y) :=
  (F.H_pure ((F.H_pure ha).coord (some y))).change rfl (by
    unfold Crit at hy; rw [deg_some]; omega)

theorem latch_turn {a T} (ha : F.On T a) (y) :
    Along (F.latch T) (F.turn a y) :=
  F.latch_H (F.on_H ha y)

/-- Leading coefficient, when at the sum of the critical weights. -/
theorem coeff_turn {a r m y z} (ha : F.g.Pure a r (2*m - 2))
    (hy : F.Crit y) (hz : F.Crit z) (h : m = F.rk y + F.rk z) :
    coord (some z) (F.turn a y) =
      -a ((r-m).toNat, [y, z]) • F.u (r-m).toNat := by
  have hp : F.g.Pure (coord (some z) (F.turn a y)) (r-m) 0 :=
    ((F.turn_pure ha hy).coord (some z)).change (by rw [rk_some]; omega)
      (by unfold Crit at hz; rw [deg_some]; omega)
  rw [F.scalar_coeff hp]
  simp [turn, coeff_H, F.crit_sign hz]

end Font

open Font Classical

namespace Sheet

variable {F : Font} (S : Sheet F)

/-- Restriction operator. -/
def arc (y : F.X) (i : F.Θ) : F.Tape :=
  (if i = some y then slot none (F.u 0) else 0) + F.H (coord (some y) (S.C.pitch i))

@[simp] theorem arc_none (y) : S.arc y none = 0 := by simp [arc]

theorem arc_some (y x) :
    S.arc y (some x) =
      (if x = y then slot none (F.u 0) else 0) - F.turn (S.flaw x) y := by
  simp [arc, pitch_some, turn, coord_slot, sub_eq_add_neg]

theorem arc_pure {y} (hy : F.Crit y) (i) :
    F.total.Pure (S.arc y i) (F.tg.rk i - F.rk y) (F.tg.deg i - 2 * F.rk y) := by
  rcases i with _|x
  · rw [arc_none]; exact .zero
  rw [arc_some, rk_some, deg_some]
  refine Over.sub ?_ ((F.turn_pure (S.pure x) hy).change rfl (by omega))
  split
  · subst y
    exact (F.peg_pure (F.u_pure 0)).change (by simp) (by unfold Crit at hy; omega)
  · exact .zero

theorem latch_arc {T} (ht : S.Closed T) (y i) (hi : F.latch T i) :
    Along (F.latch T) (S.arc y i) := by
  rcases i with _|x
  · rw [arc_none]; exact .zero
  rw [arc_some]
  refine Along.sub ?_ (F.latch_turn (ht x hi) _)
  split
  · exact .slot trivial
  · exact .zero

theorem peg_arc (y i) :
    coord none (S.arc y i) = if i = some y then F.u 0 else 0 := by
  by_cases h : i = some y <;> simp [arc, h]

theorem peg_effect (y z) :
    coord none (S.P.reg.effect (S.arc y) z) = coord (some y) z := by
  induction z using slotsInd with
  | single i a =>
    by_cases h : i = some y
    · simp [peg_arc, h]
    · simp [peg_arc, h, coord_slot_ne (Ne.symm h)]
  | _ => simp_all

theorem coeff_arc {x y z} (hx : F.Crit x) (hy : F.Crit y) (hz : F.Crit z)
    (h : F.rk x = F.rk y + F.rk z) :
    coord (some z) (S.arc y (some x)) = S.flaw x (0, [y, z]) • F.u 0 := by
  have hm : F.deg x - 1 = 2 * F.rk x - 2 := by unfold Crit at hx; omega
  have hxy : x ≠ y := by rintro rfl; have := F.rp z; omega
  rw [arc_some, _root_.ite_eq_right hxy, zero_sub, map_neg, F.coeff_turn ((S.pure x).change rfl hm) hy hz h]
  simp

variable (hb : F.Bound)

include hb

theorem in_pitch {y} (hy : F.Crit y) (i) :
    F.InI (coord (some y) (S.C.pitch i)) := by
  rcases i with _|x
  · rw [pitch_none, map_zero]; exact .zero
  by_cases h : F.rk y < F.rk x
  · refine F.pos_in ((S.full.pitch_pure (some x)).coord (some y)) ?_
    change F.deg x + 1 - 1 - (F.deg y + 1) ≠ 0
    unfold Crit at hy
    have := hb x
    omega
  · rw [(S.full.drop (some x)).coord_zero (i := some y) h]
    exact .zero

theorem δ_arc {y} (hy : F.Crit y) (i) :
    S.δ (S.arc y i) = S.P.reg.effect (S.arc y) (S.C.pitch i) := by
  induction i using (measure (fun i => (S.C.rk i).toNat)).wf.induction with
  | h i ih =>
    have hz : S.δ (S.P.reg.effect (S.arc y) (S.C.pitch i)) = 0 := by
      rw [δ, Curtain.δ_effect_of, S.full.δ_pitch, map_zero]
      refine (S.full.drop i).weaken ?_
      intro j hj
      apply ih
      change S.C.rk j < S.C.rk i at hj
      have := S.full.rk_nonneg j
      exact show (S.C.rk j).toNat < (S.C.rk i).toNat by omega
    have h := S.fill (by rw [peg_effect]; exact S.in_pitch hb hy i) hz
    rw [peg_effect] at h
    rw [arc, map_add, h]
    have h' : S.δ (slot none (F.u 0)) = 0 := by simp
    split
    · rw [h', zero_add]
    · rw [map_zero, zero_add]

theorem δ_turn {a r m y} (ha : F.g.Pure a r (2*m - 2)) (ha' : S.d a = 0)
    (hm : 2 ≤ m) (hy : F.Crit y) :
    S.δ (F.turn a y) = S.P.reg.effect (S.arc y) (F.H a) := by
  have hz : S.δ (S.P.reg.effect (S.arc y) (F.H a)) = 0 := by
    change S.C.δ _ _ = _
    rw [Curtain.δ_effect _ _ _ (S.δ_arc hb hy)]
    have : S.C.δ S.P.reg (F.H a) = _ := S.fill_peg (F.pos_in ha (by omega)) ha'
    rw [this]; simp
  rw [turn, ← S.peg_effect]
  refine S.fill ?_ hz
  rw [peg_effect]
  exact F.pos_in ((F.H_pure ha).coord (some y)) (by
    rw [deg_some]; unfold Crit at hy; omega)

end Sheet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
