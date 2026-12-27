module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Bath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.ShiftBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap
import Mathlib.Tactic.Linarith

/-!
# Entropy sorting and the shifted lattice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

namespace Nest
variable {σ : Scale} {W : Nest σ} {A B C : Label σ}

/-- Emission into a pair. -/
theorem emit_col_iff (x : W.pt A) (f : Label.Map A B) (g : Label.Map A C)
    (y : W.Bath B) (z : W.Bath C) :
    Emit x (fun n a => (f n a, g n a)) (y.val ⊗ₛ z.val) ↔
      Emit x f y.val ∧ Emit x g z.val :=
  ⟨fun h => ⟨h.comp (y.self.fst _) (fun _ _ _ => rfl),
    h.comp (z.self.snd _) (fun _ _ _ => rfl)⟩, fun h => h.1.col h.2⟩

/-- Emission out of a sum. -/
theorem emit_sum_iff (x y : W.Bath A) (v : W.pt A) :
    Emit (x.val ⊗ₛ y.val) (fun _ a => a.1 + a.2) v ↔
      Emits x.val v ∧ Emits y.val v := by
  refine ⟨fun h => ?_, fun h => h.1.row h.2⟩
  exact ⟨((x.self.inl _).comp h (fun _ _ _ => add_add_add_comm ..)).congr
      (fun _ a => add_zero a),
    ((y.self.inr _).comp h (fun _ _ _ => add_add_add_comm ..)).congr
      (fun _ a => zero_add a)⟩

namespace Bath
open OrderDual

/-- The sum shear on a pair of identical labels. -/
abbrev sumShear (A : Label σ) := Label.Sleft A.identity


theorem sumShear_add (A : Label σ) (n a b) :
    (sumShear A).hom n (a+b) = (sumShear A).hom n a + (sumShear A).hom n b :=
  Prod.ext (add_add_add_comm ..) rfl

theorem sumShear_fix (x y : W.pt A) (h : Emits y x) :
    sumShear A ◃ (x ⊗ₛ y) = x ⊗ₛ y := by
  rw [sumShear, Label.Sleft, Device.act_trans, Device.act_trans, Device.act_braid]
  change _ ◃ (Label.S (fun _ x => x) ◃ _) = _
  rw [h, Device.act_braid]

/-- Sheared pair whose grades sort. -/
def tumble (x y : W.Bath A) : W.Bath (A ⊗ A) :=
  turn (.of_add (sumShear A) (sumShear_add A)) (pairUp x y)

theorem emits_tumble_fst (x y : W.Bath A) (v : W.pt A) :
    Emits (tumble x y).fstGrade.val v ↔ Emits x.val v ∧ Emits y.val v := by
  rw [Emits, ← (tumble x y).emit_fst v A.identity (fun _ _ _ => rfl),
    tumble, val_turn, Emit.act_src_iff]
  exact emit_sum_iff x y v

theorem emit_tumble_snd (x y : W.Bath A) (v : W.pt C) (f : Label.Map C A) :
    Emit v f (tumble x y).sndGrade.val ↔ Emit v f x.val ∧ Emit v f y.val := by
  rw [← (tumble x y).emit_inr, tumble, val_turn, val_pairUp]

  let u : Label.Map C (A ⊗ A) := fun n a => (-f n a, f n a)
  have e : (fun n a => (0,f n a) : Label.Map C (A ⊗ A)) =
      fun n => (sumShear A).hom n ∘ u n := by
    funext n a
    exact Prod.ext (neg_add_cancel _).symm rfl
  rw [e, Emit.act_tgt_iff _ (sumShear_add A)]
  change Emit (B := A ⊗ A) v (fun n a => ((-f) n a, f n a)) _ ↔ _
  rw [emit_col_iff]
  exact and_congr_left' ⟨fun h => by simpa using h.neg, Emit.neg⟩

theorem le_tumble_fst (x y z : W.Bath A) :
    z ≤ (tumble x y).fstGrade ↔ z ≤ x ∧ z ≤ y :=
  emits_tumble_fst x y z.val

theorem tumble_snd_le (x y z : W.Bath A) :
    (tumble x y).sndGrade ≤ z ↔ x ≤ z ∧ y ≤ z :=
  emit_tumble_snd x y z.val A.identity

instance : Lattice (W.Bath A) where
  inf x y := (tumble x y).fstGrade
  sup x y := (tumble x y).sndGrade
  inf_le_left x y := ((le_tumble_fst x y _).mp le_rfl).1
  inf_le_right x y := ((le_tumble_fst x y _).mp le_rfl).2
  le_inf _ _ _ h k := (le_tumble_fst ..).mpr ⟨h,k⟩
  le_sup_left x y := ((tumble_snd_le x y _).mp le_rfl).1
  le_sup_right x y := ((tumble_snd_le x y _).mp le_rfl).2
  sup_le _ _ _ h k := (tumble_snd_le ..).mpr ⟨h,k⟩


theorem sort (x y : W.Bath A) :
    W.Grade (sumShear A ◃ (x.val ⊗ₛ y.val)) (x ⊓ y).val (x ⊔ y).val :=
  (tumble x y).grade

theorem emit_sup (x y : W.Bath A) (v : W.pt C) (f : Label.Map C A) :
    Emit v f (x ⊔ y).val ↔ Emit v f x.val ∧ Emit v f y.val :=
  emit_tumble_snd x y v f

/-- Rearrangement against an arbitrary emitting pair. -/
theorem compare (x y : W.Bath A) (h : y ≤ x) {u v : W.pt A} (e : Emits v u) :
    dist u y.val ^ 2 + dist v x.val ^ 2 ≤ dist u x.val ^ 2 + dist v y.val ^ 2 := by
  have g : W.Grade (sumShear A ◃ (u ⊗ₛ v)) u v := by
    rw [sumShear_fix _ _ e]
    exact W.grade_tensor ..
  have d := g.dist_le (sort x y)
  rwa [inf_of_le_right h, sup_of_le_left h, Device.dist_act, W.dist_tensor] at d

theorem norm_test {v : W.pt A} {x : W.Bath A} (hx : 0 ≤ x) (e : Emits v x.val) :
    dist 0 x ^ 2 + dist v x.val ^ 2 ≤ dist 0 v ^ 2 := by
  have h := compare x 0 hx e
  rw [val_zero, dist_comm x.val 0, norm_val, dist_self, dist_comm v 0] at h
  simpa using h


theorem length_le_of_emits {u v : W.pt A} (e : Emits v u) :
    W.length u ≤ W.length v := by
  have h := compare (translate 1 0) 0 ?_ e
  · rw [val_zero, val_translate, val_zero,
      dist_comm v (W.move 1 _), dist_comm u (W.move 1 _),
      dist_move_sq, dist_move_sq, dist_comm u, dist_comm v] at h
    linarith only [h]
  · rw [← emits_iff, val_translate_zero, val_zero]
    exact W.anchor_emit_zero zero_le_one _

instance : Shifted (W.Bath A) where
  mass := A.rate
  vol x := W.length x.val
  shift := translate
  mass_nonneg := A.rate_nonneg
  vol_mono := fun _ _ h => length_le_of_emits h
  vol_modular x y := by rw [(sort x y).length, length_act, length_tensor]
  shift_zero x := val_inj.mp ((W.tr A).shift_zero _)
  shift_shift s t x := val_inj.mp ((W.tr A).shift_add s t x.val).symm
  vol_shift t x := W.length_move t x.val
  shift_mono {s t x y} h k := by
    rw [← emits_iff, val_translate, val_translate]
    have e := W.emit_move_left ((W.emit_move s y.val A.identity x.val).mpr k)
      (sub_nonneg.mpr h)
    rwa [move, move, ← Splitter.shift_add, sub_add_cancel] at e

instance : Based (W.Bath A) where
  vol_zero := W.length_zero A

instance : Loose (W.Bath A) where
  dist_sq_shift t x y := W.dist_move_sq t x.val y.val
  dist_sq_sort x y z w := by
    have h := (sort x y).dist_le (sort z w)
    rw [Device.dist_act, W.dist_tensor] at h
    exact h


theorem val_shift (t) (x : W.Bath A) : (shift t x).val = W.move t x.val := rfl

@[simp] theorem val_anchor (t) : (shift t (0 : W.Bath A)).val = W.c t A :=
  val_translate_zero t

@[simp] theorem low_iff (x : W.Bath A) (t) : W.Low t x.val ↔ shift t 0 ≤ x := by
  rw [Therm.Low, ← val_anchor, emits_iff]

@[simp] theorem high_iff (x : W.Bath A) (t) : W.High t x.val ↔ x ≤ shift t 0 := by
  rw [Therm.High, ← val_anchor, emits_iff]

theorem window (x : W.Bath A) (a b) :
    W.Bounds a b x.val ↔ shift a 0 ≤ x ∧ x ≤ shift b 0 := x.bounds_iff

theorem emitter_iff (x : W.Bath A) : W.Emitter x.val ↔ Bound 0 x := by
  constructor
  · intro h
    obtain ⟨a,b,hb⟩ := h.capped.exists_bounds
    let r := max (max (-a) b) 0
    have ha : -r ≤ a := neg_le.mp ((le_max_left ..).trans (le_max_left ..))
    have hr : b ≤ r := (le_max_right ..).trans (le_max_left ..)
    exact ⟨r, le_max_right .., (x.window ..).mp (hb.mono ha hr)⟩
  · rintro ⟨r,_,h⟩
    exact x.emitter ((x.window ..).mpr h)

instance : Tight (W.Bath A) where
  near x y := by
    have h (z : W.Bath A) : Near 0 z :=
      closure_mono (s := {x : W.Bath A | W.Emitter x.val})
        (fun x => (x.emitter_iff).mp) (dense z)
    exact (h x).symm.trans (h y)


@[simp] theorem length_val (x : W.Bath A) : W.length x.val = vol x := rfl

@[simp] theorem mass_eq : mass (W.Bath A) = A.rate := rfl

theorem vol_grade (z : W.Bath (A ⊗ B)) :
    vol z = vol z.fstGrade + vol z.sndGrade :=
  z.grade.length.symm

@[simp] theorem vol_pairUp (x : W.Bath A) (y : W.Bath B) :
    vol (pairUp x y) = vol x + vol y := W.length_tensor x.val y.val

@[simp] theorem vol_turn {e : A ≅ B} (h : W.Gate e) (x : W.Bath A) :
    vol (turn h x) = vol x := W.length_act e x.val

theorem eq_of_grade {z w : W.Bath (A ⊗ B)} (h : z ≤ w)
    (hl : w.fstGrade ≤ z.fstGrade) (hr : w.sndGrade ≤ z.sndGrade) : z = w := by
  by_contra e
  have hv := vol_strictMono (lt_of_le_of_ne h e)
  rw [vol_grade z, vol_grade w] at hv
  exact hv.not_ge (add_le_add (vol_mono hl) (vol_mono hr))

@[simp] theorem pairUp_zero : pairUp (0 : W.Bath A) (0 : W.Bath B) = 0 :=
  val_inj.mp (W.tensor_zero ..)

@[simp] theorem pairUp_anchor (s) :
    pairUp (shift s (0 : W.Bath A)) (shift s (0 : W.Bath B)) = shift s 0 := by
  rw [← val_inj, val_pairUp, val_anchor, val_anchor, val_anchor, ← W.c_tensor]

@[simp] theorem fstGrade_anchor (s) :
    (shift s (0 : W.Bath (A ⊗ B))).fstGrade = shift s 0 := by
  rw [← pairUp_anchor, fstGrade_pairUp]


@[simp] theorem sndGrade_anchor (s) :
    (shift s (0 : W.Bath (A ⊗ B))).sndGrade = shift s 0 := by
  rw [← pairUp_anchor, sndGrade_pairUp]

/-- Meet with a hot-first cold-second axis splits off the first grade. -/
theorem inf_axis {z : W.Bath (A ⊗ B)} {a b} (h : W.Bounds a b z.val) :
    z ⊓ pairUp (shift b 0) (shift a 0) = pairUp z.fstGrade (shift a 0) := by
  symm
  apply eq_of_grade
  · refine le_inf ?_ ((pairUp_le ..).mpr
      ⟨(high_iff ..).mp (z.grade.bounds h).1.high, le_rfl⟩)
    rw [← emits_iff, val_pairUp, val_anchor]
    exact z.fst.col (h.low.emit (fun _ p => p.2))
  · rw [fstGrade_pairUp]
    exact (grade_mono inf_le_left).1
  · rw [sndGrade_pairUp]
    exact (grade_mono inf_le_right).2.trans_eq (sndGrade_pairUp ..)

/-- Join with the same axis splits off the second grade. -/
theorem sup_axis {z : W.Bath (A ⊗ B)} {a b} (h : W.Bounds a b z.val) :
    z ⊔ pairUp (shift b 0) (shift a 0) = pairUp (shift b 0) z.sndGrade := by
  apply eq_of_grade
  · refine sup_le ?_ ((pairUp_le ..).mpr
      ⟨le_rfl, (low_iff ..).mp (z.grade.bounds h).2.low⟩)
    rw [← emits_iff, val_pairUp, val_anchor]
    exact ((h.high.emit (fun _ x => (x,0))).row z.inr).congr
      (fun n p => Prod.ext (add_zero p.1) (zero_add p.2))

  · rw [fstGrade_pairUp]
    exact (fstGrade_pairUp ..).symm.trans_le (grade_mono le_sup_right).1
  · rw [sndGrade_pairUp]
    exact (grade_mono le_sup_left).2

end Bath
end Nest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
