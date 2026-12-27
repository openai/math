module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Fees and financing the game

Two distinct constraints. For roster A we need

* width of base cost paid out of the proposed pole width, besides
  the desired prefix duration;
* base cost at the focus piece ≤ the widening fee F (which must thus be
  controlled before requesting collision strength).

We also allow a level fee, needed at primes dividing the level.
This is paid separately, possibly very large; for a big composite
level with arch focus, it's important to use the fee for just one
prime power when certifying.

This file: price formula, fee lemmas; `Matinee` for starting a game using
the above allowances.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open Common P2 Interp

variable {Y : GS ℚ} {a : Shape} {M : OneMotive Y a}

namespace Leg
variable (L : Leg Y)

def base := (3 * constant L.B.M) • L.B.b
def slope := 3 * constant L.B.M * (2 * (L.B.D : ℝ))

lemma price_eq (r : Round) :
    L.price r = (r.w : ℝ) • L.base + ((r.w : ℝ) * L.slope) • levy r.n := by
  unfold price base slope
  have e : L.fee r = (constant L.B.M * (r.w : ℝ)) •
      (L.B.b + (2 * (L.B.D : ℝ)) • levy r.n) := rfl
  rw [e]
  ext
  simp only [Pole.add_apply,Pole.smul_apply]
  ring

lemma base_nonneg : 0 ≤ L.base :=
  smul_nonneg (mul_nonneg (by norm_num) (constant_pos _).le) L.B.nonneg

end Leg

namespace Roster
variable (A : Roster M)

def base := ∑ i, (A.leg i).base
def slope := ∑ i, (A.leg i).slope

lemma price_eq (r : Round) :
    A.price r = (r.w : ℝ) • A.base + ((r.w : ℝ) * A.slope) • levy r.n := by
  rw [price, base, slope, Finset.smul_sum, Finset.mul_sum, Finset.sum_smul]
  simp_rw [Leg.price_eq, Finset.sum_add_distrib]

lemma base_nonneg : 0 ≤ A.base := Finset.sum_nonneg (fun i _ => (A.leg i).base_nonneg)

end Roster

/-- Financial plan at focus v for [s,t] → arch from u.

* w at our disposal.
* Q is the target pole before taxes.
* F widening fee.
* tax times levy is the allowed tax.
-/
structure Matinee (v : Place ℚ) (s t u : ℝ) where
  r : Round
  Q : Pole
  F : ℝ
  tax : ℝ
  nonneg : 0 ≤ F
  nonneg_tax : 0 ≤ tax
  focus : High v s Q
  finish : High arch u Q
  le : s ≤ t
  clear : Clear v r.n

variable {v : Place ℚ} {s t u : ℝ}

lemma lower_off (v : Place ℚ) {P : Pole} {d : ℝ} (hd : d ≤ P.width) :
    ∃ P' ≤ P, P'.width = d ∧ ∀ y : PlaceOver v, P' y.lab = P y.lab := by
  obtain ⟨w,hw⟩ : ∃ w, v ≠ w := by
    cases v with
    | infinite => exact ⟨.finite (⟨2,Nat.prime_two⟩ : Nat.Primes),by simp⟩
    | finite => exact ⟨arch,by simp [arch]⟩
  exact ⟨P - (P.width - d) • Pole.atBase w,
    sub_le_self _ (smul_nonneg (sub_nonneg.mpr hd) (Pole.atBase_nonneg _)),
    by simp,
    fun y => by simp [y.atBase_lab_of_ne hw]⟩

namespace Matinee
variable (m : Matinee v s t u)

open Classical in
def pre := if arch = v then u - m.F else u

lemma pre_le : m.pre ≤ u := by
  unfold pre
  split
  · exact sub_le_self _ m.nonneg
  · exact le_rfl

lemma pre_low : u - m.pre ≤ m.F := by
  unfold pre
  split
  · exact (sub_sub_cancel _ _).le
  · simpa using m.nonneg

def wide := m.Q + m.F • Pole.atBase v

lemma wide_focus : High v (s - m.F) m.wide := by
  intro y
  rw [wide,Pole.add_apply,m.focus y,Pole.smul_apply,y.atBase_lab,mul_one]
  abel

lemma wide_arch : High arch m.pre m.wide := by
  intro y
  rw [pre,wide,Pole.add_apply,m.finish y,Pole.smul_apply]
  split
  · subst v; rw [y.atBase_lab,mul_one]; abel
  · rename_i h; rw [y.atBase_lab_of_ne h,mul_zero,add_zero]

def duration := t - (s - m.F)

lemma duration_nonneg : 0 ≤ m.duration :=
  sub_nonneg.mpr ((sub_le_self _ m.nonneg).trans m.le)

def dest (n : ℕ+) := m.Q + m.tax • levy n

lemma le_dest (n) : m.Q ≤ m.dest n :=
  le_add_of_nonneg_right (smul_nonneg m.nonneg_tax (levy_nonneg _))

lemma dest_place {n : ℕ+} {v' : Place ℚ} (h : Clear v' n) (y : PlaceOver v') :
    m.dest n y.lab = m.Q y.lab := by
  rw [dest,Pole.add_apply,Pole.smul_apply,h y,mul_zero,add_zero]

/-- Financial requirements. -/
structure Funds (A : Roster M) (U : Zone v) : Prop where
  width : t - s + m.r.w * A.base.width ≤ m.Q.width
  localFee : ∀ y ∈ U, m.r.w * A.base y.lab ≤ m.F
  charge : m.r.w * A.slope ≤ m.tax

variable {A : Roster M} {U : Zone v} (h : m.Funds A U)

include h

lemma width_nonneg : 0 ≤ m.Q.width :=
  (add_nonneg (sub_nonneg.mpr m.le)
    (mul_nonneg m.r.w_pos.le (Pole.width_nonneg A.base_nonneg))).trans h.width

lemma exists_P :
    ∃ P ≤ m.wide - (m.r.w : ℝ) • A.base, P.width = m.duration ∧
      ∀ y ∈ U, -s ≤ P y.lab := by
  have hw : m.duration ≤ (m.wide - (m.r.w : ℝ) • A.base).width := by
    rw [duration,wide,Pole.width_sub,Pole.width_add,Pole.width_smul,Pole.width_smul,
      Pole.width_atBase,mul_one]
    linarith only [h.width]
  obtain ⟨P,hP,w,e⟩ := lower_off v hw
  refine ⟨P,hP,w,fun y hy => ?_⟩
  rw [e,Pole.sub_apply,m.wide_focus y,Pole.smul_apply]
  linarith only [h.localFee y hy]

def seat : Seat v s t where
  le := m.le
  F := m.F
  nonneg := m.nonneg
  U := U
  P := (m.exists_P h).choose
  width := (m.exists_P h).choose_spec.2.1
  high := (m.exists_P h).choose_spec.2.2

lemma seat_le : (m.seat h).P + (m.r.w : ℝ) • A.base ≤ m.wide :=
  le_sub_iff_add_le.mp (m.exists_P h).choose_spec.1

lemma seat_pays (n) :
    (m.seat h).P + A.price (m.r.lower n) ≤ m.dest n + m.F • Pole.atBase v := by
  rw [A.price_eq,← add_assoc,dest,add_right_comm m.Q]
  exact add_le_add (m.seat_le h)
    (smul_le_smul_of_nonneg_right h.charge (levy_nonneg n))

lemma funds {v' : Place ℚ} {a}
    (hw : High v' a m.wide) (hc : Clear v' m.r.n) :
    (m.seat h).Funds v' a (A.price m.r) := by
  intro y
  refine (m.seat_pays h m.r.n y.lab).trans ?_
  rw [Pole.add_apply,m.dest_place hc y]
  exact (hw y).le

variable (D : A.Clash m.r v m.duration)

/-- Ready game. -/
@[instance_reducible] def game : Game M v s t u where
  A := A
  r := m.r
  seat := m.seat h
  pre := m.pre
  pre_le := m.pre_le
  funds := m.funds h m.wide_arch (clear_arch _)
  funds_focus := m.funds h m.wide_focus m.clear
  clash := D

lemma paid (n) (hc : Clear v n) : (m.game h D).Paid (m.dest n) n where
  focus y := (m.dest_place hc y).trans (m.focus y)
  finish y := (m.dest_place (clear_arch _) y).trans (m.finish y)
  high y := by
    rw [Pole.add_apply,m.dest_place (clear_arch _) y]
    exact m.wide_arch y
  width := (m.width_nonneg h).trans (Pole.width_le_width (m.le_dest n))
  le := le_sub_iff_add_le'.mpr (m.seat_pays h n)

lemma lite [Y.IsSemiAV] {c : ℝ}
    (hA : A.Lite c) (hw : (m.r.w : ℝ) ≤ c) (hi : (m.r.w : ℝ)⁻¹ ≤ c)
    (hf : m.F ≤ c) : (m.game h D).Lite c :=
  ⟨hA,hw,hi,hf,m.pre_low.trans hf⟩

end Matinee

/-- Festival played at a matinee, with parameter b knowing
about roster constants and number of pieces. -/
structure Festival.Booked [Y.IsSemiAV] (F : Festival M v s t u)
    (m : Matinee v s t u) (b : ℝ) : Prop where
  round (i) : (F.game i).r = m.r
  paid (i n) (hc : Clear v n) : (F.game i).Paid (m.dest n) n
  lite (c : ℝ) (hb : b ≤ c)
    (hw : (m.r.w : ℝ) ≤ c) (hi : (m.r.w : ℝ)⁻¹ ≤ c) (hf : m.F ≤ c) :
    F.Lite c

/-- Parameter uniformity of matinees.

`c`: required widening fee / w and tax coefficient / w.
`W`: required base width loss / w.
`ρ`: collision duration upper limit, divided by w.
-/
structure Matinee.Welcome (m : Matinee v s t u) (c W ρ : ℝ) : Prop where
  width : t - s + m.r.w * W ≤ m.Q.width
  fee : m.r.w * c ≤ m.F
  tax : m.r.w * c ≤ m.tax
  duration : m.duration / m.r.w ≤ ρ

lemma Matinee.Welcome.mono {m : Matinee v s t u} {c W ρ}
    (h : m.Welcome c W ρ) {d V} (hd : d ≤ c) (hV : V ≤ W) :
    m.Welcome d V ρ where
  width := (add_le_add_right (mul_le_mul_of_nonneg_left hV m.r.w_pos.le) _).trans h.width
  fee := (mul_le_mul_of_nonneg_left hd m.r.w_pos.le).trans h.fee
  tax := (mul_le_mul_of_nonneg_left hd m.r.w_pos.le).trans h.tax
  duration := h.duration

/-- Cost constraints except width. -/
structure Roster.Fair (A : Roster M) (U : Zone v) (c : ℝ) : Prop where
  base (y) : y ∈ U → A.base y.lab ≤ c
  slope : A.slope ≤ c

lemma Matinee.Welcome.funds {m : Matinee v s t u} {c W ρ}
    (h : m.Welcome c W ρ) {A : Roster M} {U : Zone v}
    (hf : A.Fair U c) (hw : A.base.width ≤ W) : m.Funds A U where
  width := (add_le_add_right (mul_le_mul_of_nonneg_left hw m.r.w_pos.le) _).trans h.width
  localFee y hy := (mul_le_mul_of_nonneg_left (hf.base y hy) m.r.w_pos.le).trans h.fee
  charge := (mul_le_mul_of_nonneg_left hf.slope m.r.w_pos.le).trans h.tax

/-- Festival layout, independent of level, scale, and poles. -/
structure Layout (M : OneMotive Y a) (v : Place ℚ) where
  I : Log.Shape
  A : I → Roster M
  U : I → Zone v
  partition : Partition U

lemma exists_layout (P : Roster M → Zone v → Prop)
    (h : ∀ y, ∃ U : Zone v, y ∈ U ∧ ∃ A, ∀ V ≤ U, P A V) :
    ∃ L : Layout M v, ∀ i, P (L.A i) (L.U i) := by
  let T := {t : Roster M × Zone v // ∀ V ≤ t.2, P t.1 V}
  obtain ⟨I,U,p,hu,hp⟩ := exists_partition (fun t : T => (· ∈ t.val.2))
    (fun y => by
      obtain ⟨V,hy,A,hA⟩ := h y
      exact ⟨V,hy,⟨⟨A,V⟩,hA⟩, fun _ => id⟩)
  exact ⟨⟨I,fun i => (p i).val.1,U,hu⟩,fun i => (p i).property _ (fun _ => hp i _)⟩

lemma Layout.width (L : Layout M v) : ∃ W, ∀ i, (L.A i).base.width ≤ W := by
  obtain ⟨W,hW⟩ := (Set.finite_range (fun i => (L.A i).base.width)).bddAbove
  exact ⟨W,fun i => hW ⟨i,rfl⟩⟩

namespace Layout

variable [Y.IsSemiAV] (L : Layout M v)

structure Light (b : ℝ) : Prop where
  card : (Fintype.card L.I : ℝ) ≤ b
  lite (i) : (L.A i).Lite b

lemma light : ∃ b, L.Light b := by
  obtain ⟨c,h⟩ := exists_all_atTop (fun i => (L.A i).lite)
    (fun _ _ _ le h => h.mono le)
  exact ⟨max (Fintype.card L.I) c,le_max_left ..,fun i => (h i).mono (le_max_right ..)⟩

/-- Issue a bookable festival, satisfying an objective. -/
lemma play {b} (hb : L.Light b) (m : Matinee v s t u) (P : Game M v s t u → Prop)
    (h : ∀ i, ∃ (hf : m.Funds (L.A i) (L.U i)), ∃ D, P (m.game hf D)) :
    ∃ F : Festival M v s t u, F.Booked m b ∧ ∀ i, P (F.game i) := by
  choose hf D hD using h
  exact ⟨⟨L.I,fun i => m.game (hf i) (D i), L.partition⟩,
    ⟨fun _ => rfl, fun i => m.paid (hf i) (D i),
      fun _ hc hw hi hfee => ⟨hb.card.trans hc,
        fun i => m.lite (hf i) (D i) ((hb.lite i).mono hc) hw hi hfee⟩⟩,
    hD⟩

end Layout

/-! ## Constants from a chain -/

namespace Rigging
variable (L : GLimits)

def cap := ∑ i, 3 * constant (L.M i) * L.c
def tilt := ∑ i, 3 * constant (L.M i) * (2 * L.D i)

/-- Allowance constant for both wide and tax. -/
def grant := max 1 (max (cap L) (tilt L))

lemma one_le : 1 ≤ grant L := le_max_left ..

lemma cap_le : cap L ≤ grant L := le_max_of_le_right (le_max_left ..)
lemma tilt_le : tilt L ≤ grant L := le_max_of_le_right (le_max_right ..)

/-- Strength H to request. Can depend on duration ratio. -/
lemma strength (ρ : ℝ) : ∃ H, ∀ i, constant (L.M i) * (L.c + ρ) < H := by
  obtain ⟨h,hh⟩ := (Set.finite_range (fun i => constant (L.M i) * (L.c + ρ))).bddAbove
  exact ⟨h+1,fun i => (hh ⟨i,rfl⟩).trans_lt (lt_add_one _)⟩

end Rigging

/-- Chain equipped with the ingredients to make a roster. -/
structure Rigging (M : OneMotive Y a) (L : GLimits) where
  y : Y.pts Qbar
  A : GChain Y L y
  arc (i) : Arc Y (A.δ i)
  m : ℕ
  h : a → ℤ
  mul : m • y = Y.extend ℚ Qbar (M.points h)

namespace Rigging

variable {L : GLimits} (T : Rigging M L)

@[instance_reducible] def roster : Roster M where
  d := L.d
  leg i := ⟨T.A.δ i, T.A.leg i, T.arc i⟩
  m := T.m
  h := T.h
  mul := by
    change T.m • (∑ i, T.A.δ i) = _
    rw [T.A.total,T.mul]

lemma base_eq :
    T.roster.base = ∑ i, (3 * constant (L.M i)) • (T.A.leg i).B.b := by
  simp_rw [← T.A.cap]
  rfl

lemma fair {U : Zone v}
    (h : ∀ y ∈ U, ∀ i, (T.A.leg i).B.b y.lab ≤ L.c) :
    T.roster.Fair U (grant L) where
  base y hy := by
    refine le_trans ?_ (cap_le L)
    rw [T.base_eq,Pole.sum_apply]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h y hy i)
      (mul_nonneg (by norm_num) (constant_pos _).le))
  slope := by
    refine le_trans (le_of_eq ?_) (tilt_le L)
    simp_rw [tilt,← T.A.cap,← T.A.coeff]
    rfl

lemma width (h : ∀ i, (T.A.leg i).B.b.width ≤ L.c) :
    T.roster.base.width ≤ grant L := by
  refine le_trans ?_ (cap_le L)
  simp_rw [T.base_eq, Pole.width_sum,Pole.width_smul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i)
    (mul_nonneg (by norm_num) (constant_pos _).le))

lemma strong {ρ H : ℝ} (hH : ∀ i, constant (L.M i) * (L.c + ρ) < H)
    {m : Matinee v s t u} (hm : m.duration / m.r.w ≤ ρ) (i : Fin L.d) :
    (T.roster.leg i).Strong m.r m.duration L.c H := by
  change constant (T.A.leg i).B.M * _ < _
  rw [T.A.cap]
  exact (mul_le_mul_of_nonneg_left (by gcongr) (constant_pos _).le).trans_lt (hH i)

end Rigging

/-- Agreement of finitely many coordinates on a clopen neighborhood. -/
lemma zone_agree {I X : Type*} (y : PlaceOver v) (s : Finset I)
    (f : PlaceOver v → I → X) (h : ∀ i, IsLocallyConstant (fun z => f z i)) :
    ∃ U : Zone v, y ∈ U ∧ ∀ z ∈ U, ∀ i ∈ s, f z i = f y i := by
  let g : Local v (s → X) := LocallyConstant.unflip (fun i : s => ⟨_,h i⟩)
  exact ⟨zoneOf g {g y},rfl,fun _ hz i hi => congrFun hz ⟨i,hi⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
