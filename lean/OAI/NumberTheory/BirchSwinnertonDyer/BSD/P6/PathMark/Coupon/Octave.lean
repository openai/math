module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Stratum
public import Mathlib.Algebra.Ring.Fin

/-!
# Octave: gauge algebra for each axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open Paint Aces

variable {n : ℕ}
variable {X U : QP ℚ} {e : U ⟶ X} {P : Fabric X → Prop}

/-- Block of four. -/
def block {T : Type*} [Mul T] (f : Seat → T) (b : Bool) :=
  (f (b,0) * f (b,1)) * (f (b,2) * f (b,3))

/-- Line ratio (denominator gauging divided by numerator gauging). -/
def keyScale (cut : Seat → Cut X.space) : Scale X :=
  block (gauge ∘ cut) true / block (gauge ∘ cut) false

/-- Geometry of one octave on X. -/
structure Octave (X : QP ℚ) where
  cut : Seat → Cut X.space
  shine : X.space.All → ℂ
  bright (x) : shine x ≠ 0
  reg (x) : (keyScale cut).Reg shine x

/-! ### Regularity -/

def tuned (x : X.space.All) : Subgroup (Scale X) where
  carrier := {s | s.Reg 1 x}
  one_mem' := Scale.Reg.one_iff.mpr .one
  mul_mem' := by
    intro a b ha hb
    change a.Reg 1 x at ha
    have := ha.mul hb
    rwa [mul_one] at this
  inv_mem' := by
    intro a ha
    change a.Reg 1 x at ha
    have := ha.inv one_ne_zero
    rwa [inv_one] at this

theorem mem_tuned {x : X.space.All} {s : Scale X} :
    s ∈ tuned x ↔ s.Reg 1 x := Iff.rfl

theorem reg_range {x : X.space.All} (s : Fin n → Scale X) (p : Fin n → X.space.All → ℂ)
    (h : ∀ i, (s i).Reg (p i) x) :
    Scale.Reg (∏ i, s i) (∏ i, p i) x := by
  suffices ∀ a : Finset (Fin n), Scale.Reg (∏ i ∈ a, s i) (∏ i ∈ a, p i) x from this _
  intro a
  induction a using Finset.induction_on with
  | empty => simpa [Scale.Reg.one_iff] using AlgAt.one
  | @insert i a hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

namespace Octave

variable (o : Octave X)

def ratio (i : Fin 4) : Scale X :=
  gauge (o.cut (true,i)) / gauge (o.cut (false,i))

theorem ratio_key :
    o.ratio 0 * o.ratio 1 * o.ratio 2 * o.ratio 3 = keyScale o.cut := by
  rw [mul_assoc]
  simp only [ratio, div_mul_div_comm]
  rfl

def pre (i : Fin 4) : Scale X :=
  if i = 0 then 1
  else if i = 1 then o.ratio 0
  else if i = 2 then o.ratio 0 * o.ratio 1
  else o.ratio 0 * o.ratio 1 * o.ratio 2

theorem ratio_next (i : Fin 4) :
    o.pre i * o.ratio i = o.pre (i+1) * swing (keyScale o.cut) (false,i) := by
  fin_cases i
  · exact (one_mul (o.ratio 0)).trans (mul_one _).symm
  · exact (mul_one (o.ratio 0 * o.ratio 1)).symm
  · exact (mul_one (o.ratio 0 * o.ratio 1 * o.ratio 2)).symm
  · exact o.ratio_key.trans (one_mul _).symm

def low (s : Seat) : Scale X :=
  (o.pre (if s.1 then s.2+1 else s.2))⁻¹

def mid (i : Fin 4) : Scale X :=
  gauge (o.cut (true,i)) / o.pre (i+1)

theorem mid_low (s : Seat) :
    o.mid s.2 / o.low s = gauge (o.cut s) * swing (keyScale o.cut) s := by
  rcases s with ⟨_|_,i⟩
  · change (gauge (o.cut (true,i)) / o.pre (i+1)) / (o.pre i)⁻¹ = _
    rw [div_inv_eq_mul, mul_comm, ← mul_div_assoc, div_eq_iff_eq_mul]
    conv_rhs => rw [mul_assoc,mul_comm (swing ..), ← ratio_next]
    rw [ratio,mul_left_comm, mul_div_cancel]
  · simp [low,mid,swing]

def note (s : Seat) (a : Peg) :=
  if a = L then o.low s else o.mid s.2

@[simp] theorem note_l (s) : o.note s L = o.low s := _root_.ite_eq_left rfl
@[simp] theorem note_m (s) : o.note s M = o.mid s.2 := _root_.ite_eq_right (by decide)
@[simp] theorem note_r (s) : o.note s R = o.mid s.2 := _root_.ite_eq_right (by decide)

theorem note_l_pair (i) :
    o.note (false,i+1) L = o.note (true,i) L := rfl

theorem note_m_pair (i) :
    o.note (false,i) M = o.note (true,i) M := rfl

theorem swing_reg (s : Seat) (x : X.space.All) :
    Scale.Reg (swing (keyScale o.cut) s) (swing o.shine s) x := by
  unfold swing
  split
  · exact o.reg x
  · exact Scale.Reg.one_iff.mpr .one

theorem swing_ne (s : Seat) (x : X.space.All) :
    swing o.shine s x ≠ 0 := by
  unfold swing
  split
  · exact o.bright x
  · exact one_ne_zero

/-- Scalar in a first arrow. -/
def pitch (s : Seat) : X.space.All → ℂ := blade (o.cut s) * swing o.shine s

theorem pitch_sears (s : Seat) {D E}
    (h : Tint.Sears (gauge (o.cut s)) (blade (o.cut s)) D E) :
    Tint.Sears (o.mid s.2 / o.low s) (o.pitch s) D E := by
  rw [mid_low]
  exact h.mul_unit (o.swing_reg s) (o.swing_ne s)

theorem pitch_reg (s : Seat) (x : X.space.All) :
    Scale.Reg (o.mid s.2 / o.low s) (o.pitch s) x := by
  rw [mid_low]
  exact (reg_blade _ _).mul (o.swing_reg s x)

theorem pass_reg (s : Seat) (x : X.space.All) {a b : Peg} (h : a ≤ b) :
    Scale.Reg (o.note s b / o.note s a) (pass (o.pitch s) a b) x := by
  cases homOfLE h using Peg.paths with
  | id a => rw [div_self', pass_self]; exact Scale.Reg.one_iff.mpr .one
  | lm => exact o.pitch_reg s x
  | long => exact o.pitch_reg s x
  | mr =>
    rw [note_r,note_m,div_self']
    exact Scale.Reg.one_iff.mpr AlgAt.one

/-- Away from the cuts. -/
def Clear (x : X.space.All) : Prop := ∀ s, x ∉ veil (o.cut s)

variable {o} {x : X.space.All}

namespace Clear

theorem gauge_ok (h : o.Clear x) (s) : gauge (o.cut s) ∈ tuned x :=
  reg_one _ (h s)

theorem ratio_ok (h : o.Clear x) (i) : o.ratio i ∈ tuned x :=
  div_mem (h.gauge_ok _) (h.gauge_ok _)

theorem pre_ok (h : o.Clear x) (i) : o.pre i ∈ tuned x := by
  unfold pre
  split_ifs
  · exact one_mem _
  · exact h.ratio_ok _
  · exact mul_mem (h.ratio_ok _) (h.ratio_ok _)
  · exact mul_mem (mul_mem (h.ratio_ok _) (h.ratio_ok _)) (h.ratio_ok _)

theorem note_ok (h : o.Clear x) (s a) : o.note s a ∈ tuned x := by
  unfold note
  split
  · exact inv_mem (h.pre_ok _)
  · exact div_mem (h.gauge_ok _) (h.pre_ok _)

theorem key_ok (h : o.Clear x) : keyScale o.cut ∈ tuned x := by
  rw [←ratio_key]
  exact mul_mem (mul_mem (mul_mem (h.ratio_ok _) (h.ratio_ok _)) (h.ratio_ok _)) (h.ratio_ok _)

theorem shine_alg (h : o.Clear x) : AlgAt o.shine x := by
  simpa using (mem_tuned.mp h.key_ok).ratio one_ne_zero (o.reg x)

theorem pitch_val (h : o.Clear x) (s) :
    o.pitch s x = swing o.shine s x := by
  rw [pitch,blade,Pi.mul_apply, mask_in (h s),one_mul]

theorem pitch_ne (h : o.Clear x) (s) : o.pitch s x ≠ 0 := by
  rw [h.pitch_val]
  exact o.swing_ne s x

end Clear

variable (o)

/-- Note headline on an open missing the cuts. -/
def tune (h : ∀ y, o.Clear (points e y)) : Tune U where
  val := re e o.shine
  alg y := (h y).shine_alg.comp e.hom
  nonzero _ := o.bright _

theorem pitch_tune (h : ∀ y, o.Clear (points e y)) (s) :
    re e (o.pitch s) = (swing (o.tune h) s).val := by
  funext y
  rw [re_val, (h y).pitch_val]
  unfold swing
  split <;> rfl

end Octave

/-! ### Many axes -/

/-- Setup for an octaves tensor. -/
structure Choir (X : QP ℚ) (n : ℕ) where
  o : Fin n → Octave X
  cross (c : Score n) : Cross (fun i => (o i).cut (c i))

namespace Choir

variable (z : Choir X n) (c : Score n)

def cut (i : Fin n) := (z.o i).cut (c i)

def D (v : Tri n) : Set X.space.All :=
  shroud (z.cut c) (script v)

def scale (v : Tri n) : Scale X :=
  ∏ i, (z.o i).note (c i) (v.c i)

def label (v w : Tri n) :=
  phrase (fun i => (z.o i).pitch (c i)) v w

theorem closed_D (v) : IsClosed (z.D c v) := closed_shroud _ _

theorem anti_D : Antitone (z.D c) :=
  fun _ _ h _ hx i hi => hx i (script_mono h hi)

theorem reg_label {v w} (h : v ≤ w) (x) :
    Scale.Reg (z.scale c w / z.scale c v) (z.label c v w) x := by
  rw [scale,scale,← Finset.prod_div_distrib]
  exact reg_range _ _ fun i => (z.o i).pass_reg _ _ (h i)

variable {i : Fin n} {f : Peg ⥤ Tri n}

theorem D_l (h : Line i f) :
    z.D c (f.obj L) = z.D c (f.obj M) := by rw [D,D,script_lm h]

theorem scale_r (h : Line i f) :
    z.scale c (f.obj R) = z.scale c (f.obj M) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j; rw [h.here,h.here]; rfl
  · rw [h.there j hj R M]

theorem scale_lm (h : Line i f) :
    z.scale c (f.obj M) / z.scale c (f.obj L) =
      (z.o i).mid (c i).2 / (z.o i).low (c i) := by
  rw [scale,scale,←Finset.prod_div_distrib, Finset.prod_eq_single i]
  · rw [h.here,h.here]; rfl
  · intro j _ hj; rw [h.there j hj M L,div_self']
  · simp

theorem label_lm (h : Line i f) :
    z.label c (f.obj L) (f.obj M) = (z.o i).pitch (c i) :=
  phrase_lm _ h

theorem label_mr (h : Line i f) :
    z.label c (f.obj M) (f.obj R) = 1 :=
  phrase_mr _ h

theorem sears_lm (h : Line i f) :
    Tint.Sears (z.scale c (f.obj M) / z.scale c (f.obj L))
      (z.label c (f.obj L) (f.obj M))
      (z.D c (f.obj M)) (z.D c (f.obj R)) := by
  rw [scale_lm _ _ h,label_lm _ _ h,D,D,script_r h]
  exact Octave.pitch_sears _ _ (sears (z.cross c)
    (by simp [h.here] : i ∉ script (f.obj M)))

def Clear (x : X.space.All) : Prop := ∀ i, (z.o i).Clear x

theorem full_D {v : Tri n} (h : script v = ∅) : z.D c v = Set.univ := by
  rw [D,h,shroud_empty]

variable {x : X.space.All}

theorem blank_D {v : Tri n} (h : script v ≠ ∅) (hx : z.Clear x) :
    x ∉ z.D c v := by
  obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr h
  exact fun k => hx j (c j) (k j hj)

theorem reg_one_scale (v) (hx : z.Clear x) : (z.scale c v).Reg 1 x :=
  mem_tuned.mp (prod_mem fun i _ => (hx i).note_ok _ _)

theorem label_ne_lm (h : Line i f) (hx : z.Clear x) :
    z.label c (f.obj L) (f.obj M) x ≠ 0 := by
  rw [label_lm _ _ h]
  exact (hx i).pitch_ne _

variable (hc : ∀ y, z.Clear (points e y))

include hc

def tune (i : Fin n) : Tune U := (z.o i).tune (fun y => hc y i)

theorem label_tune (v w) :
    re e (z.label c v w) =
      (phrase (fun i => swing (z.tune hc i) (c i)) v w).val := by
  rw [label,map_phrase]
  change _ = Tune.asHom _
  rw [map_phrase]
  congr 1
  funext i
  exact (z.o i).pitch_tune _ _

end Choir

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
