module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.MistDraw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Bridge

/-!
Room: entropic states drawn as a centered Gaussian-displacement subspace,
respecting gates and tensor. Extend drawing and operations to tight BT
ultrapowers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Geometry.Langlands

open _root_.Filter Topology MeasureTheory BT EN Lab

universe u v
variable {K : LabelKit} {G : Geo K}

/-- A family of tight spaces. -/
structure Room (G : Geo K) where
  space : Lab K → BT.Space.{u}
  whole (A) : CompleteSpace (space A).Pt
  mass (A) : BT.mass (space A).Pt = 1
  gate {A B} : Gate A B → (space A).Pt → (space B).Pt
  gate_call {A B} (e : Gate A B) (x y : (space A).Pt) (t : ℝ) :
    gap (gate e x) (shift (gate e y) t) = gap x (shift y t)
  tensor {A B} : (space A).Pt → (space B).Pt → (space (A.prod B)).Pt
  fst {A B} (x x' : (space A).Pt) (y : (space B).Pt) (t : ℝ) :
    gap (tensor x y) (shift (tensor x' y) t) = gap x (shift x' t)
  snd {A B} (x : (space A).Pt) (y y' : (space B).Pt) (t : ℝ) :
    gap (tensor x y) (shift (tensor x y') t) = gap y (shift y' t)
  sq {A B} (x x' : (space A).Pt) (y y' : (space B).Pt) :
    dist (tensor x y) (tensor x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + 2 * (rk x - rk x') * (rk y - rk y')
  draw {A} : State G A → (space A).Pt
  coat (A) : Paint (@draw A)
  wire {A B} (e : Gate A B) (x : State G A) : gate e (draw x) = draw (push e x)
  union {A B} (x : State G A) (y : State G B) :
    tensor (draw x) (draw y) = draw (x ⊗ₑ y)

attribute [instance] Room.whole

namespace Room

variable (R : Room G) {A B : Lab K} {I : Type*} (U : Ultrafilter I)

abbrev base (A : Lab K) := (R.space A).Pt
abbrev air (A : Lab K) := Mist U (R.base A)

lemma wind_gate (e : Gate A B) : Mist.Breeze (R.gate e) :=
  Mist.breeze fun _ _ _ => (R.gate_call ..).le

lemma wind : Mist.Breeze₂ (R.tensor (A:=A) (B:=B)) :=
  Mist.breeze₂ (fun _ => Mist.breeze fun _ _ _ => (R.fst ..).le)
    (fun _ => Mist.breeze fun _ _ _ => (R.snd ..).le)

variable {U}

def move (e : Gate A B) (x : R.air U A) : R.air U B :=
  Mist.float (R.gate e) x

def pair (x : R.air U A) (y : R.air U B) : R.air U (A.prod B) :=
  Mist.float₂ R.tensor x y

abbrev rep := (Mist.mist U (R.base A)).Strong

lemma rep_move {x : I → R.base A} {p : R.air U A}
    (hx : R.rep x p) (e : Gate A B) :
    R.rep (fun i => R.gate e (x i)) (R.move e p) :=
  (R.wind_gate e).strong hx

lemma rep_pair {x : I → R.base A} {p : R.air U A} {y : I → R.base B} {q : R.air U B}
    (hx : R.rep x p) (hy : R.rep y q) :
    R.rep (fun i => R.tensor (x i) (y i)) (R.pair p q) :=
  R.wind.strong hx hy

open Mist

lemma call_move (e : Gate A B) (p q : R.air U A) (t : ℝ) :
    gap (R.move e p) (shift (R.move e q) t) = gap p (shift q t) := by
  have hp := dew_spec p; have hq := dew_spec q
  have h := (R.rep_move hp e).rep.tendsto_gap ((R.rep_move hq e).shift t).rep
  simp_rw [R.gate_call] at h
  exact tendsto_nhds_unique h (hp.rep.tendsto_gap (hq.shift t).rep)

lemma call_pair_left (p p' : R.air U A) (q : R.air U B) (t : ℝ) :
    gap (R.pair p q) (shift (R.pair p' q) t) = gap p (shift p' t) := by
  have hp := dew_spec p; have hp' := dew_spec p'; have hq := dew_spec q
  have h := (R.rep_pair hp hq).rep.tendsto_gap ((R.rep_pair hp' hq).shift t).rep
  simp_rw [R.fst] at h
  exact tendsto_nhds_unique h (hp.rep.tendsto_gap (hp'.shift t).rep)

lemma call_pair_right (p : R.air U A) (q q' : R.air U B) (t : ℝ) :
    gap (R.pair p q) (shift (R.pair p q') t) = gap q (shift q' t) := by
  have hp := dew_spec p; have hq := dew_spec q; have hq' := dew_spec q'
  have h := (R.rep_pair hp hq).rep.tendsto_gap ((R.rep_pair hp hq').shift t).rep
  simp_rw [R.snd] at h
  exact tendsto_nhds_unique h (hq.rep.tendsto_gap (hq'.shift t).rep)

lemma sq_pair (p p' : R.air U A) (q q' : R.air U B) :
    dist (R.pair p q) (R.pair p' q') ^ 2 =
      dist p p' ^ 2 + dist q q' ^ 2 + 2 * (rk p - rk p') * (rk q - rk q') := by
  have hp := dew_spec p; have hp' := dew_spec p'
  have hq := dew_spec q; have hq' := dew_spec q'
  have h := ((R.rep_pair hp hq).tendsto_dist (R.rep_pair hp' hq')).pow 2
  simp_rw [R.sq] at h
  apply tendsto_nhds_unique h
  apply Tendsto.add (Tendsto.add ((hp.tendsto_dist hp').pow 2) ((hq.tendsto_dist hq').pow 2))
  apply Tendsto.mul (Tendsto.mul tendsto_const_nhds _)
  · exact ((mist ..).tendsto_rk hq.rep).sub ((mist ..).tendsto_rk hq'.rep)
  · exact ((mist ..).tendsto_rk hp.rep).sub ((mist ..).tendsto_rk hp'.rep)

end Room

section
variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]

/-- Gap and shift isometric embedding. -/
def Trace (f : X → Y) : Prop :=
  ∀ x y t, gap (f x) (shift (f y) t) = gap x (shift y t)

namespace Trace
variable {f : X → Y} (h : Trace f)
include h

lemma gap_eq (x y : X) : gap (f x) (f y) = gap x y := by simpa using h x y 0

lemma rk_sub (x y : X) : rk (f x) - rk (f y) = rk x - rk y := by
  rw [← gap_sub_gap_swap, h.gap_eq, h.gap_eq, gap_sub_gap_swap]

lemma order (x y : X) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h.gap_eq, gap_eq_zero]

lemma mono : Monotone f := fun _ _ => (h.order ..).mpr

lemma turn (x : X) (t : ℝ) : f (shift x t) = shift (f x) t := by
  apply le_antisymm
  · rw [← gap_eq_zero, h, gap_self]
  · rw [← gap_eq_zero, gap_shift_left, h, shift_shift, add_neg_cancel, shift_zero, gap_self]

lemma up (x y : X) : f (x ⊔ y) = f x ⊔ f y := by
  apply Eq.symm
  apply eq_of_le_of_rk_ge (sup_le (h.mono le_sup_left) (h.mono le_sup_right))
  have e := h.gap_eq x y
  rw [Langlands.gap_eq, Langlands.gap_eq] at e
  linarith [h.rk_sub (x ⊔ y) y]

lemma down (x y : X) : f (x ⊓ y) = f x ⊓ f y := by
  apply eq_of_le_of_rk_ge (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
  have e := h.gap_eq x y
  unfold gap at e
  linarith [h.rk_sub x (x ⊓ y)]

lemma disp (x y : X) : displacement (f x) (f y) = displacement x y := by
  apply displacement_eq _ _ (integrable_displacement ..)
  intro; rw [callPayoff_displacement,h]

lemma iso [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y] :
    Isometry f := Isometry.of_dist_eq fun x y => by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_d₂,dist_eq_d₂,← integral_sq_displacement, h.disp, integral_sq_displacement]
end Trace
end

namespace Room
variable (R : Room G) {A B : Lab K} {I : Type*} {U : Ultrafilter I}

lemma slide (e : Gate A B) : Trace (R.move (U:=U) e) := R.call_move e

lemma hold (q : R.air U B) : Trace fun p : R.air U A => R.pair p q :=
  fun _ _ _ => R.call_pair_left ..

lemma keep (p : R.air U A) : Trace fun q : R.air U B => R.pair p q :=
  fun _ _ _ => R.call_pair_right ..

abbrev print (p : Cloud U (State G A)) : R.air U A :=
  paint R.draw p

abbrev send (U : Ultrafilter I) (x : I → State G A) : R.air U A :=
  R.print (puff U x)

lemma ink (A : Lab K) : Paint (R.print (A:=A) (U:=U)) := (R.coat A).lift

lemma steady (x : State G A) :
    R.send U (fun _ => x) = Mist.fog U (R.draw x) :=
  (R.coat _).steady x

lemma center (p : Cloud U (State G A)) : rk (R.print p) = rk (0 : R.air U A) := by
  rw [← (R.ink A).zero, ← sub_eq_zero, ← integral_displacement,
      (R.ink A).bell]
  exact ProbabilityTheory.integral_id_gaussianReal

variable {x : I → State G A} {y : I → State G B}

lemma send_move (e : Gate A B) (hx : Light U x) :
    R.send U (fun i => push e (x i)) = R.move e (R.send U x) := by
  have k := R.rep_move ((R.coat _).strong hx) e
  simp_rw [R.wire] at k
  exact ((R.coat _).strong (hx.push e)).rep.unique k.rep

lemma send_pair (hx : Light U x) (hy : Light U y) :
    R.send U (fun i => x i ⊗ₑ y i) = R.pair (R.send U x) (R.send U y) := by
  have k := R.rep_pair ((R.coat _).strong hx) ((R.coat _).strong hy)
  simp_rw [R.union] at k
  exact ((R.coat _).strong (hx.tens hy)).rep.unique k.rep

end Room
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
