module

public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram

/-!
Root geometry of cogs.
-/
@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Tangent

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

open scoped unitInterval
namespace Edge

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']
  {E : Edge R W} {F : Edge R' W'}

variable (E) (e : ℕ+)

abbrev Deck := Localization.Away (Root.u E.t e)

section
variable [Nonempty (R →+* ℂ)]

abbrev hub : Edge R (E.Deck e) where
  A := Root E.t e
  t := Root.u E.t e
  base := Root.lift E.t e E.base 0 (by rw [E.zero, zero_pow e.pos.ne'])
  loc := algebraMap _ _
  smooth := Root.clear _ _ E.clear
  zero := Root.lift_u ..
  away := by rw [toAlgebra_algebraMap]; infer_instance
  conn := by
    have := E.connected
    let x : R →+* ℂ := Classical.ofNonempty
    have := Root.connected E.t e (x.comp E.base) (by simp [E.zero])
    exact (Root.clear _ e E.clear).conn

def drop : (E.hub e).Square E :=
  (E.hub e).square (Root.base _ _) (.id _) e (Root.pow E.t e).symm
    (RingHom.ext fun _ => (Root.lift_base E.t e E.base _ (by rw [E.zero,zero_pow e.pos.ne']) _).symm)

end

variable {E}
namespace RootDiagram
variable (c : E.RootDiagram)
open Puiseux

def pulse (i : I) : ℂ :=
  if c.ray.point i E.t = 0 then 0 else q (c.ray.z i / (e:ℕ))

lemma pulse_pow (i : I) : c.pulse e i ^ (e:ℕ) = c.ray.point i E.t := by
  unfold pulse
  split
  next h => rw [zero_pow e.pos.ne',h]
  next h => rw [q_div_pow,c.runs.exp i h]

def cap : Ray (Root E.t e) where
  point i := Root.lift _ _ (c.ray.point i) _ (c.pulse_pow e i)
  z i := c.ray.z i / (e:ℕ)

lemma cap_base (i) : ((c.cap e).point i).comp (Root.base _ _) = c.ray.point i :=
  RingHom.ext (Root.lift_base _ _ _ _ (c.pulse_pow e i))

lemma cap_u (i) : (c.cap e).point i (Root.u _ _) = c.pulse e i := Root.lift_u _ _ _ _ (c.pulse_pow e i)

lemma cap_zero (i) : (c.cap e).point i (Root.u _ _) = 0 ↔ c.ray.point i E.t = 0 := by
  rw [cap_u, ← pulse_pow e, pow_eq_zero_iff e.pos.ne']

section
variable {T : Type} [TopologicalSpace T] {r : T → E.RootDiagram} (fam : E.Family (fun i => (r i).ray))
include fam
open Filter

lemma pulse_cont : Continuous (fun p : T × I => (r p.1).pulse e p.2) := by
  have h := continuous_points.mp fam.cont E.t
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : (r p.1).ray.point p.2 E.t = 0
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (h.continuousAt (x := p)) (ε ^ (e:ℕ)) (pow_pos he _)] with x hx
    rw [hp,dist_zero_right,← pulse_pow e,norm_pow] at hx
    rw [show (r p.1).pulse e p.2 = 0 from ite_eq_left hp, dist_zero_right]
    exact lt_of_not_ge fun g => hx.not_ge (pow_le_pow_left₀ he.le g _)
  · have mem := (isOpen_ne_fun h continuous_const).mem_nhds hp
    refine (continuous_q.continuousAt.comp ((fam.arg.continuousAt mem).div_const (e:ℕ))).congr ?_
    filter_upwards [mem] with x hx
    exact (ite_eq_right hx).symm

lemma cap_cont : Continuous (fun p : T × I => ((r p.1).cap e).point p.2) := by
  apply continuous_points.mpr
  intro x
  obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective x
  induction x using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
    apply Continuous.mul
    · exact (continuous_points.mp fam.cont a).congr fun t =>
        RingHom.congr_fun ((r _).cap_base e _).symm a
    · exact ((pulse_cont e fam).congr fun t => ((r _).cap_u e _).symm).pow _
end

variable [Nonempty (R →+* ℂ)]

lemma cap_start : (c.cap e).point 0 = c.x.comp (E.hub e).base := by
  apply Root.ext
  · intro a
    have := RingHom.congr_fun ((c.cap_base e 0).trans c.runs.start) a
    have h := RingHom.congr_fun (E.drop e).onFace a
    exact this.trans (congrArg c.x h)
  · change _ = c.x ((E.hub e).base (E.hub e).t)
    rw [Edge.zero,map_zero,cap_zero,c.runs.start,RingHom.comp_apply,E.zero,map_zero]

def load : (E.hub e).RootDiagram :=
  let h : IsUnit ((c.cap e).point 1 (E.hub e).t) := isUnit_iff_ne_zero.mpr ((c.cap_zero e _).not.mpr c.arrives)
  ⟨c.x,(E.hub e).unlock _ h,c.cap e,
    { start := c.cap_start e
      finish := ((E.hub e).unlock_comp _ h).symm
      cont := (cap_cont e (r := fun _ : Unit => c) c.runs.family).comp
        ((continuous_const (y := ())).prodMk continuous_id)
      arg := (c.runs.arg.mono (fun _ hi => (c.cap_zero e _).not.mp hi)).div_const _
      exp i hi := ((c.cap_u e i).trans (ite_eq_right ((c.cap_zero e _).not.mp hi))).symm }⟩

lemma load_takes : (E.drop e).Takes (c.load e) c :=
  ⟨rfl, c.cap_base e, fun _ _ => (div_mul_cancel₀ _ (by exact_mod_cast e.pos.ne' : ((e:ℕ):ℂ) ≠ 0)).symm⟩

lemma load_family {T : Type} [TopologicalSpace T] {r : T → E.RootDiagram}
    (fam : E.Family (fun i => (r i).ray)) :
    (E.hub e).Family (fun i => ((r i).load e).ray) :=
  ⟨cap_cont e fam,
    (fam.arg.mono (fun i hi => ((r i.1).cap_zero e i.2).not.mp hi)).div_const _⟩

end RootDiagram

namespace Square
open RingHom

variable [Nonempty (R →+* ℂ)] [Nonempty (R' →+* ℂ)]
variable (f : E.Square F)
variable (d m : ℕ+) (h : (d:ℕ) * m = e * f.e)

include h

omit [Nonempty (R →+* ℂ)] [Nonempty (R' →+* ℂ)] in
lemma motor_pow :
    (Root.u E.t e ^ (m:ℕ)) ^ (d:ℕ) = ((Root.base E.t e).comp f.ambient) F.t := by
  rw [← pow_mul,mul_comm,h,pow_mul,Root.pow,comp_apply,f.power,map_pow]

def motor : (E.hub e).Square (F.hub d) :=
  let P := motor_pow e f d m h
  (E.hub e).square (Root.lift _ _ _ _ P) f.face m (Root.lift_u _ _ _ _ P) (by
    apply Root.ext
    · intro b
      rw [comp_apply,comp_apply,Root.lift_base _ _ _ _ P,comp_apply]
      exact (congrArg f.face (RingHom.congr_fun (F.drop d).onFace.symm b)).trans
        ((RingHom.congr_fun f.onFace b).trans (RingHom.congr_fun (E.drop e).onFace _))
    · rw [comp_apply,comp_apply,Root.lift_u _ _ _ _ P,map_pow]
      change f.face ((F.hub d).base (F.hub d).t) = (E.hub e).base (E.hub e).t ^ _
      rw [Edge.zero,Edge.zero,zero_pow m.pos.ne',map_zero])

lemma motor_ambient :
    (f.motor e d m h).ambient.comp (F.drop d).ambient = (E.drop e).ambient.comp f.ambient :=
  RingHom.ext (Root.lift_base _ _ _ _ (motor_pow e f d m h))

lemma motor_open :
    (f.motor e d m h).openMap.comp (F.drop d).openMap = (E.drop e).openMap.comp f.openMap :=
  F.loc_ext (by
    rw [comp_assoc, onOpen, ← comp_assoc,onOpen,comp_assoc, motor_ambient,
      ← comp_assoc,← onOpen, comp_assoc,← f.onOpen,comp_assoc])

open Puiseux
variable {a : E.RootDiagram} {b : F.RootDiagram}

lemma motor_takes (k : f.Takes a b) :
    (f.motor e d m h).Takes (a.load e) (b.load d) := by
  have arg (i) (hi : a.ray.point i E.t ≠ 0) :
      b.ray.z i / (d:ℕ) = a.ray.z i / (e:ℕ) * (m:ℕ) := by
    rw [k.sends.arg i hi, div_mul_eq_mul_div]
    apply (div_eq_div_iff (by exact_mod_cast d.pos.ne') (by exact_mod_cast e.pos.ne')).mpr
    rw [mul_assoc,mul_comm (f.e : ℂ),← Nat.cast_mul,← h,Nat.cast_mul]
    ring
  refine ⟨k.x, ?_, (fun i hi => arg i ((a.cap_zero e i).not.mp hi))⟩
  intro i
  apply Root.ext
  · have : (((a.load e).ray.point i).comp (f.motor e d m h).ambient).comp (F.drop d).ambient =
        ((b.load d).ray.point i).comp (F.drop d).ambient := by
      rw [comp_assoc,motor_ambient,← comp_assoc,(a.load_takes e).sends.point,
        k.sends.point,(b.load_takes d).sends.point]
    exact RingHom.congr_fun this
  · change _ = (b.cap d).point i (Root.u _ _)
    rw [comp_apply,(motor e f d m h).power,map_pow]
    change (a.cap e).point i (Root.u _ _) ^ (m:ℕ) = _
    rw [RootDiagram.cap_u,RootDiagram.cap_u,RootDiagram.pulse,RootDiagram.pulse]
    simp only [
      show (b.ray.point i F.t = 0) = (a.ray.point i E.t = 0) from by
        rw [← k.sends.point,comp_apply,f.power,map_pow,pow_eq_zero_iff f.pos.ne']]
    split
    · exact zero_pow m.pos.ne'
    next hi =>
      rw [arg i hi,q,q,← Complex.exp_nat_mul]
      congr 1
      ring

end Square
end Edge
end OAI.AlgebraicGeometry.ZilberPink.Tangent
