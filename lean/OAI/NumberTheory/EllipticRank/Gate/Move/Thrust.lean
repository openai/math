module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Pass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {t : Theater} {r : Shard} (w : t.Motor r)
  {a : Shape (t.g r)} {f : t.Ω r → a.Label}

/-- Share bounds. -/
abbrev strokes (t : Theater) := Set.Icc ((1-t.s^10)*t.v) ((1+t.s^10)*t.v)

lemma thrust_ear (h : t.Tune a f)
    {d e c : ℝ} (x : t.Wire a)
    (eq : x.1.2 ≠ 0 → ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)}
    (l : R.Held (t.ear a (t.prevWire a x) f) d) (m : R.Held w.sym e) :
    R.Held (t.ear a x (t.pass w a f)) c := by
  rw [pass_ear]
  split
  · exact .zero
  next ne =>
    refine beam.holds _ (h _) (t.gas_typed w _) l (m.map fun y => y () x.1) ?_
    intro p hp q hq pq u
    have j := eq ne _ (t.hop_act_range a _ _ x ⟨rfl,rfl⟩ p hp q hq pq u)
    change p none + q none = 1 at u
    rwa [← u,add_sub_cancel_right] at j

lemma thrust (h : t.Tune a f)
    {d e c : ℝ} (eq : ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)} (l : R.Held f d) (m : R.Held w.sym e) :
    R.Held (t.pass w a f) c :=
  ear_held fun x => thrust_ear w h x (fun _ => eq) (held_ear l _) m

lemma pass_may (h : t.Tune a f)
    {d e c : ℝ} (eq : ∀ q ∈ t.strokes, c ≤ d*(1-q) + e*q)
    (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) c) (tap f d + tap w.sym e) := by
  apply may
  simp only [Realm.has_add,tap,Realm.has_tap]
  exact fun _ j => thrust w h eq j.1 j.2

lemma stroke_lo_hi {q} (h : q ∈ t.strokes) : t.v ≤ 2*q ∧ q ≤ 2*t.v := by
  have u : t.s^10 ≤ 1/2 := by gpay t
  constructor <;> cash only [h.1,h.2,u,t.v_pos]

lemma stroke_ratio {q} (h : q ∈ t.strokes) :
    |q*t.v⁻¹ - 1| ≤ t.s^10 := by
  cash only [h.1,h.2,t.v_pos]

lemma stroke_eq (t : Theater) (d b : ℝ) :
    ∀ q ∈ t.strokes, d + b ≤
      (d + (|d|+|b|)*t.s^8)*(1-q) + (t.v⁻¹ * b)*q := by
  intro q h
  have r : d*q ≤ |d| * (t.s^8*(1-q)) := by
    gpay geometry t [stroke_lo_hi h,le_abs_self d]
  have s : b*(1-q*t.v⁻¹) ≤ |b| * (t.s^8*(1-q)) := by
    gpay geometry t [stroke_ratio h,stroke_lo_hi h]
  linear_combination r+s

/-- Steer output depth by choosing fuel depth. -/
lemma pass_fee (h : t.Tune a f) (d b : ℝ)
    (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) (d+b)) (tap f d + tap w.sym (t.v⁻¹*b))
      ((|d|+|b|)*(t.s^8*a.vol)) := by
  have l : d ≤ d + (|d|+|b|)*t.s^8 := by simp; positivity
  have j := (pass_may w h (stroke_eq t d b) τ).trans
    (((h.cheap.climb τ l).up Test.fst_le).add (.le Test.snd_le))
  simpa [mul_assoc] using j

lemma pass_unit (h : t.Tune a f) (τ : (t.lab r).Trace) :
    τ.May (tap (t.pass w a f) 1) (tap f 1 + tap w.sym) (t.s^8*a.vol) := by
  simpa using pass_fee w h 1 0 τ
