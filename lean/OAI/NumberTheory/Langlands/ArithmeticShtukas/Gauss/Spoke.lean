module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Haven

/-!
Availability of states in a tight BT ultrapower. (This is proved
separately for each singleton disk.) erase uses an arbitrarily
close-to-cylindrical available state on a variable spectator.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology BT EN Lab

universe u v w
variable {K : LabelKit} {G : Geo K}
variable {I : Type v} {J : Type w}

/-- Availability. -/
structure Hub (R : Room G) (U : Ultrafilter I) where
  zone (A : Lab K) : BT.Subspace (R.air U A)
  closed (A) : IsClosed {p | (zone A).has p}
  static {A} (x : R.base A) : (zone A).has (Mist.fog U x)
  move {A B} (e : Gate A B) {p} : (zone A).has p → (zone B).has (R.move e p)
  pair {A B} {p q} :
    (zone A).has p → (zone B).has q → (zone (A.prod B)).has (R.pair p q)
  erase {A} {p} :
    (∀ ε : ℝ, 0 < ε →
      ∃ B q, (zone (A.prod B)).has q ∧ dist (R.pair p 0) q ≤ ε) →
    (zone A).has p

variable {R : Room.{u} G} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K}


lemma Room.cat [AptAPI.{max v u}] (R : Room.{u} G) (U : Ultrafilter I) (A : Lab K) :
    CAT0 (R.air U A) := by
  have := BTMetric.rankCC (R.air U A)
  exact BT.cat _

attribute [local instance] Room.cat

namespace Hub

open Langlands

variable (H : Hub R U)

abbrev Has (p : R.air U A) := (H.zone A).has p

variable {x : I → State G A}

structure HasState (x : I → State G A) : Prop where
  light : Light U x
  zone : H.Has (R.send U x)

lemma eraseSeed {x : I → State G A} (hx : Light U x)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (B : Lab K) (y : I → State G B),
        H.HasState (fun i => x i ⊗ₑ y i) ∧ ∀ᶠ i in U, dist (y i) 0 ≤ ε) :
    H.HasState x := by
  refine ⟨hx,H.erase ?_⟩
  intro ε hε
  obtain ⟨B,y,h1,h2⟩ := h ε hε
  have hy := (light_tens.mp h1.light).2
  refine ⟨B,_,h1.zone,?_⟩
  rw [R.send_pair hx hy, (R.keep _).iso.dist_eq,
    dist_comm, ← (R.ink B).zero, (R.ink B).isometry.dist_eq]
  simpa using le_of_tendsto (hy.dist light_zero) h2

variable [AptAPI.{max v u}]

lemma shade : Shaded U (H.HasState (A:=A)) where
  light := HasState.light
  shade {x} h := by
    have hx : Light U x := by
      obtain ⟨_,hy,hxy⟩ := h 1 one_pos
      exact hy.light.near _ hxy
    refine ⟨hx, (H.closed A).closure_subset ?_⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,hy,hxy⟩ := h _ (half_pos hε)
    refine ⟨_,hy.zone,?_⟩
    rw [(R.ink A).isometry.dist_eq]
    exact (le_of_tendsto (hx.dist hy.light) hxy).trans_lt (half_lt_self hε)
  interp hx hy t := by
    constructor
    · exact light_iff.mpr (hx.light.represents.interp hy.light.represents
        (a := fun _ => t) tendsto_const_nhds).bound
    · rw [Room.send, puff_interp hx.light hy.light, (R.ink (U:=U) A).isometry.interp]
      exact (convex_space _ (H.closed A)).interp_mem hx.zone hy.zone t

def seed : Seed G U where
  has := H.HasState
  shaded _ := H.shade
  steady x := ⟨light_const _, (R.steady x).symm ▸ H.static (R.draw x)⟩
  rewire e _ hx := ⟨hx.light.push e, by
    rw [R.send_move e hx.light]; exact H.move e hx.zone⟩
  tensor hx hy := ⟨hx.light.tens hy.light, by
    rw [R.send_pair hx.light hy.light]; exact H.pair hx.zone hy.zone⟩
  erasable := H.eraseSeed

def pool : Pool G U := H.seed.pool

end Hub

/-- One specialization. -/
structure Spoke (H : Hub R U) (V : Ultrafilter J) where
  sp {A : Lab K} : R.air U A → R.air V A
  drift (A : Lab K) : Drift (H.zone A) (sp (A:=A))
  short {A : Lab K} (p q : R.air U A) : dist (sp p) (sp q) ≤ dist p q
  static {A : Lab K} (x : R.base A) : sp (Mist.fog U x) = Mist.fog V x
  move {A B : Lab K} (e : Gate A B) {p} : H.Has p → sp (R.move e p) = R.move e (sp p)
  pair {A B : Lab K} {p : R.air U A} {q : R.air U B} :
    H.Has p → H.Has q → sp (R.pair p q) = R.pair (sp p) (sp q)

namespace Spoke
variable {H : Hub R U} (D : Spoke H V)

lemma steady (x : State G A) :
    D.sp (R.send U (fun _ => x)) = R.send V (fun _ => x) := by
  rw [R.steady, R.steady, D.static]

lemma hub_zero : H.Has (0 : R.air U A) := by
  have e := (Mist.fog_spec U (0 : R.base A)).rep.unique (Mist.mist ..).rep_zero
  rw [← e]; exact H.static _

lemma zero : D.sp (0 : R.air U A) = 0 := by
  have h := D.steady (A:=A) 0
  change D.sp (R.print (puff U 0)) = R.print (puff V 0) at h
  rwa [puff_zero, puff_zero, (R.ink _).zero, (R.ink _).zero] at h

lemma centered {p : Cloud U (State G A)} (hp : H.Has (R.print p)) :
    rk (D.sp (R.print p)) = rk (0 : R.air V A) := by
  have h := (D.drift _).mass hp hub_zero
  rwa [D.zero, R.center p, sub_self, sub_eq_zero] at h

variable [AptAPI.{max w u}]

def span (A : Lab K) : Span U V (State G A) where
  D := R.air V A
  left x := D.sp (R.print x)
  right := R.print
  le x y := (D.short ..).trans_eq ((R.ink _).isometry.dist_eq x y)
  iso := (R.ink _).isometry
  diag := D.steady

lemma span_gap (x : I → State G A) (y : J → State G A) :
    (D.span A).gap x y = dist (D.sp (R.send U x)) (R.send V y) := rfl

variable [AptAPI.{max v u}]

def bridge : Bridge H.pool V where
  span := D.span
  rewire _e _ _ hx hy := by
    change H.HasState _ at hx
    rw [span_gap, span_gap, R.send_move _ hx.light, R.send_move _ hy,
        D.move _ hx.zone, (R.slide _).iso.dist_eq]
  tensor hx hy hz hw := by
    change H.HasState _ at hx hz
    rw [span_gap, span_gap, span_gap, R.send_pair hx.light hz.light, R.send_pair hy hw,
        D.pair hx.zone hz.zone, R.sq_pair, D.centered hx.zone, R.center]
    ring

lemma cost (x : I → State G A) (y : J → State G A) :
    D.bridge.gap x y = dist (D.sp (R.send U x)) (R.send V y) := rfl

end Spoke
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
