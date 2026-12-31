module

import OAI.NumberTheory.Langlands.BTBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Continuity
import OAI.NumberTheory.Langlands.BLine.HarmMax
import OAI.NumberTheory.Langlands.BLine.LineBasic
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request.Shape

/-!
# Cues: nearby classical inputs meet the same constant-height close test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith Filter Topology BLine

variable {p : Nat.Primes} {c : Cue p} {a : Scope}
  {F : GField} {r : Request F} {ι : F →+* Cp p}
  {S : Study (Tilt p (Cp p))} {U : Set (BLine (Tilt p (Cp p)))}

theorem Cue.Good.restrict (hc : c.Good S U a) {V} (h : V ⊆ U) : c.Good S V a where
  reg := hc.reg.mono h
  harm x hx := hc.harm x (h hx)
  thick hx := hc.thick (h hx)
  height hx := hc.height (h hx)

structure Cue.Same (c : Cue p) (r : Request F) (ι : F →+* Cp p) (a : Scope)
    (z z' : Tilt p (Cp p)) : Prop where
  height : c.t z' = c.t z
  mem : c.t z ∈ a.J
  left : Thick a.δ (c.y z)
  right : Thick a.δ (c.y z')
  close : ∃ d, r.Close ι (c.y z) (c.y z') d ∧ c.t z ≤ r.rate p * (d : ℝ)

theorem Cue.Good.same [BoxBranchAPI] (hc : c.Good S U a) (hU : S.Domain U) {w}
    (fit : r.Fits p w) (loc : r.Local ι) {z} (hz : pt z ∈ U) :
    ∀ᶠ z' in 𝓝 z, c.Same r ι a z z' := by
  obtain ⟨d,hd⟩ := exists_rat_gt (c.t z / r.rate p)
  have hd' : c.t z ≤ r.rate p * (d : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ fit.rate_pos).mp hd).le
  have e : ∀ᶠ z' in 𝓝 z, Thick a.δ (c.y z') :=
    (continuous_pt.continuousAt.eventually (hU.isOpen.eventually_mem hz)).mono
      fun _ hz' => hc.thick hz'
  filter_upwards [(hc.harm _ hz).constant_pt,e,loc.eventually_close hU.sub hc.reg hz a.pos e d]
    with z' ht hy' hclose
  exact ⟨ht,hc.height hz,hc.thick hz,hy',d,hclose,hd'⟩

variable [LMS.RevalueAPI.{0}] {R : Arith} {X : R.Bundle} {v : R.Place}
  {s : Stream p v X} {e : v.Eval} {hx : 0 < X.rank}

theorem Stream.Meets.same {q ε} (h : s.Meets e hx ι r q a ε) {z z'} (hc : c.Same r ι a z z') :
    s.play e hx c z' = s.play e hx c z := by
  obtain ⟨_,cl,le⟩ := hc.close
  unfold play
  rw [hc.height]
  exact congrArg Weight.val (h.close hc.left hc.right cl hc.mem le).symm

theorem Stream.act_range {t} (ht : 0 ≤ t) (y) :
    s.act e hx y t ∈ Set.Icc 0 (shift 0 t) :=
  ⟨(e.pt_zero (A := X.row hx)).ge.trans (e.pt_mono (s.nonneg y ht)),
    (e.pt_mono (A := X.row hx) (s.upper y t)).trans (e.pt_scalarLat _).le⟩

theorem Stream.play_range (hc : c.Good S U a) {z} (hz : pt z ∈ U) :
    s.play e hx c z ∈ Set.Icc 0 (shift 0 a.H) :=
  Set.Icc_subset_Icc le_rfl (shift_mono_right _ (hc.height hz).2)
    (Stream.act_range (s := s) (hc.height hz).1 _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
