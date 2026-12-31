module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.Meets.PlayHarm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Meets
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Cue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sound
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Path properties of the lifted trial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith Filter Topology BLine

variable [LMS.RevalueAPI.{0}] {p : Nat.Primes} {F : GField} {ι : F →+* Cp p}
  {r : Request F} {w : ℝ} {S : Study (Tilt p (Cp p))} {D : Set (BLine (Tilt p (Cp p)))}
  {c : Cue p} {a : Scope}

section

variable {R : Arith} {v : R.Place} {e : v.Eval} {X : R.Bundle} {pos : 0 < X.rank}
  {Y : Stream p v X} {q : Target F X}

theorem Stream.play_bound (hc : c.Good S D a) {z} (hz : pt z ∈ D) :
    rdist (Y.play e pos c z) 0 ≤ a.H := by
  obtain ⟨lo, hi⟩ := Stream.play_range (s := Y) (e := e) (hx := pos) hc hz
  rw [rdist_comm, rdist_of_le lo]
  simpa [rk_shift, LMS.mass, LMS.rk_zero] using rk_mono hi

end

theorem lift_play [BoxBranchAPI] {I : Type} {U : UFrame I} {R : I → Arith} {R' : Arith}
    {d : Passage U R R'} {v v'} {br : PlaceBridge d v v'} {e : v'.Eval}
    (s : br.Sample e)
    {X : ∀ i, (R i).Bundle} {X' : R'.Bundle} {b : Bridge d X X'}
    {Y : ∀ i, Stream p (v i) (X i)}
    {q : ∀ i, Target F (X i)} {q' : Target F X'}
    {g : ∀ j : Σ i, (v i).Eval, Rack.Gens j.2.system (Tilt p (Cp p))}
    (fit : r.Fits p w) (loc : r.Local ι) (dom : S.Domain D) (hc : c.Good S D a)
    (pos : ∀ i, 0 < (X i).rank) {pos'}
    (h : (Stream.along br b Y).Meets e pos' ι r q' a 0)
    {ε}
    (good : ∀ᶠ j in s.V.f, (Y j.1).Meets j.2 (pos _) ι r (q j.1) a ε ∧
      (Y j.1).play j.2 (pos _) c ∈ g j ((X j.1).row (pos _))) :
    s.flue.Lift D g ((Stream.along br b Y).play e pos' c) where
  tame := h.tame dom fit loc hc
  rank := h.harm dom hc
  witness := by
    refine ⟨fun i => (X i).row (pos i), b, fun j => (Y j.1).play j.2 (pos _) c,
      good.mono (fun _ hj => hj.2), ?_, ?_⟩
    · exact fun z hz => reaches_act s b pos pos' (Y := Y) (c.y z) (hc.height hz).1
    constructor

    · intro z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_fst.eventually good,
        tendsto_snd.eventually (hc.same dom fit loc hz)] with x good same
      rw [good.1.same same, rdist_self]
    · intro x hx
      exact ⟨a.H, (tendsto_snd.eventually ((tendsto_pt_cn x).eventually
        (dom.isOpen.eventually_mem hx))).mono fun _ => Stream.play_bound hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
