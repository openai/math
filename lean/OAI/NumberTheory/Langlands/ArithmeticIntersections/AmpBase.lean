module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochAmplification.Amplification
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Refinable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FlatIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack.Return
import OAI.NumberTheory.Langlands.AmpReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Link
import OAI.NumberTheory.Langlands.Profile.Size
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.BundleEquiv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Reduce
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.OC.RealizationRank

/-! # Amplification at base via reflection through trims -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet Arith

namespace Epoch.Stack

open Cardinal

variable {R S : Arith} {I : Type}

theorem runs_iso {m n : Map R S} (e : MapIso m n) (a : Stack R I) :
    (a.map m).Runs (a.map n) := by
  refine ⟨Port.ofIso (isoObj (e.c.app a.bundle.obj)), fun i => ?_⟩
  rw [Port.cut_ofIso]
  change ((m.bundle a.bundle).map (n.bundle a.bundle) (e.c.app a.bundle.obj).hom).push _ = _
  rw [e.fiber_bundle]
  exact e.g.push_sub (a.x i)

theorem reflect_base [TrimAPI] [TrimFactorAPI] [ReflectionAPI] [HullAPI]
    {B : Base} [B.Valid] [Ambient S]
    (k : #I ≤ 𝔠) {m : Map B.R S} (hm : m.Strong) {a b : Stack B.R I}
    (link : (a.map m).Link (b.map m)) : a.Link b := by
  obtain ⟨T, j, eqv, hj, _, _, _, _⟩ := TrimAPI.trim S
  obtain ⟨n, ⟨e⟩⟩ := TrimFactorAPI.factor m j eqv
  have hn := (n.strong_seq_iff j hj).mp (e.strong_iff.mpr hm)
  let := ReflectionAPI.compatible hj
  let := j.reflect_complete eqv
  let : Full T := {}
  obtain ⟨_, ec⟩ := B.exists_ec
  apply reflect_full ec k hn
  apply reflect_bundle (j.bundle_equiv eqv) hj
  rw [← map_seq, ← map_seq]
  exact link.runs (runs_iso e a) (runs_iso e b)

end Epoch.Stack

theorem reserve (B : Base) [B.Valid] (x : ℝ) (hx : 0 < x) :
    ∃ A : B.R.Bundle, A.Neutral ∧ A.rank = x := by
  obtain ⟨_, ⟨r⟩⟩ := B.ordinary
  exact (r.good ⊥).neutral_all_ranks x hx.le

public theorem epochAmplification_aux [TrimAPI] [TrimFactorAPI] [ReflectionAPI] [HullAPI]
    [Stabilization] [FlatIso] [HaveTiltTrick] [RefinableTheory] :
    EpochAmplification := by
  constructor
  intro B _ P G _ _ _ _ _ _ _ _ m hm hh Q Q' w h h'
  obtain ⟨_,_,_,hs,-,g⟩ := Epoch.Stack.link_wire (reserve B) hm hh h h'
  exact Epoch.Stack.reflect_base (Profile.card_le_continuum G) hs g

end OAI.NumberTheory.Langlands.ArithmeticIntersections
