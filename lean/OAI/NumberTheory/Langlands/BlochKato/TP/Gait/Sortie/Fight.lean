module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Setup.Permit
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Exchange
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie.Compare
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Certify
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Spans
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Frequency

/-!
# Using the horizontal class relation in the comparison square
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Scale Studio Wing Echo
open scoped Low

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {J : Type}

open REC CX

variable {P : Panel K} {R : Type} [Ring R] {F : Fabric R (HD I K)}
    [Fintype J] [DecidableEq J] {M : Roll F J}

namespace Setup

/--
`Span` after raising the x class to the floor of our square
and the y class to its Valley. We also extract `Strong` at
this seam: coherence of maps won't be lost when we change fees.
-/
private lemma move_span (s : Setup K I J) (era : Pixel.EraAPI K) (u : P.Use F)
    (glides : M.Glides (Envoy s.d.S))
    {k} (dr : Drive (fun _ => s.l) k)
    (lx : s.d.bill I s.x k ≤ s.valley s.x)
    (ly : s.d.bill I s.y (following (fun _ => s.l) k) ≤ s.valley s.y)
    {a b} (h : s.d.Match M s.x s.y (fun _ => s.l) k a b) :
    Strong pureFees F {s.cut} ∧
      Span (M.move s.x s.y s.edge s.fare)
        (voiceUp s.pay_valley_x (voiceUp lx a)) (voiceUp ly b) := by
  let t : Wing.Trip K I := ⟨s.d, s.x, s.y, fun _ => s.l, k, 0⟩
  have road : t.Road := ⟨s.valid, s.ne, dr⟩
  have strong : Strong pureFees F {seam s.x s.y (path I (fun _ => s.l))} :=
    road.strong u
  have lo : Envoy s.d.S s.x s.y (path I (fun _ => s.l)) s.fare := by
    rw [dr.path_const, ← s.stamps]
    exact s.dial_ok.envoy _
  have same := same_move glides (dr.envoy I s.d.S s.ne) lo
  rw [voiceUp_comp, cut, edge, ← dr.path_const I]
  exact ⟨strong, Span.push (road.paid era u) strong h same _ _⟩

end Setup

/-- Deflection at low frequency. -/
theorem fight {d : Desk K} {r : Radar K J} {A : Aura K}
    (era : Pixel.EraAPI K) (u : P.Use F)
    (valid : d.Valid) (infinity : Place.infinite default ∈ d.S)
    (e : P.b = d.b) (e' : A.b = d.b) (stamps : r.S = d.S)
    (qp : ∀ t : Dial K I, t.OK → RowQP (t.span r))
    (glides : M.Glides (Envoy d.S)) :
    d.Battle I r A M := by
  intro x y ne l good k dr lx ly a b h s t hx hy depth
  let q : Setup K I J := ⟨d, valid, infinity, r, stamps, qp, x, y, ne, l, good, depth⟩
  obtain ⟨strong, span⟩ := q.move_span era u glides dr lx ly h
  exact ⟨q.track_ok e', deflect u.loom.pos (q.cold_wall era u e) strong q.square
    q.pay_valley_x q.pay_hill_x q.pay_side_x q.pay_a
    (q.valley_ready era u) (q.hill_ready era u) (q.side_ready era u) q.pay_b
    hx hy span⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Sortie
