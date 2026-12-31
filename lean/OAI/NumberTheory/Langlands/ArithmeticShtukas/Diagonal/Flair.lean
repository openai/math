module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Audio.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Gleam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VTraj.Angle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sky.Copper

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Retake
import OAI.NumberTheory.Langlands.BlendProof

/-!
# FFV after the angle

`Sky.FFV.probe_copper`: echo resolutions with lag placement.
`Sky.FFV.probe_flash`: flash reading.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter FundamentalCurve VTraj

private lemma tends_const_bind {I J : Type} {U : UFrame I} (V : UFrame J)
    {f : I → ℝ} {x}
    (h : Tendsto (fun (i : Σ _ : J, I) => f i.2) (V.bind (fun _ => U)).f (𝓝 x)) :
    Tendsto f U.f (𝓝 x) := by
  intro D hD
  have t : ∀ᶠ _ in V.f, ∀ᶠ i in U.f, f i ∈ D := h hD
  exact t.exists.choose_spec

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  {L : T.Lock} {S : Store.{0}} {Book : ChartBook S} {M : PackOn Book B.R.N}
  {J : Type} [Finite J]
  {σ : SpoolData B.R.N.op} {s : Stage σ S}
  {G H : Stock B.R.N.op S}
  [Serre.Available.{0}] [Brew]
  {g : Sky s G H} {C : Console M.op (L.prod (Option J)).op G}
  {wt : UnitWeight σ} {A : T.Atlas} {x y : J} {I : Type} {U : UFrame I}

lemma Sky.FFV.copper (ffv : g.FFV C wt A (some x) y)
    (z : Sampling L M J U) (hz : z.Good A (some x) y) :
    g.Copper U (z.ray C wt) := by
  obtain ⟨_,hr⟩ := ffv (fun _ => z) (fun _ => hz)
  refine ⟨fun d X Y f p q => ?_⟩
  apply tends_const_bind s.U
  exact hr.copper.test d f p q

private lemma flashRay {t : Tie G H} (law : g.Laws t)
    (ffv : g.FFV C wt A (some x) y)
    (z : Sampling L M J U) (a : s.U.Branch U)
    (hz : ∀ᶠ θ in s.U.f, (z.retime (a.over θ)).Good A (some x) y) :
    ∃ e, g.FlashRead (z.gleam C wt (s := s) a.base a.tendsto) e := by
  classical
  -- Fill unused angles.
  let ok (V : UFrame I) := (z.retime V).Good A (some x) y
  obtain ⟨θ₀,h₀⟩ := hz.exists
  let V θ := if ok (a.over θ) then a.over θ else a.over θ₀
  have good θ : ok (V θ) := by
    unfold V
    split <;> assumption
  obtain ⟨_,hr⟩ := ffv (fun θ => z.retime (V θ)) good
  let f (i : I) : Σ _ : s.I, I := ⟨a.base i,i⟩
  have hf : Tendsto f U.f (s.U.bind V).f := by
    intro S hs
    change ∀ᶠ θ in s.U.f, ∀ᶠ i in (V θ).f, (⟨θ,i⟩ : Σ _ : s.I, I) ∈ S at hs
    show ∀ᶠ i in U.f, f i ∈ S
    apply a.eventually_iff.mpr
    filter_upwards [hs,hz] with θ hS he
    rw [show V θ = _ from ite_eq_left (show ok _ from he)] at hS
    filter_upwards [hS,a.back θ] with i hi h
    unfold f
    rw [h]; exact hi
  have := blend_theorem
  obtain ⟨e,he⟩ := hr.pull f hf
  refine ⟨e,Sky.flashRead_of_copper law _ _ he a rfl ?_⟩
  exact hz.mono fun θ h => ffv.copper (z.retime _) h

namespace Sky.FFV
variable [L.CanFold] (ffv : g.FFV C wt A (some x) y)
  {w : Audio L} (hw : w.Good A) (lamp : Lantern M w.V)
  {k : I → J → ℤ} {q : I → ℝ} {z : I → Cyc.Pt w.d.p} {ζ : I → s.I}
include ffv hw

theorem probe_copper (h : Pace U x k q z) (pos : ∀ i, 0 < q i) :
    g.Copper U ((w.probe lamp U y k q pos z).ray C wt) :=
  ffv.copper _ (w.probe_good hw lamp y h pos)

/-- FFV fires after the angle. -/
theorem probe_flash {t : Tie G H} (law : g.Laws t)
    (h : AfterAngle U x k q z s.U ζ) (pos : ∀ i, 0 < q i) :
    ∃ e, g.FlashRead
      ((w.probe lamp U y k q pos z).gleam C wt ζ h.tendsto)
      e := by
  obtain ⟨a,rfl,ha⟩ := h
  exact flashRay law ffv _ a (ha.mono fun θ hθ => w.probe_good hw lamp y hθ pos)

end Sky.FFV

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
