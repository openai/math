module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Margin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Spans
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Drive

/-!
# Pushing matches

Working at the level of raw equations on
prefixes. Use an edge (`Drive`) giving at once a good rebate on y
(`Slim`) and a tiny fee on x. See `Label` for existence.

- If the y read is zero when pushed to its finite price (so only testing
  finite pins, not infinity), the x read is zero at its finite price.
  First get the result at the slightly raised price to pay the fee; then
  use invisibility of that tiny component at infinity.
- Suffix comparison. Increasing desk width, if the y reads agree then the
  x reads agree at a common target. Easier; costs paid already.

Both use injectivity in a seam test, via freezing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Filter Studio Scale Gait
open CX

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Fabric.ForestTheorem]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)} {M : Roll F J} {spin : F.Spin}
  {p : Panel K} {d : Desk K} {x y : ℕ} {l : ℕ → Label K} {k : ℕ → ℕ}
  {v : d.Mark F J x k} {w : d.Mark F J y (following l k)}
  (ok : Station p d M spin)
  (xy : x ≠ y) (dr : Drive l k)
  (sl : Slim p.P (path I l) (HB.const I (d.width y)))
  (strong : REC.Strong REC.pureFees F {seam x y (path I l)})
  (pass : d.Match M x y l k v w)

include ok xy dr sl strong pass

/-- Consider a test pairing x-mark v with y-mark w (`pass`).
If pushing w to a finite price on y gives zero, so does pushing v to a (shallower)
finite price on x. Depth assumptions ht, hb; we have to be able to push at all (pv, pw). -/
theorem push_zero [PaletteAPI K] (g : Place.infinite default ∈ d.S)
    (tiny : Tiny d F)
    {t : ℝ} (ht : d.width x + 2 ≤ t)
    {b : HB I} (hb : HB.natScale ^ 8 ≤ b)
    (pv : d.bill I x k ≤ price d I x t)
    (pw : d.bill I y (following l k) ≤ finitePrice d y b)
    (zero : voiceUp pw w = 0) :
    voiceUp pv v = 0 := by
  have ht' : d.width x ≤ t := by linarith
  have ht0 : 0 ≤ t := (ok.valid.warm x).le.trans ht'
  have p := Span.push (ok.paid xy dr) strong pass
    (same_move ok.rig.league.glides (dr.envoy I d.S xy) (sl.envoy xy le_rfl))
    (pv.trans (price_le ..)) pw
  rw [zero, ← voiceUp_comp pv (price_le d x t)] at p
  have seen := Span.see_eq (ready_raise ok.rig.use xy sl g ht0 hb) p Span.zero
  have up := freeze ok.rig.use ok.base ok.valid xy sl ht le_rfl (raised_rect ..) seen
  funext j
  apply tiny x t ht'
  rw [Pi.zero_apply, map_zero]
  exact congrFun up j

/-- Compare the same test in two desks, with a rise in y price (pw). If y marks
agree through the rise, x marks agree pushed to a common price a. Depth and shape
assumptions to ensure a is cold enough (`freeze`), again assuming ability to push. -/
theorem push_eq {d' : Desk K} (ok' : Station p d' M spin) (pins : d.S = d'.S)
    {v' : d'.Mark F J x k} {w' : d'.Mark F J y (following l k)}
    (pass' : d'.Match M x y l k v' w')
    {t : ℝ} (ht : d.width x + 2 ≤ t)
    {a} (ha : a ≤ price d I x t) (rect : a.2 = 0)
    (pv : d.bill I x k ≤ a) (pv' : d'.bill I x k ≤ a)
    (pw : d.bill I y (following l k) ≤ d'.bill I y (following l k))
    (eqn : voiceUp pw w = w') :
    voiceUp pv v = voiceUp pv' v' := by
  have paid := ok'.paid xy dr
  have low := Span.push (ok.paid xy dr) strong pass (.refl _) pv pw
  have high := Span.push paid strong pass' (.refl _) pv' le_rfl
  rw [eqn, pins] at low
  rw [voiceUp_refl] at high
  apply freeze ok.rig.use ok.base ok.valid xy sl ht (ha.trans (price_le ..)) rect
  refine Span.see_eq ?_ low high
  obtain ⟨_, _, _, h, f, j, e⟩ := paid
  exact ⟨_, _, _, h, f, j, e.trans pv'⟩

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
