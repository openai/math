module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Interpolate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Combinators

/-!
# Cost of each node summand

Including launch/land and every intermediate site. At its node scores.
The scalar pulse grade enters explicitly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

namespace Snapshot

variable {c : LocalScene p N} {B J L' : Type} {τ : J → ℝ} [Finite L] [Finite L'] [Fintype J]

open Salon Mosaic

/-- A uniform overhead bound. -/
def Toll (c : LocalScene p N) (B : Type) (τ : J → ℝ) (s t rent C : ℝ) : Prop :=
  ∀ {L : Type} [Finite L] {x : Snapshot c B τ L}, x.WF →
  ∀ {P : Spool p c.s} {m n : ℕ} {b : P.J → B}, P.Works c.frame rent m →
  ∀ (F : ∀ j, x.Forecast j P b n)
    (pulse : P.J → Post c.s (QpBar p)) (d : P.J) (v : ℝ),
    Post.Sound c.frame (pulse d) v →
    let g := summand F pulse s t (b d) d
    Valid c.budget _ _ _ g ∧
    (x.cash * c.reader.read _ _ _ g).price ≤ (x.fund (b d)).price + ↑(C - v)

lemma acquire [Mosaic.API] [Nontrivial N]
    (c : LocalScene p N) (B : Type) (rent : ℝ) {s t : ℝ} (h : s < t)
    (hτ : ∀ j, τ j ∈ Set.Ioo s t) :
    ∃ C : ℝ, Toll c B τ s t rent C := by
  obtain ⟨C,hC⟩ := API.replace c h rent J
  refine ⟨C + 2*rent, ?_⟩
  intro L _ x hx P m n b hp F pulse d v hv
  obtain ⟨ok,hg⟩ := hC _ (hx.good (b d)) _ x.cap (x.stamp (b d)) (hx.legal _)
    (fun j => (F j).ok hp (hτ j) d) _ _ _ _ ((hp.encode d).mul hv) (hp.decode d)
  have cmp := Probe.price_mono (mul_le_mul_right hg x.cash)
  rw [Probe.mul_shift, Probe.price_shift,
    show C - (-rent + v) - -rent = C + 2*rent - v by ring] at cmp
  exact ⟨ok,cmp⟩

end Snapshot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
