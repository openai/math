module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintChorus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fresco

/-!
# Glint on a wheel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Digit BLine Measurements PosModel Stone MeasureTheory Real Filter
open scoped Topology

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {D : ALab finiteKit} {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

namespace Glint

open Epoch Cuts Template VerticalSystem
variable {N : Type} [Nontrivial N] [VerticalSystem]

variable (r : Epoch p N)
variable {I : Type} [Finite I] (B : Belt I) (f : Wheel) (t : I → ℝ)
variable (rs : List (SensorRow D S V))

def showAt (v : ℕ → Gr) :=
  belt B (f.page D.lab) (fun i => f.spin D.lab (clip rs (t i) r v))

lemma pick (v : ℕ → Gr) (s) :
    showAt r B f t rs v s = showAt r B f t rs (fun _ => v s) s := by
  simp -implicitDefEqProofs only [showAt, belt_eq, Wheel.spin_eq, clip]

lemma stillShow [TestAPI] (h : V ⊆ S.region) {z} (hz : pt z ∈ V) :
    ∀ᶠ y in 𝓝 z, showAt r B f t rs (fun _ => y) = showAt r B f t rs (fun _ => z) := by
  have k i : ∀ᶠ y in 𝓝 z, clip rs (t i) r (fun _ => y) = clip rs (t i) r (fun _ => z) :=
    (still rs (t i) h hz).mono fun _ h => funext fun _ => h _ _
  filter_upwards [eventually_all.mpr k] with y hy
  simp only [showAt,hy]

local notation "ph" => physical (p:ℕ) D

variable [PPower p D] [PeriodAPI] [PacketAPI]

lemma band [Literal.Helpers] [ObserveAPI] (h : V ⊆ S.region)
    {m} (hc : ∀ z, (ph).cost (signal rs z) = m)
    (s) {R} (k : Compatible (r.c s) R) :
    Band R S V (fun z => showAt r B f t rs (fun _ => z) s) := by
  unfold showAt belt

  refine Band.pull ?_ k.law _
  apply bandCrowd k.law
  intro i
  apply bandCrowd k.law
  intro _
  refine Band.pull ?_ k.law _
  apply bandCrowd k.law
  intro _
  change Band R S V (stamp rs _ (r.c s) r.ap)
  have q z := paid rs (t i) (c := r.c s) r.ap z
  exact ⟨stamp_info _ _ h k _,fun z => (q z).clear,fun z => by rw [(q z).price,(q _).price,hc,hc]⟩

lemma bright {d} (h : ∀ z, (ph).dSq (signal rs z) (ph).std = d) :
    ∃ e, ∀ v,
      r.Tame norming (showAt r B f t rs v) ∧
      r.Curve norming (showAt r B f t rs v) r.blank e ∧
      r.Curve norming r.blank (showAt r B f t rs v) e := by
  have b : belt B _ (fun _ => f.spin D.lab r.blank) = r.blank := by
    simpa only [blank_eq, Wheel.spin_heat,oven_zero, Pi.zero_apply] using r.belt_heat B (f.page D.lab) 0
  refine ⟨∑ᶠ i, (B.spool i).rate * (f.size * (exp (t i) ^ 2 * d)), fun v => ?_⟩
  rw [← b]
  have k i := gleam rs (t i) r h v
  exact ⟨Tame.belt _ _ (fun i => f.tame _ (k i).2.2),
    Curve.belt _ _ (fun i => f.curve _ (k i).1),
    Curve.belt _ _ (fun i => f.curve _ (k i).2.1)⟩

end Glint
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
