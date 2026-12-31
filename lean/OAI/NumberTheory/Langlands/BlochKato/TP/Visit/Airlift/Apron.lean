module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Runway

/-! Prepare peel fee for return to prefixes. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Studio Gait Filter
open scoped NNReal _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {J : Type}
  {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (S : Finset (Place ℚ))
variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype J] (rad : Echo.Radar K J)

open scoped Echo.Low
open Scale

variable {B T S rad}

lemma Trip.gate {t : Trip K} (vld : t.Valid D.b)
    {L} (flight : Peel.Flight D dye rad.R L (t.budget B) t.C J)
    {n e} (tick : Peel.Tickets rad n t.h L t.μ e) :
    t.Gate B T rad e n := by
  intro gx gy wet
  have : NeZero (dg n) := ⟨(dg_pos n).ne'⟩
  filter_upwards [wet] with σ w z hz
  have f := flight hz w rfl tick vld.nonneg
  unfold levy peeled
  rw [←vld.match_b, ← mul_assoc, ← mul_div_assoc]
  exact f

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

theorem from_apron
    (sky : Skies B T S)
    (U : Zoom T.target)
    (rain : ∀ {d : Desk K}, d.Plays D S → d.Rain B T U batch rad)
    (bits : ∀ μ, 0 < μ → μ ≤ 1 → Peel.Bits rad μ)
    (reads : ∀ {e : Seam K}, Postcard e → ∀ᶠ n in atTop, rad.Reads n e (rad.comb n e))
    (peel : ∀ {L : ℕ} {a : ℝ}, 2 ≤ L → 1 ≤ a →
      ∃ C : ℕ, 2 ≤ C ∧ Peel.Flight D dye rad.R L a C J) :
    Flightpath B T S rad := by
  suffices Clearance B T S rad sky U from this.fly
  intro a μ ha hm m1
  obtain ⟨L,L2,tickets⟩ := bits μ hm m1
  have b1 : 1 ≤ boost B.loudness a :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast loud B)) (by linarith)
  obtain ⟨C,_,peel⟩ := peel L2 b1
  refine ⟨C,?_⟩
  rintro t rfl rfl rfl A w
  obtain ⟨e,post,ticks⟩ := tickets t.h w.vld.pos
  refine w.clear sky (rain w.plays) post ?_
  filter_upwards [ticks,reads post] with n tick ok
  exact Trip.gate w.vld peel (tick ok)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
