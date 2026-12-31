module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY.Statement
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Streamer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Craft
public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.QuaternionicBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY.Marks
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX.Lower
import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.Frequency

/-!
# Rank via MX

Baseline lower bound on sites responding to our marker request, via
the Streamer technology: independent columns, from a unit-rank wire.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY

open FundamentalCurve

set_option autoImplicit false

open Studio Gait Scale _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top Fanfare Launch
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] {R : Rates K}

private theorem high {d : Type} [Fintype d] {χ : Chime K d}
    (play : MX.Streamer R) (pw : Powered R)
    (C : Craft R χ) (T : TanShift C.D.E) (site : Site R C.B T)
    (U : UDual K) (sound : (realify 2 U.ρ).Sound)
    (m : ℕ) (order : Wave.freq U {0} = m)
    (duet : Duet (modeI _) χ (realify 2 U.ρ).U (2 * m)) :
    High R C.B T U := by
  have act : Action (full U) := by
    rw [show full U = _ from (funext (realify_U 2 U.ρ)).symm]
    exact action_of_sound sound
  refine ⟨act, ?_⟩
  intro S permit A card wide
  obtain ⟨ℓ, level, paid⟩ := act.lift permit
  have sail : Sailing (realify 2 U.ρ) ℓ := ⟨sound, level⟩
  have charged : Charged R C.W ℓ S := ⟨C.fixture, C.ok, C.face, paid⟩
  obtain ⟨y, hy, _⟩ := duet
  have wire := site.2.1
  obtain ⟨z, bz, hz⟩ := wire.spare.exists_notMem_finset A
  let := Epoch.standard
  obtain ⟨Ω⟩ := pw.zoom T.target
  have size : (Fintype.card (Fin (2 * m) × Bool) : ℝ≥0∞) = 4 * m := by
    simp
    ring
  rw [order, ← size]
  exact play.lower pw charged sail rfl C.B T (Finset.card_pos.mp (by omega)) wide
    ⟨z, hz, bz⟩ (C.D.baseline_plays (window_of_paid paid)).toValid permit.1
    χ C.S y hy Ω (MX.scalar_rank wire)

theorem claim {H : HilbRep (TimeGroup K)} [Wave.Realizes H]
    (still : HasStill H) (Q : QuatStr H)
    (hq : ∀ z x, Q.J (H.ρ z x) = H.ρ z (Q.J x))
    (play : MX.Streamer R) (pw : Powered R)
    (shift : ∀ E, Nonempty (TanShift E))
    (response : ∀ {d : Type} [Fintype d] (χ : Chime K d) (q : LieQuotient K),
      χ.Born H q.proj → χ.Spare → ∃ C : Craft R χ, ∀ T, Site R C.B T) :
    Claim K := by
  obtain ⟨_, nz⟩ := still.center
  refine ⟨⟨_, pos_iff_ne_zero.mpr nz⟩, R, ?_⟩
  intro ι _ U
  obtain ⟨_, _, χ, q, born, spare, h⟩ := markers still Q hq U
  obtain ⟨C, site⟩ := response χ q born spare
  refine ⟨_, _, _, shift _, fun T => ⟨site T, fun i => ?_⟩⟩
  obtain ⟨sound, m, order, duet⟩ := h i
  exact high play pw C T (site T) _ sound m order duet

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY
