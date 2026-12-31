module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Plan
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Engine.Stage
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.LogEnvelope
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Setup.Inked
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Cosmic
import OAI.NumberTheory.Langlands.BlochKato.TP.Motion
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Row
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry.Parse

/-! # Post-realizability assembly -/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry

open ED Join Poles Spec Pad Filter

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]

public theorem regulated {b : Piers P}
    (hm : ∀ p, b.mass p = width p)
    (hH : ∀ r, b.pin (r • Pin.H) = strip r)
    (E : Environment P V) (h : V → ℝ) :
    (E.setup b h).Regulated where
  zero a := by
    change width (b.pin (Pin.log a)) = 0
    rw [← hm, b.mass_pin, Pin.width_log]
  le a ha _ := by
    rw [← hH]
    exact b.mono_pin (log_le_height a ha)

variable [Division] [TorsionData] [AddCommGroup V]
  {s : Setup P V} {Good : (A : Type) → [Ring A] → Prop} {pin : Pin →ₗ[ℝ] P}

theorem billed (hs : s.Regulated) (hH : ∀ r, r • pin Pin.H = strip r)
    (hp : ∀ a, s.principal a = pin (Pin.log a))
    {w} (X : Cosmic (Chart.ofPoles P) w s.script) :
    Local.Billed X.B X.E pin := by
  intro i
  obtain ⟨f,hf⟩ := Setup.inked hs X i
  have he : inkFee i = Local.Bills.up pin i := by
    funext r w
    refine Prod.ext ?_ (Finsupp.ext fun q => ?_)
    · simp [inkFee_fst,hH]
    · simp [inkFee_snd]
  rw [he] at hf
  simp only [hp] at hf
  exact ⟨f,hf⟩

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P] [Module Torsion.P V]

set_option backward.isDefEq.respectTransparency.types false in
theorem stage (eng : Engine Good) (hv : s.env.Valid s.h) (up : UpgradeTask s)
    {n} (hn : 2 ≤ n) (hr : Realizable Good (fee s.h n) (s.eqnAt n)) :
    Nonempty (Stage (Chart.ofPoles P) s.script n) := by
  have hn' : 0 < n := by omega
  refine eng.stage hn' (frame P n) rfl
    (fun p => ⟨_, (unpack_le ..).mp le_rfl⟩) hr ?_ (output_motion s n)
  intro O ho
  obtain ⟨a,h⟩ := rules_at (s := s) O.valid.solves
  exact up n hn O ho h (h.rows hv hn' hn)

public theorem produce [TorsionLaws]
    (hs : s.Regulated) (hv : s.env.Valid s.h)
    (hH : ∀ r, r • pin Pin.H = strip r)
    (hp : ∀ a, s.principal a = pin (Pin.log a))
    (eng : Engine Good) (pad : Formation) (up : UpgradeTask s)
    (hr : ∀ n, 2 ≤ n → Realizable Good (fee s.h n) (s.eqnAt n))
    (w : Widths) :
    ∃ W : World (Chart.ofPoles P) w s.h, Engraved s W ∧ Local.Billed W.B W.E pin := by
  have staged : Staged (Chart.ofPoles P) s.script :=
    (eventually_ge_atTop 2).mono fun n hn => stage eng hv up hn (hr n hn)
  obtain ⟨X⟩ := pad (poles_strong P) staged w
  obtain ⟨W,e,hW⟩ := engrave s hv X
  refine ⟨W,hW,?_⟩
  rw [e]
  exact billed hs hH hp X

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Registry
