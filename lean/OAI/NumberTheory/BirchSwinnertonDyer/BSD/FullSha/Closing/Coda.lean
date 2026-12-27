module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Loaded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Inscription
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Closing.Load
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ChargeSignal

/-!
# The coda

Ending the obstruction argument, on the hypothesis of RAM, Terminal
and GeoAS outputs at the stage in question.

-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H Obs _root_.CategoryTheory CategoryTheory MonoidalCategory SharedCat Geo Terminal Filter

namespace Closing

variable {A : Arith} [Shifts A] {k : Knob} {s : Stage k}
variable (T : Tape A) [T.Base] (D : BitDeck A)
variable {p : Nat.Primes} {K₀ : Level}

section
variable {K K' : Level} {h : K₀ ≤ K} {h' : K ≤ K'}
variable {Γ : Type} [AddCommGroup Γ] [BitSpace Γ]
  {q : Pins K p → (Fin s.m → ℤ) →+ Γ}
  {e : Fin s.m → ℤ}
variable (S : Script s p h h' q e)
variable (m : Mask (D.mark (T.obj 1) (Cassette s Γ)) (D.obj (S.d.Y × ZMod s.r))
  (Cassette s Γ) S.game)
variable (gates : m.gate = D.shift (T.obj 1) (ZMod s.r))
  (broadcast : Broadcast D (T.obj 1) S.d.tick m.W)
  (short : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P)

include short broadcast gates

omit [T.Base] in
private lemma absorbs :
    Absorbs (Q := fun v => D.label (T.obj 1) (q v) e) S m := by
  intro v g
  rw [gates]
  exact broadcast.absorb_label short _ _ _

/-- A Script with mask and marker collision is impossible,
at a stage with all three main tools available. -/
private theorem coda_mask (collide : Collide s (Region.pins A K p)
    (fun v => D.label (T.obj 1) (q v) e) (fun v => D.label (T.obj 1) (q v) 0))
    (geo : Geo.Ready A s) (ram : s.BandReady K₀ T) (final : Sound K₀ T D s)
    (hL : 4 ≤ s.L) (unram : K.Unram p)
    (hl : s.P ≤ Real.log p) (hu : Real.log p ≤ 2*s.P) :
    False := by
  have hV : mass (D.mark (T.obj 1) (Cassette s Γ)) = 1 := by simp
  have hN := D.mass_obj (S.d.Y × ZMod s.r)
  obtain ⟨F⟩ := geo S.plan m hV hN
  refine final K h p unram hl hu _ (S.drum.events A) rfl Γ q e collide
    S.d.Y S.d.tick _ broadcast S.target S.slope F.M F.massM ?_
  let Q := fun v => D.label (T.obj 1) (q v) e
  have ink : s.InkOK Q :=
    ⟨fun _ => (D.clear_label _ _ _).rational,
      fun _ => D.label_lower _ _ _, fun _ => D.label_upper _ _ _⟩
  have fixes (f v) : (m.gate f).Fixes (Q v) := by
    rw [gates]
    exact D.shift_fixes_label _ _ _ _ _
  obtain ⟨loaded⟩ := can_load S m F ink fixes hV hN hL
    (absorbs T D S m gates broadcast short) unram broadcast.cost
  rw [← gates]
  exact ram loaded

end

private lemma volume (I : Inscription s p K₀) :
    s.vol^2 * Real.log (Nat.card I.Γ) ≤ (k.u : ℝ)^11 := by
  refine (mul_le_mul_of_nonneg_left I.short (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, s.vol_sq_mul_log_P]
  ring

/-- At sufficiently advanced stages, the three main tools preclude
inscriptions. -/
theorem coda [TensorSlope A] (K₀ : Level) (k : Knob) :
    ∀ᶠ s in k.life, Geo.Ready A s → s.BandReady K₀ T → Sound K₀ T D s →
      ∀ p : Nat.Primes, s.P ≤ Real.log p → Real.log p ≤ 2*s.P →
        IsEmpty (Inscription s p K₀) := by
  filter_upwards [k.tendsto_L.eventually (eventually_ge_atTop 4),
    Tags.exists_collide k ((k.u : ℝ)^11), Dial.signal k]
    with s hL tags signal geo ram final p hl hu
  constructor
  intro I
  have one : mass (T.obj 1) = 1 := by simp
  obtain ⟨e,he₁,he₂,hit⟩ := tags A D _ one _ _
    (Region.sum_weight_pins A I.K p) I.Γ (volume I) I.q
  obtain ⟨c,-,hc,K',h',⟨S⟩⟩ := I.script e he₁ he₂
  obtain ⟨m,broadcast,gates⟩ := signal A D _ one S.d _ S.game S.bins
    (funext S.bin) (Cassette s I.Γ)
  have coll := hit c (by rw [← s.cast_base]; exact_mod_cast hc)
  exact coda_mask T D S m gates broadcast I.short coll geo ram final hL I.unram hl hu

end Closing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
