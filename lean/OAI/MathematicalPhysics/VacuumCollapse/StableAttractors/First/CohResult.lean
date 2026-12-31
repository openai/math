module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohPrelude -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTrialAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatFieldsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radiation.CovAvailable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Residual -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Focus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohCap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

-- internal

/-!
# Statistical proposition, before selection

[V] D0.3.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

attribute [local instance] Run.curr

/-- Stronger version recording the polynomial bound on number of independent noises. -/
@[expose] public def RawFew [Cut] [Run] : Prop :=
  ∀ q : ℋ (X 4 → Set Inlet), Admits (fun u => (wheel u).g) q →
    ∃ (I : ℋ Type) (_ : ∀ [Cur], Fintype I) (n : ℕ)
      (s : ℋ (X 4 → (I → ℝ) → Script)), Stat.Few N I ∧ Raw q I n s

-- begin internal

open Stat Coh

/-- Bookkeeping at one macro sequence. -/
lemma script_works [Cut] [Run] {I : ℋ Type}
    [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    {u : ℋ (X 4)} {q : ℋ (Set Inlet)} {s : ℋ (Stat.Scene (I × Bool))}
    (hs : Stat.Scene.Data q s) (he : ∀ [Cur], s.c = wheel u)
    (hp : Radiation.HasPlane s.c q s.F)
    (hc : Guard u (s.total - s.M))
    (hl : Lens s.c s.M) :
    ∀ᶠ x : ℋ (I × Bool → ℝ) in safe N (I × Bool),
      ∀ p : ℋ (↥q),
        Stat.Scene.Win s x p → Works u (s.script x) p := by
  have : ∀ [Cur], Nonempty ↥q := @hs.nonempty
  have hJ : Few N (I × Bool) := hs.card.modt
  -- Quadratic cap uses frozen parity and an additional safe condition.
  have hcap := hc.quad hJ (f := fun (p : ↥q) => s.F.A p) hs.law.Apos (by
    intro p
    obtain ⟨a, h₁, h₂, h₃⟩ := hp p
    exact ⟨a, h₁, h₂, (hl hJ a ⟨h₁, h₃⟩).1⟩)
  refine hcap.mono ?_
  intro x hx p hw
  -- Coherent mass cancellation upgrades the hard first-chaos estimate.
  obtain ⟨a, h₁, h₂, h₃⟩ := hp p
  obtain ⟨_, z, hz⟩ := hl hJ a ⟨h₁, h₃⟩
  obtain ⟨_, hm, hr⟩ := hs.mass
  have hperk := perk hs.bg hJ (hs.hs p) (hs.feed p) hm hr h₁ h₂ hz
  have hg : (fun [Cur] => s.c.g) = fun [Cur] => (wheel u).g :=
    funext fun _ => congrArg _ he
  have htail := wave_tail hw
  refine ⟨?_, hx p, ?_, hw.shadow, hw.match_a,
    htail.band_mono (by norm_num) le_rfl⟩
  · have ha := pass_residual hw hs.bg (hs.feed p) hJ (hs.hs p) hperk
    have hb := hc.linear hw.A htail
    rw [← hg] at hb ⊢
    refine (ha.add hb).congr ?_
    evt []
    simp only [Stat.Scene.script, defect, waveLin, Stat.Scene.g, he]
    abel
  · simp only [← he]
    exact hw.line

-- end internal

/-- [V] D0.3 type result, before noise selection. -/
public theorem rawFew [Cut] [Run] : RawFew := /-impl-/ by
  have hw : Ev (ContinuousOn wheel cube) := wheel_cont
  -- Choose two masses.
  obtain ⟨b, C, hC, hg⟩ := exists_guard
  obtain ⟨m, M, hM, hl⟩ := exists_lens hw (fun _ => wheel_background)
  have ht := hC.add hM
  -- Build radiation using both.
  intro q hq
  obtain ⟨I, _, _, F, hI, hF, hL⟩ := Radiation.available ht q hq
  have hj : N.Bd 3 (Nat.cast (R := ℝ) (Fintype.card (I × Bool))) := by
    simpa using hI.mul (N.const_bd (2 : ℝ))
  let s : ℋ (X 4 → Stat.Scene (I × Bool)) := fun u =>
    ⟨wheel u, F u, M u, C u + M u⟩
  -- Invoke statistical assembly.
  have hd (u : ℋ (X 4)) (hu : Ev (u ∈ cube)) : Stat.Scene.Data (q u) (s u) :=
    { bg := wheel_background hu
      zero := hq.zero _
      feed p := hq.feeds hu (Ev.all p.property)
      card := hj
      law := (hL u hu).1
      mass := ⟨_, hM.good hu, hM.rep hu⟩
      total := ⟨_, ht.good hu, ht.rep hu⟩ }
  have raw : ∃ n, Raw q (I × Bool) n (fun u => (s u).script) := by
    refine Stat.Scene.raw (s := s) hq hd ?_ hF hM ?_
    · exact hw.mono fun h => h.fst
    · intro u hu
      refine script_works (hd u hu) rfl (hL u hu).2 ?_ (hl u hu)
      simpa [s] using hg u hu
  obtain ⟨_, h⟩ := raw
  exact ⟨_, _, _, _, hj.modt, h⟩

public theorem rawStats [Cut] [Run] : RawStats := /-impl-/ by
  intro q hq
  obtain ⟨_, _, _, _, _, h⟩ := rawFew q hq
  exact ⟨_, _, _, _, h⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
