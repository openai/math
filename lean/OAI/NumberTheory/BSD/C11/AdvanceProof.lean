module

public import OAI.NumberTheory.BSD.C11.Advance
public import OAI.NumberTheory.BSD.C11.B.Starter.Spec
public import OAI.NumberTheory.BSD.C11.E.Harvest.Collect
public import OAI.NumberTheory.BSD.C11.A.Twin.Finish
public import OAI.NumberTheory.BSD.C11.FoliosAssembly
public import OAI.NumberTheory.BSD.C11.H.Final.Ship
import OAI.NumberTheory.BSD.Central.UltraSplit.Shop

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

/-! Propagate realization and compatibility properties as a pair,
during the part of the proof involving repeated word grouping. -/

section
variable {G : PhaseGroup} {D : Deck G} {I : Type}

private def realStore (s : D.Shop I) (β : Set.Ioc (0 : ℝ) 1) : Store s.M where
  has S := S.toScript.Spect ∧ Twins.Available s β S

private theorem realStore_issued [Word.Coherence]
    (s : D.Shop I) (β : Set.Ioc (0 : ℝ) 1) : (realStore s β).Issued β := by
  rintro X ι _ _ S h ⟨spect, av⟩ w
  exact ⟨spect.group h.warps.toCovariant w, av.group h w⟩

end

/-! Second half: take rank limit and produce realization. -/

open RawW RawW.Print
variable [_root_.OAI.NumberTheory.BSD.Deck.ShopSumBuild]
  [_root_.OAI.NumberTheory.BSD.C11.RawW.Produce] [_root_.OAI.NumberTheory.BSD.C11.TwinFinish]
  [_root_.OAI.NumberTheory.BSD.C11.Word.Coherence]
  [_root_.OAI.NumberTheory.BSD.C11.RawW.Print.Interpolation]
  [_root_.OAI.NumberTheory.BSD.C11.RawW.Print.MatchedLift]
  [_root_.OAI.NumberTheory.BSD.C11.PureResolution] [_root_.OAI.NumberTheory.BSD.C11.SlopeLaw]
  [_root_.OAI.NumberTheory.BSD.C11.G.SurfaceMoment] [_root_.OAI.NumberTheory.BSD.C11.Ship]

private theorem of_raw {a : ℕ} {G : PhaseGroup} {D : Deck G}
    (s : D.Story)
    (pad : CanPad s)
    (sp : s.old.UltraSplit (Rot a))
    {I : ℕ → Type} (stage : ∀ n, D.Shop (I n))
    (flash : ∀ n, (stage n).Flashback s)
    {β : Set.Ioc (0 : ℝ) 1}
    {R : RawW (fun n => (stage n).M)} (h : R.Good a β)
    (mem : ∀ n, (realStore (stage n) β).has (R.P n).S)
    {g : R.Garden} (hg : g.Good (fun n => (stage n).kM)) :
    ∃ (J : Type) (e : D.Screen J), Nonempty (C12.Recover.Realization e a) := by
  -- Flatten outer screens, transporting neutral categories
  obtain ⟨u, ⟨flash'⟩⟩ := Deck.ShopSumBuild.build wFilter stage s flash
  -- Take W with both centered and uncentered degrees
  obtain ⟨p, hp⟩ := Produce.exists_print u.ultra_PM h
  -- Obtain gauge-compatible scored families by interpolation,
  -- event matching and moment analysis
  obtain ⟨F, good, bright⟩ := exists_folios hp hg (k := u.shop.kM) u.linear_PM
  -- Realizations at W and the exact tensor rule
  obtain ⟨⟨T, twin⟩, warp⟩ := TwinFinish.finish stage u
    (fun n => ⟨s, pad, ⟨flash n⟩⟩) (fun n => (mem n).2) hp
  -- Exact spectator compatibility
  have spect := hp.ctr_spect (fun n => (h.stage n).initial_spect (mem n).1) warp
  -- Recover the full frame in dimension 4a and realize
  have ha : 0 < a := by exact_mod_cast h.pos
  exact ⟨_, u.shop.toScreen, Ship.ship (E := u.shop) ha (sp.mapsSplit flash')
    hp.pale.vol warp spect twin good bright⟩

/-! Full chain -/

public theorem advance [Start] [E.Collect] : Advance where
  step a ha {_ _} s h sep pad sp := by
    have h1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt ha
    let β : Set.Ioc (0 : ℝ) 1 := ⟨(a : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ h1⟩
    -- From variation, obtain the initial series with the realization properties
    obtain ⟨I, stage, S, good, hh⟩ := Start.obtain s a ha sep h β rfl
    -- Harvest calibrated planes and initial interpolation families
    obtain ⟨f, _, R, hR, mem, g, hg⟩ := E.Collect.get (F := fun n => realStore (stage n) β)
      good (fun n => (hh n).2) (fun n => realStore_issued _ _)
    exact of_raw s pad sp (fun n => stage (f n)) (fun n => (hh (f n)).1.some) hR mem hg

end OAI.NumberTheory.BSD.C11
