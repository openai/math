module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.Locks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge

import OAI.NumberTheory.Langlands.BlochKato.TP.Inference
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Kit
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.BacklashClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaClosure

/-!
# Closure: analytical recovery
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.X

open Gait Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [ContactMarginal K] [PrimeDistribution K]
  {R : Rates K} [R.Valid]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
  {rot : Rotor K p J} {d : Desk K}

theorem recovery (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (pl : d.Plays D S) (B : Braid D dye) (T : TanShift D.E) :
    Recovery (d.orchestra B T (rot.radar R S)) := by
  exact infer_recovery (kit ch sa pl B T pw) Concerto.apiCall Concerto.backlashAPI

theorem locks (pw : Powered R) (ch : Charged R W ℓ S) (sa : Sailing rot ℓ)
    (pl : d.Plays D S) (B : Braid D dye) (T : TanShift D.E) :
    Locks (d.orchestra B T (rot.radar R S)) d.width := by
  have q := kit ch sa pl B T pw
  refine ⟨infer_catch q Concerto.apiCall Concerto.backlashAPI,infer_anchor q Concerto.apiCall ?_⟩
  intro t _
  obtain ⟨U⟩ := pw.zoom T.target
  obtain ⟨bat⟩ := pw.battery (A := W.aura (T.zoom U)) ⟨ch.fixture,ch.ok⟩ ch.face ch.taxed
    Concerto.theater
  have g := (mighty ch sa pl B T U bat).toFlowing
  have ay := ((gait R).journey ch sa pl B T U bat).assay
  refine ⟨_,_,g,?_⟩
  intro x y ne l _ mass k f a h
  exact ay.predict_mass ne ((Orchestra.drive_iff _ d).mp f).2 mass h (g.zero f)
