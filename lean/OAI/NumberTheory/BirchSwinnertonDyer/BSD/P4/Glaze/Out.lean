module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Maritime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoomCompass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze.Deep.Gale

/-!
# Tying a Betti mark in the exit complex
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze

open _root_.CategoryTheory CategoryTheory Limits SharedCat Landing Basin Strict Strict.Exit Reflex
open Log

variable {B : Basin} {Y : Primary} {p : Nat.Primes} {s : Soundings}
  {S Ω : Finset Nat.Primes} {r : Filling.Radius p} {d : ℤ → ℝ}
  {H : B.Harbor Y s S Ω r d} {g : B.Gravel}
  (M : Maritime H g)

local notation "π" => Soundings.Drift.press (H.drift g)
local notation "D" => M.bench.mooring
local notation "E" => Exit.K π D
local notation "T" => Torch B.toContext p
local notation:max "♭₀" => Frac.functor (some p.val)
local notation:max "𝒬" => Frac.obj (some p.val)

open Soundings Filling Local Rec Splice Filter

lemma aboard (m : Marking Y) :
    ∃ t : B.Touch m, B.Flush s S t ∧
      ∃ a : 𝒬 T ⟶ 𝒬 ((E).homology 1),
        (∀ e, Tied π D (B.archLift H.sup_guard H.hp H.sup_entry m e) a) ∧
        Seal.Mark ♭₀ D (loc π) (arch π) (B.bleu p t) 0 a := by
  obtain ⟨s', le, h⟩ := ((eventually_ge_atTop s).and
    (deepen B H.guard H.subset H.entry m)).exists
  obtain ⟨t, ht⟩ := B.exists_flush s' S m
  refine ⟨t, flush_mono B le ht, ?_⟩
  obtain ⟨ki, kp⟩ := B.aligned_desig m.designated
  let l := g.natural p m.ι ki
  let ses := h.base.ses h.extension h.unit l (g.natural p m.π kp) m.designated
    (B.azimuthMap_ses p m.designated) H.sup_guard H.hp
  let f := h.fits H.sup_guard H.hp t H.subset
    (B.whorl_d H.sup_guard H.hp m h.extension.entry)
    (g.launch_zero p h.extension) ht l
  let back := slide h.base H.head le (g.compass p Y) H.sup_guard H.hp
  let U := zone (B.enter H.sup_guard h.unit.entry) p
  have mono : Mono U.plumb.arch :=
    inferInstanceAs (Mono ((air _).map U.arch))
  obtain ⟨a, ha, mark⟩ := Wedge.anchor ♭₀ (H.fitsDock M.rain M.bench)
    (Harbor.zeta_iso M.bench) ses mono back rfl rfl f
  refine ⟨a, fun e => ?_, mark⟩
  exact ⟨_, _, ses.flag.D, show Mono (U.plumb.arch.f 0) from inferInstance, ha⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
