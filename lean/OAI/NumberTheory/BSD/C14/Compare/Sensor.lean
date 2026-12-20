module

public import OAI.NumberTheory.BSD.C14.Compare.Reflect
import OAI.NumberTheory.BSD.C14.Dual.Clear
import OAI.NumberTheory.BSD.C14.Dual.Strict

/-!
# Sensor readings on a loom

Here we collect four observations one can make about flags on a loom.
They pass along integral morphisms. In the next file we show how
extension by a neutral spectator likewise carries observations to
observations.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.C14.Loom

/-- An observation on a loom. -/
inductive Sensor where
  | input (B : Box) (t : ℝ)
  | start (w : ℝ)
  | tail (w d : ℝ)
  | dial (s : Spot) (t : ℝ)

@[reducible] def Sensor.pos : Sensor → RV
  | .input B _ => .slot B 0
  | .start w => .tape w
  | .tail _ d => .tape d
  | .dial s _ => s.pos

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {p r : pr} (X Y : Loom V p r)

/-- Reading. -/
def sense (f : X.Flags) : (s : Sensor) → (X.obj s.pos).DCut
  | .input B t => cut (f B) t
  | .start w => X.early f w
  | .tail w d => X.wire.tail d (X.early f w)
  | .dial s t => cut (X.reflect f s) t

/-! ## Reading transport -/

/-- A transport commutes with tape radices and slot-to-tape evaluation. -/
structure Transports
    (a : ∀ i, (Y.obj i).DCut → (X.obj i).DCut) : Prop where
  bot i : a i ⊥ = ⊥
  mono i : Monotone (a i)
  rad (q : pr) {w d} (h : d ≤ w) (U) :
    a (.tape d) ((Y.trad q h).fiber.dmap U) = (X.trad q h).fiber.dmap (a (.tape w) U)
  eval (B : Box) (w : ℝ) (U) :
    X.out (a (.slot B 0) U) w = a (.tape w) (Y.out U w)

variable {X Y} {a : ∀ i, (Y.obj i).DCut → (X.obj i).DCut}
  {f : X.Flags} {g : Y.Flags}

theorem Transports.transfer (h : Transports X Y a) :
    Wire.Transfer Y.wire X.wire (fun w => a (.tape w)) where
  bot _ := h.bot _
  mono _ := h.mono _
  pref := h.rad r
  suf := h.rad p

variable [A.Ambient] [TapeResults] (ox : X.OK) (oy : Y.OK)
include ox oy

theorem Transports.dial (h : Transports X Y a) (hf : X.GoodFlag f) (hg : Y.GoodFlag g)
    (pass : ∀ c w, a (.tape w) (Y.early (Y.raise g c) w) ≤ X.early (X.raise f c) w)
    (s : Spot) (t : ℝ) :
    a s.pos (cut (Y.reflect g s) t) ≤ cut (X.reflect f s) t := by
  let c := max (X.padding f) (Y.padding g)
  have lf : 0 ≤ X.raise f c :=
    fun B => (hf.padded ox B).trans (monotone_shift _ (le_max_left ..))
  have lg : 0 ≤ Y.raise g c :=
    fun B => (hg.padded oy B).trans (monotone_shift _ (le_max_right ..))
  rw [hf.reflect_eq ox lf, hg.reflect_eq oy lg, cut_shift, cut_shift]
  cases s with
  | tape d hd =>
    rw [(hf.raise c).cut_reflectPos_tape ox lf, (hg.raise c).cut_reflectPos_tape oy lg]
    exact h.transfer.pulse_le (pass c) _ _
  | slot B =>
    rw [(hf.raise c).cut_reflectPos_slot ox lf, (hg.raise c).cut_reflectPos_slot oy lg]
    refine h.transfer.level_le (A := Y.antenna B) (B := X.antenna B)
      (a (.slot B 0)) ?_ (pass c) _
    intro w U
    rw [antenna_dmap, antenna_dmap]
    exact (h.eval B w U).le

/-! ## Reading along an integral morphism -/

variable (j : X.toBDiag ⟶ᴰ Y.toBDiag)

omit [A.Ambient] [TapeResults] in
private theorem read_dmap (B : Box) (w : ℝ) (U) :
    X.read B w ((j.slot B 0).fiber.dmap U) = (j.slot B w).fiber.dmap (Y.read B w U) :=
  ox.read_hom_dmap oy (j.slotRad B) U w

omit [A.Ambient] [TapeResults] in
private theorem transports_dmap : Transports X Y (fun i => (j.app i).fiber.dmap) where
  bot _ := Hom.dmap_bot _
  mono _ := Hom.dmap_mono _
  rad q _ _ h U := by
    change (j.tape _).fiber.dmap _ = _
    rw [← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, ← j.natural_trad,
      AC.Bundle.Hom.comp_fiber, Hom.comp_dmap]
  eval B w U := by
    change X.out ((j.slot B 0).fiber.dmap U) w = _
    rw [out, out, read_dmap ox oy, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber,
      j.natural_eval, AC.Bundle.Hom.comp_fiber, Hom.comp_dmap]

open OrderDual

omit ox oy [A.Ambient] [TapeResults] in
private lemma spec_dcomap {B D : A.Bundle} (v : A.Place) (t : ℝ) (i : B ⟶ᵦ D)
    {H : B.DCut} (h : B.DClear H) (hD : D.Neutral) :
    toDual (v.spec t D (ofDual (i.fiber.dcomap H))) =
      (i.red v t).dcomap (toDual (v.spec t B (ofDual H))) := by
  apply (v.dwrapR t D).injective
  exact v.dclear_dspec_dcomap t i h hD

/-- Pulling back a solution gives a solution. -/
private lemma recv_dcomap
    (pass : ∀ B s, (j.slot B 0).fiber.dmap (cut (g B) s) ≤ cut (f B) s)
    {w : ℝ} {H : (X.tape w).DCut} (h : X.Receives f w H) :
    Y.Receives g w ((j.tape w).fiber.dcomap H) := by
  have hn := (oy.early_clear g w).neutral
  refine ⟨h.clear.dcomap (j.tape w) hn, ?_⟩
  intro B s t hs ht
  let v := V.place p
  rw [spec_dcomap _ _ _ h.clear hn, ← Hom.dmap_le_iff_le_dcomap, ← Hom.comp_dmap,
    ← AC.Bundle.Hom.red_sq _ _ (j.natural_eval B w), Hom.comp_dmap]
  refine le_trans (Hom.dmap_mono _ (le_inf ?_ ?_)) (h.recv B hs ht)
  · refine le_trans (Hom.dmap_mono _ inf_le_left) ?_
    have hr :
        (j.slot B w).fiber.dmap (Y.read B w (cut (g B) s)) ≤ X.read B w (cut (f B) s) := by
      rw [← read_dmap ox oy]
      exact X.read_mono _ _ (pass B s)
    exact v.dmap_dspec_le t (j.slot B w) hr
  · rw [← Hom.dmap_eq_bot, ← Hom.comp_dmap,
      AC.Bundle.Hom.red_sq _ _ (j.natural_srad B p _), Hom.comp_dmap,
      (Hom.dmap_eq_bot _ _).mpr inf_le_right, Hom.dmap_bot]

theorem dmap_early
    (pass : ∀ B s, (j.slot B 0).fiber.dmap (cut (g B) s) ≤ cut (f B) s)
    (w : ℝ) :
    (j.tape w).fiber.dmap (Y.early g w) ≤ X.early f w :=
  Hom.dmap_le_iff_le_dcomap.mpr
    (recv_dcomap ox oy j pass (ox.early_receives f w)).minimal

variable (hf : X.GoodFlag f) (hg : Y.GoodFlag g)
include hf hg

theorem dmap_sense
    (pass : ∀ B t, (j.slot B 0).fiber.dmap (cut (g B) t) ≤ cut (f B) t)
    (s : Sensor) :
    (j.app s.pos).fiber.dmap (Y.sense g s) ≤ X.sense f s := by
  have e := dmap_early ox oy j pass
  have h := transports_dmap ox oy j
  cases s with
  | input B t => exact pass B t
  | start w => exact e w
  | tail w d => exact (h.transfer.tail_le _ d).trans (X.wire.tail_mono d (e w))
  | dial u t =>
    refine h.dial ox oy hf hg (fun c => dmap_early ox oy j ?_) u t
    intro B t
    rw [raise_eq, raise_eq, cut_shift, cut_shift]
    exact pass B _

theorem iso_sense (i : X.toBDiag ≅ᴰ Y.toBDiag)
    (pass : ∀ B t, (i.slot B 0).fiber.hom.dmap (cut (g B) t) = cut (f B) t)
    (s : Sensor) :
    (i.app s.pos).fiber.hom.dmap (Y.sense g s) = X.sense f s := by
  refine le_antisymm (dmap_sense ox oy i.hom hf hg (fun B t => (pass B t).le) s) ?_
  rw [← (i.app s.pos).fiber.dmap_dcomap (X.sense f s)]
  apply Hom.dmap_mono
  rw [(i.app s.pos).fiber.dcomap_eq]
  refine dmap_sense oy ox i.symm.hom hg hf ?_ s
  intro B t
  rw [← pass]
  change (i.slot B 0).fiber.symm.hom.dmap _ ≤ _
  rw [← Iso.dcomap_eq, Iso.dcomap_dmap]

end OAI.NumberTheory.BSD.C14.Loom
