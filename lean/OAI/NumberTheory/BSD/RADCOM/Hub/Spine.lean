module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Construction
public import OAI.NumberTheory.BSD.RADCOM.C06.Stage
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Stage
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Spine
public import OAI.NumberTheory.BSD.RADCOM.C09.Spine
public import OAI.NumberTheory.BSD.RADCOM.C10.Spine
public import OAI.NumberTheory.BSD.RADCOM.C11.Stage
public import OAI.NumberTheory.BSD.RADCOM.C12.Stage
public import OAI.NumberTheory.BSD.RADCOM.C13.Stage
public import OAI.NumberTheory.BSD.RADCOM.C15.Stage

public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Push
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Pads
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Service

import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DiagHere
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Scaled
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Transform

namespace OAI.NumberTheory.BSD.RADCOM.Spine

open Sheet Diag

/-! ### Some side conditions -/

theorem perm [PermService] (W : Coh) [W.Coords] (sep : ∃ d, Sep.CatSep d W.N) :
    HasPerm W.N := by
  let := W.N.restrictLinear ℚ KB
  obtain ⟨_, h⟩ := sep
  exact PermService.hasPerm h

theorem saturated [UPTheory] [Coh.IsoSatService.{1}]
    {ι : Type 1} {U : Ultrafilter ι} {V D : Coh} [V.Here] [D.Here]
    (N : Joint U V D) [N.Here] (good : IsGoodUl U) :
    D.IsoSat D.place :=
  Coh.IsoSatService.sat N good D.place fun r => ⟨_, N.place r⟩

theorem scalars [UPTheory]
    {ι : Type 1} {U : Ultrafilter ι} {V D : Coh} [V.Coords] [D.Coords]
    (N : Joint U V D) [N.Linear KB] (free : FreeUl U) :
    Nonempty (D.Linear ℂ) := by
  obtain ⟨rep⟩ := ScalarReps.exists_complex (U := U) (k := KB) FreeUl.exists_tendsto
  obtain ⟨s, _⟩ := N.exists_extension rep
  exact ⟨s⟩

/-- The W→V extension with coordinates. -/
theorem inner [UPTheory] [Coh.CoordTheory]
    [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    (W : Coh) [W.Coords] :
    ∃ (Uj : Ultrafilter ℕ), FreeUl Uj ∧
    ∃ (V : Coh) (_ : V.Coords) (J : Joint Uj W V),
      Shifted J ∧ ∃ δ : J.Const, δ.Coords := by
  let Uj : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have jf : FreeUl Uj := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨V, core, J⟩ := Coh.Limit.Theory.exists_limit Uj (fun _ => W)
  obtain ⟨J⟩ := J
  obtain ⟨h, hh⟩ := J.exists_here
  let := h.here
  have jh : J.Here := hh
  have js : Shifted J := ⟨(J.place none).toLines⟩
  let δ := J.const
  obtain ⟨c, dc⟩ := Coh.CoordTheory.push_more δ.toStrong
  exact ⟨Uj, jf, V, c.coords, J, js, δ, dc⟩

/-! ### Variation and Gram families (stages C10 and C11) -/

theorem calibrate [UPTheory] [C10.Spine] [C11.Stage]
    {W V : Coh} [W.Coords] [V.Coords] [W.Scaled]
    {Uj : Ultrafilter ℕ} [FreeUl Uj]
    {J : Joint Uj W V} [Shifted J] (δ : J.Const) [δ.Coords]
    {a : ℕ} (ha : 0 < a) {G : QGroup} (hG : G.Full) (hp : HasPerm W.N)
    {Φ : CoreAction W G} [Φ.Optimal] (pad : Φ.PadSupply)
    (room : ∃ r : C10.Room W G a, r.Φ = Φ ∧ r.Good) :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D₀ : Coh) (_ : D₀.Here) (_ : D₀.Linear KB),
    ∃ L : Joint U V D₀, Shifted L ∧ L.Linear KB ∧
    ∃ (R : Rig δ.toStrong L Φ) (c : C12.CalBase D₀ a (Fin (4*a)) (ZSeq G ι)),
      c.Valid R := by
  obtain ⟨r, rfl, _⟩ := room
  obtain ⟨_, _, _, _, _, _, _, _, _, rig, β, A, hb, hA, guard⟩ :=
    C10.Spine.realize hp δ hG r
  exact C11.Stage.realize hG pad δ rig ha hb hA guard

/-! ### Spine -/

set_option maxHeartbeats 1000000 in
public theorem lowerShort
    [UPTheory] [EvalTheory]
    -- stages
    [Tower.Existence] [C04.Construction] [C06.Stage] [C07.Stage]
    [C09.Spine] [C10.Spine] [C11.Stage]
    [C12.Installer] [C12.Stage] [C13.Stage] [C15.Stage]
    -- additional inputs
    [PermService] [RestrictionTheory]
    [Coh.CoordTheory] [Coh.Limit.Theory.{0}] [Coh.Limit.DiagTheory.{0}]
    [PhaseRF.PushThm] [BookData.Keep] [Coh.IsoSatService.{1}]
    [Split.Spine.{1}] [C08.OptimizerTheory] [C08.PadTheory]
    [C08.Persistence] [C08.PhasePriceTheory] :
    LowerShort := by
  classical
  intro E a ha hord
  obtain ⟨T, rfl, _, _, ⟨_⟩⟩ := Tower.exists_tower E

  -- One system for both colors.
  let s : Finset Curve := {T.E, Curve.aux}
  have mem (h : Color) : h.curve T.E ∈ s := by cases h <;> simp [s]
  obtain ⟨P, W, _, _, _, _, _, _, _, book, sep, packet⟩ :=
    C04.Construction.simultaneous s ⟨_, mem .E⟩
  obtain ⟨⟨Y, hY, tag⟩, K, hK, supply⟩ :=
    C06.Stage.build T W P sep (fun h => packet _ (mem h))

  -- Phases with common rotation.
  have primes := fun h => (packet _ (mem h)).1
  have input : C07.Input P Y K := ⟨primes, hY, tag, hK, supply⟩
  obtain ⟨G, R, _, hG, haar, trc, ready, _, primed⟩ := C07.Stage.build input

  -- Energy, volume; action in W (optimal since law + tapes).
  obtain ⟨tapes, room⟩ := C09.Spine.room ha hord hG trc ⟨_, ready⟩
  have law := Rotation.rotor_law haar

  -- Inner limit W→V; variation and Gram families in D₀ over V.
  obtain ⟨_, _, V, _, J, _, δ, _⟩ := inner W
  obtain ⟨_, U, _, D₀, _, _, L, _, _, _, _, valid⟩ :=
    calibrate δ ha hG (perm W sep) R.rotor.padSupply room

  -- Persistence in V (incl optimal action).
  let F := δ.toStrong
  have _ := J.torComplete
  have _ := F.scaled
  have book' := BookData.Keep.strong F book
  let R' := R.push F
  let Y' := Y.push F.n
  have hY' : Y'.Good := hY.pushT F.n
  have haar' : R'.Haar := haar.push F
  have trc' := trc.push F
  have primed' := C07.Stage.push primed (primes .E) F
  have pres := C08.Persistence.preserve F R R' haar haar' (fun _ _ => rfl)
  have law' := Rotation.rotor_law haar'
  have tapes' : R'.rotor.HasTapes := (ready.push F).toPrefull.hasTapes

  -- Final limit D over V.
  obtain ⟨_, _, D, _, _, N, i, good, _, _, ⟨flatten⟩, _, _, _⟩ := C12.Installer.install L
  have _ := N.torComplete
  have _ := i.toStrong.scaled
  have book'' := BookData.Keep.strong i.toStrong book'
  have sat := saturated N good

  -- Align using splitting over U.
  have _ := Split.Spine.splitting W U
  obtain ⟨S, _, calib, aligned⟩ :=
    C12.Stage.align T ha hG R' R'.rotor.padSupply pres valid flatten i hY'

  -- Translations → points.
  have setup : C13.Setup T D R' :=
    ⟨primes .E _, primes .M _, hG, haar', trc', sat⟩
  obtain ⟨mix, _, _, _, _, _⟩ :=
    C13.Stage.exists_mix i.toStrong Y' R' K S setup primed' calib aligned
  exact C15.Stage.points P mix ⟨ha, sat, book'', scalars N good.free, setup.good, setup.aux⟩

end OAI.NumberTheory.BSD.RADCOM.Spine
