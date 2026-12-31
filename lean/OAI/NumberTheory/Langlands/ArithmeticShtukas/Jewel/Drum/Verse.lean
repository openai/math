module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sweet.Weathervane
public import OAI.NumberTheory.Langlands.LatticeModifications.Snap
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
import OAI.NumberTheory.Langlands.Luna
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Margin
import OAI.NumberTheory.Langlands.ChargePull
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.ReplaySpread
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Ledger

/-!
# Fee propagation in a lock

Rise invariance buys time invariance: steps carry the fee to both
sides by the triangle (canonical walk equals left leg followed by
inverse right leg).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel
open _root_.CategoryTheory Filter _root_.Topology
open scoped Ac

open DG in
private theorem fee_triangle {A B C : DGCat.{0}} [Stable B] [Stable C]
    {u : A.Obj → ℝ} {v : B.Obj → ℝ} (hv : IsCharge (C := B.triCat) v)
    {a : A ⟶ C} {b : B ⟶ C} {f : A ⟶ B} (i : IsIso b) (e : f ≫ b = a)
    (h : f.pull v = u) :
    ∃ w : C.Obj → ℝ, IsCharge (C := C.triCat) w ∧ a.pull w = u ∧ b.pull w = v := by
  refine ⟨(inv b).pull v, hv.pull _, ?_, hv.pull_inv _⟩
  rw [← e, ← hv.pull_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id, h]

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}

section

variable (d : Drum c)

theorem yVisible : Visible d.b d.face := visible _ _

theorem yWorks {I : Type} {U : UFrame I} {i : Node d.G U} (hi : Stem d.b d.G i) :
    d.G.Works d.Y d.b.union (i.stop d.b.union) :=
  hi.works _

abbrev key (L : Lock d.yard) : L.years.Buttons := c.v.coupon L.w

namespace Offer

variable {d} (ok : d.Offer) (L : Lock d.yard)
include ok

theorem yShort : d.Y.Short := side_short _ _ ok.short

theorem lit : VHS.Lit d.b d.G L.U (d.key L) :=
  ok.moorage.lit L.U .vert L.w

theorem age {e m} (hm : Here d.b d.G (U := L.U) e m) :
    L.years.Age L.U (d.key L) (sequence g) e d.face m :=
  hm.age (ok.lit L) d.yVisible

variable (f : d.Cone) {i j : Node d.G L.U}

theorem valid (hi : Stem d.b d.G i) :
    (L.pier i.data).Valid (d.fee f L.w i) :=
  Bonus.spread_charge ok.reg ok.reg' f _ _ (d.yWorks hi)

variable [Theme.GrowLaw] (l : d.depot.BasicLaw)
include l

theorem step {m} (t : (VHS.floor d.b d.G L.U).Tile i j m) :
    ∃ a, d.depot.Step L.U L.years (d.key L) (sequence g) d.face i.data j.data m a ∧
      a.pull (d.fee f L.w j) = d.fee f L.w i :=
  ⟨_, ((ok.lit L).ground d.yVisible).step l
    (Travel.Realm.tile_plot ⟨d.yVisible.sub, le_rfl⟩ t),
    Bonus.spread_walk ok.reg ok.reg' f L.w _ (d.yWorks t.src) (d.yWorks t.tgt) t.step.1⟩

theorem mirror {P} (keeps : d.Keeps L P)
    (hi : Stem d.b d.G i) (hj : Stem d.b d.G j)
    (le : i.tempo ≤ j.tempo) :
    P (d.deck i) i.data (d.fee f L.w i) ↔ P (d.deck j) j.data (d.fee f L.w j) := by
  let Q (k : Node d.G L.U) := P (d.deck k) k.data (d.fee f L.w k)
  have go {i j m} (t : (VHS.floor d.b d.G L.U).Tile i j m) : Q i ↔ Q j := by
    obtain ⟨a, h, e⟩ := ok.step L f l t
    obtain ⟨w, hw, u, v⟩ := fee_triangle (ok.valid L f t.tgt) h.iso h.eq e
    exact (keeps t.inc₁ _ w (ok.valid L f t.src) hw (congrFun u)).trans
      (keeps t.inc₂ _ w (ok.valid L f t.tgt) hw (congrFun v)).symm
  obtain ⟨_, _, _, s, t⟩ := (ok.lit L).valid.via hi hj le
  exact (go s).trans (go t)

end Offer

variable (L : Lock d.yard)

abbrev buoy (f : d.Cone) (i : Node d.G L.U) (v : Skiff L.I Idle) :
    Buoy d.course L.years L.U := ⟨i.data, v, d.fee f L.w i⟩

namespace Offer

variable {d} (ok : d.Offer)
include ok

theorem amber {e m} (hm : Here d.b d.G (U := L.U) e m) :
    ∃ a, Amber L.U m d.face Costume.seedRoles a ∧ a.width = d.ζ :=
  Amber.obtain_width (r := Costume.seedRoles) (ok.age L hm).decks ⟨0, rfl⟩ _ ok.supported

variable [Years.SummerLaw] [Rollout.Tools]

theorem wind {e m} (hm : Here d.b d.G (U := L.U) e m) :
    (L.pier m).Wind :=
  (ok.age L hm).sweet.windward .direct

variable [SnapLaw]

theorem vacancy {e m} (hm : Here d.b d.G (U := L.U) e m)
    {v w : Skiff L.I Idle} (e : v.width = w.width) : Vac (L.pier m) v w := by
  let a : Aglet L.I := ⟨v.w, v.width⟩
  let b : Aglet L.I := ⟨w.w, w.width⟩
  have ev : v = Rod.skiff a := congrArg (Skiff.mk v.w v.width) (Subsingleton.elim v.yaw _)
  have ew : w = Rod.skiff b := congrArg (Skiff.mk w.w w.width) (Subsingleton.elim w.yaw _)
  rw [ev, ew]
  exact fun hv hw _ hr =>
    moon_vac (ok.age L hm).grown (ok.wind L hm) hr hv hw e

variable [Theme.GrowLaw] (l : d.depot.BasicLaw) (f : d.Cone)
    {i j : Node d.G L.U} {v w : Skiff L.I Idle}
include l

theorem tick {m} (t : (VHS.floor d.b d.G L.U).Tile i j m)
    (hv : (L.pier i.data).Live v) (hw : (L.pier j.data).Live w)
    (e : v.width = w.width) :
    Tick (d.key L) (d.buoy L f i v) (d.buoy L f j w) := by
  obtain ⟨a, h, paid⟩ := ok.step L f l t
  exact ⟨hv, hw, m, a, h, ok.wind L t.station, ok.vacancy L t.station e, congrFun paid⟩

theorem beat (hi : Stem d.b d.G i) (hj : Stem d.b d.G j)
    (le : i.tempo ≤ j.tempo)
    (hv : (L.pier i.data).Live v) (hw : (L.pier j.data).Live w)
    (ev : v.width = d.ζ) (ew : w.width = d.ζ) :
    Beat (d.key L) (d.buoy L f i v) (d.buoy L f j w) := by
  obtain ⟨k, _, _, s, t⟩ := (ok.lit L).valid.via hi hj le
  obtain ⟨a, ha, e⟩ := ok.amber L s.tgt
  have hm : (L.pier k.data).Live (Rod.skiff a) := ⟨ha.usage, ha.width⟩
  exact (ok.tick L l f s hv hm (ev.trans e.symm)).beat.trans
    (ok.tick L l f t hm hw (e.trans ew.symm)).beat

end Offer
end

/-!
# Agenda chronology

Nodes, widths as locks, flags and fees throughout a crossing.
Flat clearance: replay and intern pay perfectly on the late slot.

-/

section

variable (d : Drum c) (r : Regatta) (i : Node d.G r.y)

abbrev tide (_d : Drum c) (r : Regatta) := (c.d.plan W.shop r).tide

abbrev thin : Lock d.yard := d.lock (d.tide r).slow (c.d.slowW (B := W.bg) r)
abbrev deep : Lock d.yard := d.lock (d.tide r).late (c.d.lateW (B := W.bg) r)

abbrev slow : Node d.G (d.tide r).slow :=
  nodePlay i (d.tide r).thin.playback

abbrev late : Node d.G (d.tide r).late :=
  nodePlay i (d.tide r).blade.playback

abbrev inner : Node d.G (d.tide r).expansion :=
  nodePlay (nodePlay i (r.n.rightPlayback r.y)) ((d.tide r).a.rightPlayback _)

abbrev mid : Node d.G (d.tide r).tail :=
  nodePlay (d.inner r i) (r.m.rightPlayback _)

abbrev fast : Node d.G (d.tide r).late :=
  nodePlay (d.mid r i) (r.y.rightPlayback _)

abbrev fees (f : d.Cone) : (d.chart r i).Fees :=
  ⟨d.fee f (d.thin r).w (d.slow r i),
    d.fee f (d.deep r).w (d.late r i),
    d.fee f (d.deep r).w (d.fast r i),
    d.income f i⟩

section

variable {i} (hi : Stem d.b d.G i)
include hi

theorem slow_stem : Stem d.b d.G (d.slow r i) := hi.play _
theorem late_stem : Stem d.b d.G (d.late r i) := hi.play _
theorem inner_stem : Stem d.b d.G (d.inner r i) := (hi.play _).play _
theorem mid_stem : Stem d.b d.G (d.mid r i) := (d.inner_stem r hi).play _
theorem fast_stem : Stem d.b d.G (d.fast r i) := (d.mid_stem r hi).play _

theorem late_le_fast : (d.late r i).tempo ≤ (d.fast r i).tempo :=
  Tempo.left_le_right hi.in_time (d.mid_stem r hi).in_time

theorem fast_sync (b : (d.tide r).Rows) :
    (d.fast r i).tempo.Sync ((d.tide r).sampler.piece b) i.tempo := by
  have h : i.tempo.Valid := hi.in_time
  have k : (d.inner r i).tempo.Valid := (d.inner_stem r hi).in_time
  have l : (d.mid r i).tempo.Valid := (d.mid_stem r hi).in_time
  exact (((l.sample _ b.1).comp (k.sample _ b.2.1)).comp
    ((h.play _).sample _ b.2.2.1)).comp (h.sample _ b.2.2.2)

end

theorem live {i} {a} (ha : d.Flies r i a) :
    (d.chart r i).Live a := by
  have slow := ha.2.read (d.tide r).thin.tendsto (d.slow r i).data rfl
  have late := ha.2.read (d.tide r).blade.tendsto (d.late r i).data rfl
  have fast : Tendsto (fun k => k.2.2.2.2) (d.tide r).late.f r.y.f :=
    (r.n.rightPlayback _).r.tendsto.comp <|
      ((d.tide r).a.rightPlayback _).r.tendsto.comp <|
        (r.m.rightPlayback _).r.tendsto.comp (r.y.rightPlayback _).r.tendsto
  have fast := ha.2.read fast (d.fast r i).data rfl
  exact {
    base := ⟨ha.2.usage, ha.2.width⟩
    slow := ⟨slow.usage, slow.width⟩
    late := ⟨late.usage, late.width⟩
    fast := ⟨fast.usage, fast.width⟩
    horizon := ⟨ha.2.usage, ha.2.width⟩
    port _ := ⟨ha.2.usage, ha.2.width⟩ }

namespace Offer

variable {d i}
variable (ok : d.Offer) (hr : r.Brisk) (hi : Stem d.b d.G i)
include ok hr hi

theorem cohort : (d.chart r i).Cohort (d.helm r) := by
  have t := Harbor.armed (B := W.bg) ok.moorage.ready hr
  have thin := ok.moorage.air .north .vert _ t.thin hi d.yVisible
  have replay := ok.moorage.air .vert .vert _ t.replay (d.slow_stem r hi) d.yVisible
  have drop := ok.moorage.air .north (.polar _) _ t.drop hi d.yVisible
  have intern := ok.moorage.air (.polar _) .vert _ t.intern hi d.yVisible
  have blade := ok.moorage.air .north .vert _ t.blade hi d.yVisible
  exact ⟨thin, replay, drop, intern, blade⟩

theorem calm (f : d.Cone) :
    (d.chart r i).Calm (d.helm r) (d.fees r i f).slow (d.fees r i f).late := by
  have g := ok.cohort r hr hi
  have late := d.late_stem r hi
  refine ⟨ok.valid (d.deep r) f (i := d.late r i) late, ?_, ?_⟩
  · have projection : Vice.Projection c.U (d.tide r).replay (d.tide r).angle :=
      fun _ => ⟨(d.tide r).fork _, rfl⟩
    have eq := Bonus.spread_replay (n := (d.late r i).data)
      (i := (d.slow r i).stop d.b.union) ok.replays ok.replays' f projection (d.thin r).w
      (fun _ => d.ν) ok.yShort (d.yWorks (d.slow_stem r hi)) (d.yWorks late) g.replay
    have p := congrFun eq
    exact p
  · have hlate := Here.ok late
    have eq := ok.accord r hr (i.stop d.b.union) (d.late r i).data (d.yWorks hi)
      ⟨hlate, g.intern.links⟩
    exact fun X => (congrArg f (sub_eq_zero.mpr (congrFun eq X))).trans (map_zero f)

end Offer
end

/-!
# Month choirs

Fee continuity along sampling cuts. Endpoints literal projections.

-/

section

namespace Offer

variable {d : Drum c} (ok : d.Offer)
include ok

theorem choir (r : Regatta) {i : Node d.G r.y} (hi : Stem d.b d.G i) :
    (d.chart r i).Choir := by
  have : (d.tide r).y.CI := Here.ci hi
  exact ⟨inferInstanceAs (d.tide r).rows.CI, (d.tide r).bijective,
    (ok.age (d.deep r) (d.fast_stem r hi)).grown,
    .of_forall fun b =>
      (ok.age ((d.quay i).lock (r.width b.2.1)) hi).grown⟩

variable (l : d.depot.BasicLaw) [Lab.BookLaw]
include l

theorem scan {I : Type} {U : UFrame I} (f : d.Cone)
    {i : Node d.G U} (hi : Stem d.b d.G i) (t : Typhoon (d.quay i)) :
    Samples t (d.income f i) (d.fee f t.outer.w (d.swift i)) := by
  have : (d.quay i).U.CI := Here.ci hi
  obtain ⟨w, hw, ht, e⟩ :=
    Bonus.spread_samples l ok.sound ok.yShort ok.reg ok.reg' (d.quay i).swell t.outer.w
      (fun _ => d.ν) (fun _ => i.tempo)
      (inferInstanceAs (d.quay i).rows.CI) (d.quay i).bijective
      (d.yWorks (d.swift_stem hi)) (.of_forall fun _ => d.yWorks hi)
      (.of_forall fun b => d.swift_sync hi b) f
  exact ⟨w, hw, ht, congrFun e⟩

theorem priced (r : Regatta) (hr : r.Brisk)
    {i : Node d.G r.y} (hi : Stem d.b d.G i)
    (f : d.Cone) (par : d.Par f) :
    (d.fees r i f).Priced (d.helm r) where
  calm := ok.calm r hr hi f
  valid a := ok.valid ((d.quay i).lock a) f (i := i) hi
  par a := par (fun _ => a) i hi
  sample := by
    obtain ⟨w, hw, ht, e⟩ :=
      Bonus.spread_samples l ok.sound ok.yShort ok.reg ok.reg' (d.tide r).sampler
        (d.deep r).w (fun _ => d.ν) (fun _ => i.tempo)
        (ok.choir r hi).ci (d.tide r).bijective
        (d.yWorks (d.fast_stem r hi)) (.of_forall fun _ => d.yWorks hi)
        (.of_forall fun b => d.fast_sync r hi b) f
    exact ⟨w, hw, ht, congrFun e⟩

variable [Theme.GrowLaw]

theorem pulse : d.Pulse where
  valid {L} f := ok.valid L f
  mirror {L} f _ k _ _ hi hj := ok.mirror L f l k hi hj
  scan := ok.scan l
  cohort r hr _ hi := ok.cohort r hr hi
  live := d.live

variable [Years.SummerLaw] [Rollout.Tools] [SnapLaw]

theorem licensed (r : Regatta) (hr : r.Brisk)
    {i : Node d.G r.y} (hi : Stem d.b d.G i)
    (f : d.Cone) (par : d.Par f)
    {a} (ha : d.Flies r i a) :
    (d.chart r i).Licensed (d.helm r) (d.fees r i f) a where
  cohort := ok.cohort r hr hi
  live := d.live r ha
  wind := ⟨
    ok.wind (d.thin r) (m := (d.slow r i).data) (d.slow_stem r hi),
    ok.wind (d.deep r) (m := (d.late r i).data) (d.late_stem r hi),
    fun b => ok.wind ((d.quay i).lock b) (m := i.data) hi⟩
  choir := ok.choir r hi
  priced := ok.priced l r hr hi f par
  beat := by
    have z := d.live r ha
    have b := ok.beat (d.deep r) l f (v := a.late) (w := a.fast)
      (d.late_stem r hi) (d.fast_stem r hi) (d.late_le_fast r hi)
      z.late z.fast ha.1 ha.1
    exact b

end Offer
end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum
