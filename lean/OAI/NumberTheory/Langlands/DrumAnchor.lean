module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Nocturne
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Landing
public import OAI.NumberTheory.Langlands.Schooner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Dinghy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Inbreak
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.VoyageFuel
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Revel.HarpJP
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Quay.Badge.Scale

/-!
# Dock provision

From a per-width claim on the unit passenger, clearance follows over
arbitrary passengers using the Island; sufficient cost and JP action
then yield cabins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Years Reservoir _root_.CategoryTheory ArithmeticShtukas.Double
open scoped Water Real

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  (A : Cloud) [QLinear A.C] {x : CloudYears K S (fun _ => A)}
  {U : UFrame I} {F : Face} {m : S.Records}

namespace CloudYears.Ship

variable (h : x.Ship U F m) (w)
    {v : Skiff I Idle} (u : v.Trim (x.shore U F m))
    {z} (hz : z ∈ F.cone.tube)

local notation "D" => x.dock U F m w
set_option quotPrecheck false in
local notation "Q" => (x.port U F m w).P.price z

include h hz

private theorem berth (o : (x.shore U F m).Open)
    {p} (hp : IsCharge (C := (x.port U F m w).C.triCat) p) (le : ∀ X, |p X| ≤ (Q).mass X)
    (sm : (Q).Ioc (-(1/8)) (1/8) (u.beam (D).gen (tUnit _)))
    {c : ℝ} (cap : (Q).mass (u.beam (D).gen (tUnit _)) ≤ Real.cos (π * (1/8)) * c) :
    (∀ X, (Q).High (-(1/8)) (u.beam (D).gen (A.moored U X))) ∧
    (∀ k : (x.shore U F m).Oar, ∃ d : Cabin A u k (D).gen w,
      d.toFrame.Sound Q p c) := by
  constructor
  · intro X
    have f := h.flotilla w
    have i := f.deck.some.island (f.bay.sea hz).factor (u.base (fun _ => True))
    let a := A.moored U X
    exact (Q).high_iso (i.high a sm.1) (u.unloaded o f.rivet a)
  · intro k
    refine h.cabin A w u k hz ?_ (((Q).turnRe_le_mass ..).trans cap) ?_
    · rw [neg_div]
      exact ⟨fun _ lt => (Q).high_mono sm.1 lt.le, sm.2⟩
    · intro X
      have capped : (Q).Capped p 1 := ⟨hp, zero_le_one, fun Y => by
        simpa only [one_mul, Real.norm_eq_abs] using le Y⟩
      have ok := ((h.sweet w).revel .direct).jpActs capped (A.moored U X)
      rwa [A.wt_moored] at ok

end CloudYears.Ship
end OAI.NumberTheory.Langlands.LatticeModifications.Emission

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel Double
open _root_.CategoryTheory Filter _root_.Topology
open scoped Ac Real Water

variable [WaterLaw] {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs} {d : Drum c}
    {I : Type} {U : UFrame I} {i : Node d.G U}

def Lease (d : Drum c) (i : Node d.G U) (k : ℝ) : Prop :=
  ∀ w (a : Pilot ((d.quay i).captain w)), a.v.width = d.ζ →
    ((d.quay i).pier w).price.Ioc (-(1/8)) (1/8) (a.seat (tUnit _)) ∧
    ((d.quay i).pier w).price.mass (a.seat (tUnit _)) ≤ Real.cos (π * (1/8)) * k

theorem Cabinet.lease (cb : d.Cabinet i) : ∃ k > 0, d.Lease i k := by
  obtain ⟨a, ha⟩ := cb
  have p : 0 < Real.cos (π*(1/8)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨_, div_pos (lt_of_lt_of_le zero_lt_one (le_max_right a _)) p, ?_⟩
  intro w b hb
  rw [mul_div_cancel₀ _ p.ne']
  exact ⟨(ha w b hb).1, (ha w b hb).2.trans (le_max_left ..)⟩

namespace Offer

variable (ok : d.Offer)
include ok

theorem ocean (hi : Stem d.b d.G i) :
    (c.diary I).Ship U d.face i.data :=
  ⟨d.key ((d.quay i).lock d.ν), sequence g, fun w =>
    ⟨_, ok.age ((d.quay i).lock w) hi⟩⟩

theorem dock (r : Regatta) {i : Node d.G r.y}
    (hi : Stem d.b d.G i) {k} (hb : d.Lease i k)
    {f} (par : d.Par f)
    {a} (ha : d.Flies r i a) :
    Dock (d.live r ha) (d.fees r i f) k := by
  let z := d.chart r i
  let l := d.live r ha
  have h (w) :
      (∀ X, (z.port w).price.High (-(1/8)) ((l.port w).obj ((d.plan r).bollard w X))) ∧
      (∀ o : z.Oar w, ∃ x : Double.Cabin c.d.s.D (l.trimmed w) o (z.beacon w) w.val,
        x.toFrame.Sound (z.port w).price ((d.fees r i f).port w) k) := by
    obtain ⟨sm, cap⟩ := hb w ⟨_, l.port w⟩ ha.1
    have b := (ok.ocean hi).berth (p := (d.fees r i f).port w) c.d.s.D w (l.trimmed w) d.zone
      (((d.plan r).port w).portOpen ..)
      (ok.valid ((d.quay i).lock w) f hi) (par (fun _ => w) i hi) sm cap
    exact b
  exact dock_of_cabin (fun w => (h w).1) (fun w => (h w).2)

variable [Theme.GrowLaw] [Lab.BookLaw] [SnapLaw]

theorem badge_par (l : d.depot.BasicLaw) (echo : d.depot.EchoLaw)
    (law : Caravel.Law) (hi : Stem d.b d.G i)
    (cb : d.Cabinet i) {A} (pledge : d.Pledge i A) {f} (par : d.Par f) :
    (d.quay i).Badge (d.income f i) A := by
  obtain ⟨k, pos, hb⟩ := cb.lease
  apply Jewel.badge k pos.le
  rintro P q v rfl cap t adverse
  obtain ⟨N, n, quorum⟩ := exists_quorum c.d.s.D.S
  obtain ⟨a, ha, live, tow, loss⟩ := pledge f par q v P t adverse n
  let r := d.regatta i t n
  have hr := d.brisk i t n
  obtain ⟨j, fuel⟩ := c.d.fuel W.shop r ok.capsule.register ok.capsule.daylight v quorum
  have L := ok.licensed l r hr hi f par ha
  have engine := ok.capsule.engine r hr
  have dock := ok.dock r hi hb par ha
  have valid := ok.valid (d.thin r) f (d.slow_stem r hi)
  have beat := shelter law echo v P cap L fuel engine dock valid tow
  exact loss beat

end Offer

variable [Theme.GrowLaw] [Lab.BookLaw] [SnapLaw] [BareLaw] [SealLaw] [DayLaw]

theorem gala (law : Caravel.Law) (ok : d.Offer) : d.Gala := by
  have ac : Acoustics W.bg.N.op := {
    emits h := (BareLaw.valid _ _).emits h
    sampled c h := (BareLaw.valid _ c).sampled h
    landing c h := h.landing c
  }
  have P : d.depot.Law := bareLaw _ .direct
  have l := P.toBasicLaw
  refine { ok.pulse l with
    quiet := fun hi => ok.quiet ac l hi
    badge := ?_ }
  intro I U i hi cb A pledge f
  obtain ⟨k, hk, par⟩ := ok.scale l f
  exact (ok.badge_par l P.toEchoLaw law hi cb pledge par).scale hk fun _ _ => rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum
