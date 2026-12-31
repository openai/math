module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.License
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Stand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Seat
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sonar
import OAI.NumberTheory.Langlands.BlochKato.TP.Braid.Endorse

/-!
# Issuing licenses

Compile seat licenses from the cascade service (assumed via supply).
* `course` transfers the abstract seat to the pedal case and proves
  the edge property for a pedal satisfying dose compatibility.
* `issue` applies this to actual journeys, also checking the
  dot and fixed stamp properties.
* `keeper_of_supply` assembles pilot licenses and thus launches.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio Gait Amp
open scoped TargetRingTC

variable {ep : Unit} [Epoch ep]

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point} (O : Orchestra K E) (d : Desk K)
  {U : Zoom E} {I : Batch} {J : Type} [Fintype J]
  {F : Fabric U.target.R (HD I K)} (M : CX.Roll F J)
  (digit : ∀ x k, O.standard.Pulse U I x k → d.Mark F J x k)

private structure Course
    (seat : ∀ x, (O.standard.tune x).Temp U →ₗ[U.target.R] d.Rollup F J x) : Prop where
  peek (x z k) (hk : swift k) :
    d.peek x k (seat x ((O.standard.tune x).pack U z)) =
      digit x k (O.standard.readSong x k (U.summon I z.val))
  carries {x y} (ne : x ≠ y) (l : Label K) (ok : l.Valid) (a b) :
    O.standard.Tie (x := x) (y := y) U l a b → d.On M x y l (seat x a) (seat y b)

private theorem course
    (ay : d.Assay M) (sv : (O.tactus d).Service)
    (flow : (O.pedal d M digit).Flowing (O.tactus d))
    (shade : ∀ {x y}, x ≠ y → ∀ {e k}, Drive e k →
      ∀ {u v}, O.standard.Low room u → O.standard.Low room v →
        d.Match M x y e k (digit x k u) (digit y _ v) →
        ∀ {r}, QP r → d.Match M x y e k
          (digit x k (O.standard.shade r u)) (digit y _ (O.standard.shade r v))) :
    ∃ seat, Course O d M digit seat := by
  refine ⟨flow.seat, fun _ z k hk ↦ flow.seat_records z k hk, ?_⟩
  intro x y ne l ok a b tie
  obtain ⟨u,v,rfl,rfl,hor⟩ := tie
  apply (O.rides_iff d M digit sv.steady ay ne ok _ _).mp
  have gen : (O.tactus d).Genuine (O.standard.soloEdge (x := x) (y := y) l) := by
    rintro i j f ⟨rfl,rfl,rfl⟩
    exact ⟨ne,ok⟩
  refine flow.seat_rides sv.steady (sv.forward flow) ne (sv.sharp slow _ gen) ?_ hor
  exact fun dr ↦ shade ne ((O.drive_iff d).mp dr).2

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target}
  {R : Rates K} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  {I : Batch} {bat : Battery (W.aura (T.zoom U)) R ℓ S I}
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J]
  {rot : Rotor K p J} {r : Echo.Radar K J}

local notation "O" => d.orchestra B T r
local notation "C" => d.concerto B T r
local notation "P" => d.tactus B T r
local notation "M" => bat.fleet.roll rot
local notation "digitize" => d.emit B T U W R I
local notation "notes" => Orchestra.pedal O d M digitize

variable {seat : ∀ x, ((d.concerto B T r).tune x).Temp U →ₗ[U.target.R]
      d.Rollup (((W.aura (T.zoom U)).dust I).X) J x}
  (s : Course (d.orchestra B T r) d (bat.fleet.roll rot) (d.emit B T U W R I) seat)
include s

private theorem dot_seat (h : d.Valid) (pf : d.Performs B T U bat rot) (x) :
    ∀ z, REC.GoodLeaf bat.spin (seat x z) := by
  refine (((C).tune x).pack_surjective U).forall.mpr (fun u ↦ ?_)
  refine good_leaf h _ _ fun k hk j ↦ ?_
  rw [s.peek _ u k hk]
  have lo := Concerto.summon_low I hk u.property
  rw [Concerto.read_summon] at lo ⊢
  exact pf.dot hk lo j

private theorem stamp_seat (gt : Gait.API R) (pl : d.Plays D S)
    (he : B.Endorsed T) (x) {u} (hu : d.Nice u) :
    ∀ z, d.atPrice x (d.leaf x (HP.const I u)) (seat x z) = 0 ↔
      d.preview B T r U x u z = 0 := by
  refine (((C).tune x).pack_surjective U).forall.mpr (fun v ↦ ?_)
  exact atPrice_sonar pl.toValid pl.b.symm he bat.a.toShines
    (gt.performing B T U W bat.a.toShines) v _ hu
    (fun k hk j ↦ congrFun (s.peek _ v k hk) j)

omit s

variable [DecidableEq J]

public theorem issue (gt : Gait.API R) (pl : d.Plays D S) (he : B.Endorsed T)
    (journey : d.Journey B T U bat rot) (sv : (P).Service)
    (flow : (notes).Flowing (P)) :
    ∃ seat, d.License B T r U bat.spin M seat := by
  obtain ⟨seat, s⟩ := course O d M digitize journey.assay sv flow
    (fun ne _ _ dr _ _ lo lo' mat _ q ↦ journey.performs.match_dose ne dr lo lo' mat q)
  exact ⟨seat, dot_seat s pl.toValid journey.performs, stamp_seat s gt pl he, s.carries⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Scale Studio Gait Amp
open scoped TargetRingTC

variable {ep : Unit} [Epoch ep]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

public theorem keeper_of_supply {R : Rates K} (gt : Gait.API R)
    (supply :
      ∀ {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {ℓ S}
        {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
        {rot : Rotor K p J} {d : Desk K},
        Powered R → Charged R W ℓ S → Sailing rot ℓ → d.Plays D S →
        ∀ (B : Braid D dye) (T : TanShift D.E) (U : Zoom T.target)
          {I : Batch} (bat : Battery (W.aura (T.zoom U)) R ℓ S I),
          (d.tactus B T (rot.radar R S)).Service ∧
          ((d.orchestra B T (rot.radar R S)).pedal d (bat.fleet.roll rot)
            (d.emit B T U W R I)).Flowing (d.tactus B T (rot.radar R S))) :
    Keeper R where
  pilots := by
    intro D dye W B T U ℓ S p _ J _ _ rot sound pw ch sa win av a f
    let bat : Battery (W.aura (T.zoom U)) R ℓ S f.I :=
      ⟨sound, ch.taxed, f.fleet, f.works, f.lease⟩
    have pl := D.baseline_plays win
    have he := B.endorsed T ch.equipped ch.ok
    have eng := supply pw ch sa pl B T U bat
    exact (Desk.issue gt pl he (gt.journey ch sa pl B T U bat) eng.1 eng.2).elim
      fun _ license ↦ license.launch (f := f) pl.toValid rfl rfl rfl he eng.1.toResult av a

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
