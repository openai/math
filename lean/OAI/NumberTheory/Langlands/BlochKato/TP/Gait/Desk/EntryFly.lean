module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APIFly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Battle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Battery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.CoreRotor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Concert
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Send
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Dawn
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Depth
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power

/-!
# Rain from Dawn, Battle and Echo

Apply the two-axis argument to a batch signal in an actual solution ball.
Each Catching hypothesis concerns one of the axes (blindness and lifting).

* For one axis, connect a decanted page pulse to a sun pulse, using Dawn.
* Pick deep pages for the given seam; read matching via Cascade evaluation.
* Apply Battle and Send.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open scoped Echo.Low
open Studio Scale Echo _root_.Filter

namespace Desk

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye} {R : Rates K}
  {B : Braid D dye} {T : TanShift D.E} {U : Zoom T.target} {I : Batch}
  {J : Type} {d : Desk K}

local notation "∞ₚ" => Place.infinite (K := ℚ) default

open scoped TargetRingTC NNReal
variable [Fintype J]

section
variable {r : Radar K J}

local notation "C" => d.concerto B T r
local notation "play" => B.play T U I

/- A single component of the batch page pulse of z. -/
private abbrev pane (z : (C).Signal U I) (x : ℕ) (k : ℕ → ℕ) (j : J) :
    play (d.sheetsSeq x k) :=
  U.decant I J _ ((C).pre x k z) j

private lemma pane_room {z : (C).Signal U I} {V : Finset ℕ} {b : ℝ≥0}
    (h : ∀ᶠ ω in U.env, ∀ i, U.rep z ω i ∈ (C).Ball V (tests 0.06) b)
    {x : ℕ} {k : ℕ → ℕ} (hk : swift k) (j : J) :
    pane z x k j ∈ U.ice (B.troupe T I (d.sheetsSeq x k)) Amp.room := by
  have q := ((C).pre_low (z := z) h x hk).relax
  obtain ⟨s, hs, qs, q⟩ := q
  refine ⟨s, hs, qs, ?_⟩
  rw [U.mem_floe] at q ⊢
  filter_upwards [q, U.rep_decant I J _ ((C).pre x k z)] with ω h e
  rw [pane, e]
  exact fun i => h i j

local notation "A" => W.aura (T.zoom U)
local notation "digit" => B.digit T U W R I

/- Through a deep page get, at reach, the sun pulses with their
lift property and the Butterfly pairing for their digits. -/
private lemma window_at
    (d0 : d.Valid) (di : ∞ₚ ∈ d.S) (db : D.b = d.b)
    (he : B.Endorsed T)
    {shine : (A).Shines R} (pe : B.Performing T U W R shine)
    {z : (C).Signal U I} {V : Finset ℕ} {b : ℝ≥0}
    (hz : ∀ᶠ ω in U.env, ∀ i, U.rep z ω i ∈ (C).Ball V (tests 0.06) b)
    {x : ℕ} {g} {f : ℕ → ℝ}
    (qp : QP' f)
    (hg : d.Catching B T U I r z x g f)
    {k : ℕ → ℕ} (hk : swift k) (deep : isDeep k)
    (l : d.bill I x k ≤ d.Valley x (reach I)) :
    ∃ s : J → play (d.horizon x),
      (∀ j, d.Covered x (s j) (g j)) ∧
      (∀ j, Wing.Pairs ((A).dust I).X (d.Valley x (reach I)) (d.Hill I x) (d.Sky x (reach I))
        ((((A).dust I).X.up ∅ l).H 1 (d.pageCodec W R (pane z x k j)))
        (digit _ _ (s j))) := by
  let lane (j : J) : (C).Score →ₗ[T.target.R] d.Ray B T x := {
    toFun := fun w n => w x n j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  let cut (j : J) (n : ℕ) :=
    LinearMap.piMap fun _ : I n => (d.crop B T x (reachN n)).comp (lane j)
  let s j := U.lin (cut j) z
  refine ⟨s, forall_and.mp ?_⟩
  intro j
  have cu := U.rep_lin (cut j) z
  have tg : d.Together (t := fun n => reachN n) (pane z x k j) (s j) := by
    filter_upwards [hz, hg, cu, (C).rep_pre z x k,
      U.rep_decant I J _ ((C).pre x k z)] with ω hz hg cu e e'
    intro n i
    refine ⟨lane j (U.rep z ω i), ?_, (hg i j).1, ?_, (congrFun cu i).symm⟩
    · have c := ((C).tune_ball.mp ((C).stage_ball.mp (hz i).1 x)).2
      exact fun _ _ le => congrFun (c le) j
    · exact ((congrFun (e' j) i).trans (congrFun (e i) j)).symm
  obtain ⟨lo, p⟩ := d0.dawn di db he pe hk deep (reach_draw I) (reach_nonneg I)
    le_rfl l (pane_room hz hk j) tg
  refine ⟨⟨lo, f, qp, ?_⟩, p⟩
  filter_upwards [cu, hg] with ω cu hg
  rw [cu]
  exact fun i => (hg i j).2

end

variable [ContactMarginal K] [PrimeDistribution K]
  {p : ℕ} [Fact p.Prime] {rot : Rotor K p J}
  {ℓ : LieQuotient K} {S : Finset (Place ℚ)}

local notation "A" => W.aura (T.zoom U)
local notation "rad" => rot.radar R S
local notation "C" => d.concerto B T rad
local notation "O" => d.orchestra B T rad

theorem give_rain (echo : EchoAPI) (rated : Rated rad ℓ)
    (d0 : d.Valid) (di : ∞ₚ ∈ d.S) (db : D.b = d.b)
    (he : B.Endorsed T)
    (bat : Battery A R ℓ S I) (pe : B.Performing T U W R bat.a.toShines)
    (ev : (d.cascade B T U W R rad (bat.fleet.roll rot)).Evaluates (d.tactus B T rad))
    (war : d.Battle I rad A (bat.fleet.roll rot)) :
    d.Rain B T U I rad := by
  intro x y ne V hx hy h e post small z b hz gx gy f qp hgx hgy
  obtain ⟨l, ok, rfl⟩ := valid_of_postcard post
  obtain ⟨k, dr, deep, deep'⟩ := ok.exists_drive_deep
  have res := ev.perform ((C).sparse small z) hz
    (((O).drive_iff d).mpr ⟨ne, dr⟩) hx hy (.of_forall fun _ => ⟨ne, ok.allowed⟩)
  have lx := d0.bill_le_valley (I := I) di x dr.swift deep le_rfl
  have ly := d0.bill_le_valley (I := I) di y dr.following_swift deep' le_rfl
  obtain ⟨s, hs, ps⟩ := window_at d0 di db he pe hz qp hgx dr.swift deep lx
  obtain ⟨t, ht, pt⟩ := window_at d0 di db he pe hz qp hgy dr.following_swift deep' ly
  obtain ⟨ready, defl⟩ := war ne l ok dr lx ly res ps pt h
  exact send echo rated d0 di db bat pe ready hs ht defl

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
