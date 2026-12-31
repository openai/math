module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.ScanSleeve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Wages
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.UltraFunctional
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent

/-!
# Underwriting a campaign

A ticket fixes sensors and rates for the entire campaign. Sponsor
conditions are global. The rate-cap C can be chosen before sensor
kit, depending only on the price z, degree and uniform estate
voucher cap M.

Each wave (at a prime) needs in addition an award from Aero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}
open Emission Lab
variable {Λ H : Type}
open scoped Ac
open DG in
lemma pool_eq_take {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
    {q : ∀ i, (C i).Obj → ℂ} (h : K.Summable q) (v : K.Valid) :
    K.functional q = K.take q := by
  let := v.pre_stable
  have d := BUP.descends v.verdier.toFractions h.eventually h.bulk h.neg
  funext X
  obtain ⟨x, ⟨e⟩⟩ := v.exists_rep X
  rw [← d.isCharge.iso e, ← (h.isCharge v).iso e]
  exact tendsto_nhds_unique (d.tendsto x) (h.tendsto v x)

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}

lemma dues_of_sleeve [BookLaw] {S : Theme I} {x : Years L S} {g : Face} {m}
    {W : UFrame J} {H : J → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U}
    {w : Wages x U o g m} {v}
    (h : (bareDepot L o).ScanSleeve x π g m w v) :
    dues π v = w := by
  unfold dues stipend
  have e := pool_eq_take h.solvent.summable h.solvent.valid
  erw [e]
  exact h.eq.symm

structure TickerData (Fare : Type) (Est : Type*) (Knob : Type*) (Set : Type*) where
  E : Est
  c : Multiplier
  z : Fare
  C : ℝ
  M : ℝ
  δ : ℝ
  a : ℝ
  knob : Knob
  r : Set

def Ticker (D : Street g K L) (o : Seal.Mode) (s : Stage g.d.N) (q : Donor K)
    (b : Spark g) (Λ H : Type) :=
  TickerData (b.face → ℂ) (Estate (straight D o)) (Arch.Knob (D.R.years Unit) H)
    (Radio D o s q b Λ)

def Reserves (b : Spark g) (z : b.face → ℂ) (M C : ℝ) : Prop :=
  ∀ A : Venue (orth b.face), A.P.Bench (b.face.light g.dimensions) →
    ∀ v : A.C.triCat → ℂ, IsCharge v → A.Funds (orth b.face).base (|M| * 2) v →
    (A.P.price z).Capped v C ∧ A.Funds z C v

omit [Serre.Available] in
lemma prearrange [Price.InitialAPI] {z : b.face → ℂ} (hz : z ∈ (orth b.face).tube) (M : ℝ) :
    ∃ C > 0, Reserves b z M C :=
  reserve _ hz _

namespace Ticker

variable (t : Ticker D o s q b Λ H)

structure Sponsor [Ring H] : Prop where
  summer : Summer t.E
  short : b.Short
  prime : q.p ∉ g.S₀
  radio : ∃ N, Receiver t.r N
  full : t.knob.Full
  tube : t.z ∈ (orth b.face).tube
  reserves : Reserves b t.z t.M t.C
  positive : 0 < t.a
  small : 4*t.C*t.δ ≤ 1

abbrev venue (_ : Ticker D o s q b Λ H) (i : D.R.Pad U) :=
  D.R.hub (straight D o).D b.face i

abbrev wage (i : D.R.Pad U) :=
  (t.venue i).C.triCat → ℂ

abbrev price (i : D.R.Pad U) := (t.venue i).P.price t.z

abbrev cap (i : D.R.Pad U) (v : t.wage i) : Prop := (t.price i).Capped v t.C

structure Funded [Finite Λ] (w : Wave g s q p I) (U : UFrame I) : Prop where
  prime : p.p ∉ g.S₀
  ok : w.OK U
  ci : U.CI
  fits : w.Fits b
  fare : Fare t.E b p prime t.M
  award : ∀ᶠ k in U.f,
    let i := w.stopPad D.R b k
    let v := stopPay t.E prime w b t.c k
    (t.venue i).Funds t.z t.C v →
      Clef (t.r.listen (w.flash k _) i) (t.price i) v t.a (t.δ*t.a)

abbrev keys (I : Type) : Arch.Knob (D.R.years I) H := t.knob.pull (fun _ => ())

abbrev card (x : Afterglow g s q I) (i : D.R.Pad U) (v : t.wage i) :=
  server (t.r.listen x i) (t.price i) v (t.keys I)

abbrev posted (w : Wave g s q p I) (U : UFrame I) (hp : p.p ∉ g.S₀) :=
  t.card w.cup.glow (w.cupPad D.R U b) (cupPay t.E hp w b t.c U)

variable [Finite Λ]

lemma relayScore [BareLaw] [BUP.Law] [BookLaw] [Price.InitialAPI] [Arch.ServiceAPI]
    (hr : RUp D.R D.q) {N} (rc : Receiver t.r N) (hz : t.z ∈ (orth b.face).tube)
    {x y} {i : D.R.Pad (spool U V)} {τ}
    (f : Feed (s := s) (q := q) D N b x i y τ)
    (v : ∀ k, t.wage (row D i τ k))
    {w : t.wage i}
    (c : ∀ᶠ k in U.f, t.cap _ (v k))
    (d : dues (x := D.R.years _) (g := b.face) (c := o) (m := i.data)
      (W := U) (Z := fun _ => V) (.id _) v = w) :
    t.cap i w ∧ ∀ a,
      Tendsto (fun k => (t.card (y k) (row D i τ k) (v k)).score
        (fun l j => a l ⟨k, j⟩)) U.f (𝓝 ((t.card x i w).score a)) := by
  have out := broadcast (t.keys _) (f.choir hr) (rc.sample f) hz c d
  refine ⟨out.1, fun a => ?_⟩
  have ok := out.2 a
  exact ok

lemma slowScore [BareLaw] [Theme.GrowLaw] [Arch.ServiceAPI]
    (hr : RUp D.R D.q) {N} (rc : Receiver t.r N) (hz : t.z ∈ (orth b.face).tube)
    {x : Afterglow g s q I} {i j : D.R.Pad U} (hi : Heard D N b x i) (hj : Heard D N b x j)
    (u : i.tempo ≤ j.tempo)
    {v : t.wage j} (c : t.cap j v)
    {w : t.wage i}
    (r : v ∘ (shuttle o (D.R.years _) (stage D b x) b.face b.union i j).obj = w) :
    t.cap i w ∧ (t.card x i w).score = (t.card x j v).score := by
  have m := check_walk (rc.joint hi.toLive) (hi.ground hr)
    (partial_pad hi.apt) (partial_pad hj.apt) u
    (le_antisymm hi.apt.pal.2 hi.apt.pal.1)
    (le_antisymm hj.apt.pal.2 hj.apt.pal.1)
    hz c r (t.keys _)
  exact ⟨m.1, m.2⟩

variable {t} [Ring H]
variable [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [BookLaw] [Price.InitialAPI]
variable [Arch.ServiceAPI]

omit [BareLaw] in
theorem flashes (s' : t.Sponsor) (p' : t.Funded w U) :
    ∀ᶠ k in U.f,
      (t.card (w.flash k _) (w.stopPad D.R b k) (stopPay t.E p'.prime w b t.c k)).Active
        t.C (t.a/4) := by
  obtain ⟨N, rc⟩ := s'.radio
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  filter_upwards [(cupFeed D N hr p'.ok s'.short p'.fits p'.ci).hears,
    stop_funds p'.prime t.c s'.summer p'.ok s'.short p'.fits p'.fare,
    p'.award] with k hk m award
  have hear : Heard D N b (w.flash k _) (w.stopPad D.R b k) := hk
  have age := hear.aged hr
  have bench := s'.summer.sunny.law.base.bench age
  obtain ⟨ch, M, hM, base⟩ := m
  have f := base.mono bench
    ((orth b.face).tube_subset_ctube (orth b.face).base_mem) hM
  obtain ⟨c, pay⟩ := s'.reserves (t.venue _) bench _ ch f
  have fill : (t.keys MainIdx).Full := t.knob.full_pull _ s'.full
  exact active age fill (rc.adjusts hear) c s'.positive s'.small (award pay)

variable [BUP.Law] [SplitLaw]

theorem report (s' : t.Sponsor) (p' : t.Funded w U) :
    (t.posted w U p'.prime).Capped t.C ∧
    ∃ R : I → SSP.Panel Λ (MainIdx → H),
      (∀ᶠ k in U.f, (R k).Active t.C (t.a/4)) ∧
      ∀ f, Tendsto (fun k => (R k).score (fun l y => f l ⟨k, y⟩)) U.f
        (𝓝 ((t.posted w U p'.prime).score f)) := by
  obtain ⟨N, rc⟩ := s'.radio
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  have hit := flashes s' p'
  have d := dues_of_sleeve (cup_reads p'.prime t.c s'.summer p'.ok s'.short p'.fits p'.ci)
  have out := t.relayScore hr rc s'.tube
    (cupFeed D N hr p'.ok s'.short p'.fits p'.ci)
    (stopPay t.E p'.prime w b t.c)
    (hit.mono fun _ m => m.1)
    d
  exact ⟨out.1, _, hit, out.2⟩
