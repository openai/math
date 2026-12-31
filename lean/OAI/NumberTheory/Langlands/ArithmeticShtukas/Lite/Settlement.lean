module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ticker
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funding
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Table settlement

Explicit wage on table: bill from each cup's toll, pulled through
the fast/slow walk. Uniform cap, and raw match on annual keys.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite
noncomputable section

open _root_.CategoryTheory LatticeModifications _root_.Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {b : Spark g} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J} {w : Wave g s q p I}
open Emission Lab
variable {Λ H : Type}
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}

variable {field : J → Donor K} {Δ : Type} {A : UFrame Δ}
variable {ws : ∀ j, Wave g s q (field j) I}

omit [Serre.Available] in
lemma solvent_cap [Price.InitialAPI] {ι : Type} [Finite ι] {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
    (ci : U.CI) {V : I → Venue L} {d : ℕ}
    (v : ∀ᶠ i in U.f, (V i).P.Bench d) {z} (hz : z ∈ L.tube)
    {C} {x : ∀ i, (V i).C.Obj → ℂ}
    (c : ∀ᶠ i in U.f, ((V i).P.price z).Capped (x i) C) :
    Venue.Solvent U V x := by
  obtain ⟨s, p, e⟩ := (mem_tube.mp L.base_mem).exists_fitsC (z - L.base)
  refine ⟨⟨ci, inferInstance, _, v⟩, c.mono fun _ h => h.charge,
    C * Real.exp (6*d*(1+s)), ?_⟩
  filter_upwards [v, c] with i b h
  refine Venue.Funds.cost ?_ b (L.tube_subset_ctube L.base_mem)
    (L.tube_subset_ctube hz) p.le e h.nn
  intro X
  rw [b.fare_eq hz, Price.fare_m]
  exact h.bound X

namespace Ticker

variable (t : Ticker D o s q b Λ H)
variable [Finite Λ]
variable {t} [Ring H]
variable [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [BookLaw] [Price.InitialAPI]
variable [Arch.ServiceAPI]
variable [BUP.Law] [SplitLaw]

omit [BareLaw] [Finite Λ] [StandardLaw] [Theme.GrowLaw] [CableKit] [BookLaw]
    [Arch.ServiceAPI] [BUP.Law] [SplitLaw] in
lemma sleeve (s' : t.Sponsor)
    {N} {x y} {i : D.R.Pad (spool U V)} {τ}
    (f : Feed (s := s) (q := q) D N b x i y τ)
    (v : ∀ k, t.wage (row D i τ k)) (c : ∀ᶠ k in U.f, t.cap _ (v k)) :
    (straight D o).D.ScanSleeve (X := U) (U' := fun _ => V) (D.R.years _)
      (.id _) b.face i.data (ledger D o b i τ v) v := by
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  have v := solvent_cap (V := fun k => t.venue (row D i τ k))
    f.ci (f.hears.mono fun _ h => s'.summer.sunny.law.base.bench (h.aged hr)) s'.tube c
  exact ⟨v, rfl⟩

abbrev settlement (t : Ticker D o s q b Λ H) (hp : ∀ j, (field j).p ∉ g.S₀)
    (ws : ∀ j, Wave g s q (field j) I) (U : UFrame I) (V : UFrame J) (A : UFrame Δ) :=
  t.card (timing ws Δ).glow (tableSlow U V A (D.traffic g.S₀ s) b ws)
    (slowPay t.E hp ws b t.c U V A)

/-- The yaw from foyer. -/
def Outbound (t : Ticker D o s q b Λ H)
    (ws : ∀ j, Wave g s q (field j) I) (U : UFrame I) (V : UFrame J) (A : UFrame Δ) : Prop :=
  Air t.r.here
    (t.r.listen (timing ws Δ).glow (tableSlow U V A (D.traffic g.S₀ s) b ws))
    ((D.traffic g.S₀ s).fly (tableBranch U V A) (timing ws Δ).wind)

theorem dispatch (s' : t.Sponsor) (book : ∀ j, t.Funded (ws j) U)
    (hp : ∀ j, (field j).p ∉ g.S₀) (V : UFrame J) (A : UFrame Δ) :
    t.Outbound ws U V A ∧
    (t.settlement hp ws U V A).price.Regular ∧
    (t.settlement hp ws U V A).Capped t.C ∧
    ∀ f : Λ → Telemetry.Table I J Δ → H,
      Tendsto (fun i : Head J Δ =>
        (t.posted (ws i.2.2) U (hp i.2.2)).score (fun l j => f l ⟨i, j⟩)) (headF V A).f
        (𝓝 ((t.settlement hp ws U V A).score f)) := by
  obtain ⟨N, rc⟩ := s'.radio
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  have ok j := (book j).ok
  have f := tableFeed D N hr ok s'.short (fun j => (book j).fits) V A
  have gen := s'.summer.sunny.gen subset_rfl s
  have go := tableSlow_journey ok gen.air hr gen.gUp s'.short s'.prime V A
  have hs : Heard D N b (timing ws Δ).glow (tableSlow U V A (D.traffic g.S₀ s) b ws) :=
    ⟨f.sees.toLive, go.leg.arrival⟩
  refine ⟨rc.air hs go, (s'.summer.sunny.law.base.bench (hs.aged hr)).regular s'.tube, ?_⟩
  have cap j : t.cap _ (cupPay t.E (hp j) (ws j) b t.c U) :=
    (report s' (book j)).1
  have scan := sleeve s' f (fun i => cupPay t.E (hp i.2.2) (ws i.2.2) b t.c U)
    (.of_forall fun i => cap i.2.2)
  have fast := t.relayScore hr rc s'.tube f _ (.of_forall fun i => cap i.2.2)
    (dues_of_sleeve scan)
  have slow := t.slowScore hr rc s'.tube hs f.sees (roll_le_table U V A) fast.1
    (w := slowPay t.E hp ws b t.c U V A) rfl
  refine ⟨slow.1, fun a => ?_⟩
  have e := fast.2 a
  rw [← slow.2] at e
  exact e

/-- The fast wage has the standard reimbursement law from posted wages. -/
theorem fast_sleeve (s' : t.Sponsor) (book : ∀ j, t.Funded (ws j) U)
    (hp : ∀ j, (field j).p ∉ g.S₀) (V : UFrame J) (A : UFrame Δ) :
    (straight D o).D.ScanSleeve (X := headF V A) (U' := fun _ => cupF U) (D.R.years _)
      (.id (tableF U V A)) b.face (tableFast D.R U V A b ws).data
      (fastPay t.E hp ws b t.c U V A)
      (fun i => cupPay t.E (hp i.2.2) (ws i.2.2) b t.c U) := by
  have f := tableFeed D 0 s'.summer.sunny.rUp (fun j => (book j).ok)
    s'.short (fun j => (book j).fits) V A
  exact sleeve s' f (fun i => cupPay t.E (hp i.2.2) (ws i.2.2) b t.c U)
    (.of_forall fun i => (report s' (book i.2.2)).1)
