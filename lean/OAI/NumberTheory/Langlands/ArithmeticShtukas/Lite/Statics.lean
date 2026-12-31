module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Collision
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Wages
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Ticker

/-!
# Returning silently

Operational form of the static test. A play at the Cup which (as a
play, **not its spike**) can travel by air from the dais for a silent
prime-level upgrade has zero-money readings in `posted`.

Requires the Era geometry Triangle.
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
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}

structure Triangle (D : Street g K L) (S : Finset Nat.Primes) (b : Spark g)
    (e : Upgrade (D.G g.S₀ s) (D.G S s))
    (w : Wave g s q p I) (U : UFrame I) (j : D.R.Pad (labF U)) : Prop where
  direct : Journey b (D.traffic g.S₀ s) w.lab.glow (labBranch U) w.lab.sked.wind j
  second : Telemetry.Leg (w.labShift U (D.traffic S s))
    ((D.G S s).coupon _) (D.R.coupon _) g.dimensions
    ((D.G S s).gPatch (b.both _)) (gentle D.R w.lab b) b.union (e.dais b) j

namespace Ticker

variable (t : Ticker D o s q b Λ H)

def Spelling (e : Upgrade (D.G g.S₀ s) (D.G S s))
    (w : Wave g s q p I) (U : UFrame I) (j : D.R.Pad (labF U)) (f : Telemetry.Cup I → H) :=
  ∃ a, Arch.Tune (w.labShift U (D.traffic S s)) b.face (e.dais b).data j.data
    a ((t.keys _).note (fun i => f i.2))

variable [Finite Λ]
variable {t} [Ring H]
variable [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [BookLaw] [Price.InitialAPI]
variable [Arch.ServiceAPI]
variable [BUP.Law] [SplitLaw]

lemma playback (s' : t.Sponsor) (p' : t.Funded w U)
    {j : D.R.Pad (labF U)} (hj : (solid D.R w.lab b).Apt b.union b.union j)
    (hjt : j.tempo ≤ labTempo U) :
    let v := fromLab t.E p'.prime w b t.c U j
    t.cap j v ∧ ∀ f : Λ → Telemetry.Cup I → H,
      (t.posted w U p'.prime).score f =
        (t.card w.lab.glow j v).score (fun l i => f l i.2) := by
  obtain ⟨N, rc⟩ := s'.radio
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  have row := (report s' p').1
  have feed := labFeed D N hr p'.ok s'.short p'.fits
  have cap : t.cap _ (cupPay t.E p'.prime w b t.c U) := row
  have d := dues_of_sleeve (lab_reads p'.prime t.c s'.summer p'.ok s'.short p'.fits)
  have fast := t.relayScore hr rc s'.tube feed
    (fun _ => cupPay t.E p'.prime w b t.c U) (.of_forall fun _ => cap) d
  have slow := t.slowScore hr rc s'.tube ⟨feed.sees.toLive, hj⟩ feed.sees hjt fast.1
    (w := fromLab t.E p'.prime w b t.c U j) rfl
  refine ⟨slow.1, fun f => ?_⟩
  rw [slow.2]
  have a := fast.2 (fun l i => f l i.2)
  exact tendsto_nhds_unique tendsto_const_nhds a

theorem mute (s' : t.Sponsor) (p' : t.Funded w U)
    {hS : g.S₀ ⊆ S} {hp : p.p ∉ S}
    (driver : Chauffeur t.E s hS p hp)
    (tips : Offline t.E b s hS p hp t.c)
    {e : Upgrade (D.G g.S₀ s) (D.G S s)} {j : D.R.Pad (labF U)}
    (he : e.OK S (D.traffic g.S₀ s) (D.traffic S s))
    (tri : Triangle D S b e w U j)
    {f : Λ → Telemetry.Cup I → H} (spell : ∀ l, t.Spelling e w U j (f l)) :
    ((t.posted w U p'.prime).score f).2 = 0 := by
  obtain ⟨N, rc⟩ := s'.radio
  have hr : RUp D.R D.q := s'.summer.sunny.rUp
  have hj := tri.direct.leg.arrival
  have ht : j.tempo ≤ labTempo U := by
    rw [tri.direct.leg.roll]
    exact roll_le_lab U
  have heard : Heard D N b w.lab.glow j :=
    ⟨(labFeed D N hr p'.ok s'.short p'.fits).sees.toLive, hj⟩
  have move : Journey b (D.traffic g.S₀ s) w.lab.glow
      ((UFrame.Branch.id _).trans (labBranch U)) w.lab.sked.wind j := by
    rw [UFrame.Branch.id_trans]
    exact tri.direct
  have air := rc.air heard move
  have gen := s'.summer.sunny.gen hS s
  have gen₀ := s'.summer.sunny.gen subset_rfl s
  have ch := he.chains (labBranch U) w.lab.sked.wind
    ⟨p'.ok.lab.ok.sked.stabilizes, _, p'.ok.lab.soars hp⟩
  have first := (he.leg gen₀.gUp gen.gUp s'.short).air b.nonempty b.sub_union
  have second := tri.second.air b.nonempty b.sub_union
  have direct := move.leg.air b.nonempty b.sub_union
  have grid := playback s' p' hj ht
  have et : (e.dais b).tempo = mainTempo := Tempo.roll_id _
  have silent := collision s'.summer driver tips p'.ok s'.short p'.fits tri.second hj et
  rw [grid.2 f]
  choose a tune using spell
  have z := check_silent air ch first second direct s'.tube grid.1.charge silent tune
  exact z
