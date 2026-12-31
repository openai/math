module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Forecast
public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastShift
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! Placed displacement trials as PM Alerts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type} [AddCommGroup D]
variable (a : Arena x t s U f D ι)


variable [OpenWater] [HarborCore]
variable {a}
variable (h : a.Manor) {β : a.Ballot}
variable {d : Term I D} {c : Challenge a.engine d} {b : TestCase a.engine D}
include h

omit h [VelocityKit] [OpenWater] [HarborCore] in
lemma star_sees {z} (r : b.Ready (a.edict β).st (a.edict β).roles) (u : b.Sees (a.edict β) z) :
    a.Star b z :=
  ⟨u.lit r,u.markedFee r,r.badge u.ok.toParcel u.useCtx⟩

lemma stars_go (r : b.Ready (a.edict β).st (a.edict β).roles)
    {z z'} (u : b.Sees (a.edict β) z) (u' : b.Sees (a.edict β) z')
    {g} (k : (a.edict β).program.Go false z z' g) :
    a.Stars b z z' g ∧ g.Uses U (a.edict β).region :=
  ⟨(((h.roof β).validates (a.rd.storage a.v a.j.L)).toAdmits.sees r u u' k).1,
    Loom.uses k⟩

lemma alerts_of_situated (v : c.Valid (a.edict β)) {d' : c.Next} (w : d'.OK (a.edict β))
    (f : d'.Situated (a.edict β) b)
    (ht : OrdLE a.old.st (b.caster.tag + d.tag).width ⊤
      (a.office.duo.hi (b.caster.tag + d.tag).yaw))
    (g : ∀ p, a.crew p → c.Solved p b.ctx ∧ d'.Exact p b.ctx) :
    a.Alerts b (a.edict β).region c := by
  let l := f.placed
  let r := l.ready
  have u := l.start.useCtx
  rw [Term.sheet_use] at u
  exact {
    bank := (h.basic β).bank
    stamp := r.stamp
    fresh := r.fresh
    apart := TestCase.caster_apart u
    start := star_sees r l.start
    port j := star_sees r (l.port j)
    dest k := star_sees r (l.dest k)
    tall := ht
    dyed := l.dyed h.key.aboard.toAdjusted (h.basic β) v
    aim k := stars_go h r l.start (l.dest k) (v.aim k)
    via j k := stars_go h r (l.port j) (l.dest k) (v.via j k)
    solved p hp := (g p hp).1
    continuation := ⟨d', fun k j =>
      (stars_go h r (l.dest k) (f.later j) (w.map k j)).1, fun p hp => (g p hp).2⟩ }

omit [OpenWater] [HarborCore] in
lemma has_rill (β : a.Ballot) :
    Nonempty (Rill (a.edict β) a.office) :=
  h.key.rill.elim fun r =>
    ⟨⟨r.width,r.white,r.live,r.small,r.low,r.tall⟩⟩

/-- Take a stair for a passing challenge. -/
lemma flurry (r : Rill (a.edict β) a.office) (v : c.Valid (a.edict β))
    (g : c.PassesPlus (a.edict β) r.d a.crew)
    {A} (u : Usage U a.old.st.K a.old.st.F (a.edict β).roles A) :
    ∃ s : Stair a.engine, s.Ready a.old.st (a.edict β).roles A ∧ c.Hosted (a.edict β) s ∧
      ∀ᶠ n in atTop, a.Alerts (s.sample (r.d d.tag n)) (a.edict β).region c := by
  let good := h.basic β
  obtain ⟨d',w,s,ready,f,hs⟩ := g.stair good v u
  refine ⟨s,ready,f.hosted,?_⟩
  filter_upwards [hs] with n hn
  have k := r.cash ready v.start.approaches.supports n
  refine alerts_of_situated h v w (f.situate good v w k (r.d_live ..)) ?_ (hn k)
  change OrdLE _ (r.d d.tag n + d.tag).width _ (a.office.duo.hi (r.d d.tag n + d.tag).yaw)
  rw [r.width_d,r.yaw_d]
  exact r.tall n

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
