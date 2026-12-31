module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.CapRoll
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.CarrySalary

/-! # Check-in

Once the room prices have been identified with those at an indicated fine
stamp at every valid costume, the activation lemmas transfer. For assumptions
`pays`, `carries` the intended inputs are `Album.Clerk.salaried` and
`Album.Clerk.carries` at that stamp; see `LatticeModifications.Author.ClerkLaw`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Lander Author Emission AG AG.Space BoxOffice

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {b : Album x U} [Serre.Available.{0}]
  [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale] [WTProgram (l.roster Unit)]

variable [DayLaw] [WTBasicAPI (l.roster Unit)]

lemma lobby_of
    {r : Sash g l floor} {M : ℝ}
    {a : b.Snap} {j : ℕ} {c : Face} (slot : c.slots = {j})
    {d : Wall.Dial (g.arcForm l) c} (valid : d.Valid) (basis : d.Basis M)
    {k : Diadem (g.arcRise l)} (ready : k.A.WTReady)
    {f : Creator (g.arcForm l)} (degree : f.j = g.clock.totalDim / 2)
    (uw : f.Underwritten k.A)
    (grown : b.run.years.Grown U b.run.buttons (fun _ => g.clock.totalDim) c a.m)
    (payroll : ∀ ly n, (k.A.alcove d).Bounty ((b.run.years.resize ly).venue U n c a.m))
    (pays : ∀ ly, (b.run.years.resize ly).Grown U b.run.buttons
      (fun _ => g.clock.totalDim) c a.m →
      ∀ n, (payroll ly n).Pays (tariff (c.light fun _ => g.clock.totalDim)))
    (carries : ∀ ly ly', b.run.years.Enlarges U ly ly' b.run.buttons
      (fun _ => g.clock.totalDim) c a.m →
      ∀ n, (payroll ly n).Carries (payroll ly' n)
        (b.run.years.enlarge U ly ly' n c a.m) 1)
    (agrees : ∀ ly, (b.run.years.resize ly).Grown U b.run.buttons
      (fun _ => g.clock.totalDim) c a.m →
      ∀ n w, r.room a n ly j c w = f.salary (payroll ly n) (l.weightsUnit w)) :
    r.Lobby a j c M := by
  have staff ly (h : (b.run.years.resize ly).Grown U b.run.buttons
      (fun _ => g.clock.totalDim) c a.m) n :
      ((b.run.years.resize ly).venue U n c a.m).Staffed :=
    (h.choose_spec.lights n).staffed
  refine ⟨grown, ?_, ?_⟩
  · intro ly h n
    rw [funext (agrees ly h n), ← degree]
    refine g.rolled_caps l _ uw valid basis (staff ly h n) ?_
    simpa [Face.light, slot] using pays ly h n
  · intro ly ly' he n w Z
    rw [agrees ly he.src, agrees ly' he.tgt]
    rw [← (carries ly ly' he n).salary ready valid
      (staff ly he.src n) (staff ly' he.tgt n) (pays ly he.src n) (pays ly' he.tgt n)]
    rw [DG.DMap.collect_one]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash
