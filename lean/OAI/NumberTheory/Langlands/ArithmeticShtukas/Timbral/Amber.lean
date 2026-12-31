module

public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Yield
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Annals
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-! Era Aura certificate (statement format). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} (t : Timbral d)
open Filter _root_.Topology
open scoped Ac
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)
variable (z : I → Badge → ℕ) (A : Badges)

abbrev bids := ∀ i, t.YearCut (x i) (loc B S z A i)
abbrev Volume (r : ℝ) :=
  Tendsto (fun i => (x i).1.base.sched.harvest A) U.f (𝓝 r)

structure Aura (r : ℝ) : Prop where
  sky : t.Sky U x z A r
  clear {p : t.bids x z A} {w}
    {q : ∀ j : Host.Loft x, FCut d (loc B S z A j.1)} :
    Host.LoftStays U f x w →
    FAuth d (Host.loft U x) (Host.loftFloors x w) (fun j => z j.1) A r q →
    (∀ᶠ i in U.f, p i = t.combine (x i) (fun j => q ⟨i,j⟩)) →
    t.Auth U x z A r p
  replays {m : I → Cabin} (j : ∀ i, (m i).Reindex (x i).2)
    {p : t.bids x z A} {q : t.bids (fun i => ((x i).1, m i)) z A} :
    (∀ᶠ i in U.f, t.ReplaysFG (x i) (j i) (p i) (q i)) →
    t.Auth U x z A r p →
    t.Auth U (fun i => ((x i).1,m i)) z A r q
  ep (h : t.Valid) {a w g} :
    Host.Welcomes U f x a w g →
    Terrain.Fits f g →
    ∀ {p : t.bids x z A} {k : ∀ j : Host.Ix x, FCut d (loc B S z A j.1)},
    (∀ᶠ i in U.f, t.YearOn (x i) (p i)) →
    t.Auth U x z A r p →
    FAuth d (Host.era U x) (Host.floors x w) (fun j => z j.1) A r k →
    ∀ {e : I → ℝ} (_ : ∀ i, 1 ≤ e i) (pos : ∀ i, 0 < e i)
      (q : ∀ j : Host.Ix x, Plate d (loc B S z A j.1) (e j.1)),
    (∀ᶠ i in U.f, washYear (x i) h (fun j => a ⟨i,j⟩) (pos i) (genRed (e i) (p i))
      = t.pave (x i) (fun j => q ⟨i,j⟩)) →
    Tendsto (fun j => dist (q j) (genRed (e j.1) (k j)) /
      (e j.1 * (t.cap x z A).unit j.1)) (Host.era U x).f (𝓝 0)

structure Amber (l : S.Scope p) (y : ℕ → S.QuakeShape) : Prop where
  valid : t.Valid
  aura {I : Type} {U : UFrame I} {f x z A} :
    Host.Balmy U f x (Terrain.Fits f) → Terrain.On U f A z → A.slots.card = 1 →
    ∃ r, Volume U (l := l) (y := y) x A r ∧ t.Aura U f x z A r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
