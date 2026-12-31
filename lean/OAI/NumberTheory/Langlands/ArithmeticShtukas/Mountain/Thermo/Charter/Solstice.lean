module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-!
# Flash transport

Suppose a bare beacon is lit at a larger layout. Pull it down.
Other choices of operator (including across task labels) can
be used at destination.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Supply PIT Emission Stereo Filter _root_.CategoryTheory
open Cuisine Cache Sweep Probe Detect.Signal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
    {S : Theme I} {c : Crew K S}
variable [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {t : Twin} {m : S.Records} {o : Thermo t} {k j : Knapsack}
variable [MintLaw] [DG.RoofLaw] [CharterLaw]

namespace Thermo.Charter

variable {g : Grant Z c.years U m} {τ τ' : Task Z} {s : ℕ → ℕ}
variable (q : o.Charter c.p s g τ) (ac : o.Access c U m g τ)
include q ac


lemma uniqueS [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]
    (u : k.Sound) {z}
    {a b} (h : a ∈ (o.gift (k.perch c U t m) g τ).S z)
    (h' : b ∈ (o.gift (k.perch c U t m) g τ).S z) : Nonempty (a ≅ b) :=
  (Permit.of_license q.license u.toFits).carousel.uniqueS
    (q.alpine.base ac k u).plain h h'

lemma apex (u : k.Sound)
    (ac' : o.Access c U m g τ') (ap : τ.a = τ'.a) (mask : τ.mask = τ'.mask)
    {y y'} (e : y - τ.label = y' - τ'.label)
    {a b} (h : a ∈ (o.gift (k.perch c U t m) g τ).T y)
    (h' : b ∈ (o.gift (k.perch c U t m) g τ').T y') :
    let f := k.X.grow k.next.X c U t.fx m
    ∃ z, a.Square z f f ∧ b.Square z f f := by
  have q' : o.Charter c.p s g τ' := by
    obtain ⟨_, _, _⟩ := τ
    obtain ⟨_, _, _⟩ := τ'
    cases ap
    exact ⟨q.ready, q.pos, q.rate, q.tide, q.live, q.bountyX, q.bountyY⟩
  have host := q.hostel (Permit.of_license q.license u.toFits).layout
  exact (host.unison ap mask (ac k u) (ac' k u)).apex
    (q'.alpine.base ac' k u).crane e h h'


lemma lift (u : k.Sound) (u' : j.Sound) (same : k.Y = j.Y) (grow : k.X.Edge j.X)
    {y} {a} (h : a ∈ (o.gift (k.perch c U t m) g τ).T y) :
    let f := k.X.grow j.X c U t.fx m
    ∃ b ∈ (o.gift (j.perch c U t m) g τ).T y, a.Square b f f :=
  q.flex (Permit.of_license q.license u.toFits).layout
    (Permit.of_license q.license u'.toFits).layout
    (congrArg (·.layouts c) same)
    grow.growth (ac k u) (ac j u') h

lemma peak (u : k.Sound) (u' : j.Sound) (same : k.Y = j.Y) (grow : k.X.Edge j.X)
    (ac' : o.Access c U m g τ') (ap : τ.a = τ'.a) (mask : τ.mask = τ'.mask)
    {y y'} (e : y - τ.label = y' - τ'.label)
    {a b} (h : a ∈ (o.gift (k.perch c U t m) g τ).T y)
    (h' : b ∈ (o.gift (j.perch c U t m) g τ').T y') :
    let f := k.X.grow j.X c U t.fx m
    let i := j.X.grow j.next.X c U t.fx m
    ∃ z, a.Square z (f ≫ i) (f ≫ i) ∧ b.Square z i i := by
  obtain ⟨a', ha', v⟩ := q.lift ac u u' same grow h
  obtain ⟨z, ha, hb⟩ := q.apex ac u' ac' ap mask e ha' h'
  exact ⟨z, v.comp ha, hb⟩


/-- Pull back a bare-beacon tag from a larger layout and possibly
different label. The fee argument here may be arbitrary. Likewise the
cash argument (typically mask). -/
theorem flash [BareLaw] [EnlargeLaw]
    (u : k.Sound) (u' : j.Sound) (same : k.Y = j.Y) (grow : k.X.Edge j.X)
    (ac' : o.Access c U m g τ') (ap : τ.a = τ'.a) (mask : τ.mask = τ'.mask)
    {y y'} (e : y - τ.label = y' - τ'.label)
    {a b} (h : a ∈ (o.gift (k.perch c U t m) g τ).T y)
    (h' : b ∈ (o.gift (j.perch c U t m) g τ').T y')
    {w : Z} {G : Detect.Signal.Grid} {r : ℝ} {money}
    (lit : BareBeacon (heights (j.X.dial c U o.X m)) G (cashBow w b) money r) :
    BareBeacon (heights (k.X.dial c U o.X m)) G (cashBow w a)
      (money ∘ (k.X.grow j.X c U t.fx m).obj) r := by
  obtain ⟨z, ha, hb⟩ := q.peak ac u u' same grow ac' ap mask e h h'
  exact lit.apex
    (R := heights (j.next.X.dial c U o.X m))
    (fun t _ => Cargo.displays (grow.shows q.ready.x q.license.fx (imag t)))
    (fun t _ => Cargo.displays
      (u'.toFits.edge.shows q.ready.x q.license.fx (imag t)))
    ((Cargo.tracks ha w).iso (DG.DMap.hComp ..))
    (Cargo.tracks hb w)

end Thermo.Charter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
