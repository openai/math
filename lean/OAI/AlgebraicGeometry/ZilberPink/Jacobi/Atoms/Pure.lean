module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.DyadicTransport

/-!
# A realized pure atom
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator

variable [DomainLaws] [PureDomainLaws]

structure Dress (s : System) (m : PointedDomain) (K : m.Level) where
  prime : m.Prime
  crisp : m.IntegralNeat K
  [q : QForm (m.Base s K)]
  shines : HasPeriodAtlas (prime.venue s crisp)
  shell : Pure.Shell (prime.venue s crisp) (Pure.dyadic m) (Dyadic.K m.P)

structure Flank (s : System) extends PointedDomain where
  K : toPointedDomain.Level
  dress : Dress s toPointedDomain K

variable {s : System}

namespace Flank
variable (b : Flank s)

abbrev X := b.Base s b.K
abbrev π : b.dom → b.X := b.proj s b.K
abbrev Γ := b.Gamma b.K
abbrev hp := b.dress.prime
abbrev venue := b.hp.venue s b.dress.crisp

scoped instance : QForm b.X := b.dress.q

abbrev shell := b.dress.shell

lemma cm (x : b.X) (hx : b.CM x) : QPt x := by
  obtain ⟨d,rfl,h⟩ := hx
  exact b.dress.shines.cm d h

lemma forms : Nonempty (Forms b.venue) := b.dress.shines.forms

lemma atlas : Nonempty (Atlas b.venue) := b.dress.shines.atlas

end Flank

def Dress.flank {m : PointedDomain} {K} (d : Dress s m K) : Flank s := ⟨m,K,d⟩

open scoped Flank

open Jacobi.Dyadic
lemma Flank.escape (b : Flank s) (blue : b.K = blue b.toPointedDomain)
    {x} (hx : QPt (b.π x)) (l : Fieldlet) {u : ℂˣ →* b.P} (test : Purity.Test u) :
    ∃ σ : GalC, Fixes σ l.E ∧ ∃ p : b.shell.Follows σ x x, ¬ Purity.Extends u (emb _ (b.shell.β p)) := by
  obtain ⟨m,K,d⟩ := b
  change K = Jacobi.blue m at blue
  subst K
  let := d.q
  exact Pure.escaped d.prime s d.shell d.shines.forms.some hx l test

lemma dress [PureDescent] {m : PointedDomain} (s : System) (hp : m.Prime) {K} (hc : m.IntegralNeat K)
    (small : K.val ≤ (blue m).val) : Nonempty (Dress s m K) := by
  obtain ⟨_,h⟩ := PureDescent.main _ (hp.bright s hc)
  exact ⟨⟨hp,hc,h,(Pure.transport hp s hc small h).some⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
