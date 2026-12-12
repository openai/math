module

public import OAI.NumberTheory.Transcendence.Groups.Arith.VLe
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureAtoms

/-!
# Pure seats API.

On `hp : m.Prime`, assuming `[DomainLaws] [PureDomainLaws]` (the two blackboxes to prove):
* `hp.stage` and `hp.venue`
* `hp.bright`, `hp.hecke`
* `hp.lights`, further properties.
We use `PureDomain` and `PeriodQuotient`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Analytic AG Set Filter Topology OAI.NumberTheory.Transcendence.MumfordTate PurePeriod

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Operator

namespace PointedDomain

variable (m : PointedDomain)

abbrev toric := {x | (m.h x).Toric}

abbrev flag (x : m.dom) : Spec.Filtration m.P.n := (m.h x).F

abbrev movesMat : m.moves →* m.P.Mat :=
  (Units.coeHom _).comp (m.P.std.comp m.moves.subtype)

/-- Polarization, stage ingredients, arithmetic properties. -/
structure PureDomainData where
  B : Spec.Pairing m.P.n
  rat : B.IsRat
  isom (g) : B.Isom (m.movesMat g)
  pure (x) : B.Pure (m.flag x)
  eqvt (g : m.moves) (x) : m.flag (g • x) = Spec.push (m.movesMat g) (m.flag x)
  horiz {I : Type} [Fintype I] (f : (I → ℂ) → m.dom) (z) :
    HolAt f z → OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (m.flag ∘ f) z
  inj : Function.Injective m.flag

  nonempty : Nonempty m.P.n
  simply : SimplyConnectedSpace m.dom
  real : m.D.plus = m.P.pts ℝ
  seed (x) : (m.h x).PureSeed
  dense : connectedComponent (1 : m.moves) ⊆ closure (m.rats : Set m.moves)
  compact (C : ℝ) : IsCompact
    {g : m.moves | ‖m.movesMat g‖ ≤ C ∧ ‖m.movesMat (g⁻¹)‖ ≤ C}
  powers (g : m.moves) : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ connectedComponent 1
  span : Submodule.span ℂ (m.movesMat '' connectedComponent 1) = ⊤
  mono (K) : Groups.zClosure (m.Gamma K : Set m.P) = univ

  elliptic : ∃ h : m.rats, ∀ᶠ g : m.rats in 𝓝 h, ∃ x ∈ m.toric, g.val • x = x
  stable (g) : g ∈ m.rats → MapsTo (fun x => g • x) m.toric m.toric
  centralizer (x) (hx : x ∈ m.toric) (b : m.P.Mat) :
    (∀ g ∈ m.rats, g • x = x → Commute (m.movesMat g) b) →
      ∀ p v, v ∈ m.flag x p → b *ᵥ v ∈ m.flag x p

variable {m} [DomainLaws]

/-- PureDomain from pure seat. -/
abbrev PureDomainData.stage (l : PureDomainData m) : PureDomain where
  n := m.P.n
  nonempty := l.nonempty
  D := m.dom
  t2 := DomainLaws.t2 m
  simply := l.simply
  o := m.pt
  cm := m.toric
  G := m.moves
  H := m.rats
  r := m.movesMat
  B := l.B
  F := m.flag
  cont x := by
    have := DomainLaws.continuous_act m
    exact continuous_id.smul continuous_const
  hol g := DomainLaws.hol_act m g.val
  trans := DomainLaws.transitive m
  dense := l.dense
  continuous := Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  compact := l.compact
  r_rat g hg := by
    intro σ hσ
    exact congrArg Units.val (mem_subpoints.mp (show g.val ∈ m.P.pts ℚ from hg) σ hσ)
  powers g _ := l.powers g
  span := l.span
  elliptic := by
    obtain ⟨h,hh⟩ := l.elliptic
    exact ⟨h, hh.mono (by rintro g ⟨x,-,hx⟩; exact ⟨x,hx⟩)⟩
  isom := l.isom
  B_rat := l.rat
  pure_F := l.pure
  eqvt := l.eqvt
  horiz := l.horiz
  fibers w := (finite_singleton w).preimage l.inj.injOn
  cm_ne := by
    obtain ⟨h,hh⟩ := l.elliptic
    obtain ⟨x,hx,-⟩ := hh.self_of_nhds
    exact ⟨x,hx⟩
  cm_stable := l.stable
  cm_centralizer := l.centralizer

/-- PeriodQuotient from pure seat at crisp level. -/
abbrev PureDomainData.venue (l : PureDomainData m) (s : System) {K} (hc : m.IntegralNeat K) :
    PeriodQuotient l.stage where
  X := m.Base s K
  smooth := DomainLaws.smooth hc s
  qp := DomainLaws.qp m s K
  p := m.proj s K
  Γ := m.deck K
  rat g hg := m.Gamma_rat K (show g.val ∈ m.Gamma K from hg)
  integral g hg i j := by
    obtain ⟨a,ha⟩ := hc.integral (show g.val ∈ m.Gamma K from hg)
    refine ⟨a.val i j, ?_⟩
    simpa using congrArg (fun b => b.val i j) ha
  neat g hg A hA := by
    obtain rfl := Units.ext (show A.val = g.val.val.val from hA)
    exact hc.neat _ hg
  free g hg _ h := Subtype.ext (DomainLaws.free hc (show g.val ∈ m.Gamma K from hg) h)
  surj := DomainLaws.proj_surj m s K
  fiber x y := by
    refine (DomainLaws.proj_fiber m s K x y).trans ⟨?_, ?_⟩
    · rintro ⟨g,hg,h⟩
      exact ⟨⟨g, m.Gamma_moves K hg⟩,hg,h⟩
    · rintro ⟨g,hg,h⟩
      exact ⟨g.val,hg,h⟩
  cover := DomainLaws.cover hc s
  hol := DomainLaws.proj_hol m s K
  inverse := DomainLaws.inv hc s

end PointedDomain

/-- Full graph Hecke correspondence conclusion. -/
def CompleteHecke {a : PureDomain} (V : PeriodQuotient a) (g : a.G) : Prop :=
  ∃ E : Hecke V g, HasHeckeForms E.U ∧
    (∀ k, k ∈ E.U.Γ ↔ k ∈ V.Γ ∧ g * k * g⁻¹ ∈ V.Γ) ∧
    VLe V.Γ E.U.Γ ∧ VLe V.Γ (E.U.Γ.map (MulAut.conj g).toMonoidHom)

/-- Pure seats API. -/
class PureDomainLaws : Prop where
  get [DomainLaws] {m : PointedDomain} : m.Prime → ∃ l : m.PureDomainData,
    ∀ (s : System) {K} (hc : m.IntegralNeat K), HasHeckeForms (l.venue s hc) ∧
      ∀ g ∈ l.stage.H, CompleteHecke (l.venue s hc) g

namespace PointedDomain.Prime

variable [DomainLaws] [PureDomainLaws] {m : PointedDomain} (hp : m.Prime)

/-- PureDomainData of a prime seat. -/
def lights (hp : m.Prime) : m.PureDomainData := (PureDomainLaws.get hp).choose

/-- PureDomain of a prime seat. -/
abbrev stage := hp.lights.stage

/-- PeriodQuotient of a prime seat and crisp level. -/
abbrev venue (s : System) {K} (hc : m.IntegralNeat K) := hp.lights.venue s hc

theorem bright (s : System) {K} (hc : m.IntegralNeat K) : HasHeckeForms (hp.venue s hc) :=
  ((PureDomainLaws.get hp).choose_spec s hc).1

theorem hecke (s : System) {K} (hc : m.IntegralNeat K) {g} (hg : g ∈ hp.stage.H) :
    CompleteHecke (hp.venue s hc) g :=
  ((PureDomainLaws.get hp).choose_spec s hc).2 g hg

end PointedDomain.Prime
