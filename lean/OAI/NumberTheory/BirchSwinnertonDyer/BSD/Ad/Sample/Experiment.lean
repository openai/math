module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs

/-!
# Sampling interface

A `Draw` at one scale consists of an ambient thermal world (including all
replicas), together with a Galois conjugation and Puiseux parameters. An
`Experiment` measures a distance involving the corresponding action. `CanSample`
is the statement that draws for different packets can be coordinated to make
macro measurements equal, for low-cost experiments. `canSample` proves this form
of the matching result of Ad H.9.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open H H.Row Flat _root_.Filter Filter Topology
open scoped Classical

universe u v

variable {p : Place} {A : Slot}

structure Draw (p : Place) where
  g : GalAbs ℚ
  z : ℕ → ℂ
  H : TF Base (AlgebraicClosure ℚ)
  triv : H.Triv
  realizes : H.Realizes
  σ : ℕ → (AlgebraicClosure ℚ →+* ℂ)
  P : ∀ i : ℕ, Price Base (p.lam i)
  fits : ∀ i, (P i).Fits H (σ i)

namespace Draw

@[expose, instance_reducible]
def ambient (a : Draw p) : Ambient :=
  ⟨p, a.H, a.triv, a.realizes, a.σ, a.P, a.fits⟩

structure On (a : Draw p) (ρ : ℝ) (S : Set (GalAbs ℚ)) : Prop where
  mem : a.g ∈ S
  circle (i : ℕ) : ‖a.z i‖ = ρ

variable [Live A]

/-- Evaluation, up to eventual equality, as a gate when possible. -/
def gate (a : Draw p) (G : Mat A A Poly) : Gate a.ambient.env A A :=
  if h : ∃ u : Gate a.ambient.env A A, Agrees p G a.g a.z u.change then
    h.choose
  else Gate.refl A

theorem gate_agrees (a : Draw p) {G : Mat A A Poly} {s}
    (w : Works p G a.g a.z s) :
    Agrees p G a.g a.z (a.gate G).change := by
  have h : ∃ u : Gate a.ambient.env A A, Agrees p G a.g a.z u.change := by
    obtain ⟨u,hu,h1,h2⟩ := w
    exact ⟨⟨u,.tame h1.tame h2.tame⟩,hu⟩
  rw [gate,_root_.dite_eq_left h]
  exact h.choose_spec

theorem gate_cost (a : Draw p) {G : Mat A A Poly} {s}
    (w : Works p G a.g a.z s) :
    p.Cost (a.gate G).change.mat s ∧ p.Cost (a.gate G).change.inv s :=
  (a.gate_agrees w).cost w

end Draw

@[expose] section

/-- Two possibly hot factors and a cold spectator. All slots are live.
The slot A need not carry a chosen Live instance here. -/
structure Template (A : Slot) where
  X : Slot
  Y : Slot
  Z : Slot
  [liveX : Live X]
  [liveY : Live Y]
  [liveZ : Live Z]
  tx : ℝ
  ty : ℝ
  perm : Reindex (X * Y * Z) A

attribute [instance] Template.liveX Template.liveY Template.liveZ

namespace Template

def point [Live A] (T : Template A) (a : Ambient) : Core a.env A :=
  T.perm ◂ₛ (a.ghz T.X 0 T.tx ⊗ₛ a.ghz T.Y 0 T.ty ⊗ₛ (0 : Core _ T.Z))

/-- Temperature control using the rate of the entire template. -/
structure Cool (T : Template A) (p : Place) (c : ℝ) : Prop where
  tx_nonneg : 0 ≤ T.tx
  ty_nonneg : 0 ≤ T.ty
  tx_le : T.tx * Real.sqrt (p.rate A) ≤ c
  ty_le : T.ty * Real.sqrt (p.rate A) ≤ c

theorem Cool.mono {T : Template A} {c c'} (h : T.Cool p c) (le : c ≤ c') :
    T.Cool p c' :=
  ⟨h.tx_nonneg, h.ty_nonneg, h.tx_le.trans le, h.ty_le.trans le⟩

end Template

structure Experiment where
  A : Slot
  [liveA : Live A]
  source : Template A
  target : Template A
  G : Mat A A Poly

attribute [instance] Experiment.liveA

namespace Experiment

def measure (E : Experiment) (a : Draw p) : ℝ :=
  dist ((E.source.point a.ambient).act (a.gate E.G)) (E.target.point a.ambient)

/-- Control uniformly on all packets. Two costs: M-height scale
and R-distance scale (parameters m and r include constant prefactors). -/
structure Bounded (E : Experiment) (p : Place) (K : SubNF) (ρ : ℝ)
    {ι : Type u} (S : ι → Set (GalAbs ℚ)) (m r : ℝ) : Prop where
  rated : p.Rated E.A
  rate_le : p.rate E.A ≤ m
  source : E.source.Cool p r
  target : E.target.Cool p r
  affordable : Affordable p K E.G m
  works (i : ι) (g) (mem : g ∈ S i) (z) (circle : ∀ l, ‖z l‖ = ρ) :
    Works p E.G g z r

namespace Bounded

variable {E : Experiment} {K : SubNF} {ρ : ℝ} {ι : Type u} {S : ι → Set (GalAbs ℚ)}
  {m r : ℝ}

theorem mono {m' r'} (h : E.Bounded p K ρ S m r)
    (hm : m ≤ m') (hr : r ≤ r') :
    E.Bounded p K ρ S m' r' :=
  ⟨h.rated, h.rate_le.trans hm, h.source.mono hr, h.target.mono hr,
    h.affordable.mono hm, fun i g hg z hz => (h.works i g hg z hz).mono hr⟩

theorem works_at {i} {a : Draw p}
    (h : E.Bounded p K ρ S m r) (ha : a.On ρ (S i)) :
    Works p E.G a.g a.z r :=
  h.works i _ ha.mem _ ha.circle

end Bounded
end Experiment

/-- Joint selection statement.

Outer scales n along U. Height scale M, distance scale R (large),
inverse density d (`Thick`). K finite over ℚ, radius ρ. Main arithmetic
requirement: d*M/R tends to zero. Any packets satisfying thickness and
countably many experiments satisfying bounds. Draws can be coordinated
to give the same limits (of scaled distances) in every packet. -/
def CanSample : Prop :=
  ∀ (p : Place) (U : Ultrafilter ℕ) (_ : (U : Filter ℕ) ≤ atTop)
    (K : ℕ → SubNF) (ρ d M R : ℕ → ℝ)
    {ι : Type u} (S : ℕ → ι → Set (GalAbs ℚ)),
  (∀ n, 0 < ρ n) →
  (∀ n, 0 < R n) →
  (∀ n i, (S n i).Nonempty) →
  (∀ᶠ n in U, FiniteDimensional ℚ (K n) ∧ ρ n < 1 ∧ 1 ≤ d n ∧ 1 ≤ M n ∧
    ∀ i, Thick (K n) (S n i) (d n)) →
  Tendsto (fun n => d n * M n / R n) U (𝓝 0) →
  ∀ {J : Type v} [Countable J] (E : J → ℕ → Experiment),
  (∀ j, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in U,
    (E j n).Bounded p (K n) (ρ n) (S n) (C * M n) (C * R n)) →
  ∃ a : ι → ℕ → Draw p, (∀ i n, (a i n).On (ρ n) (S n i)) ∧
    ∀ j, ∃ x : ℝ, ∀ i,
      Tendsto (fun n => (E j n).measure (a i n) / R n) U (𝓝 x)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
