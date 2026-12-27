module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Mass.Impl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Geometry

/-!
Estimates and replica instances for use in transfer arguments.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MvPolynomial

namespace BSD.P3.Jump
open BSD.Common.Hodge

variable {p : Nat.Primes} {ι : Type} [Fintype ι] {a : ι → Marker.Ori} {d : ℝ} {k : ℕ}

theorem mass_nonneg (X : Mlat p ι) : 0 ≤ mass a d k X := by
  unfold mass
  positivity

theorem mass_mono {X Y : Mlat p ι} (h : cube p a k ⊓ X ≤ Y) :
    mass a d k X ≤ mass a d k Y := by
  exact Mass.mass_mono h

theorem mass_le (X : Mlat p ι) : mass a d k X ≤ max d 0 := by
  exact Mass.mass_le X

theorem mass_top (hk : 0 < k) : mass a d k (⊤ : Mlat p ι) = max d 0 := by
  exact Mass.mass_top hk

/-- If coordinates detect all classes in the depth quotient, the lattice mass
is bounded above by the coordinate mass. -/
theorem mass_le_coord {X : Mlat p ι} (hd : 0 ≤ d)
    {α : Type} [Fintype α] (c : α → MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)
    (h : ∀ f ∈ cube p a k, ∀ i, ‖c i f‖ ≤ 1)
    (hdet : ∀ f ∈ cube p a k ⊓ X, (∀ i, ↑((k : ℝ) * d) ≤ valp p (c i f)) →
      f ∈ tailLat p a d k) :
    mass a d k X ≤ d * Fintype.card α / boxCount a k := by
  exact Mass.mass_le_coord hd c h hdet

/-- If one can realize each unit vector of coordinates in a lattice, the
mass is bounded below by the coordinate mass. -/
theorem coord_le_mass {X : Mlat p ι} (hk : 0 < k)
    {α : Type} [Fintype α] [DecidableEq α]
    (c : α → MvPolynomial ι (Cp p) →ₗ[Cp p] Cp p)
    (h : ∀ f ∈ cube p a k, ∀ i, ‖c i f‖ ≤ 1)
    (hlift : ∀ i, ∃ f ∈ cube p a k ⊓ X, ∀ j, c j f = if j = i then 1 else 0) :
    d * Fintype.card α / boxCount a k ≤ mass a d k X := by
  exact Mass.coord_le_mass hk c h hlift

theorem tendsto_mass (u : Ultrafilter ℕ) (a : ι → Marker.Ori) (d : ℝ)
    (X : ℕ → Mlat p ι) :
    Tendsto (fun k => mass a d k (X k)) (u : Filter ℕ) (𝓝 (limitMass u a d X)) := by
  exact Mass.tendsto_mass u a d X

/-- Weighted coefficient bounds imply valuation bounds on the triangular region,
up to a constant independent of degree (handling fixed residual exponents). -/
theorem Tri.region_bound (T : Tri ι (Cp p)) (w : ι → ℝ) :
    ∃ C : ℝ, ∀ s, ∀ f ∈ T.level w s, ∀ x ∈ T.region w,
      ↑(s - C) ≤ valp p (eval x f) := by
  exact GA.region_bound T w

variable {u : Ultrafilter ℕ}

theorem TriTest.q_tests (hu : (u : Filter ℕ) ≤ atTop) (a : ι → Marker.Ori)
    (c : TriTest p ι) : c.q ∈ tests u a c.level := by
  obtain ⟨C, hC⟩ := c.T.region_bound c.w
  intro b hb
  change b < c.b at hb
  apply hu
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (C / (c.b - b)))] with k hk f hf x hx
  refine le_trans (WithTop.coe_le_coe.mpr ?_) (hC (k * c.b) f hf.2 x hx)
  linarith [(div_le_iff₀ (sub_pos.mpr hb)).mp hk]

theorem replica_levels (hu : (u : Filter ℕ) ≤ atTop) (a : ι → Marker.Ori)
    {α : Type} [Finite α] (c : α → TriTest p ι) : Replica u a (levels c) := by
  intro d _ ε hε
  refine ⟨α, inferInstance, c, fun i => ?_, le_add_of_nonneg_right hε.le⟩
  apply tests_anti _ ((c i).q_tests hu a)
  exact Eventually.of_forall fun k => inf_le_right.trans (iInf_le _ i)

theorem replica_top (hu : (u : Filter ℕ) ≤ atTop) (a : ι → Marker.Ori) :
    Replica u a (fun _ => (⊤ : Mlat p ι)) := by
  let c : Empty → TriTest p ι := Empty.elim
  have h : levels c = fun _ => ⊤ := funext fun k => by simp [levels]
  rw [← h]
  exact replica_levels hu a c

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
