module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Count

/-!
# Inertial elements over a domain
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon

variable (R : Type) [CommRing R] [Countable R] [IsNoetherianRing R]
  {K : Type} [Field K] [Algebra R K]

/-- Inertia element: fixes some geometric point of the absolute
integral closure. No point specified. -/
@[expose]
def Inertial (σ : Gabs K) : Prop :=
  ∃ (x : (spec R).Pt) (u : Branch K x), u.act σ = u

variable {R}

private theorem top_mem (x : (spec R).Pt) (a : R) :
    a ∈ x.top.asIdeal ↔ x.ring a = 0 := by
  unfold Land.Pt.top
  rw [← pt_ring_scm x]
  change (¬ IsUnit (x.ring a)) ↔ _
  simp

/-- Every proper ideal of R⁺ vanishes along a branch over a closed point. -/
theorem branch_zero (I : Ideal (Plus R K)) (p : I ≠ ⊤) :
    ∃ (x : (spec R).Pt) (_ : IsClosed {x.top}) (u : Branch K x),
      I ≤ RingHom.ker u.ring := by
  let J := I.comap (algebraMap R _)
  obtain ⟨m, mx, jm⟩ := J.exists_le_maximal (mt Ideal.comap_eq_top_iff.mp p)
  obtain ⟨x, hx⟩ := (spec R).top_surjective ⟨m, inferInstance⟩
  obtain ⟨u, k, e⟩ := lift_ac_over x.ring I fun r hr =>
    (top_mem x _).mp (by rw [hx]; exact jm hr)
  refine ⟨x, ?_, ⟨u, e⟩, k⟩
  rw [hx]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr mx

theorem Inertial.closed {σ : Gabs K} (h : Inertial R σ) :
    ∃ (x : (spec R).Pt) (_ : IsClosed {x.top}) (u : Branch K x), u.act σ = u := by
  obtain ⟨_, u, e⟩ := h
  obtain ⟨x, c, v, k⟩ := branch_zero (RingHom.ker u.ring) (RingHom.ker_ne_top _)
  refine ⟨x, c, v, Branch.ext (RingHom.ext fun a => ?_)⟩
  change v.ring (Plus.act R σ a) = _
  rw [← sub_eq_zero, ← map_sub]
  apply k
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact congrArg (fun u => u.ring a) e

theorem inertial_field (σ : Gabs K) [Countable K] (h : Inertial K σ) : σ = 1 := by
  obtain ⟨x, u, e⟩ := h
  have inj : Function.Injective u.ring := by
    rw [RingHom.injective_iff_ker_eq_bot]
    refine bot_unique fun z hz => ?_
    change z = 0
    apply Subtype.ext
    by_contra ne
    let w : Plus K K := ⟨_, Algebra.IsIntegral.isIntegral z.val⁻¹⟩
    have : z*w = 1 := Subtype.ext (mul_inv_cancel₀ ne)
    exact one_ne_zero (by
      rw [← map_one u.ring, ← this, map_mul, RingHom.mem_ker.mp hz, zero_mul])
  ext a
  let z : Plus K K := ⟨a, Algebra.IsIntegral.isIntegral _⟩
  exact congrArg Subtype.val (inj (show u.ring (Plus.act K σ z) = _ from
    congrArg (fun u => u.ring z) e))

theorem Box.Lives.inertial [Countable K] [IsFractionRing R K] {A : Box (spec R)} (a : A.Lives)
    (p : Pin K) (σ : Gabs K) (h : Inertial R σ) (r) :
    (Box.pull (germPt R K) A).gal p σ r = r := by
  obtain ⟨_, _, e⟩ := h
  exact a.inertia_plus _ _ _ e _

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
