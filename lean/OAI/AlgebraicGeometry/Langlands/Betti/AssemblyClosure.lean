module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.AlgebraicGeometry.Langlands.Betti.Bt.Contact
public import OAI.AlgebraicGeometry.Langlands.Betti.Z.API
public import OAI.AlgebraicGeometry.Langlands.Betti.Report
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HR
import OAI.AlgebraicGeometry.Langlands.Betti.World
import OAI.AlgebraicGeometry.Langlands.Betti.AnalyticClosure
import OAI.AlgebraicGeometry.Langlands.Betti.An.CClosure
import OAI.AlgebraicGeometry.Langlands.Betti.VClosure
import OAI.AlgebraicGeometry.Langlands.Betti.L.Closure
import OAI.AlgebraicGeometry.Langlands.Betti.Z.BaseTicket
import OAI.AlgebraicGeometry.Langlands.Betti.Nest.BClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

private theorem world :
    World := by
  exact world_of An.claims (Spine.geoAPI ℂ).toForms analyticClaim

private theorem victory :
    Report ∧ ∃ (T : HTheory ℂ ℂ) (F : T.Filtration) (f : Z.Map T Bt.theory),
      Z.Diamond F f := by
  have := concrete
  have := Spine.cartierAPI
  have := smoothMV
  obtain ⟨_,f,h⟩ := L.diamond (Spine.geoAPI ℂ) analyticClaim An.claims Spine.concert
    world.sink world.thin
  exact ⟨⟨h.duality.finite, h.duality.sp world,
    f,h.bijective,h.strict,h.natural⟩,
    _,_,_,h⟩

public theorem report : Report := by
  exact victory.1

variable [Concrete] {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℚ_[ℓ] ℂ]

private theorem ticket (w : Mu.Wheel (spec ℂ) ℓ) :
    Z.Ticket (Bt.adic w) := by
  have := Spine.wheelLaws
  exact Z.baseTicket (Spine.geoAPI ℂ) (RAdic.WheelLaws.laws w)

private theorem contact (w : Mu.Wheel (spec ℂ) ℓ) :
    ∃ η : Z.Map (Bt.adic w) Bt.theory, Bt.Contact η := by
  have := Spine.lynFacts
  have := Spine.lynBasis
  have := smoothMV
  exact Nest.contact An.claims SmoothMV.localExact w

public theorem adicComparison (w : Mu.Wheel (spec ℂ) ℓ) :
    ∃ η : Z.Map (Bt.adic w) Bt.theory, Bt.Contact η ∧ Z.Bijective η := by
  obtain ⟨_,_,_,h⟩ := victory.2
  obtain ⟨η,c⟩ := contact w
  exact ⟨η,c,(h.etale (ticket w) η c.natural (c.proj _)).bijective⟩

public theorem etaleHR (w : Mu.Wheel (spec ℂ) ℓ) :
    ((RAdic.theory (RAdic.chern w)).baseChange ℂ).HR := by
  obtain ⟨_,_,_,h⟩ := victory.2
  obtain ⟨η,c⟩ := contact w
  exact h.transfer world c.natural (h.etale (ticket w) η c.natural (c.proj _))

public theorem adicUniform :
    ∃ c : Z.Classes Bt.theory,
      ∀ (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] ℂ] (w : Mu.Wheel (spec ℂ) p),
        ∃ η : Z.Map (Bt.adic w) Bt.theory, Bt.Contact η ∧ Z.ScaleComparison c η := by
  obtain ⟨_,_,f,h⟩ := victory.2
  refine ⟨Z.normalized f, ?_⟩
  intro p _ _ w
  obtain ⟨η,c⟩ := contact w
  exact ⟨η,c,h.etale (ticket w) η c.natural (c.proj _)⟩

end OAI.AlgebraicGeometry.Langlands.Betti
