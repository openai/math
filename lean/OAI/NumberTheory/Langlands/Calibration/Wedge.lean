module

public import OAI.NumberTheory.Langlands.Calibration.Floor
public import OAI.NumberTheory.Langlands.Calibration.Optimal
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.DeformationAPI.DeformAPI
public import OAI.NumberTheory.Langlands.Calibration.Together
import OAI.NumberTheory.Langlands.Calibration.Buffered
import OAI.NumberTheory.Langlands.Calibration.CleftLemmas
import OAI.NumberTheory.Langlands.Price.D

/-!
# Calibration in a wedge

We subtract the Euler charge of a probe from a reading's Euler charge.
Under aisle inclusion and domination hypotheses, the new reading itself
is a probe. See `Buffered` for the kernel bound directly with triangles;
we avoid passing to heart category ranks.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open LatticeModifications

open _root_.CategoryTheory Price Law ActionA

variable {C : TriCat.{0}}

public structure Wedge (P Q : Price C) (p b q c : ℝ) (w : C → ℝ) : Prop where
  after : p ≤ b
  narrow : b ≤ p+1
  supported : Supported P w p (b+1)
  small : ∀ ⦃X⦄, P.Ioc p b X → w X ≤ P.r p X
  lower : ∀ ⦃X⦄, P.High p X → Q.High q X
  upper : ∀ ⦃X⦄, Q.High (q+1) X → P.High b X
  pos : 0 < c
  charge (X : C) : turnIm q (Q.Z X) = c * (turnIm p (P.Z X) - chi w X)

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [EnvelopeAPI]

public class WedgeAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  floor {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C} {p b q c} {w} :
    Regular S → Wedge P Q p b q c w → Probe S (P.r p) → Probe S w → Probe S (Q.r q)

public theorem wedgeAPI [Lifting.DeformationAPI] [AllLengths A] [Calc]
    (join : JoinPrinciple A) : WedgeAPI A := by
  constructor
  intro C S P Q p b q c w reg d fl wt
  let t : Region S := ⟨fun _ => True, ⟨⟨trivial, fun _ _ x => x,
    fun _ _ x => x, fun _ _ x => x⟩, fun _ x => x⟩, fun _ x _ => x⟩
  have cut R : Cushion R t t := ⟨le_rfl, fun _ x => ⟨x,x⟩⟩
  have h : Buffered P Q p b q c w t := by
    refine ⟨d.after,d.narrow,d.supported,?_,d.lower,d.upper,d.pos,fun X _ => d.charge X⟩
    intro X _ k
    let u := P.cut p X
    rw [P.r_split p u]
    apply (wt.triangle u.ext).trans
    exact add_le_add (d.small ⟨u.high,u.low_A k⟩) (by
      rw [d.supported.low u.low]
      exact P.r_nonneg ..)
  exact (h.floor join (cut _) (cut _) (cut _) (cut _) reg fl
    (wt.gains t)).toProbe fun _ => trivial

end OAI.NumberTheory.Langlands.Calibration
