module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.PtCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Period
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Accessor

/-!
# Compatibility of geometric realizations with pullbacks, products and base change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open TensorProduct Filter Function ExtQ Sing CategoryTheory
open scoped _root_.Topology Common.Analytic

variable {R S : Type} [CommRing R] [CommRing S]

namespace Dia

variable (D E : Dia (QP R)) (b : R →+* Qbar)

local notation "incl" => qbarComplex.toRingHom

theorem attachBC (a : R →+* S) (t : S →+* Qbar) :
    (D.realize (t.comp a)).Hom ((D.bc a).realize t)
      LinearMap.id (seat t) := by
  apply (D.loom_realize (t.comp a)).weave.bc a t ((D.bc a).loom_realize t).weave
  intro x hx
  exact ((D.bc a).mem_realize_D t x).mpr ((D.mem_realize_D (t.comp a) x).mp hx)

variable {D E} in
theorem Hom.attachHom {k} (f : D.Hom E k) :
    (E.realize b).Hom (D.realize b)
      ((f.pt (arch b)).B ℚ).overQ (seat b) := by
  apply (D.loom_realize b).weave.hom f (E.loom_realize b).weave
  intro x hx
  obtain ⟨y,hy⟩ := (E.mem_realize_D b x).mp hx
  rw [D.mem_realize_D b,inflate_B, ← hy]
  exact ⟨_,per_dR (f.bc b) incl y⟩

theorem attachPair :
    (D.realize b).Pair (E.realize b) ((D.tensor E).realize b)
      (D.ptCup E (arch b) ℚ).overQ (seat b) := by
  apply (D.loom_realize b).weave.pair (E.loom_realize b).weave
    ((D.tensor E).loom_realize b).weave
  intro x y hx hy
  obtain ⟨u,hu⟩ := (D.mem_realize_D b x).mp hx
  obtain ⟨v,hv⟩ := (E.mem_realize_D b y).mp hy
  rw [(D.tensor E).mem_realize_D b,inflate_ptCup,← hu,← hv]
  have h := (D.bc b).per_dCup (E.bc b) incl u v
  rw [ptCup_bc] at h
  exact ⟨_,h⟩

end Dia

theorem QP.attachOne (X : QP R) (b : R →+* Qbar) :
    Rzn.unit.Hom (X.realize b)
      (LinearMap.toSpanSingleton ℚ _ (bOne (X.pt (arch b)) ℚ)) (seat b) := by
  apply Rzn.unit_hom <;> simp only [LinearMap.toSpanSingleton_apply,one_smul]
  · apply X.mem_realize_D_of b
    rw [inflate_emb,bCoeff_bOne]
    exact ⟨_,X.per_dOne _⟩
  · apply (X.mem_realize_W b _ _).mpr
    rw [inflate_emb,bCoeff_bOne]
    exact (X.MH_one _).1
  · apply (X.mem_realize_F b _ _).mpr
    rw [inflate_emb,bCoeff_bOne]
    exact (X.MH_one _).2.1
  · apply (X.mem_realize_G b _ _).mpr
    rw [inflate_emb,bCoeff_bOne]
    exact (X.MH_one _).2.2
  · filter_upwards [X.eventually_close (seat_drift b)] with g hg
    apply inflate_injective
    rw [X.inflate_realize_ρ,inflate_emb,bCoeff_bOne]
    exact X.gact_bCnst b _ hg 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
