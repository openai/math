module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Dense
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.RankCircuits.EC.Residue

/-!
# Dense points over valuation rings in algebraically closed fields
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space IsLocalRing

variable (E : Curve) {K : Type} [Field K] [IsAlgClosed K]

theorem dense_val (V : ValuationSubring K) : (E.X V).Dense Set.univ := by
  have := OAI.NumberTheory.RankCircuits.EC.residue_closed V
  apply dense_of_residue
  refine Set.Infinite.of_image (fun P => P.x) (Set.infinite_univ.mono ?_)
  rintro t _
  obtain ⟨x,rfl⟩ := residue_surjective t
  let r : V := x^3 + E.a * x + E.b
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (V.subtype r) (n := 2) (by decide)
  have hyV : y ∈ V := by
    by_cases e : y = 0
    · rw [e]; exact V.zero_mem
    rcases V.mem_or_inv_mem y with h|h
    · exact h
    rw [← inv_mul_cancel_left₀ e y, ← sq, hy]
    exact mul_mem h r.property
  have hon : E.On x ⟨y,hyV⟩ := V.subtype_injective (by rw [map_pow]; exact hy)
  refine ⟨_, ⟨ofValue (X := E.X V) (Proj.affine _ _ hon), Set.mem_univ _, rfl⟩, ?_⟩
  dsimp only
  rw [value_ofValue, Proj.map_affine]
  rfl

theorem dense_powX_val (V : ValuationSubring K) {ι : Type} (c : ι → Color) :
    (E.powX V c).Dense Set.univ :=
  (Dense.pi fun i => ((c i).curve E).dense_val V).mono (Set.subset_univ _)

end OAI.NumberTheory.BSD.RADCOM.Curve
