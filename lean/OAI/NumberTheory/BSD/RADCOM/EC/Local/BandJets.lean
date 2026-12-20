module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Natural
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Band

/-!
# Jet matrices over smooth local models

Rows are actual jet functionals in the model's normalized local frames.
Proper-length prefixes are split-surjective; also stacked prefixes for
distinct reductions and proper total length. See service `BandStack`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Matrix

variable (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  (P : E.Proj A) (n k : ℕ)

namespace Curve

@[expose]
def bandJets : Matrix (Fin k) (Fin n) A :=
  Matrix.of fun i j => E.jet P i (E.band A n j)

theorem bandJets_mulVec (x) (i) :
    (E.bandJets P n k *ᵥ x) i = E.jet P i (E.bandSec A n x) := by
  rw [Matrix.mulVec, dotProduct, bandSec_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

theorem bandJets_van (x) :
    E.bandJets P n k *ᵥ x = 0 ↔ E.Van P k (E.bandSec A n x) := by
  rw [van_iff_seq, show E.bandJets P n k *ᵥ x = E.jetSeq P k (E.bandSec A n x)
    from funext (bandJets_mulVec _ _ _ _ x)]

variable {B : Type} [CommRing B] [IsLocalRing B] [E.Smooth B]

theorem map_bandJets (f : A →+* B) [IsLocalHom f] :
    (E.bandJets P n k).map f = E.bandJets (P.map f) n k := by
  ext i j
  rw [Matrix.map_apply, bandJets, Matrix.of_apply,
    ←jet_extend P (E.band_mem ..), extend_band]
  rfl

theorem bandJets_van_map {f : A →+* B} (hf : Function.Injective f) (x) :
    E.bandJets P n k *ᵥ x = 0 ↔ E.Van (P.map f) k (E.bandSec B n (f ∘ x)) := by
  rw [bandJets_van, ←van_extend_iff_of_injective P (E.bandSec_mem ..) hf, extend_bandSec]

end Curve

/-- Stacked rank theorem for unary jets over local models. -/
class BandStack : Prop where
  surj {ι : Type} [Fintype ι]
      (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
      (P : ι → E.Proj A)
      (hP : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
      {n : ℕ} (k : ι → ℕ) (hk : ∑ i, k i < n)
      (y : ∀ i, Fin (k i) → A) :
      ∃ x, ∀ i, E.bandJets (P i) n (k i) *ᵥ x = y i

namespace Curve

variable [BandStack] {n k : ℕ}

theorem bandJets_surjective (hk : k < n) :
    Function.Surjective (E.bandJets P n k).mulVec := by
  intro y
  obtain ⟨x,hx⟩ := BandStack.surj E (fun _ : Unit => P)
    (Function.injective_of_subsingleton _) (fun _ => k) (by simpa using hk) (fun _ => y)
  exact ⟨x, hx ()⟩

theorem bandJets_stack_surjective {ι : Type*} [Fintype ι]
    (P : ι → E.Proj A)
    (hP : Function.Injective fun i => (P i).map (IsLocalRing.residue A))
    (k : ι → ℕ) (hk : ∑ i, k i < n)
    (y : ∀ i, Fin (k i) → A) :
    ∃ x, ∀ i, E.bandJets (P i) n (k i) *ᵥ x = y i := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨x,hx⟩ := BandStack.surj E (P ∘ e) (hP.comp e.injective)
    (fun j => k (e j)) ((e.sum_comp _).trans_lt hk) (fun j => y (e j))
  exact ⟨x, fun i => by obtain ⟨j,rfl⟩ := e.surjective i; exact hx j⟩

end Curve
end OAI.NumberTheory.BSD.RADCOM
