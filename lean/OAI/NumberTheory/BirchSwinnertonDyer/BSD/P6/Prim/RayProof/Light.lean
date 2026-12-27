module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.Catch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Conductors for reciprocity symbols
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof

open Common
open Nat (Primes)

open NumberField Filter Topology

abbrev μ := Multiplicative QModZ

lemma detect {A : Type*} [CommGroup A] {x : A} (h : ∀ χ : A →* μ, χ x = 1) : x = 1 :=
  Additive.ofMul.injective (QModZ.eq_zero fun χ => h χ.toMultiplicativeRight)

lemma probe {A : Type*} [CommGroup A] {x : A} (H : Subgroup A)
    (h : ∀ χ : A →* μ, H ≤ χ.ker → χ x = 1) : x ∈ H :=
  (QuotientGroup.eq_one_iff _).mp (detect fun χ => h (χ.comp (QuotientGroup.mk' _)) (by
    intro a ha
    change χ (a : A ⧸ H) = 1
    rw [(QuotientGroup.eq_one_iff a).mpr ha, map_one]))

variable [Palette] {d : ℕ} (χ : GLabel d →* μ)

abbrev Lift := ArtinLift (χ.comp (key d))

lemma exists_lift : Nonempty (Lift χ) :=
  exists_artinLift _ ((lc_key d) (χ.ker : Set (GLabel d)))

variable {χ} (A : Lift χ)

open Classical in
def beam (w : FPlace gField) (x : w.Completion) : μ :=
  if h : x ≠ 0 then A.loc (.finite w) (Units.mk0 x h) else 1

theorem beam_val (w : FPlace gField) (x : w.Completionˣ) :
    beam A w x = A.loc (.finite w) x := by
  rw [beam,_root_.dite_eq_left x.ne_zero]
  exact congrArg _ (Units.ext rfl)

theorem beam_one (w) : beam A w 1 = 1 := (beam_val A w 1).trans (map_one _)

theorem beam_unram (w : FPlace gField) : w.inertia ≤ (χ.comp (key d)).ker ↔
    ∀ x, ‖x‖ = 1 → beam A w x = 1 := by
  rw [A.unram]
  constructor
  · intro h x hx
    rw [beam,_root_.dite_eq_left (norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero))]
    exact h _ hx
  intro h x hx
  rw [← beam_val A w x]
  exact h _ hx

-- As in [Artin](../../../Common/Bore/Artin.lean), use the range property, then
-- local power-surjectivity near one.
theorem dark (v : Place gField) (x : v.Completionˣ) :
    A.loc v x ^ Nat.card (GLabel d) = 1 := by
  obtain ⟨g,e⟩ := (A.range v).le (show A.loc v x ∈ (A.loc v).range from ⟨x,rfl⟩)
  rw [← e]
  change χ _ ^ _ = _
  rw [← map_pow,pow_card_eq_one',map_one]

variable [NeZero d]

lemma arch (v : IPlace gField) (x : v.Completionˣ) : A.loc (.infinite v) x = 1 := by
  have hv : ¬ v.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr
    (IsTotallyComplex.isComplex v.toInfinite)
  let i := v.equivComplex hv
  have hn : 0 < Nat.card (GLabel d) := Nat.card_pos
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (i x) hn
  obtain ⟨z,rfl⟩ := i.surjective z
  rw [← map_pow, i.injective.eq_iff] at h
  have hz : z ≠ 0 := fun e => x.ne_zero (by rw [← h,e, zero_pow hn.ne'])
  rw [← show Units.mk0 z hz ^ Nat.card (GLabel d) = x from Units.ext h,map_pow]
  exact dark ..

def Tight (d : ℕ) (w : FPlace gField) (r : ℝ) : Prop :=
  ∀ {χ : GLabel d →* μ} (A : Lift χ) {x y : w.Completion}, ‖x‖ = 1 → ‖y-x‖ ≤ r →
    beam A w y = beam A w x

lemma tight (w : FPlace gField) :
    ∀ᶠ r in 𝓝 (0:ℝ), Tight d w r := by
  have hn : Nat.card (GLabel d) ≠ 0 := Nat.card_pos.ne'
  have h := (hasStrictDerivAt_pow (Nat.card (GLabel d)) (1:w.Completion)).map_nhds_eq
    (by simp)
  rw [one_pow] at h
  obtain ⟨δ, hδ, inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (h ▸ range_mem_map) (compl_singleton_mem_nhds one_ne_zero))
  filter_upwards [ge_mem_nhds hδ] with r hr
  intro χ A x y hx hxy
  have nx := norm_ne_zero_iff.mp (ne_zero_of_eq_one hx)
  have hv : y/x ∈ Metric.closedBall 1 δ := by
    rw [Metric.mem_closedBall,dist_eq_norm,div_sub_one nx,norm_div,hx,div_one]
    exact hxy.trans hr
  obtain ⟨⟨z,e⟩,ne⟩ := inc hv
  have nz : z ≠ 0 := by
    intro hz
    exact ne (by rw [← e,hz]; exact zero_pow hn)
  let X := Units.mk0 x nx
  let Z := Units.mk0 z nz
  rw [show y = (Z ^ Nat.card (GLabel d) * X : w.Completionˣ) from
    ((eq_div_iff nx).mp e).symm,beam_val, map_mul,map_pow,dark,one_mul]
  exact (beam_val A w X).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof
