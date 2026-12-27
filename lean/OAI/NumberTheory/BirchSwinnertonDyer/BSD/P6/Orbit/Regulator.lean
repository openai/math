module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Regulator of a single orbit in the split-at-infinity case
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit

open NumberField

open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]

abbrev Ch (G : Type) [CommGroup G] := G →* ℂˣ

def pair : G ≃* Ch G :=
  (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm

scoped instance : Fintype (Ch G) :=
  Fintype.ofEquiv _ pair.toEquiv

theorem card_Ch : Fintype.card (Ch G) = Fintype.card G :=
  (Fintype.card_congr pair.toEquiv).symm

theorem ch_sum [DecidableEq G] (g : G) :
    ∑ ξ : Ch G, (ξ g : ℂ) = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  split
  · rename_i h
    simp [h, card_Ch]
  rename_i h
  obtain ⟨η, hη⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ h
  have hn : (η g : ℂ) ≠ 1 := fun e ↦ hη (Units.ext e)
  rw [← mul_eq_zero_iff_left (sub_ne_zero.mpr hn)]
  rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun ξ => rfl

abbrev Away (G : Type) [One G] := {g : G // g ≠ 1}

section Fourier
open Matrix Finset

private theorem kernel (a b : Away G) :
    ∑ ξ : Away (Ch G), ((ξ.val a : ℂ) - 1) * (ξ.val b.val⁻¹ : ℂ) =
      if a = b then (Fintype.card G : ℂ) else 0 := by
  have h := Fintype.sum_eq_add_sum_subtype_ne
    (fun ξ : Ch G => ((ξ a : ℂ) - 1) * (ξ b.val⁻¹ : ℂ)) 1
  rw [MonoidHom.one_apply, Units.val_one, sub_self, zero_mul, zero_add] at h
  rw [← h]
  simp only [sub_mul, one_mul, ← Units.val_mul, ← map_mul, sum_sub_distrib,
    ch_sum, mul_inv_eq_one, inv_eq_one, Subtype.val_inj, b.property, _root_.ite_false, sub_zero]

private theorem eigen (f : G → ℂ) (a : G) (ξ : Ch G) :
    ∑ b : Away G, (f (a⁻¹ * b.val) - f b) * ((ξ b : ℂ) - 1) =
      ((ξ a : ℂ) - 1) * ∑ g, (ξ g : ℂ) * f g := by
  have h := Fintype.sum_eq_add_sum_subtype_ne
    (fun b : G => (f (a⁻¹ * b) - f b) * ((ξ b : ℂ) - 1)) 1
  rw [map_one, Units.val_one, sub_self, mul_zero, zero_add] at h
  rw [← h]
  conv_lhs => simp only [sub_mul, sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.mulLeft a) _, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Units.val_mul]
  ring

/-- Pairing away from the trivial character. -/
def offset : Away G ≃ Away (Ch G) :=
  pair.toEquiv.subtypeEquiv (fun x => by
    change x ≠ 1 ↔ pair x ≠ 1
    exact not_congr (@MulEquiv.map_eq_one_iff G (Ch G) _ _ pair x).symm)

/-- Truncated Fourier matrix on augmentation hyperplane. -/
@[expose] def tuning (G : Type) [CommGroup G] [Fintype G] : Matrix (Away G) (Away G) ℂ :=
  .of fun a i => ((offset i).val a : ℂ) - 1

@[expose] def counter (G : Type) [CommGroup G] [Fintype G] : Matrix (Away G) (Away G) ℂ :=
  .of fun i a => ((offset i).val a.val⁻¹ : ℂ)

theorem tuning_counter : tuning G * counter G = (Fintype.card G : ℂ) • 1 := by
  ext a b
  rw [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ← kernel, mul_apply]
  exact Fintype.sum_equiv offset _ _ (fun _ => rfl)

private theorem dft
    (f : G → ℂ) (M : Matrix (Away G) (Away G) ℂ)
    (hM : ∀ i j, M i j = f (i.val⁻¹ * j.val) - f j) :
    M.det = ∏ ξ : Away (Ch G), ∑ g, (ξ.val g : ℂ) * f g := by
  have h : (tuning G).det * (counter G).det ≠ 0 := by
    rw [← det_mul, tuning_counter, det_smul, det_one, mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let d (ξ : Away (Ch G)) := ∑ g, (ξ.val g : ℂ) * f g
  have hMX : M * tuning G = tuning G * diagonal (d ∘ offset) := by
    ext i j
    rw [mul_diagonal, mul_apply]
    simp only [hM]
    exact eigen f i (offset j)
  change M.det = ∏ ξ, d ξ
  apply mul_right_cancel₀ (left_ne_zero_of_mul h)
  rw [← det_mul, hMX, det_mul, det_diagonal, mul_comm]
  congr 1
  exact offset.prod_comp d

end Fourier

open InfinitePlace
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : G ≃* Gal(L/K)) (w : InfinitePlace L)

@[expose] def logVec (β : L) (g : G) : ℝ :=
  w.mult * Real.log (w (σ g β))

@[expose] def coeff (β : L) (ξ : Ch G) : ℂ :=
  ∑ g, (ξ g : ℂ) * logVec σ w β g

/-- Augmented orbit of units, together with torsion. -/
@[expose] def aug (u : G → (𝓞 L)ˣ) : Subgroup (𝓞 L)ˣ :=
  Subgroup.closure (Set.range u) ⊔ Units.torsion L

variable [IsGalois K L] [Subsingleton (InfinitePlace K)]

def places (hw : w.IsUnramified K) : G ≃ InfinitePlace L :=
  Equiv.ofBijective (fun g => (σ g)⁻¹ • w) (by
    constructor
    · intro g h e
      change (σ g)⁻¹ • w = (σ h)⁻¹ • w at e
      have hm : σ h * (σ g)⁻¹ ∈ MulAction.stabilizer Gal(L/K) w := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, e, smul_inv_smul]
      rw [hw.stabilizer_eq_bot, Subgroup.mem_bot, mul_inv_eq_one] at hm
      exact σ.injective hm.symm
    · intro w'
      obtain ⟨τ, rfl⟩ := exists_smul_eq_of_comap_eq (k := K) (w := w) (w' := w')
        (Subsingleton.elim _ _)
      exact ⟨σ.symm τ⁻¹, by simp⟩)

omit [Fintype G] in
theorem places_eq (hw : w.IsUnramified K) (g : G) :
    places σ w hw g = (σ g)⁻¹ • w := by rfl

@[expose] def sheet (u : Away G → (𝓞 L)ˣ) : Matrix (Away G) (Away G) ℝ :=
  .of fun i g => logVec σ w (u i) g

variable [NumberField L]

theorem sheet_det (hw : w.IsUnramified K) (u : Away G → (𝓞 L)ˣ) :
    (Subgroup.closure (Set.range u) ⊔ Units.torsion L).index * Units.regulator L =
      |(sheet σ w u).det| := by
  let I := {v : InfinitePlace L // v ≠ w}
  let e : I ≃ Fin (Units.rank L) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    simp [I, Fintype.card_subtype_compl, Units.rank])
  let P := places σ w hw
  have hP : P 1 = w := by simp [P, places_eq]
  let q : I ≃ Away G := P.symm.subtypeEquiv (fun _ => by
    rw [ne_eq, ne_eq, Equiv.symm_apply_eq, hP])
  have he : Set.range (fun i => u (q (e.symm i))) = Set.range u :=
    (e.symm.trans q).surjective.range_comp u
  rw [← he, ← Units.regOfFamily_div_regulator,
    div_mul_cancel₀ _ (Units.regulator_ne_zero L), Units.regOfFamily_eq_det _ w e]
  rw [← Matrix.det_submatrix_equiv_self q (sheet σ w u)]
  congr 2
  ext i j
  have eq : j.val = (σ (q j))⁻¹ • w := by
    rw [← places_eq σ w hw]
    exact (P.apply_symm_apply j.val).symm
  rw [Matrix.of_apply, e.symm_apply_apply i]
  have hm : j.val.mult = w.mult := by rw [eq]; simp [InfinitePlace.mult, isReal_smul_iff]
  rw [hm, eq]
  rfl

omit [Fintype G] [NumberField L] in
private theorem full (u : G → (𝓞 L)ˣ) (h : u 1 = 1) :
    Subgroup.closure (Set.range (fun i : Away G => u i.val⁻¹)) ⊔ Units.torsion L = aug u := by
  refine congrArg (· ⊔ Units.torsion L) (le_antisymm ?_ ?_)
  · apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    rcases eq_or_ne g 1 with rfl|hne
    · rw [h]
      exact Subgroup.one_mem _
    exact Subgroup.subset_closure ⟨⟨g⁻¹, by simpa⟩, congrArg u (inv_inv g)⟩

theorem reg (hw : w.IsUnramified K) {β : L} (hβ : β ≠ 0)
    (u : G → (𝓞 L)ˣ) (hu : ∀ g, ((u g : 𝓞 L) : L) = σ g β / β) :
    (aug u).index * Units.regulator L = ∏ ξ : Away (Ch G), ‖coeff σ w β ξ‖ := by
  change ∀ g, algebraMap (𝓞 L) L (u g) = _ at hu
  have hu1 : u 1 = 1 := by
    apply Units.ext
    apply RingOfIntegers.coe_injective
    rw [hu, map_one, AlgEquiv.one_apply, div_self hβ, Units.val_one, map_one]
  let x (i : Away G) := u i.val⁻¹
  rw [← full u hu1, sheet_det σ w hw x,
    ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_prod]
  congr 1
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  refine dft (fun g => logVec σ w β g) _ ?_
  intro i j
  change ((w.mult * Real.log (w (σ j (algebraMap (𝓞 L) L (u i.val⁻¹)))) : ℝ) : ℂ) = _
  rw [hu, map_div₀, ← AlgEquiv.mul_apply, ← map_mul, mul_comm j.val i.val⁻¹,
    map_div₀, Real.log_div, mul_sub, Complex.ofReal_sub]
  · rfl
  all_goals simp [hβ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit
