module

public import OAI.NumberTheory.BirchSwinnertonDyer.exteriorPower.Exterior
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
# Characters and spectra of exterior powers

By the matrix-coefficient identity in [Exterior](../../exteriorPower/Exterior.lean), taking powers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Rho

open _root_.exteriorPower exteriorPower

variable {G : Type} [Group G] (V : Rho G)

/-- Exterior power. -/
def wedge (k : ℕ) : Rho G := .of (E := ⋀[ℂ]^k V) {
  toFun g := exteriorPower.map k (V.ρ g)
  map_one' := by rw [map_one]; exact map_id
  map_mul' x y := by rw [map_mul]; exact map_comp ..
}

variable (k : ℕ)

@[simp]
theorem dim_wedge : (V.wedge k).dim = V.dim.choose k :=
  finrank_eq ..

theorem pull_wedge {H : Type} [Group H] (f : H →* G) :
    (V.wedge k).pull f = (V.pull f).wedge k := rfl

theorem char_wedge (g : G) :
    (V.wedge k).char g = (V.roots g).esymm k :=
  trace_map_eq_esymm (V.ρ g) (IsAlgClosed.splits _) k

theorem roots_wedge (g : G) :
    (V.wedge k).roots g = ((V.roots g).powersetCard k).map Multiset.prod := by
  apply BSD.Common.eq_of_power_sums
  intro n
  rw [roots, ← BSD.Common.trace_pow, ← map_pow]
  change (V.wedge k).char (g ^ n) = _
  rw [char_wedge, roots, roots, map_pow, BSD.Common.roots_charpoly_pow,
    Multiset.esymm, Multiset.powersetCard_map]
  simp only [Multiset.map_map, Function.comp_def]
  have he (s : Multiset ℂ) : (s.map (· ^ n)).prod = s.prod ^ n := by
    simpa using Multiset.prod_map_pow (m := s) (f := id) (n := n)
  simp_rw [he]

theorem scalar_wedge {g : G} {z : ℂ} (h : V.ρ g = z • (1 : Module.End ℂ V)) :
    (V.wedge k).ρ g = z ^ k • (1 : Module.End ℂ (V.wedge k)) := by
  change exteriorPower.map k (V.ρ g) =
    z ^ k • (LinearMap.id : Module.End ℂ (⋀[ℂ]^k V))
  rw [h, map_smul_homogeneous]
  exact congrArg _ map_id

theorem ker_le_wedge : V.ρ.ker ≤ (V.wedge k).ρ.ker := by
  intro g h
  change (V.wedge k).ρ g = 1
  change V.ρ g = 1 at h
  simpa using scalar_wedge V k (g := g) (z := 1) (by simpa)

theorem wedge_twist (χ : G →* ℂ) :
    (V.twist χ).wedge k = (V.wedge k).twist (χ ^ k) := by
  suffices ((V.twist χ).wedge k).ρ = ((V.wedge k).twist (χ ^ k)).ρ from
    congrArg of this
  apply MonoidHom.ext
  intro g
  change exteriorPower.map k (χ g • V.ρ g) =
    (χ ^ k) g • exteriorPower.map k (V.ρ g)
  rw [map_smul_homogeneous, MonoidHom.pow_apply]

omit [Group G] in
private theorem det_mem {n : ℕ} (A : Subalgebra ℂ (G → ℂ))
    (M : G → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, (fun g => M g i j) ∈ A) :
    (fun g => (M g).det) ∈ A := by
  let P : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => ⟨_, h i j⟩
  have he : (P.det : G → ℂ) = fun g => (M g).det := by
    ext g
    exact ((Pi.evalAlgHom ℂ (fun _ : G => ℂ) g).comp A.val).map_det P
  exact he ▸ P.det.prop

theorem coeff_mem_wedge (A : Subalgebra ℂ (G → ℂ))
    (h : ∀ (v : V) (e : Module.Dual ℂ V), (fun g => e (V.ρ g v)) ∈ A)
    (v : V.wedge k) (e : Module.Dual ℂ (V.wedge k)) :
    (fun g => e ((V.wedge k).ρ g v)) ∈ A := by
  let b := Module.finBasis ℂ V
  let I := Set.powersetCard (Fin (Module.finrank ℂ V)) k
  let c : Module.Basis I ℂ (V.wedge k) := b.exteriorPower k
  let f (i j : I) := fun g => LinearMap.toMatrix c c ((V.wedge k).ρ g) i j
  have hf (i j : I) : f i j ∈ A := by
    change (fun g =>
      LinearMap.toMatrix (b.exteriorPower k) (b.exteriorPower k)
        (exteriorPower.map k (V.ρ g)) i j) ∈ A
    simp_rw [toMatrix_map_apply]
    apply det_mem
    intro p q
    simp_rw [Matrix.submatrix_apply, LinearMap.toMatrix_apply]
    exact h _ (b.coord _)
  have hu (j : I) :
      (fun g => e ((V.wedge k).ρ g (c j))) ∈ A := by
    have he :
        (fun g => e ((V.wedge k).ρ g (c j))) = ∑ i, e (c i) • f i j := by
      funext g
      calc
        _ = e (∑ i, f i j g • c i) := by
          simp only [f, LinearMap.toMatrix_apply, Module.Basis.sum_repr]
        _ = _ := by simp [mul_comm]
    rw [he]
    exact A.sum_mem fun i _ => A.smul_mem (hf i j) _
  have he : (fun g => e ((V.wedge k).ρ g v)) =
      ∑ j, c.repr v j • (fun g => e ((V.wedge k).ρ g (c j))) := by
    funext g
    conv_lhs => rw [← c.sum_repr v]
    simp [-Module.Basis.sum_repr]
  rw [he]
  exact A.sum_mem fun j _ => A.smul_mem (hu j) _

end BSDSpec.Trace.Rho

namespace BSDSpec.Trace

open Polynomial

theorem esymm_ext {R : Type*} [CommRing R] [IsDomain R] {s t : Multiset R}
    (hc : s.card = t.card) (h : ∀ k, s.esymm k = t.esymm k) : s = t := by
  rw [← roots_multiset_prod_X_sub_C s, ← roots_multiset_prod_X_sub_C t]
  simp_rw [Multiset.prod_X_sub_X_eq_sum_esymm, hc, h]

theorem map_esymm {F R S : Type*} [CommSemiring R] [CommSemiring S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (s : Multiset R) (k : ℕ) :
    f (s.esymm k) = (s.map f).esymm k := by
  simp_rw [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map,
    Multiset.map_map, Function.comp_def, map_multiset_prod]

end BSDSpec.Trace

end OAI.NumberTheory.BirchSwinnertonDyer
