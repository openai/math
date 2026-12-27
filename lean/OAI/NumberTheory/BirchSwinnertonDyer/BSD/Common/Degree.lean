module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatMore

/-!
# Frobenius on coinduction, degree version

If the inclusion of decomposition groups maps degrees by multiplication
by the residue degree n, we can apply the expansion formula.
Covers both arithmetic and geometric Frobenius conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common


open Multiplicative _root_.Representation Representation

private theorem unique_residue (n : ℕ+) (z u : ZHat) (hu : u = 1 ∨ u = -1) :
    ∃! i : Fin n, ZHat.eval n (i.val • u) = ZHat.eval n z := by
  let e := ZHat.eval n
  let t := e z * e u
  have h : e u * e u = 1 := by rcases hu with rfl|rfl <;> simp
  refine ⟨⟨t.val, ZMod.val_lt _⟩, ?_, ?_⟩
  · change e (t.val • u) = e z
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    dsimp only [t]
    rw [mul_assoc, h, mul_one]
  · intro i hi
    change e (i.val • u) = e z at hi
    apply Fin.ext
    change i.val = (e z * e u).val
    rw [← hi, map_nsmul, nsmul_eq_mul, mul_assoc, h, mul_one, ZMod.val_natCast_of_lt i.isLt]

theorem inertiaCharpoly_coind_deg
    {G H : Type*} [Group G] [Group H] {k V : Type*} [Field k] [Infinite k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) (φ : H →* G) [FiniteDimensional k (coindV φ ρ)]
    (d : G →* Multiplicative ZHat) (e : H →* Multiplicative ZHat)
    (I : Subgroup G) (J : Subgroup H)
    (g : Subgroup.normalizer (I : Set G)) (h : Subgroup.normalizer (J : Set H)) (n : ℕ)
    (hn : 0 < n) (hI : I = d.ker) (hJ : J = e.ker)
    (hg : d g.val = ZHat.gen ∨ d g.val = ZHat.gen⁻¹)
    (he : Function.Surjective e) (hh : e h.val = d g.val)
    (hφ : ∀ a, d (φ a) = e a ^ n) :
    inertiaCharpoly (coind φ ρ) I g = (inertiaCharpoly ρ J h).expand k n := by
  subst I J
  apply inertiaCharpoly_coind
  · ext a
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker, hφ]
    simp [hn.ne']
  · simp [hφ, hh]
  · intro x
    refine (existsUnique_congr ?_).mp (unique_residue ⟨n,hn⟩ (d x).toAdd (d g.val).toAdd hg)
    intro i
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ZHat.eval_eq_zero_iff]
    simp only [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hφ, inv_mul_eq_one]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨a,ha⟩ := he (ofAdd z)
      refine ⟨a, ?_⟩
      rw [ha]
      rw [← nsmul_eq_mul] at hz
      exact (sub_eq_iff_eq_add.mp hz).symm
    · rintro ⟨a,ha⟩
      refine ⟨(e a).toAdd, ?_⟩
      rw [← nsmul_eq_mul]
      exact sub_eq_iff_eq_add.mpr ha.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
