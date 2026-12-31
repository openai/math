module

public import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
public import OAI.NumberTheory.Langlands.MGL.Level

/-!
# Positive levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace MGL

lemma exists_level_conj {m : ℕ} (hm : 0 < m) {S : Set G} (hS : IsCompact S) :
    ∃ d, 0 < d ∧ ∀ g ∈ S, ∀ k ∈ levelK n F d, g⁻¹ * k * g ∈ levelK n F m := by
  let f : G × FinGL n F → FinGL n F := fun p => ⟨p.1⁻¹ * p.2.val * p.1, by
    rw [mem_finGL_iff_arch, map_mul, map_mul, arch_coe_finGL, mul_one, map_inv,
      inv_mul_cancel]⟩
  have hf : Continuous f := ((continuous_fst.inv.mul continuous_snd.subtype_val).mul
    continuous_fst).subtype_mk _
  obtain ⟨U, V, -, hV, hU, h1, hw⟩ := generalized_tube_lemma hS
    (isCompact_singleton (x := (1 : FinGL n F)))
    ((isOpen_finLevel n F hm.ne').preimage hf) (by
      rintro ⟨g, k⟩ ⟨-, rfl : k = 1⟩
      change g⁻¹ * 1 * g ∈ levelK n F m
      simp)
  obtain ⟨d, hd, hdV⟩ := (basis_finLevel n F).mem_iff.mp
    (hV.mem_nhds (Set.singleton_subset_iff.mp h1))
  exact ⟨d, hd, fun g hg k hk =>
    hw (a := (g, ⟨k, (mem_levelK_iff.mp hk).1⟩)) ⟨hU hg, hdV hk⟩⟩

end MGL

namespace HilbRep

variable (π : HilbRep (MGL n (Adele F))) {m d : ℕ}

lemma exists_level (v : π.ASmooth) : ∃ m, 0 < m ∧ v ∈ π.aLevel m := by
  obtain ⟨m, hm, hv⟩ := (basis_finLevel n F).eventually_iff.mp (π.mem_aSub.mp v.property)
  exact ⟨m, hm, π.mem_aLevel.mpr fun k hk => hv (x := ⟨k, (mem_levelK_iff.mp hk).1⟩) hk⟩

lemma aLevel_mono (h : m ∣ d) : π.aLevel m ≤ π.aLevel d :=
  fun _ hv => π.mem_aLevel.mpr fun k hk => π.mem_aLevel.mp hv k (levelK_le h hk)

lemma aLevel_eventually_fixed (hm : 0 < m) :
    ∀ᶠ k : FinGL n F in 𝓝 1, ∀ v ∈ π.aLevel m, π.aρ k v = v :=
  (basis_finLevel n F).eventually_iff.mpr
    ⟨m, hm, fun k hk _ hv => π.mem_aLevel_iff.mp hv k hk⟩

lemma mem_aSub_of_level (hm : 0 < m) {v : π.arch.Smooth}
    (hv : v.val ∈ π.fixed (levelK n F m)) : v ∈ π.aSub :=
  π.mem_aSub.mpr ((basis_finLevel n F).eventually_iff.mpr
    ⟨m, hm, fun _ hk => hv _ hk⟩)

lemma exists_level_mapsTo (hm : 0 < m) {S : Set G} (hS : IsCompact S) :
    ∃ d, 0 < d ∧ ∀ (π : HilbRep G), ∀ g ∈ S, Set.MapsTo (π.aρ g) (π.aLevel m) (π.aLevel d) := by
  obtain ⟨d, hd, h⟩ := exists_level_conj hm hS
  exact ⟨d, hd, fun π g hg _ hv => π.aρ_mem (h g hg) hv⟩

end HilbRep

end OAI.NumberTheory.Langlands
