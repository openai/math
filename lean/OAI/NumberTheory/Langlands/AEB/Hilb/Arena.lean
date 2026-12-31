module

public import OAI.NumberTheory.Langlands.AutLevel
public import OAI.NumberTheory.Langlands.AEB.Hilb.Samples
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The little group

We use `K` times an arbitrary positive level. Every K-finite vector of finite
level is locally finite for this group and satisfies our corner condition.

We don't put a Lie action on such vectors on sight! Later we'll show they're
smooth, as a consequence of the corner.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open Langlands
open Langlands.MGL _root_.NumberField Filter Topology

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

def arena (K : Subgroup (ArchGL n F)) (m : ℕ) : Subgroup (MGL n (Adele F)) :=
  K.comap arch ⊓ (finLevel n F m).comap MGL.finite

lemma split (g : MGL n (Adele F)) :
    g = (MGL.finite g).val * ofArch (arch g) := by
  rw [← (commute_ofArch _ (MGL.finite g).property).eq, ofArch_mul_finite]

/-- The Hilbert-vector conditions. -/
structure Warm (π : HilbRep (MGL n (Adele F))) (K : Subgroup (ArchGL n F)) (x : π) : Prop where
  kFinite : π.arch.KFinite K x
  eventually : ∀ᶠ g : FinGL n F in 𝓝 1, π.ρ g x = x

variable {π : HilbRep (MGL n (Adele F))} {K : Subgroup (ArchGL n F)} {x : π}


lemma kFinite_fin {g : MGL n (Adele F)} (hg : g ∈ FinGL n F)
    (h : π.arch.KFinite K x) : π.arch.KFinite K (π.ρ g x) := by
  have hi : π.arch.Intertwines π.arch (π.ρ g) := by
    intro a y
    change π.ρ g (π.ρ (ofArch a) y) = π.ρ (ofArch a) _
    rw [← π.ρ_mul, ← (commute_ofArch a hg).eq, π.ρ_mul]
  exact hi.kFinite h

lemma kFinite_rt {g : MGL n (Adele F)} (hg : arch g ∈ K)
    (h : π.arch.KFinite K x) : π.arch.KFinite K (π.ρ g x) := by
  rw [split g, π.ρ_mul]
  exact kFinite_fin (MGL.finite g).property (h.ρ hg)

lemma Warm.finite (h : Warm π K x) (m : ℕ) : x ∈ (π.res (arena K m)).finitePart := by
  let f (g : finLevel n F m) := π.ρ g.val.val x
  have hl : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).mpr fun g => ?_
    have ht : Tendsto (fun k : finLevel n F m => g.val⁻¹ * k.val) (𝓝 g) (𝓝 1) := by
      simpa using! ((continuous_const (y := g.val⁻¹)).mul continuous_subtype_val).tendsto g
    filter_upwards [ht.eventually h.eventually] with k hk
    exact π.ρ_injective (g.val.val⁻¹) (by dsimp only [f]; rw [π.ρ_inv_ρ, ← π.ρ_mul]; exact hk)

  have : Finite (Set.range f) := hl.range_finite.to_subtype
  let V (z : Set.range f) : Submodule ℂ π := (π.arch.res K).cyclic z.val
  have hv (z) : (V z).FG := by
    rcases z with ⟨_, g, rfl⟩
    exact kFinite_fin g.val.property h.kFinite
  refine (π.res _).mem_finitePart_of_mem (Submodule.fg_iSup V hv) ?_
  rintro ⟨g, hg, hk⟩
  change π.ρ g x ∈ _
  let z : Set.range f := ⟨_, (show finLevel n F m from ⟨MGL.finite g, hk⟩), rfl⟩
  rw [← ofArch_mul_finite g, π.ρ_mul]
  exact Submodule.mem_iSup_of_mem z ((π.arch.res K).ρ_mem_cyclic ⟨_, hg⟩ z.val)

/-- Conjugate to the standard maximal compact. -/
def Standard (K : Subgroup (ArchGL n F)) : Prop :=
  ∃ a : ArchGL n F, ∀ g, g ∈ K ↔ ∀ v, (a * g * a⁻¹) v ∈ maxK n v.Comp

lemma Warm.corner [HasFlath] [HasArchAdmissibility] [HasNonarchAdmissibility]
    [HasSphericalLine] {P : HilbDual (MGL n (Adele F))} {y : P.rep}
    (h : Warm P.rep K y) (hk : Standard K) {m : ℕ} (hm : 0 < m) :
    Corner (P.rep.res (arena K m)) y := by
  obtain ⟨a, ha⟩ := hk
  obtain ⟨d, hd, fix⟩ := (basis_finLevel n F).eventually_iff.mp h.eventually
  have le : levelK n F (m * d) ≤ FinGL n F := levelK_le_finGL _
  refine adelic_corner P _ (h.finite _) (Nat.mul_pos hm hd) ?_ ?_ (ofArch a)
    (fun _ hg => (commute_ofArch a (le hg)).symm) ?_
  · intro g hg
    lift g to FinGL n F using le hg
    change arch g.val ∈ K ∧ MGL.finite g.val ∈ finLevel n F m
    rw [arch_coe_finGL, finite_coe_finGL]
    exact ⟨K.one_mem, levelK_le (dvd_mul_right ..) hg⟩
  · intro g hg
    exact fix (show (⟨g, le hg⟩ : FinGL n F) ∈ finLevel n F d from
      levelK_le (dvd_mul_left ..) hg)

  · intro v g hg
    constructor
    · refine (ha _).mpr fun w => ?_
      rw [map_mul, map_mul, map_inv, arch_ofArch, mul_assoc _ _ a⁻¹,
        mul_inv_cancel_right, mul_inv_cancel_left, arch_apply]
      by_cases he : w = v
      · subst w; rwa [eval_single]
      · rw [eval_single_of_ne (by rintro e; exact he (Place.infinite.inj e))]
        exact (maxK _ _).one_mem
    · have e : single v.toPlace g = ofArch (arch (single v.toPlace g)) := by
        apply ext_eval
        rintro (w | w)
        · exact (eval_single_of_ne (by intro h; cases h) _).trans (eval_ofArch_finite _ _).symm
        · exact (eval_ofArch_infinite (arch (single v.toPlace g)) w).symm
      change MGL.finite _ ∈ finLevel n F m
      rw [e, ← map_inv, ← map_mul, ← map_mul, finite_ofArch]
      exact (finLevel n F m).one_mem

end OAI.NumberTheory.Langlands.AEB.Hilb
