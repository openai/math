module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.TileProblems
import OAI.NumberTheory.Transcendence.ACF.Poly

/-!
# Packets of bounded cost

All sets cut within a fixed coded affine space by collections of cheap
integer equations, and their components, can be listed effectively for
a fixed cost budget.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

open MvPolynomial Tile

variable {ι : Type} [ERep ι] [Easy ι]

@[local effect]
lemma eff_cheap : Eff (Cheap (ι := ι)) := by
  eff_intro n p
  eff_via p.totalDegree ≤ n ∧ ∀ d ∈ p.support, (p.coeff d).natAbs ≤ n
  · eff
  · simp only [Cheap,mem_support_iff]
    refine propext (and_congr_right fun _ => forall_congr' fun d => ?_)
    by_cases h : p.coeff d = 0 <;> simp [h]

lemma can_cheap :
    Can (INPUT n : ℕ, FIND l : Finset (MvPolynomial ι ℤ),
      ∀ p, p ∈ l ↔ Cheap n p) := by
  eff_intro n
  eff_obtain s hs := ACF.Mv.can_exponents ι n
  · eff
  · eff
  -- dense coefficient representation as in ACF.Mv.present_support
  eff_use (((Fintype.piFinset fun _ : s => Finset.Icc (-(n : ℤ)) n).image
    fun c => ∑ d : s, monomial d.1 (c d)).filter (Cheap n))
  · eff
  · intro p
    rw [Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
    intro hp
    refine ⟨fun d => p.coeff d.1, Fintype.mem_piFinset.mpr fun d => ?_, ?_⟩
    · have he : (MvPolynomial.coeff d.1 p).natAbs ≤ n := hp.2 d
      rw [Finset.mem_Icc]
      omega
    · exact (Finset.sum_attach _ _).trans (ACF.Mv.sum_eq (fun d hd => (hs d).mpr
        ((ACF.Mv.totalDegree_le_iff ..).mp hp.1 d hd)))

variable [Finite ι]

@[local effect]
lemma eff_zeros : Eff (fun l : Finset (MvPolynomial ι ℤ) => zeros (l : Set (MvPolynomial ι ℤ))) := by
  eff_intro l
  eff_apply eff_affine _ ⟨(zc_zeros _).zk,defined_zeros _⟩
  simp only [zeros, mem_ofPred, Finset.mem_coe]
  esa_eff

variable {T} (hs : T.Spec)
variable [ERep T.I] [Easy T.I] {J : FI} [ERep J] [Easy J]
include hs

lemma eff_space : Eff (T.space 1 J) :=
  coded_iff.mp ⟨hs.zc_space.zk, hs.defined_space⟩

lemma eff_base : Eff (T.base 1) :=
  coded_iff.mp ⟨hs.zc_base.zk, hs.defined_base⟩

lemma can_packets : Can (INPUT n, FIND l : Finset (Set (T.Ext 1 J)),
    ∀ X, X ∈ l ↔ T.IntInput n X) := by
  have := eff_space hs (J := J)
  eff_intro n
  eff_obtain p hp := (can_cheap (ι := T.iext 1 J)) n
  · eff
  eff_use p.powerset.image (fun l : Finset _ => T.space 1 J ∩ zeros l)
  · eff
  · intro X
    rw [Finset.mem_image]
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact ⟨_,fun _ hf => (hp _).mp ((Finset.mem_powerset.mp hl) hf),rfl⟩
    · rintro ⟨P,hP,rfl⟩
      use p.filter (· ∈ P)
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), ?_⟩
      congr 2
      ext
      simpa [hp] using hP _

lemma eff_packet : Eff (fun n (X : Set (T.Ext 1 J)) => T.IntInput n X) := by
  eff_intro n X
  eff_obtain l hl := (can_packets hs (J := J)) n
  · eff
  rw [← hl]
  eff

lemma can_pool : Can (INPUT n, FIND l : Finset (Set (T.Ext 1 J)),
    ∀ W, W ∈ l ↔ T.IntOutput n W) := by
  eff_intro n
  eff_obtain l hl := (can_packets hs (J := J)) n
  · eff
  eff_use l.biUnion components
  · eff
  · simp [hl, IntOutput]

end OAI.AlgebraicGeometry.ZilberPink.Listing
