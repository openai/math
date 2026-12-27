module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Stored
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.FrameJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet

/-!
# Filtered integral jet basis

As furnished by Disk for crystalline coefficients. `compare` presents
the period basis in frame coordinates via an invertible AInf matrix,
through order p at the first leg. This fixes the lattice on de Rham,
and any filtered basis of that lattice works.
`stored` is redundant, for convenience in Degree.

This basis gives integral representatives for jet columns and dual rows
on short bands (width at most log p, chamber thickness at most p).
For existence and lifting, see the module
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
open Module Common.Hodge Disk

structure CrystalBasis (A : Primary) {p : Nat.Primes}
    (b : Basis A.obj.ι ℚ_[p] (A.dR p)) : Prop where
  adapted : ∃ w, DR.Adapted (K := base p) b w
  compare : ∃ M : MIso A.obj.ι A.obj.ι (AInf p),
    ∀ τ : ℕ, τ ≤ (p : ℕ) →
      M.val.map ((algebraMap _ (Jet p τ)).comp (legPlus p 0)) =
        ((A.obj.localRep p).jets 0 ((A.obj.localRep p).frame 1) b).map (algebraMap _ (Jet p τ))
  stored (i) : A.Stored (b i)

private lemma imageBasis {K V W ι κ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (b : Basis ι K V) (f : V →ₗ[K] W) (s : ι → Prop)
    (ker : ∀ x, f x = 0 ↔ ∀ i, s i → b.repr x i = 0)
    (surj : Function.Surjective f) (e : Basis κ K W) :
    ∃ c : Basis κ K W, (∀ j, ∃ i, f (b i) = c j) ∧
      (∀ i, f (b i) = 0 ∨ ∃ j, f (b i) = c j) := by
  classical
  let v : Subtype s → W := fun i => f (b i)
  have eq (i) : f (b i) = 0 ∨ ∃ j, f (b i) = v j := by
    by_cases h : s i
    · exact .inr ⟨⟨i,h⟩,rfl⟩
    refine .inl ((ker _).mpr fun j hj => ?_)
    simp [show i ≠ j from fun e => h (e ▸ hj)]
  have sp : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← LinearMap.range_eq_top.mpr surj, ← Submodule.map_top,
      ← b.span_eq, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rcases eq i with h|⟨j,h⟩
    · rw [h]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨_,h.symm⟩

  have li : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro t a hz i hit
    simp only [v, ← map_smul, ← map_sum] at hz
    have hi := (ker _).mp hz i i.property
    simpa [Finsupp.single_apply, Subtype.val_inj, hit] using hi
  let c := Basis.mk li sp
  let j := c.indexEquiv e
  have cv : ⇑c = v := Basis.coe_mk ..
  refine ⟨c.reindex j, fun i => ?_, fun i => ?_⟩
  · exact ⟨(j.symm i).1, by rw [Basis.reindex_apply, cv]⟩
  · exact (eq i).imp_right (fun ⟨k,h⟩ => ⟨j k, by simpa [cv]⟩)

variable {A : Primary} {p : Nat.Primes} {b : Basis A.obj.ι ℚ_[p] (A.dR p)}

/-- The nonzero images form a quotient basis. -/
lemma CrystalBasis.quotient (h : A.CrystalBasis b)
    {κ : Type*} (e : Basis κ ℚ_[p] (A.tangent p)) :
    ∃ c : Basis κ ℚ_[p] (A.tangent p), (∀ j, ∃ i, A.tan p (b i) = c j) ∧
      (∀ i, A.tan p (b i) = 0 ∨ ∃ j, A.tan p (b i) = c j) := by
  obtain ⟨w,hb⟩ := h.adapted
  refine imageBasis _ _ (fun i => 0 < w i) (fun x => ?_) (A.tan_surjective p) e
  rw [← LinearMap.mem_ker, ker_tan]
  exact hb 0 x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary
