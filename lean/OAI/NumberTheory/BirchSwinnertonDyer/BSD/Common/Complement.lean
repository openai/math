module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ReducedComponent

/-!
# Pulling back polarizations and splitting homomorphisms

The polarization and retraction proofs adapt the closed-immersion arguments
of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SimpleReduction` (`restrict`, `retraction`). Here we also
get complements by taking images of quasi-idempotents, and deduce
quasi-inverses (partial inverses up to an integer factor).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K]

open LineBundle in
theorem LineBundle.IsAmpleClosed.pull_finite {R : Type} [CommRing R] {X Y : Sch R}
    {L : LineBundle X} (h : L.IsAmpleClosed) (f : Y ⟶ X)
    (hf : IsFinite f.scheme.left) : (L.pull f).IsAmpleClosed := by
  have := h.isProper
  have : IsProper Y.scheme.hom := by
    rw [← Over.w f.scheme]
    infer_instance
  obtain ⟨n, hn, h⟩ := h
  refine .of_pow n hn (AffineCover.ample (L := (L^n).pull f) ?_)
  intro y
  obtain ⟨s, hm, ha⟩ := veryAmple_affineCover h (f.scheme.left y)
  refine ⟨s.pull f, ?_, ⟨(Sch.OpenSub.isAffineOpen_opens _).mp ?_⟩⟩
  · rw [Section.basicOpen_pull, Sch.OpenSub.opens_pull]
    exact hm
  · rw [Section.basicOpen_pull, Sch.OpenSub.opens_pull]
    exact ((Sch.OpenSub.isAffineOpen_opens _).mpr ha.scheme).preimage _

namespace AV

variable {A B : AV K}

open GS.Var in
theorem IsPolarization.pull {f : A.Hom A.dual} (hf : IsPolarization f)
    (i : B.Hom A) (hi : IsFinite i.scheme.left) :
    IsPolarization (A := B) (i ≫ f ≫ dualHom i) := by
  have h := dualHom_isAdjoint (A := B) (B := A) i
  refine ⟨?_,(hf.ample.pull_finite i.space hi).of_cl_eq ?_⟩
  · simpa only [Category.assoc] using h.trans (hf.symmetric.trans h.flip)
  · exact (h.pair_eq (gen B.toGS) (push (i ≫ f) (gen B.toGS))).symm

theorem retraction (i : B.Hom A) (hi : IsFinite i.scheme.left) :
    ∃ (n : ℕ), 0 < n ∧ ∃ p : A.Hom B, i ≫ p = n • 𝟙 _ := by
  obtain ⟨f,hf⟩ := A.exists_isPolarization
  obtain ⟨n,hn,j,h,-⟩ := (hf.pull i hi).isIsogeny
  exact ⟨n,hn,(f ≫ dualHom i) ≫ j, (Category.assoc ..).symm.trans h⟩

/-- Complement to an abelian subvariety (or even a map in with finite
kernel), up to isogeny. Returns the map out. -/
theorem complement (i : B.Hom A) (hi : IsFinite i.scheme.left) :
    ∃ (C : AV K) (p : A.Hom B) (q : A.Hom C), i ≫ q = 0 ∧
      (GS.prodLift p q).IsIsogeny := by
  obtain ⟨n, hn, p, hip⟩ := retraction i hi
  obtain ⟨C, q, j, h⟩ := GS.exists_image (n • 𝟙 _ - p ≫ i)
  have := h.mono
  have := h.fpqcExact.epi
  have hiq : i ≫ q = 0 := by
    rw [← cancel_mono j, Category.assoc, h.fac, Preadditive.comp_sub,
      ← Category.assoc i, hip]
    simp
  have hjp : j ≫ p = 0 := by
    rw [← cancel_epi q, ← Category.assoc, h.fac, Preadditive.sub_comp,
      Category.assoc, hip]
    simp
  have hjq : j ≫ q = n • 𝟙 _ := by
    rw [← cancel_epi q, ← Category.assoc, h.fac, Preadditive.sub_comp,
      Category.assoc, hiq]
    simp
  refine ⟨⟨C,h.isAV⟩, p, q, hiq, n, hn, GS.prodFst _ _ ≫ i + GS.prodSnd _ _ ≫ j, ?_, ?_⟩
  · rw [Preadditive.comp_add, ← Category.assoc, GS.prodLift_fst,
      ← Category.assoc, GS.prodLift_snd, h.fac, add_sub_cancel]
  · apply GS.prod_ext
    · simp [hip,hjp]
    · simp [hiq,hjq]

/-- Dual of surjection is finite: the reduced identity component of its kernel
vanishes by full faithfulness, applied after algebraic closure. -/
theorem finite_dualHom (p : A.Hom B) (hp : Surjective p.scheme.left) :
    IsFinite (dualHom p).scheme.left := by
  let a := algebraMap K (AlgebraicClosure K)
  let A' := A.bc a
  let B' := B.bc a
  let p' : A'.Hom B' := p.bc a
  have epi : Epi p' := ((GS.fpqcExact_of_dom p).bc a).epi
  apply GS.descend_left (@IsFinite) (ff_field a)
  apply GS.finite_of_ker
  apply (GS.finiteFree_iff_finite _).mp
  apply GS.finiteFree_ker_of_no_subgroup
  intro C _ _ _ i hi h
  have : IsProper C.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  let D : AV _ := ⟨C,C.isAV_of_proper⟩
  let j : D.Hom B'.dual := i ≫ (B.dualBC a).hom
  have hj : j ≫ dualHom p' = 0 := by
    dsimp [j]
    rw [Category.assoc, dualBC_naturality, ← Category.assoc, h]
    simp
  have hj' : j = 0 := by
    apply dualHom_injective D B'.dual
    rw [dualHom_zero, ← cancel_epi B'.bidual.hom, ← cancel_epi p',
      ← bidual_naturality_assoc, ← dualHom_comp, hj]
    simp
  rw [← cancel_mono (B.dualBC a).hom]
  exact hj'.trans (by simp)

theorem splitting (p : A.Hom B) (hp : Surjective p.scheme.left) :
    ∃ (n : ℕ), 0 < n ∧ ∃ s : B.Hom A, s ≫ p = n • 𝟙 _ := by
  obtain ⟨n, hn, g, h⟩ := retraction _ (finite_dualHom p hp)
  obtain ⟨s, rfl⟩ := dualHom_surjective B A g
  exact ⟨n, hn, s, dualHom_injective B B (by simpa using h)⟩

/-- Arbitrary maps have quasi-inverses: factor through image and split both
pieces. -/
theorem exists_quasinverse (f : A.Hom B) :
    ∃ (n : ℕ), 0 < n ∧ ∃ g : B.Hom A, f ≫ g ≫ f = n • f := by
  obtain ⟨C, q, i, h⟩ := GS.exists_image f
  let D : AV K := ⟨C,h.isAV⟩
  have := h.closed
  obtain ⟨m, hm, r, hr⟩ := retraction (B := D) i (by infer_instance)
  obtain ⟨n, hn, s, hs⟩ := splitting (B := D) q h.surjective
  refine ⟨m * n, Nat.mul_pos hm hn, r ≫ s, ?_⟩
  rw [← h.fac, Category.assoc, Category.assoc r, ← Category.assoc i, hr,
    ← Category.assoc s, hs, mul_smul]
  rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.nsmul_comp,
    Category.id_comp, Preadditive.comp_nsmul, Preadditive.comp_nsmul]

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
