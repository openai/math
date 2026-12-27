module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact

/-!
# The boundary on rational points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory CRep

namespace GS

variable {K : Type} [Field K] (X : GS K) [X.LocallyFiniteType]
  {Y Z : GS K} [Y.LocallyFiniteType] [Z.LocallyFiniteType]

def galPointInv : X.pts K →+ X.galPts.invariants :=
  X.galPoint.codRestrict _ fun x σ => X.ρ_galPoint σ x

lemma galPointInv_bijective [CharZero K] : Function.Bijective X.galPointInv where
  left _ _ e := X.galPoint_injective (congrArg Subtype.val e)
  right y := by
    obtain ⟨x, e⟩ := X.galPoint_surj y.val y.property
    exact ⟨x, Subtype.ext e⟩

variable {X}

lemma invts_galPointInv (u : X ⟶ Y) (x : X.pts K) :
    u.onGalPts.invts (X.galPointInv x) = Y.galPointInv (u.onPts K x) :=
  Subtype.ext (u.onGalPts_galPoint x)

namespace SmoothExact

variable {i : X ⟶ Y} {p : Y ⟶ Z} (h : SmoothExact i p)

-- Low-degree version of [`SmoothExact.galSES`](SelmerTorus.lean).
include h in
lemma boundarySES : LeftStrictSES i.onGalPts p.onGalPts where
  injective := h.injective _
  inducing := (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap i.onGalPts.cont
    (h.injective _) (fun _ _ => isOpen_discrete _)).isEmbedding.isInducing
  exact := h.exact _
  surjective := h.surjective_app _

/-- Boundary for a smooth exact sequence. -/
def boundary : Z.pts K →+ X.galPts.H1 :=
  h.boundarySES.connecting.toAddMonoidHom.comp Z.galPointInv

lemma boundary_eq_mk_iff (z : Z.pts K) (c : X.galPts.Z1) :
    h.boundary z = H1.mk c ↔
    ∃ y, p.onGalPts y = Z.galPoint z ∧
      ∀ σ : GalAbs K, i.onGalPts (c σ) = Y.galPts.ρ σ y - y := by
  rw [show h.boundary z = h.boundarySES.connecting (Z.galPointInv z) from rfl,
    LeftStrictSES.connecting_eq_iff]
  exact exists_congr fun _ => and_congr_right fun _ => DFunLike.ext_iff

lemma exists_boundary_cocycle (z : Z.pts K) {y} (hy : p.onGalPts y = Z.galPoint z) :
    ∃ c, h.boundary z = H1.mk c ∧ ∀ σ, i.onGalPts (c σ) = Y.galPts.ρ σ y - y := by
  obtain ⟨c, hc⟩ := h.boundarySES.exists_coboundary_preimage y
    (by rw [hy]; exact (Z.galPointInv z).property)
  exact ⟨c, h.boundarySES.connecting_eq _ y hy c hc, DFunLike.congr_fun hc⟩

lemma exact_boundary_left [CharZero K] : Function.Exact (p.onPts K) h.boundary := by
  intro z
  refine (h.boundarySES.exact_connecting_left (Z.galPointInv z)).trans ?_
  rw [Set.mem_range, Y.galPointInv_bijective.2.exists]
  simp_rw [invts_galPointInv, Z.galPointInv_bijective.1.eq_iff]
  rfl

lemma exact_boundary_right [CharZero K] : Function.Exact h.boundary i.onGalPts.H1 := by
  intro x
  refine (h.boundarySES.exact_connecting_right x).trans ?_
  rw [Set.mem_range, Z.galPointInv_bijective.2.exists]
  rfl

lemma boundary_map {X' Y' Z' : GS K} [X'.LocallyFiniteType] [Y'.LocallyFiniteType] [Z'.LocallyFiniteType]
    {i' : X' ⟶ Y'} {p' : Y' ⟶ Z'} (h' : SmoothExact i' p')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    (hi : i ≫ v = u ≫ i') (hp : p ≫ w = v ≫ p') (z : Z.pts K) :
    h'.boundary (w.onPts K z) = u.onGalPts.H1 (h.boundary z) := by
  change h'.boundarySES.connecting (Z'.galPointInv _) = _
  rw [← invts_galPointInv]
  exact h.boundarySES.connecting_natural h'.boundarySES u.onGalPts v.onGalPts w.onGalPts
    (congrArg NatHom.onGalPts hi) (congrArg NatHom.onGalPts hp) _

lemma galResH1_boundary {L : Type} [Field L] [Algebra K L]
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (z : Z.pts K) :
    X.galResH1 j (h.boundary z) = (h.bc (algebraMap K L)).boundary (Z.extend K L z) := by
  have him : mapInv (GalAbs.restrict j) (Z.galPtsRes j) (Z.galPointInv z) =
      (Z.bc (algebraMap K L)).galPointInv (Z.extend K L z) :=
    Subtype.ext (Z.galPtsRes_galPoint j z)
  change _ = (h.bc _).boundarySES.connecting (galPointInv _ _)
  rw [← him]
  exact (h.boundarySES.connecting_map (h.bc _).boundarySES _ _ _ _
    (X.galPtsRes_natural j i) (Y.galPtsRes_natural j p) _).symm

lemma boundary_mem_sha [NumberField K] [Places K] (z : Z.pts K) :
    h.boundary z ∈ X.sha ↔ ∀ v : Place K, ∃ y, p.onPts v.Completion y = Z.extend K v.Completion z := by
  rw [mem_sha_iff]
  refine forall_congr' fun v => ?_
  rw [galLocH1, galResH1_boundary, exact_boundary_left]
  rfl

end SmoothExact
end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
