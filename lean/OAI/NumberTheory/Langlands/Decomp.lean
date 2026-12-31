module

public import OAI.NumberTheory.Langlands.AutEmbedding
public import OAI.NumberTheory.Langlands.CompactSmoothing

/-!
# Decomposition from a regular model with cusp subspace
-/


noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

open scoped InnerProductSpace ComplexConjugate
open HilbRep

namespace RegularData

variable (D : RegularData n F)
variable {D} {C : Subrep D.rep}

private structure Label (A : Subrep C.rep) where
  π : UCusp F n
  e : π.rep ≃ₗᵢ[ℂ] A.rep
  he : π.rep.Intertwines A.rep e

private lemma label [HaveAutoApprox]
    (hC : D.IsCuspSpace C) (A : Subrep C.rep) (hi : A.rep.Irred)
    (iso : ∀ (π : HilbRep G) (hu : π.Unitary) (hi : π.Irred),
      (π.mkDual hu hi).rep.IsIso π) :
    Nonempty (Label A) := by
  have hu := A.unitary (C.unitary D.unitary)
  obtain ⟨e, he⟩ := iso _ hu hi
  have h := D.occurs_of_embedding (C.emb.comp A.emb)
    (C.intertwines_emb.comp A.intertwines_emb) hC (fun x => C.emb_mem (A.emb x)) hu hi
  exact ⟨⟨_, h⟩, e, he⟩

namespace Label

variable {A : Subrep C.rep} (L : Label A)

private def emb : L.π.rep →ₗᵢ[ℂ] D.rep :=
  C.emb.comp <| A.emb.comp L.e.toLinearIsometry

private def proj : D.rep →L[ℂ] L.π.rep :=
  L.e.symm.toLinearIsometry.toContinuousLinearMap.comp (A.proj.comp C.proj)

private lemma int_emb : L.π.rep.Intertwines D.rep L.emb :=
  C.intertwines_emb.comp (A.intertwines_emb.comp L.he)

private lemma int_proj : D.rep.Intertwines L.π.rep L.proj :=
  L.he.symm.comp <| (A.intertwines_proj (C.unitary D.unitary)).comp
    (C.intertwines_proj D.unitary)

private lemma mem (x) : L.emb x ∈ C.S := C.emb_mem _

private lemma adjoint (x y) : ⟪L.proj x, y⟫_ℂ = ⟪x, L.emb y⟫_ℂ := by
  change ⟪L.e.symm (A.proj (C.proj x)), y⟫_ℂ = _
  rw [← L.e.inner_map_map, L.e.apply_symm_apply,
    A.inner_proj_left, C.inner_proj_left]
  rfl

private lemma inner (x y) :
    ⟪L.proj x, L.proj y⟫_ℂ = ⟪A.proj (C.proj x), A.proj (C.proj y)⟫_ℂ :=
  L.e.symm.inner_map_map ..

end Label

public lemma decomp [HaveAutoApprox] [CuspDecay] [NeZero n]
    [IsFiniteMeasure (autoMeasure n F)]
    (hC : D.IsCuspSpace C)
    (hn : ∀ {f}, IsAutoL2 f → f ≠ 0 → D.ofFn f ≠ 0)
    (iso : ∀ (π : HilbRep G) (hu : π.Unitary) (hi : π.Irred),
      (π.mkDual hu hi).rep.IsIso π) :
    Nonempty (CuspDecomp n F) := by
  obtain ⟨d⟩ := (D.realize C.emb C.intertwines_emb hC C.emb_mem).discreteSum
    (C.unitary D.unitary)
  let L (i) := (label hC _ (d.irred i) iso).some
  have hp (x y) (hx : x ∈ C.S) :
      HasSum (fun i => ⟪(L i).proj x, (L i).proj y⟫_ℂ) ⟪x, y⟫_ℂ := by
    have he : C.emb (C.proj x) = x := C.S.starProjection_eq_self_iff.mpr hx
    simp_rw [Label.inner]
    simpa only [C.inner_proj_right (C.proj x) y, he] using d.parseval (C.proj x) (C.proj y)
  refine ⟨{
    I := d.I
    cusp := fun i => (L i).π
    centered := fun i => D.split_of_embedding _ (L i).int_emb
    r := fun i => D.realize _ (L i).int_emb hC (L i).mem
    proj := fun i => (L i).proj.toLinearMap.comp D.ofFn
    proj_right := ?_
    maps_integrals := fun i =>
      MapsAutoIntegrals.comp D.maps_integrals D.unitary (L i).proj (L i).int_proj
    proj_adjoint := ?_
    parseval := ?_
    proj_ne_zero := ?_
  }⟩
  · intro i f hf g
    change (L i).proj (D.ofFn _) = _
    rw [D.ofFn_right hf, (L i).int_proj]; rfl
  · intro i f hf v
    obtain ⟨h, he⟩ := D.ofFn_realize _ (L i).int_emb hC (L i).mem v
    rw [← D.inner hf h, he]
    exact (L i).adjoint _ _
  · intro f f' hf hc hf' _
    rw [← D.inner hf hf']
    exact hp _ _ (hC.mem hf hc)
  · intro f hf hc hne
    by_contra! hz
    change ∀ i, (L i).proj (D.ofFn f) = 0 at hz
    have h := hp _ (D.ofFn f) (hC.mem hf hc)
    simp only [hz, inner_zero_left] at h
    exact hn hf hne (inner_self_eq_zero.mp (h.unique hasSum_zero))

end RegularData

end OAI.NumberTheory.Langlands
