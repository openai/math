module

public import OAI.NumberTheory.Langlands.CFT.World.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Fixed fields and common Galois overextensions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT.World

open Function

variable {W : World} {K L M : W.Obj}

/-- Model the fixed field of any subgroup in our world. -/
theorem fixed {f : Emb K L} (hf : f.IsGalois) (H : Subgroup f.Gal) :
    ∃ (M : W.Obj) (i : Emb K M) (j : Emb M L) (e : j.comp i = f),
      (RingHom.galIncl i.hom j.hom (congrArg Emb.hom e)).range = H ∧
      (H.Normal → i.IsGalois) := by
  let := f.hom.toAlgebra
  have : FiniteDimensional (W.F K) (W.F L) := f.finite
  have : IsGalois (W.F K) (W.F L) := hf
  let H' : Subgroup Gal(W.F L/W.F K) := H
  let T := IntermediateField.fixedField H'
  obtain ⟨M, r, hi⟩ := W.complete (K := K) (algebraMap (W.F K) T)
    (RingHom.finite_algebraMap.mpr inferInstance)
  let i : Emb K M := ⟨_, hi⟩
  let j₀ := T.val.toRingHom.comp r.symm.toRingHom
  have e : j₀.comp i.hom = f.hom := by
    ext x
    change (r.symm (r (algebraMap (W.F K) T x)) : W.F L) = f.hom x
    rw [RingEquiv.symm_apply_apply]
    rfl
  let j : Emb M L := ⟨j₀, W.over i.valid (by rw [e]; exact f.valid)⟩
  refine ⟨M, i, j, Emb.ext e, ?_, ?_⟩
  · ext g
    rw [RingHom.mem_range_galIncl]
    change (∀ x, g ((r.symm x : T) : W.F L) = r.symm x) ↔ g ∈ H'
    have ff : g ∈ H' ↔ ∀ x ∈ T, g x = x := by
      let g' : Gal(W.F L/W.F K) := g
      exact (show g' ∈ H' ↔ g' ∈ T.fixingSubgroup from by
        rw [IntermediateField.fixingSubgroup_fixedField]).trans
          (IntermediateField.mem_fixingSubgroup_iff _ _)
    rw [ff]
    constructor
    · intro h x hx
      simpa using h (r ⟨x,hx⟩)
    · intro h x
      exact h _ (r.symm x).property
  · intro h
    have : H'.Normal := h
    exact (RingHom.isGalois_algebraMap (W.F K) T |>.mpr inferInstance).comp_equiv r

private theorem raw_common {K L M : Type} [Field K] [Field L] [Field M]
    [CharZero K] [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra K N),
      FiniteDimensional K N ∧ IsGalois K N ∧ Nonempty (L →ₐ[K] N) ∧ Nonempty (M →ₐ[K] N) := by
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let j : M →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E := i.fieldRange ⊔ j.fieldRange
  let N := IntermediateField.normalClosure K E (AlgebraicClosure K)
  have hi : i.fieldRange ≤ N := le_trans le_sup_left E.le_normalClosure
  have hj : j.fieldRange ≤ N := le_trans le_sup_right E.le_normalClosure
  have : FiniteDimensional K i.fieldRange := i.toLinearMap.finiteDimensional_range
  have : FiniteDimensional K j.fieldRange := j.toLinearMap.finiteDimensional_range
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_sup ..
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(IntermediateField.inclusion hi).comp i.equivFieldRange.toAlgHom⟩,
    ⟨(IntermediateField.inclusion hj).comp j.equivFieldRange.toAlgHom⟩⟩

/-- A common Galois overextension. -/
theorem common (f : Emb K L) (g : Emb K M) :
    ∃ (N : W.Obj) (u : Emb K N) (i : Emb L N) (j : Emb M N),
      u.IsGalois ∧ i.comp f = u ∧ j.comp g = u := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  have : FiniteDimensional (W.F K) (W.F L) := f.finite
  have : FiniteDimensional (W.F K) (W.F M) := g.finite
  obtain ⟨T, _, _, hfin, hgal, ⟨i⟩, ⟨j⟩⟩ :=
    raw_common (K := W.F K) (L := W.F L) (M := W.F M)
  obtain ⟨N, e, hv⟩ := W.complete (algebraMap (W.F K) T)
    (RingHom.finite_algebraMap.mpr hfin)
  let u : Emb K N := ⟨_, hv⟩
  have hi : (e.toRingHom.comp i.toRingHom).comp f.hom = u.hom :=
    RingHom.ext fun x => congrArg e (i.commutes x)
  have hj : (e.toRingHom.comp j.toRingHom).comp g.hom = u.hom :=
    RingHom.ext fun x => congrArg e (j.commutes x)
  exact ⟨N, u,
    ⟨e.toRingHom.comp i.toRingHom, W.over f.valid (by rw [hi]; exact u.valid)⟩,
    ⟨e.toRingHom.comp j.toRingHom, W.over g.valid (by rw [hj]; exact u.valid)⟩,
    ((RingHom.isGalois_algebraMap ..).mpr hgal).comp_equiv e,
    Emb.ext hi, Emb.ext hj⟩

end OAI.NumberTheory.Langlands.CFT.World
