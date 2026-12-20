module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Columns
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-! Building section codes by an interpolation projector. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob}
open Ob Hom

private theorem split_idem [C.Reg] {X : C.Ob} (p : X.End) (hp : p ⊚ₜ p = p) :
    ∃ (Y : C.Ob) (i : Y.Hom X) (a : X.Hom Y), i ⊚ₜ a = p ∧ a ⊚ₜ i = 1 := by
  let i : (X.sub p.arr.im).Hom X := ⟨_, X.incl_on _⟩
  let a : X.Hom _ := ⟨p.arr.into i.arr, ⟨by simp, (Arr.tgt_into ..).trans i.on.src⟩⟩
  have mon : i.arr.Mono := X.mono_incl _
  have im : i.arr.im = p.arr.im := im_incl (by simpa using p.arr.im_le_full)
  have epi : a.arr.Epi := Arr.epi_into mon (by simp) im.symm
  have eq : i ⊚ₜ a = p := Hom.ext (Arr.comp_into mon (by simp) im.ge)
  refine ⟨_, i, a, eq, cancel_mono mon (cancel_epi epi ?_)⟩
  rw [comp_one, ← comp_assoc i a, comp_assoc (i ⊚ₜ a), eq, hp]

variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

variable {J : Type} [Fintype J] {e : J → T} {u : J → W → T → K}

variable (B) in
private theorem split_rows [C.Reg] (hu : Frame D e u)
    (hd : Separates D (Set.range e)) :
    ∃ (Y : C.Ob) (i : Ob.Hom Y (V.cols J)) (a : (V.cols J).Hom Y),
      (∀ j, row B u (e j) ⊚ₜ i = V.cproj j ⊚ₜ i) ∧
      (∀ t, row B u t ⊚ₜ i ⊚ₜ a = row B u t) ∧ a ⊚ₜ i = 1 := by
  let p := clift (fun j ↦ row B u (e j))
  have pp (j) : V.cproj j ⊚ₜ p = row B u (e j) := cproj_clift ..
  have pi (j) : p ⊚ₜ V.cinc j = col B e (u j) := by
    apply cproj_ext; intro k
    rw [← comp_assoc, pp, row_cinc, cproj_col]
  have rp (t) : row B u t ⊚ₜ p = row B u t := by
    apply cinc_ext; intro j
    rw [comp_assoc, pi, hu.row_col hd t _ (hu.mem j), row_cinc]
  have idem : p ⊚ₜ p = p := by
    apply cproj_ext; intro j
    rw [← comp_assoc, pp, rp]
  obtain ⟨Y, i, a, eq, eq'⟩ := split_idem p idem
  refine ⟨Y, i, a, fun j ↦ ?_, fun t ↦ by rw [eq, rp], eq'⟩
  rw [← pp, ← eq]
  simp only [comp_assoc, eq', comp_one]

variable (B)

theorem exists_model [C.Reg] (hρ : ∀ t, IsUnit (ρ t))
    (hd : Separates D (Set.range e)) :
    ∃ s : SectCode V T, s.IsModel B ρ D := by
  obtain ⟨u, hu⟩ := exists_frame D e
  obtain ⟨Y, i, a, he, hr, ai⟩ := split_rows B hu hd
  let f (t) := ρ t ⊚ₜ row B u t ⊚ₜ i
  let s : SectCode V T := ⟨Y, _, fun t ↦ (f t).on⟩
  have fa (t) : s.eval t ⊚ₜ a = ρ t ⊚ₜ row B u t := by
    change f t ⊚ₜ a = _
    simp only [f, comp_assoc, hr]
  refine ⟨s, hρ, ?_, ?_, ?_⟩
  · have eq : s.evals e = returns ρ e ⊚ₜ i := by
      apply cproj_ext; intro j
      rw [cproj_evals, ← comp_assoc, cproj_returns, comp_assoc, ← he]
      rfl
    have hiso : (returns ρ e).arr.Iso :=
      (V.colsStack J).iso_diag _ (fun j ↦ (ρ (e j)).on)
        (fun j ↦ (isUnit_iff_iso _).mp (hρ (e j)))
    refine Detects.mono ((s.mono_evs_iff e).mp ?_) (Set.subset_univ _)
    rw [← arr_evals, eq, arr_comp]
    exact hiso.mono.comp (mono_of_left_inv ai) (by simp)
  · intro v hv
    refine ⟨a ⊚ₜ col B e v, fun t ↦ ?_⟩
    rw [← comp_assoc, fa, comp_assoc, hu.row_col hd t v hv, mul_def]
  · refine ⟨J, inferInstance, u, fun j ↦ a ⊚ₜ V.cinc j, fun j ↦ V.cproj j ⊚ₜ i,
      hu.mem, fun j t ↦ ?_, (comp_via_cols a i).symm.trans ai⟩
    rw [← comp_assoc, fa, comp_assoc, row_cinc, mul_def]

theorem isModel [C.Reg] (hρ : ∀ t, IsUnit (ρ t))
    {S : Set T} (hS : S.Finite) (hd : Separates D S) :
    (model B ρ D).IsModel B ρ D := by
  let := hS.fintype
  apply isModel_of_exists
  apply exists_model B (e := fun t : S ↦ t.val) hρ
  rw [Subtype.range_val]
  exact hd

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
