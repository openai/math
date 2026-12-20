module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Frame
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColHom

/-! Sampling and interpolation columns. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SectCode
open Sheet

variable {C : Sheet} {T : Type} {V : C.Ob} (s : SectCode V T)

open Ob Hom

section
variable {J : Type} [Finite J] (ρ : T → V.End) (e : J → T)

def evals : s.obj.Hom (V.cols J) := clift (fun i ↦ s.eval (e i))

def raws : s.obj.Hom (V.cols J) := clift (fun i ↦ s.raw ρ (e i))

@[simp] theorem arr_evals : (s.evals e).arr = s.evs e := rfl

theorem cproj_evals (i) : V.cproj i ⊚ₜ s.evals e = s.eval (e i) := cproj_clift ..
theorem cproj_raws (i) : V.cproj i ⊚ₜ s.raws ρ e = s.raw ρ (e i) := cproj_clift ..

def returns : (V.cols J).End :=
  ⟨(V.colsStack J).diag (V.colsStack J) (fun i ↦ (ρ (e i)).arr), ⟨rfl, rfl⟩⟩

theorem arr_returns :
    (returns ρ e).arr = (V.colsStack J).diag (V.colsStack J) (fun i ↦ (ρ (e i)).arr) := rfl

theorem cproj_returns (i) : V.cproj i ⊚ₜ returns ρ e = ρ (e i) ⊚ₜ V.cproj i :=
  Hom.ext ((V.colsStack J).pr_diag _ (fun j ↦ (ρ (e j)).on) i)

end

variable {s} {J : Type}

variable {K W : Type} [Field K] [C.Linear K]
  {B : (W → K) →ₐ[K] V.End}
  {ρ : T → V.End}
  {D : W → Submodule K (T → K)}

section

variable [Finite J]

/-- Sampled column. -/
def col (B : (W → K) →ₐ[K] V.End) (e : J → T) (v : W → T → K) :
    V.Hom (V.cols J) :=
  clift (fun j ↦ B (fun w ↦ v w (e j)))

/-- Interpolation row from a list of scalar families. -/
def row (B : (W → K) →ₐ[K] V.End) (u : J → W → T → K) (t : T) :
    (V.cols J).Hom V :=
  cdesc (fun j ↦ B (fun w ↦ u j w t))

theorem cproj_col (e : J → T) (v : W → T → K) (j) :
    V.cproj j ⊚ₜ col B e v = B (fun w ↦ v w (e j)) :=
  cproj_clift _ _

theorem row_cinc (u : J → W → T → K) (t : T) (j) :
    row B u t ⊚ₜ V.cinc j = B (fun w ↦ u j w t) :=
  cdesc_cinc _ _

namespace IsModel
variable (h : s.IsModel B ρ D)
include h

theorem raws_gen (e : J → T) {u} {g} (hg : s.Gen B ρ u g) :
    s.raws ρ e ⊚ₜ g = col B e u := by
  apply cproj_ext; intro j
  rw [← comp_assoc, cproj_raws, cproj_col, h.raw_gen hg]

theorem iso_returns (e : J → T) : (returns ρ e).arr.Iso :=
  (V.colsStack J).iso_diag _ (fun j ↦ (ρ (e j)).on) (fun j ↦ h.iso (e j))

theorem evals_eq (e : J → T) :
    s.evals e = returns ρ e ⊚ₜ s.raws ρ e := by
  apply cproj_ext; intro j
  rw [cproj_evals, ← comp_assoc, cproj_returns, comp_assoc, cproj_raws]
  exact h.eval_eq _

theorem evs_eq (e : J → T) :
    s.evs e = (returns ρ e).arr ⊚ (s.raws ρ e).arr :=
  congrArg arr (h.evals_eq e)

theorem ker_evs (e : J → T) :
    (s.evs e).ker = (s.raws ρ e).arr.ker := by
  rw [h.evs_eq, (h.iso_returns e).mono.ker_comp (by simp)]

end IsModel
end

variable [Fintype J]

theorem row_col (u : J → W → T → K) (t : T) (e : J → T) (v : W → T → K) :
    row B u t ⊚ₜ col B e v = B (fun w ↦ replay u e w (v w) t) := by
  unfold row col
  rw [cdesc_clift]
  simp_rw [← mul_def, ← map_mul]
  rw [← map_sum]
  congr 1
  funext w
  rw [replay_apply, Finset.sum_apply]
  rfl

theorem Frame.row_col {u : J → W → T → K} {e : J → T}
    (h : Frame D e u) (hd : Separates D (Set.range e))
    (t : T) (v : W → T → K) (hv : ∀ w, v w ∈ D w) :
    row B u t ⊚ₜ col B e v = B (fun w ↦ v w t) := by
  rw [SectCode.row_col]
  simp only [fun w ↦ h.replay_eq hd w _ (hv w)]

end OAI.NumberTheory.BSD.RADCOM.C11.SectCode
