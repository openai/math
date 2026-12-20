module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomLine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Frames in the dual give maps into lines -/

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod} {L : X.Line} {ι : Type}

private noncomputable def column (u : (X.𝒪.free ι).Hom M) (i : ι) : M.Sections :=
  M.sheets.mkGlobal _ (Sheets.global_of_regAt fun x => (u.homRegAt x).column i)

private lemma maps_of_dual_frame (hm : M.VB)
    (u : (X.𝒪.free ι).Hom (hm.fp.fdual.twist L)) :
    ∃ f : ι → M.Hom L.toMod,
      ∀ x, Bijective (u x) → Bijective (fun m => fun i => f i x m) := by
  refine ⟨fun i => hm.fp.fdualTwistSections L (column u i), fun x hx => ?_⟩
  let e : (ι →₀ X.𝒪 x) ≃ₗ[X.𝒪 x] Module.Dual (X.𝒪 x) (M x) :=
    LinearEquiv.ofBijective (u x) hx
  have := (hm x).free
  have := (hm x).finite
  exact (Finsupp.llift (X.𝒪 x) (X.𝒪 x) (X.𝒪 x) ι).symm.bijective.comp
    (e.dualMap.bijective.comp (Module.evalEquiv (X.𝒪 x) (M x)).bijective)

variable {r : ℕ}

public lemma Generated.dual_frame_at (h : (M.dual.twist L).Generated)
    (hm : M.VBOfRank r) (x : X) :
    ∃ f : Fin r → M.Hom L.toMod,
      Bijective (fun m => fun i => f i x m) := by
  rw [dual_eq hm.fp] at h
  have hd := hm.dual
  rw [dual_eq hm.fp] at hd
  obtain ⟨u,hu⟩ := h.frame_at (hd.twist L) x
  obtain ⟨f,hf⟩ := maps_of_dual_frame hm.vb u
  exact ⟨f,hf x hu⟩

public lemma Generated.dual_frame {k : Type} [Field k] [Infinite k]
    (h : (M.dual.twist L).Generated) (hm : M.VBOfRank r)
    (π : X ⟶ Sp k) {S : Set X} (hS : S.Finite) :
    ∃ f : Fin r → M.Hom L.toMod,
      ∀ x ∈ S, Bijective (fun m => fun i => f i x m) := by
  rw [dual_eq hm.fp] at h
  have hd := hm.dual
  rw [dual_eq hm.fp] at hd
  obtain ⟨u,hu⟩ := h.frame (hd.twist L) π hS
  obtain ⟨f,hf⟩ := maps_of_dual_frame hm.vb u
  exact ⟨f,fun x hx => hf x (hu x hx)⟩

end OAI.NumberTheory.Transcendence.ModSh
