module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Slot
public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.FpqcTools

/-! # A coboundary of frames trivializes the line -/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC Function

variable {S T : Site} {X Y U V : Spc}
variable {A B : CommAlgCat.{0} ℤ} {L M : Line X} {P : Family X} {Q : Family Y}

namespace Gm

open Line.Frame Slot

variable (E : Frames L P) (d : (Gm X).LocalData P) {x : X A}

private def scaled (s : Slot P x) : L.Frame x :=
  (s.frame E).scale (weight d s).toMul

private lemma uniform (hd : d.diff = E.cocycle) (s t : Slot P x) :
    (scaled E d s).vec = (scaled E d t).vec := by
  rw [scaled, scaled, vec_scale, vec_scale]
  apply (s.frame E).coeff_injective
  rw [coeff_smul, coeff_smul, coeff_vec, mul_one, ← value, ← hd, ratio_diff]
  exact congrArg (fun a => a.toMul.val)
    (show weight d s = weight d t + (weight d s - weight d t) from by abel)

private lemma global (hd : d.diff = E.cocycle) (h : FpqcJoint P.u) :
    ∃ t : L.sheaf.Sec, ∀ ⦃A⦄ ⦃x : X A⦄ (s : Slot P x), t.eval x = (scaled E d s).vec := by
  refine (QC.exists_sec (M := L.sheaf)
    (fun x m => ∃ s : Slot P x, m = (scaled E d s).vec) ?_ ?_ ?_).imp
      (fun _ ht _ _ s => ht _ ⟨s, rfl⟩)
  · rintro _ _ _ _ φ e _ ⟨s, rfl⟩
    refine ⟨s.map φ e, ?_⟩
    rw [scaled, scaled, vec_scale, vec_scale, frame_map, weight_map, vec_map]
    exact (L.sheaf.mapL φ e).map_smulₛₗ ..
  · rintro _ _ _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact uniform E d hd s t
  · exact fun x => (h x).mono fun _ ⟨i, y, e⟩ => ⟨_, ⟨i, y, e⟩, rfl⟩

lemma Frames.cls_zero (h : FpqcJoint P.u) (hz : E.cocycle.Coboundary) : L.cls = 0 := by
  obtain ⟨d, hd⟩ := hz
  obtain ⟨t, ht⟩ := global E d hd h
  have : IsIso t.hom := by
    refine h.qc_isIso fun i => isIso_of_app_bijective _ ?_
    intro A y
    change Bijective (fun a : A => a • t.eval ((P.u i).app y))
    rw [ht ⟨i,y,rfl⟩]
    generalize scaled .. = e
    exact ⟨(show LeftInverse e.coeff (fun a : A => a • e.vec) from fun a => by simp).injective,
      fun m => ⟨_, e.coeff_smul_vec m⟩⟩
  exact (L.cls_eq_zero_iff).mpr ⟨(asIso t.hom).symm⟩

end Gm
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
