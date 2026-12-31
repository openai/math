module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameTo
public import OAI.NumberTheory.Langlands.AG.QC.Line.Framing
public import OAI.NumberTheory.Langlands.AG.QC.LocalData

/-!
# Descent by frames

Two lines with the same change-of-frame ratios for some local framings
are canonically isomorphic.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X : Space k}
  {L M : Line X} {A : CommAlgCat.{0} k} {x : X A}

namespace Frame

/-- Pointwise equivalence taking one frame to another. -/
def ident (e : L.Frame x) (d : M.Frame x) :
    L.sheaf.obj x ≃ₗ[A] M.sheaf.obj x :=
  e.coeffL ≪≫ₗ d.coeffL.symm

@[simp] lemma coeff_ident (e : L.Frame x) (d : M.Frame x) (m) :
    d.coeff (e.ident d m) = e.coeff m :=
  d.coeffL.apply_symm_apply _

@[simp] lemma ident_vec (e : L.Frame x) (d : M.Frame x) :
    e.ident d e.vec = d.vec :=
  d.coeff_injective (by simp)

lemma ident_scale (e : L.Frame x) (d : M.Frame x) (a : Aˣ) :
    (e.scale a).ident (d.scale a) = e.ident d := by
  ext m
  apply (d.scale a).coeff_injective
  rw [coeff_ident]
  simp

end Frame

namespace Framing

variable {D : DSpace X} (F : Framing D L) (G : Framing D M)
  (hD : D.LocallyNonempty)
  (h : ∀ {B} {y : X B} (d d' : D.obj y),
    (F.atPt d).ratio (F.atPt d') = (G.atPt d).ratio (G.atPt d'))

include hD h

lemma exists_iso :
    ∃ e : L.sheaf ≅ M.sheaf, ∀ ⦃B⦄ ⦃y : X B⦄ (d : D.obj y),
      (F.atPt d).To (G.atPt d) e.hom := by
  refine Exists.imp ?_ (exists_iso_of_local hD
    (fun d => (F.atPt d).ident (G.atPt d)) ?_ ?_)
  · intro _ he _ _ d
    rw [Frame.To, he d, Frame.ident_vec]
  · intro _ _ _ _ φ he d m
    apply (G.atPt _).coeff_injective
    rw [Frame.coeff_ident, ← G.naturality, ← F.naturality]
    simp
  · intro _ _ d d' m
    rw [← (F.atPt d).scale_ratio (F.atPt d'),
      ← (G.atPt d).scale_ratio (G.atPt d'), h, Frame.ident_scale]

/-- Isomorphism preserving the given frames. -/
def iso : L.sheaf ≅ M.sheaf :=
  (F.exists_iso G hD h).choose

lemma to_iso (d : D.obj x) :
    (F.atPt d).To (G.atPt d) (F.iso G (@hD) (@h)).hom :=
  (F.exists_iso G hD h).choose_spec d

variable {F G hD h} in
/-- Useful to apply descent to concrete frames, inferring the
framings and proof arguments from the isomorphism. -/
lemma to_iso_of {e : L.Frame x} {e' : M.Frame x}
    (hd : ∃ d, e = F.atPt d ∧ e' = G.atPt d) :
    e.To e' (F.iso G (@hD) (@h)).hom := by
  obtain ⟨d, rfl, rfl⟩ := hd
  exact F.to_iso G hD h d

end Framing

lemma sec_ext_frame (L : Line X) {N : QC X} {s t : N.Sec}
    (h : ∀ {B} {y : X B}, L.Frame y → s.eval y = t.eval y) : s = t :=
  Sec.ext_of_local L.locallyNonempty_frames h

lemma hom_ext_frame (L : Line X) {P Q : QC X} {f g : P ⟶ Q}
    (h : ∀ {B} {y : X B}, L.Frame y → ∀ m, f.app y m = g.app y m) : f = g :=
  hom_ext_of_local L.locallyNonempty_frames h

section

variable (L : Line X) (n : ℤ)
  (u : ∀ {B} {y : X B}, L.Frame y → B)
  (nat : ∀ {B C} {y : X B} {z : X C} (φ : B ⟶ C) (h : X.map φ y = z)
    (e : L.Frame y), u (e.map φ h) = φ (u e))
  (scale : ∀ {B} {y : X B} (e : L.Frame y) (a : Bˣ),
    u (e.scale a) = ↑((a ^ n)⁻¹) * u e)

include nat scale

lemma exists_pow_sec :
    ∃ s : (L.pow n).sheaf.Sec, ∀ ⦃B⦄ ⦃y : X B⦄ (e : L.Frame y),
      (e.pow n).coeff (s.eval y) = u e := by
  refine Exists.imp ?_ (exists_sec_of_local L.locallyNonempty_frames
    (fun (e : L.Frame _) => u e • (e.pow n).vec) ?_ ?_)
  · intro s hs _ _ e
    rw [hs e]
    simp
  · intro _ _ _ _ φ h e
    rw [map_smul', frames_map, nat, ← Frame.pow_map, Frame.vec_map]
  · intro B y e e'
    change L.Frame y at e e'
    rw [← e.scale_ratio e', scale, Frame.pow_scale, Frame.vec_scale,
      smul_smul, mul_comm _ (u e), mul_assoc]
    simp

/-- Section of a line power by homogeneous coefficients on frames. -/
def ofHomogeneous : (L.pow n).sheaf.Sec :=
  (L.exists_pow_sec n u nat scale).choose

@[simp] lemma coeff_ofHomogeneous (e : L.Frame x) :
    (e.pow n).coeff ((L.ofHomogeneous n (@u) (@nat) (@scale)).eval x) = u e :=
  (L.exists_pow_sec n u nat scale).choose_spec e

end

lemma pow_sec_ext {n : ℤ} {s t : (L.pow n).sheaf.Sec}
    (h : ∀ {B} {y : X B} (e : L.Frame y),
      (e.pow n).coeff (s.eval y) = (e.pow n).coeff (t.eval y)) : s = t :=
  sec_ext_frame L fun e => (e.pow n).coeff_injective (h e)

namespace Frame

lemma coeff_map_pow (e : L.Frame x) (n : ℤ) {B} {y : X B}
    (φ : A ⟶ B) (h : X.map φ x = y) (m : (L.pow n).sheaf.obj x) :
    ((e.map φ h).pow n).coeff ((L.pow n).sheaf.map φ h m) =
      φ ((e.pow n).coeff m) := by
  rw [← pow_map, coeff_map]

lemma coeff_pow_eval_map (e : L.Frame x) {n : ℤ} (s : (L.pow n).sheaf.Sec)
    {B} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) :
    ((e.map φ h).pow n).coeff (s.eval y) = φ ((e.pow n).coeff (s.eval x)) := by
  rw [← s.naturality φ h, coeff_map_pow]

lemma coeff_pow_scale (e : L.Frame x) (a : Aˣ) (n : ℤ)
    (m : (L.pow n).sheaf.obj x) :
    ((e.scale a).pow n).coeff m = ↑((a ^ n)⁻¹) * (e.pow n).coeff m := by
  rw [pow_scale, coeff_scale]

end Frame

end QC.Line
end OAI.NumberTheory.Langlands.AG
