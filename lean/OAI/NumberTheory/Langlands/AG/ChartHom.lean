module

public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.QC.Basic
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Morphisms of QC on schemes via charts

Morphisms can be given as compatible linear maps on all affine charts. We
prove a relative version for morphisms from a pullback: it suffices to give
semilinear maps from the chart modules to modules on all points above.
-/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [CommRing k] {X Y : Space k}
variable {A B C : CommAlgCat.{0} k}

lemma IsChart.common {x : X A} {y : X B} (hx : IsChart x) (hy : IsChart y)
    {α : A ⟶ C} {β : B ⟶ C} (e : X.map α x = X.map β y) :
    ZLocal C fun φ => ∃ (D : _) (z : X D), IsChart z ∧
      ∃ (a : A ⟶ D) (b : B ⟶ D), X.map a x = z ∧ X.map b y = z ∧
        ∃ r, a ≫ r = α ≫ φ ∧ b ≫ r = β ≫ φ := by
  let q : (pb (ofPoint x) (ofPoint y)) C := ⟨(α, β), e⟩
  have H := hx.base (pb.isPullback _ (ofPoint y))
  have := H.scheme
  refine (zar_factors_chart q).mono ?_
  rintro _ φ ⟨D, t, ht, r, hr⟩
  exact ⟨_, _, (H.comp hy).isChart_iff.mpr ht, _, _, t.property, rfl,
    r, congrArg (·.val.1) hr, congrArg (·.val.2) hr⟩

namespace QC

variable [IsScheme Y] {M : QC Y} {N : QC X}

lemma pull_hom_ext (f : X ⟶ Y) {a b : (pull f).obj M ⟶ N}
    (h : ∀ ⦃A B⦄ (y : Y A), IsChart y → ∀ (x : X B) (φ : A ⟶ B)
      (e : Y.map φ y = f.app x) (m), a.app x (M.map φ e m) = b.app x (M.map φ e m)) :
    a = b := by
  refine hom_ext fun _ x m => eq_of_fLocal (((zar_factors_chart (f.app x)).fpqc).mono ?_)
  rintro B ψ ⟨A, y, hy, φ, e⟩
  have E : Y.map φ y = f.app (X.map ψ x) := e.trans (f.naturality ψ x).symm
  have eq : a.appL (X.map ψ x) = b.appL (X.map ψ x) :=
    (M.isBC φ E).ext (h y hy _ φ E)
  rw [← a.naturality, ← b.naturality]
  exact LinearMap.congr_fun eq _

lemma exists_pull_hom (f : X ⟶ Y)
    (g : ∀ ⦃A B⦄ (y : Y A), IsChart y → ∀ (x : X B) (φ : A ⟶ B),
      Y.map φ y = f.app x → M.obj y →ₛₗ[φ.hom.toRingHom] N.obj x)
    (nat : ∀ ⦃A B C⦄ (y : Y A) (hy) (x : X B) (z : X C) (φ : A ⟶ B) (ψ : B ⟶ C)
      (e) (e' : X.map ψ x = z) (m), N.map ψ e' (g y hy x φ e m) =
        g y hy z (φ ≫ ψ) (by rw [Y.map_comp, e, ← e', f.naturality]) m)
    (res : ∀ ⦃A B C⦄ (y : Y A) (z : Y B) (hy hz) (x : X C) (φ : A ⟶ B) (ψ : B ⟶ C)
      (e : Y.map φ y = z) (e') (m), g z hz x ψ e' (M.map φ e m) =
        g y hy x (φ ≫ ψ) (by rw [Y.map_comp, e, e']) m) :
    ∃ a : (pull f).obj M ⟶ N, ∀ ⦃A B⦄ (y : Y A) (hy) (x : X B) (φ : A ⟶ B)
      (e : Y.map φ y = f.app x) (m), a.app x (M.map φ e m) = g y hy x φ e m := by
  let F {A B} (y : Y A) hy (x : X B) (φ : A ⟶ B) (e : Y.map φ y = f.app x) :=
    (M.isBC φ e).lift (g y hy x φ e)
  have lift {A B} (y : Y A) hy (x : X B) (φ : A ⟶ B) e m :
      F y hy x φ e (M.map φ e m) = g y hy x φ e m :=
    (M.isBC φ e).lift_apply _ _
  have natural {A B C} (y : Y A) hy (x : X B) (z : X C)
      (φ : A ⟶ B) (ψ : B ⟶ C) e (e' : X.map ψ x = z) m :
      N.map ψ e' (F y hy x φ e m) =
        F y hy z (φ ≫ ψ) (by rw [Y.map_comp, e, ← e', f.naturality])
          (M.map ψ (by rw [← e', f.naturality]) m) := by
    induction m using (M.isBC φ e).inductionOn with
    | mem m => rw [mapL_apply, lift, nat, M.map_map, lift]
    | add _ _ h k => simp only [_root_.map_add, N.map_add', M.map_add', h, k]
    | smul _ _ h => simp only [_root_.map_smul, N.map_smul', M.map_smul', h]
  have restrict {A B C} (y : Y A) (z : Y B) hy hz (x : X C) (a : A ⟶ B)
      (r : B ⟶ C) (e : Y.map a y = z) (h : Y.map r z = f.app x)
      (φ : A ⟶ C) (w : a ≫ r = φ) (h') :
      F y hy x φ h' = F z hz x r h := by
    subst φ
    refine (M.isBC (a ≫ r) h').ext fun m => ?_
    rw [mapL_apply, lift, ← M.map_map a r e h, lift]
    exact (res y z hy hz x a r e h m).symm
  refine Exists.imp ?_ (exists_hom (M := (pull f).obj M)
    (fun x m n => ∃ (A : _) (y : Y A) (hy : IsChart y), ∃ φ e, F y hy x φ e m = n) ?_ ?_ ?_)
  · exact fun a ha _ _ y hy x φ e m => ha x ⟨_, y, hy, φ, e, lift ..⟩
  · rintro B C x z ψ w m _ ⟨A, y, hy, φ, e, rfl⟩
    exact ⟨_, y, hy, _, _, (natural y hy x z φ ψ e w m).symm⟩
  · rintro C x m _ _ ⟨A, y, hy, α, e, rfl⟩ ⟨B, z, hz, β, e', rfl⟩
    refine eq_of_fLocal ((hy.common hz (e.trans e'.symm)).fpqc.mono ?_)
    rintro E φ ⟨D, t, ht, a, b, ea, eb, r, ha, hb⟩
    have h : Y.map r t = f.app (X.map φ x) := by
      rw [← ea, ← Y.map_comp, ha, Y.map_comp, e, f.naturality]
    erw [natural, natural, restrict y t hy ht _ a r ea h _ ha,
      restrict z t hz ht _ b r eb h _ hb]
  · intro C x
    refine (zar_factors_chart (f.app x)).fpqc.mono ?_
    rintro _ ψ ⟨A, y, hy, φ, e⟩
    exact ⟨F y hy _ φ (e.trans (f.naturality ψ x).symm), fun m => ⟨_, y, hy, φ, _, rfl⟩⟩

variable {P : QC Y}

lemma chart_hom_ext {a b : M ⟶ P}
    (h : ∀ ⦃A⦄ (y : Y A), IsChart y → ∀ m, a.app y m = b.app y m) :
    a = b := by
  refine pull_hom_ext (M := M) (𝟙 _) ?_
  exact fun _ _ y hy z φ e m => (a.naturality φ e m).trans
    ((congrArg (P.map φ e) (h y hy m)).trans (b.naturality φ e m).symm)

/-- Morphisms of QC can be given on the affine charts. -/
lemma exists_chart_hom
    (g : ∀ ⦃A⦄ (y : Y A), IsChart y → M.obj y →ₗ[A] P.obj y)
    (nat : ∀ ⦃A B⦄ (y : Y A) (z : Y B) (hy hz) (φ : A ⟶ B)
      (e : Y.map φ y = z) (m), g z hz (M.map φ e m) = P.map φ e (g y hy m)) :
    ∃ a : M ⟶ P, ∀ ⦃A⦄ (y : Y A) (hy) (m), a.app y m = g y hy m := by
  have H := exists_pull_hom (M := M) (N := P) (𝟙 Y)
    (fun _ _ y hy z φ e => (P.mapL φ (show Y.map φ y = z from e)).comp (g y hy))
    (fun _ _ _ _ _ _ _ φ ψ e e' _ => P.map_map φ ψ e e' _)
    (fun _ _ _ y z hy hz _ φ ψ e e' m =>
      (congrArg (P.map ψ e') (nat y z hy hz φ e m)).trans (P.map_map φ ψ e e' _))
  obtain ⟨a, ha⟩ := H
  refine ⟨a, fun _ y hy m => ?_⟩
  exact (congrArg (a.app y) (M.map_id y m).symm).trans
    ((ha y hy y (𝟙 _) (Y.map_id _) m).trans (P.map_id ..))

lemma isIso_of_chart (a : M ⟶ P)
    (h : ∀ ⦃A⦄ (y : Y A), IsChart y → Function.Bijective (a.app y)) :
    IsIso a := by
  let g {A} (y : Y A) hy := LinearEquiv.ofBijective (a.appL y) (h y hy)
  have nat {A B} (y : Y A) (z : Y B) hy hz (φ : A ⟶ B) (e : Y.map φ y = z) p :
      (g z hz).symm (P.map φ e p) = M.map φ e ((g y hy).symm p) := by
    apply (g z hz).symm_apply_eq.mpr
    exact ((a.naturality φ e _).trans
      (congrArg (P.map φ e) ((g y hy).apply_symm_apply p))).symm
  obtain ⟨b, hb⟩ := exists_chart_hom (fun _ y hy => (g y hy).symm.toLinearMap) @nat
  exact ⟨b,
    chart_hom_ext fun _ y hy m => (hb y hy _).trans ((g y hy).symm_apply_apply m),
    chart_hom_ext fun _ y hy p =>
      (congrArg (a.app y) (hb y hy p)).trans ((g y hy).apply_symm_apply p)⟩

end QC
end OAI.NumberTheory.Langlands.AG
