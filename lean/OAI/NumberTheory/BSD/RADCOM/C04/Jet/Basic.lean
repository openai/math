module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Page
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels

/-!
# Page basics and splitting by colors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Tape First Set OAI.NumberTheory.HeckeWeil OAI.NumberTheory.HeckeWeil.AR
variable {T : First} {E : Curve} {ι : Type}

lemma named_const {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational T.K) :
    Named T (fun _ => P) :=
  fun _ => hP

lemma named_zero : Named T (0 : Labels T E ι) :=
  fun _ _ => (E.rational _).zero_mem

lemma named_horiz {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational T.K) :
    Named T (horiz T P) :=
  fun _ i => E.gal_rational_normal _ (hP i)

lemma horiz_zero : horiz T (0 : ι → E.Point KB) = 0 :=
  funext fun _ => funext fun _ => map_zero _

section
variable {F K : NF} [Normal ℚ F]

lemma restrict_lift (h : F ≤ K) (g : Gal(K/ℚ)) :
    (NF.liftGal g).restrictNormal F = NF.restrictGal h g := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  exact ((NF.liftGal g).restrictNormal_commutes F x).trans (NF.liftGal_restrict h g x)

lemma restrict_lift_self (g : Gal(F/ℚ)) : (NF.liftGal g).restrictNormal F = g := by
  rw [restrict_lift le_rfl, NF.restrictGal_refl]

lemma mem_colorsOver (h : F ≤ T.K) {g : Gal(F/ℚ)} {σ : T.Color} :
    σ ∈ colorsOver T g ↔ NF.restrictGal h σ = g := by
  rw [← restrict_lift]; rfl

lemma restrict_trans (h : F ≤ K) [Normal ℚ K] (σ : Gal(KB/ℚ)) :
    NF.restrictGal h (σ.restrictNormal K) = σ.restrictNormal F := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  calc
    _ = (NF.incl h (NF.restrictGal h (σ.restrictNormal K) x) : KB) := rfl
    _ = σ x := by
      rw [NF.incl_restrictGal]
      exact σ.restrictNormal_commutes K _
    _ = _ := (σ.restrictNormal_commutes F x).symm

lemma colorsOver_split (T : First) (h : F ≤ K) [Normal ℚ K] (g : Gal(F/ℚ)) :
    colorsOver T g = ⋃ r : {r // NF.restrictGal h r = g}, colorsOver T r.val := by
  ext σ; simp [colorsOver, restrict_trans]

lemma colorsOver_all (T : First) (F : NF) [Normal ℚ F] :
    ⋃ g : Gal(F/ℚ), colorsOver T g = univ := by
  ext; simp [colorsOver]

lemma horiz_colorsOver {P : ι → E.Point KB} (hP : ∀ i, P i ∈ E.rational F)
    {g : Gal(F/ℚ)} {σ : T.Color} (h : σ ∈ colorsOver T g) :
    horiz T P σ = fun i => E.gal (NF.liftGal g)⁻¹ (P i) := by
  change (NF.liftGal σ).restrictNormal F = g at h
  refine funext fun i => E.gal_congr (hP i) ?_
  have inv (τ : Gal(KB/ℚ)) : τ⁻¹.restrictNormal F = (τ.restrictNormal F)⁻¹ :=
    map_inv (AlgEquiv.restrictNormalHom F) τ
  rw [inv, h, inv, restrict_lift_self]

end

namespace Page

variable [Fintype ι] [DecidableEq ι] (p : Page T E ι)

lemma rho_nonneg : 0 ≤ p.rho :=
  mul_nonneg p.dim.ratio_nonneg (absDeg_pos _).le

lemma scale_nonneg (C) : 0 ≤ p.scale C :=
  mul_nonneg p.dim.ratio_nonneg (Nat.cast_nonneg _)

lemma scale_singleton (g) : p.scale {g} = p.dim.ratio := by simp [scale]

lemma scale_univ : p.scale univ = p.rho := by
  rw [scale, Nat.card_congr (Equiv.Set.univ T.Color), IsGalois.card_aut_eq_finrank]
  rfl

lemma scale_colorsOver {F : NF} [IsGalois ℚ F] (h : F ≤ T.K) (g : Gal(F/ℚ)) :
    p.scale (colorsOver T g) = p.rho / (Module.finrank ℚ F : ℝ) := by
  rw [scale, rho, factor, show colorsOver T g = {σ | NF.restrictGal h σ = g} by
    ext; exact mem_colorsOver h]
  rw [absDeg, NF.card_restrictGal h g, Nat.cast_mul,
    mul_comm (Module.finrank ℚ F : ℝ), ← mul_assoc, mul_div_cancel_right₀]
  · rfl
  · exact (absDeg_pos F).ne'

variable (w : ℝ) (B : Box)

lemma packet_iUnion {κ : Sort*} (C : κ → Set T.Color) :
    p.packet w B (⋃ i, C i) = ⨆ i, p.packet w B (C i) :=
  iSup_iUnion C _

lemma event_iUnion {κ : Sort*} (C : κ → Set T.Color) (P U) :
    p.event w B (⋃ i, C i) P U = ⨆ i, p.event w B (C i) P U :=
  iSup_iUnion C (fun g => T.paint w B g (p.rows (P g) U))

lemma packet_singleton (g) : p.packet w B {g} = T.slot p.dim w B g := by
  simp [packet]

lemma event_singleton (g P U) :
    p.event w B {g} P U = T.paint w B g (p.rows (P g) U) := by
  simp [event]

lemma packet_color {C D} (h : C ⊆ D) : p.packet w B C ≤ p.packet w B D :=
  iSup₂_le fun _ hg => le_iSup₂_of_le _ (h hg) le_rfl

lemma event_color {C D} (h : C ⊆ D) (P U) : p.event w B C P U ≤ p.event w B D P U :=
  iSup₂_le fun _ hg => le_iSup₂_of_le _ (h hg) le_rfl

lemma event_congr_color {C} {P Q : Labels T E ι} (h : EqOn P Q C) (U) :
    p.event w B C P U = p.event w B C Q U :=
  iSup_congr fun _ => iSup_congr fun hg =>
    congrArg (fun R => T.paint w B _ (p.rows R U)) (h hg)

lemma simplex_congr_color {C} {P Q : Labels T E ι} (h : EqOn P Q C) (b) :
    p.simplex w B C P b = p.simplex w B C Q b := by
  simp only [simplex, level, p.event_congr_color w B h]

lemma simplex_cap (C P b) : InCap 0 B.h (p.simplex w B C P b) :=
  ⟨le_sup_left, sup_le (anchor_mono B.h_nonneg) inf_le_right⟩

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
