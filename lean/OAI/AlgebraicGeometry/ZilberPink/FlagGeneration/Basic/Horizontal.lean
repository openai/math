module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Dual
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Slide
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
import OAI.NumberTheory.Transcendence.MumfordTate.H.FiltrationTrivialization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
Horizontal flags: sum, tensor (in positive domain), dual.

Following the release. Adapting in particular from PeriodBounds.SchwarzBounds.Motion
(dropping weight and mixed Hodge structure requirements; modified code).
Cf. also PLift.Fierce.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration (dualF)
open Matrix Groups Filter Topology Module
open PeriodBounds.MarkedSystems.FormalFlags (ModuleFlag)
open Spec.View (Slide risers)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}
variable {n m : Type} [Fintype n] [Fintype m]
variable {X : E → ModuleFlag ℂ n} {Y : E → ModuleFlag ℂ m}

private lemma riser_map (h : Horizontal X z) {f : Matrix m n ℂ}
    (hf : ∀ x p, ((X x) p).map f.mulVecLin ≤ (Y x) p) (p : ℤ) :
    ((X z) p).map f.mulVecLin ≤ risers Y z p := by
  have lift := (Spec.View.slide_of_horizontal h).shift f.mulVecLin 0
  simp only [add_zero] at lift
  intro v hv
  obtain ⟨s, hs, rfl, dh⟩ := lift p hv
  exact ⟨s, ⟨hs.hol, hs.mem.mono fun x hx => hf x _ hx⟩, rfl, fun a => hf _ _ (dh a)⟩

lemma rank_plus (F : ModuleFlag ℂ n) (G : ModuleFlag ℂ m) (p) :
    finrank ℂ (F.plus G p) = finrank ℂ (F p) + finrank ℂ (G p) := by
  unfold ModuleFlag.plus
  let e : ↥((F p).prod (G p)) ≃ₗ[ℂ] (F p × G p) := {
    toFun x := (⟨_,x.2.1⟩,⟨_,x.2.2⟩)
    invFun x := ⟨(x.1.1,x.2.1), x.1.2, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  rw [← finrank_prod, ← e.finrank_eq]
  exact ((vecSumEquiv n m ℂ).ofSubmodules _ _ (Submodule.map_equiv_eq_comap_symm _ _)).finrank_eq.symm

lemma sum (h : Horizontal X z) (k : Horizontal Y z) :
    Horizontal (fun x => (X x).plus (Y x)) z where
  rank p := by
    filter_upwards [h.rank p, k.rank p] with y left right
    rw [rank_plus, rank_plus]
    exact add_le_add left right
  lift := by
    classical
    change Slide (fun x p => sumSub (X x p) (Y x p)) z
    intro p
    beta_reduce
    rw [sumSub_sup]
    refine sup_le (h.riser_map ?_ _) (k.riser_map ?_ _)
    · intro x q; rw [sumSub_sup]; exact le_sup_left
    · intro x q; rw [sumSub_sup]; exact le_sup_right

lemma tensor [DecidableEq n] [DecidableEq m] {A : Spec.Pairing n} {B : Spec.Pairing m}
    (h : Horizontal X z) (k : Horizontal Y z)
    (hpos : ∀ᶠ x in 𝓝 z, A.Positive (X x))
    (kpos : ∀ᶠ x in 𝓝 z, B.Positive (Y x)) :
    Horizontal (fun x => (X x).tensor (Y x)) z where
  rank p := by
    obtain ⟨g,-,-,eg⟩ := Spec.FramedAt.of_horizontal h hpos
    obtain ⟨u,-,-,eu⟩ := Spec.FramedAt.of_horizontal k kpos
    filter_upwards [eg, eu] with x gx ux
    change X x = (X z).map (g x) at gx
    change Y x = (Y z).map (u x) at ux
    rw [gx, ux, ← ModuleFlag.map_tensor]
    exact Submodule.finrank_map_le _ _
  lift := (Spec.View.slide_of_horizontal h).bilin (Spec.View.slide_of_horizontal k) vecTensor

private lemma liftFunctional (h : Horizontal X z) (hX : ∀ᶠ x in 𝓝 z, Antitone (X x))
    (p : ℤ) (a : (n → ℂ) →L[ℂ] ℂ)
    (ha : ∀ v ∈ X z p, a v = 0) :
    ∃ s, AnalyticAt ℂ s z ∧ s z = a ∧
      (∀ᶠ x in 𝓝 z, ∀ v ∈ X x p, s x v = 0) ∧
      ∀ u, ∀ v ∈ X z (p + 1), (fderiv ℂ s z u) v = 0 := by
  obtain ⟨g, -, gz, gi, he⟩ := OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal.hasAnalyticTrivialization h p
  let s x := a.comp (Ring.inverse (g x))
  have an : AnalyticAt ℂ s z :=
    ((ContinuousLinearMap.compL ℂ (n → ℂ) (n → ℂ) ℂ a).analyticAt _).comp gi
  have sz : s z = a := by unfold s; rw [gz, Ring.inverse_one]; rfl
  have kill : ∀ᶠ x in 𝓝 z, ∀ v ∈ X x p, s x v = 0 := by
    filter_upwards [he] with x hx v hv
    rw [← hx.2] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    change a ((Ring.inverse (g x) * (g x)) w) = 0
    rw [Ring.inverse_mul_cancel _ hx.1]
    exact ha _ hw
  refine ⟨s, an, sz, kill, ?_⟩
  intro u v hv
  obtain ⟨t, ht, rfl, dh⟩ := h.lift _ _ hv
  have e : (fun x => s x (t x)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [kill, ht.mem, hX] with x hx hx' anti
    exact hx _ (anti (by omega) hx')
  have hd := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℂ)) u
  rw [fderiv_clm_apply an.differentiableAt ht.hol.differentiableAt, fderiv_fun_const] at hd
  change s z (fderiv ℂ t z u) + _ = 0 at hd
  rw [sz, ha _ (by simpa using dh u), zero_add] at hd
  exact hd

lemma dual (h : Horizontal X z) (hX : ∀ᶠ x in 𝓝 z, Antitone (X x)) :
    Horizontal (fun x => dualF (X x)) z := by
  constructor
  · intro p
    filter_upwards [(Spec.View.slide_of_horizontal h).lsc (1-p)] with x hx
    unfold dualF
    have a := finrank_add_finrank_dotPerp (X z (1-p))
    have b := finrank_add_finrank_dotPerp (X x (1-p))
    omega
  classical
  intro p v hv
  let e := (dotProductEquiv ℂ n).trans LinearMap.toContinuousLinearMap
  let L := e.symm.toLinearMap.toContinuousLinearMap
  have inv (a) : e (L a) = a := e.apply_symm_apply a
  obtain ⟨s, an, sz, mem, dm⟩ := h.liftFunctional hX (1 - p) (e v) (mem_dotPerp.mp hv)
  refine ⟨L ∘ s, ⟨(L.analyticAt _).comp an, ?_⟩, ?_, ?_⟩
  · filter_upwards [mem] with x hx
    apply mem_dotPerp.mpr
    intro w hw
    change e (L (s x)) w = _
    exact inv _ ▸ hx _ hw
  · rw [Function.comp_apply, sz]
    exact e.symm_apply_apply v
  intro u
  rw [fderiv_comp _ L.differentiableAt an.differentiableAt, L.fderiv]
  apply mem_dotPerp.mpr
  rw [show 1 - (p - 1) = 1 - p + 1 by omega]
  intro w hw
  change e (L (fderiv ℂ s z u)) w = _
  rw [inv]
  exact dm _ _ hw

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal
