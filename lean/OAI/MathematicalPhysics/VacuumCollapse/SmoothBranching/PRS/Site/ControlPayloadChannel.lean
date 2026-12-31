module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasSite

/-!
# Pinning and the bordering channel

Linear conversions for Replay solutions into the Cartesian exterior game
of the wave construction (PRS III.E). Near the center the Bank normalization
agrees with canonical chamber acceleration, up to the same change of basis
as for fields; we use this only on fields confined to radius .120.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Matrix Replay
open scoped Matrix FastInstances

variable (s : Site) (side : Bool)

/-- Send a field (or forcing) to chamber coordinates. -/
def ch : Fabric →ₗ[ℝ] Fabric where
  toFun f y := if rad (sp y) ≤ 0.121 then s.mint.T side y *ᵥ f (putAt side y) else 0
  map_add' f g := by
    funext y
    simp only [Pi.add_apply]
    split
    · exact mulVec_add ..
    · rw [add_zero]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply]
    split
    · exact mulVec_smul ..
    · rw [smul_zero]

open scoped Classical in
/-- Return a field from chamber coordinates. -/
def back : Fabric →ₗ[ℝ] Fabric where
  toFun f x := if x ∈ zone side 0.121 then
    (s.mint.T side (getAt side x))⁻¹ *ᵥ f (getAt side x)
    else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split
    · exact mulVec_add ..
    · rw [add_zero]
  map_smul' r f := by
    funext x
    simp only [Pi.smul_apply]
    split
    · exact mulVec_smul ..
    · rw [smul_zero]

/-- Observe a field with the Replay border functional. -/
def listen (band : Band) : Fabric →ₗ[ℝ] ℝ :=
  band.peek.comp (s.ch side)

/-- Add a complex multiple of the twisted border column to a forcing. -/
def post (z : ℂ) (band : Band) : ℂ →ₗ[ℝ] (Bool → Fabric) :=
  LinearMap.pi fun b => (s.back side).comp
    ((roll s.period z band.column).toLinear.comp (LinearMap.mulLeft ℝ (probe b)))

lemma ch_apply (f : Fabric) (y) :
    s.ch side f y =
      if rad (sp y) ≤ 0.121 then s.mint.T side y *ᵥ f (putAt side y) else 0 :=
  rfl

open scoped Classical in
lemma back_apply (f : Fabric) (x) :
    s.back side f x = if x ∈ zone side 0.121 then
      (s.mint.T side (getAt side x))⁻¹ *ᵥ f (getAt side x)
    else 0 :=
  rfl

lemma listen_apply (band : Band) (f : Fabric) :
    s.listen side band f = band.peek (s.ch side f) :=
  rfl

lemma post_apply (z : ℂ) (band : Band) (q : ℂ) (b : Bool) :
    s.post side z band q b = s.back side (roll s.period z band.column (probe b * q)) :=
  rfl

lemma listen_blank : s.listen side Band.blank = 0 :=
  LinearMap.ext fun _ => by rw [listen_apply, Band.blank_peek]; rfl

lemma post_blank (z : ℂ) : s.post side z Band.blank = 0 := by
  have e : roll s.period z Band.blank.column = 0 := by
    unfold roll
    apply Cx.ext_pair
    · rw [Cx.pair_re]
      funext x
      simp only [Band.blank, Pi.zero_apply, smul_zero, tsum_zero]
      rfl
    · rw [Cx.pair_im]
      funext x
      simp only [Band.blank, Pi.zero_apply, smul_zero, tsum_zero]
      rfl
  refine LinearMap.ext fun q => funext fun b => ?_
  rw [post_apply, e, Cx.zero_apply, map_zero]
  rfl

section

-- State these assuming only the coordinate left-inverse identity.

variable (hg : ∀ y, getAt side (putAt side y) = y)
include hg

lemma ch_confined (f : Fabric) (hf : Function.support f ⊆ zone side 0.12) :
    Confined (s.ch side f) := by
  intro y hy
  have hn : f (putAt side y) ≠ 0 := by
    refine fun he => hy ?_
    rw [ch_apply, he, mulVec_zero, ite_self]
  obtain ⟨u, hu, he⟩ := hf hn
  have ey : u = y := (hg _).symm.trans ((congrArg _ he).trans (hg _))
  exact ey ▸ hu

lemma back_support (f : Fabric) (hf : Confined f) :
    Function.support (s.back side f) ⊆ zone side 0.12 := by
  intro x hx
  change s.back side f x ≠ 0 at hx
  rw [back_apply] at hx
  split at hx
  · rename_i h
    obtain ⟨y, -, rfl⟩ := h
    rw [hg] at hx
    have hn : f y ≠ 0 := fun e => hx (by rw [e, mulVec_zero])
    exact ⟨y, hf y hn, rfl⟩
  · exact (hx rfl).elim

lemma ch_put (f : Fabric) (hf : Function.support f ⊆ zone side 0.12) (y) :
    s.ch side f y = s.mint.T side y *ᵥ f (putAt side y) := by
  rw [ch_apply]
  split
  · rfl
  · rename_i h
    have hz : f (putAt side y) = 0 := by
      by_contra he
      obtain ⟨u, hu, he⟩ := hf he
      have ey : u = y := (hg _).symm.trans ((congrArg _ he).trans (hg _))
      cases ey
      exact h (le_trans hu (by norm_num))
    rw [hz, mulVec_zero]

lemma back_put (f : Fabric) (hf : Confined f) (y) :
    s.back side f (putAt side y) = (s.mint.T side y)⁻¹ *ᵥ f y := by
  rw [back_apply, hg]
  split
  · rfl
  · rename_i h
    have hz : f y = 0 :=
      of_not_not fun he => h ⟨y, le_trans (hf y he) (by norm_num), rfl⟩
    rw [hz, mulVec_zero]

variable (hT : ∀ y, rad (sp y) ≤ 0.12 → (s.mint.T side y).det ≠ 0)
include hT

lemma ch_back (f : Fabric) (hf : Confined f) : s.ch side (s.back side f) = f := by
  funext y
  rw [ch_put _ _ hg _ (s.back_support side hg _ hf), back_put _ _ hg _ hf]
  by_cases hy : f y = 0
  · rw [hy, mulVec_zero, mulVec_zero]
  · rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hT y (hf y hy))), one_mulVec]

lemma back_ch (f : Fabric) (hf : Function.support f ⊆ zone side 0.12) :
    s.back side (s.ch side f) = f := by
  funext x
  have hc := s.ch_confined side hg f hf
  by_cases hx : x ∈ zone side 0.12
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [back_put _ _ hg _ hc, ch_put _ _ hg _ hf, mulVec_mulVec,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hT y hy)), one_mulVec]
  · exact (of_not_not fun he => hx (s.back_support side hg _ hc he)).trans
      (of_not_not fun he => hx (hf he)).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site
