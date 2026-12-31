module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
public import OAI.Analysis.AsymptoticField.LaunchDerivative


open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open MovingDomain Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

open Function (support)

section
variable [Scale]

/-- Filtered launch coefficient and primitive. -/
structure LaunchFiltered (H Z R C : ℝ) (Δ K : Set AsymptoticVector3)
    (g p q : AsymptoticVector3 → 𝓡) : Prop where
  lineExtensionBound_p : MovingDomain.LineExtensionBound (space H R) p C
  lineExtensionBound_q : MovingDomain.LineExtensionBound (space H Z) q (C / R)
  support_p : support p ⊆ Δ
  support_q : support q ⊆ Δ
  curl_p : support (ccurl univ (vertical p)) ⊆ K
  curl_q : support (ccurl univ (vertical q)) ⊆ K
  diff : dirDerivWithin univ (asymptoticUnitVec 2) q = fun x => p x - g x

/-- Filtered stress T: improved prices and controlled change from S. -/
structure ProbeBudget.Filtered [Params] (d : ProbeBudget) (C D A : ℝ) (S T : Stress) : Prop where
  paid : MovingDomain.LineExtensionBound d.paid T C
  dot : MovingDomain.LineExtensionBound d.paid (MovingDomain.dot T) D
  inside : MovingDomain.Inside d.floorplan d.floor T
  symm : ∀ p ∈ d.floorplan, (T p).IsSymm
  anchor : ∀ i, MovingDomain.LineExtensionBound d.paid (d.anchored i T) (d.tier.Z * C)
  error : MovingDomain.LineExtensionBound d.daybook (fun p => T p - S p) (A / d.tier.Z)

end

/-! ## Curl of vertical data -/
variable [Scale]
section
variable {g : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3}

lemma dirDerivWithin_vertical (h : RegularAt g x) (v) :
    dirDerivWithin univ v (vertical g) x = dirDerivWithin univ v g x • asymptoticUnitVec 2 := by
  unfold vertical
  rw [h.cdr.dirDerivWithin_smul (RegularAt.const _).cdr, dirDerivWithin_const, smul_zero]
  simp

lemma jacobianWithin_vertical (h : RegularAt g x) (i j) :
    jacobianWithin univ (vertical g) x i j =
      if i = 2 then dirDerivWithin univ (asymptoticUnitVec j) g x else 0 := by
  change ((jacobianWithin _ _ _).col j) i = _
  rw [jacobianWithin_col, dirDerivWithin_vertical h]
  by_cases he : i = 2 <;> simp [asymptoticUnitVec, he]

lemma ccurl_vertical (h : RegularAt g x) :
    ccurl univ (vertical g) x = ![dirDerivWithin univ (asymptoticUnitVec 1) g x,
      -dirDerivWithin univ (asymptoticUnitVec 0) g x, 0] := by
  rw [ccurl_eq_axial]
  simp [axial, jacobianWithin_vertical h]

lemma ccurl_vertical_zero (h : RegularAt g x) :
    ccurl univ (vertical g) x = 0 ↔ ∀ i : Fin 3, i ≠ 2 →
      dirDerivWithin univ (asymptoticUnitVec i) g x = 0 := by
  rw [ccurl_vertical h]
  simp [funext_iff, Fin.forall_fin_succ]
  exact and_comm

lemma support_ccurl_vertical (h : Regular g) {K : Set AsymptoticVector3} :
    Function.support (ccurl univ (vertical g)) ⊆ K ↔
      ∀ i : Fin 3, i ≠ 2 → Function.support (dirDerivWithin univ (asymptoticUnitVec i) g) ⊆ K := by
  simp only [Function.support_subset_iff', ccurl_vertical_zero (h.regAt Filter.univ_mem)]
  exact ⟨fun h i hi x hx => h x hx i hi, fun h x hx i hi => h i hi x hx⟩

end

/-! ## Transfer through the late anchor

Spatial rates across the anchor: in either direction the third
coordinate is unchanged; the other two obey a displacement estimate.
-/

variable [Params]
open Filter Topology

namespace ProbeBudget

/-- Passage to anchor labels, including time. -/
def anchorPoint (d : ProbeBudget) (p : ST) := (p.1, d.psi p.2)

namespace Climate
variable {d : ProbeBudget} (h : d.Climate) {x : AsymptoticVector3}
include h

lemma psi_image : d.psi '' d.omega = d.omega := by
  by_cases k : d.tier = .K
  · exact (h.columns.anchor k).image
  rw [h.columns.simple k, image_id]

lemma psi_change : IsChange d.omega d.psi := by
  by_cases k : d.tier = .K
  · exact (h.columns.anchor k).change
  rw [h.columns.simple k]
  exact (Place.id h.open_omega).toIsChange

lemma psi_last (hx : x ∈ d.omega) : d.psi x 2 = x 2 := by
  by_cases k : d.tier = .K
  · exact (h.columns.anchor k).last x hx
  rw [h.columns.simple k]
  rfl

omit h [Params] in
private lemma anchor_jet {H Z : ℝ} (hh : 0 < H) (hz : H ≤ Z) {P : Set AsymptoticVector3}
    (hp : P ⊆ {v | ‖cap H Z v‖ ≤ 1}) {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularAt f x) (hl : ∀ᶠ y in 𝓝 x, f y 2 = y 2)
    (hs : JetBound P (fun y => f y - f x) x H⁻¹ ∨ f =ᶠ[𝓝 x] (fun y => y)) :
    PositiveOrderJetBound P f x {v | ‖cap H Z v‖ ≤ 1} := by
  have hm := PositiveOrderJetBound.id (x := x) (by simp [cap_norm hh hz]) hp
  rcases hs with hs | hs
  · refine ⟨hf, fun vs hvs hne => (cap_le hh hz).mpr ⟨?_, ?_⟩⟩
    · have a := hs.bound vs hvs
      rwa [hf.cdr.cds_sub (RegularAt.const _).cdr, cds_const _ hne, sub_zero] at a
    · rw [← hf.cdr.cds_apply, cds_congr_nhds hl,
          (RegularAt.id (p := x)).cdr.cds_apply]
      exact ((cap_le hh hz).mp (hm.maps vs hvs hne)).2
  · exact hm.congr hs

lemma psi_mem (hx : x ∈ d.omega) : d.psi x ∈ d.omega :=
  h.psi_image.le (mem_image_of_mem _ hx)

lemma psi_jet [HarmonicTransfer.FarApart] (hx : x ∈ d.omega) :
    PositiveOrderJetBound {v | ‖cap d.tier.H d.tier.payZ v‖ ≤ 1} d.psi x
      {v | ‖cap d.tier.H d.tier.Z v‖ ≤ 1} := by
  have hz : d.tier.Z ≤ d.tier.payZ := by ratify d.tier []
  refine anchor_jet d.tier.H_pos d.tier.H_Z
    (fun v hv => (cap_mono d.tier.H_pos d.tier.H_Z hz v).trans hv)
    (h.psi_change.regAt hx) (mem_of_superset (h.psi_change.nhds hx) fun _ => h.psi_last) ?_
  by_cases k : d.tier = .K
  · exact .inl ((h.columns.anchor k).size x hx)
  · exact .inr (by rw [h.columns.simple k]; exact .rfl)

lemma psi_inverse_jet [HarmonicTransfer.FarApart] {Z : ℝ} (hz : d.tier.H ≤ Z) (hx : x ∈ d.omega) :
    PositiveOrderJetBound {v | ‖v‖ ≤ d.tier.H⁻¹ ∧ v 2 = 0} (Function.invFunOn d.psi d.omega) x
      {v | ‖cap d.tier.H Z v‖ ≤ 1} := by
  have hx' := h.psi_image.ge hx
  have he := h.psi_change.inj.leftInvOn_invFunOn
  have hi := h.psi_change.inverse he
  refine anchor_jet d.tier.H_pos hz ?_ (hi.regAt hx') ?_ ?_
  · rintro v ⟨hv, h2⟩
    exact (cap_le d.tier.H_pos hz).mpr ⟨hv, by
      rw [h2, norm_zero]; exact inv_nonneg.mpr (d.tier.H_pos.le.trans hz)⟩
  · filter_upwards [hi.nhds hx']
    rintro _ ⟨y, hy, rfl⟩
    rw [he hy, h.psi_last hy]
  · by_cases k : d.tier = .K
    · exact .inl ((h.columns.anchor k).sizeInv x hx)
    · right
      filter_upwards [hi.nhds hx']
      rintro _ ⟨y, hy, rfl⟩
      rw [he hy, h.columns.simple k]
      rfl

variable {p : ST}

lemma anchorPoint_reg : RegularOn d.anchorPoint d.floorplan :=
  RegularOn.id.fst.prod (h.psi_change.reg.comp RegularOn.id.snd
    (fun _ hp => (h.floor_eq.le hp).2))

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : ST → E}

private lemma dirDerivWithin_anchor_comp (hp : p ∈ d.floorplan) (hf : RegularAt f (d.anchorPoint p))
    (u : ST) :
    dirDerivWithin univ u (fun z => f (d.anchorPoint z)) p =
      dirDerivWithin univ (u.1, jacobianWithin univ d.psi p.2 *ᵥ u.2) f (d.anchorPoint p) := by
  rw [jacobianWithin_mulVec]
  have hi : HasRegularDerivAlongAt p u id u := .id
  have hm := (h.psi_change.regAt (h.floor_eq.le hp).2).cdat u.2
  exact ((hf.cdat _).comp (hi.fst.prod (hm.comp hi.snd))).eqn

lemma dot_anchor_comp (hp : p ∈ d.floorplan) (hf : RegularAt f (d.anchorPoint p)) :
    MovingDomain.dot (fun z => f (d.anchorPoint z)) p = MovingDomain.dot f (d.anchorPoint p) := by
  simpa only [MovingDomain.dot, Matrix.mulVec_zero] using h.dirDerivWithin_anchor_comp hp hf (1, 0)

lemma anchored_comp (hp : p ∈ d.floorplan) (hf : RegularAt f (d.anchorPoint p)) (i) :
    d.anchored i (fun z => f (d.anchorPoint z)) p =
      dirDerivWithin univ (0, asymptoticUnitVec i) f (d.anchorPoint p) := by
  have hd := h.psi_change.det _ (h.floor_eq.le hp).2
  rw [anchored, h.dirDerivWithin_anchor_comp hp hf, basis]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.one_mulVec]

end Climate
end ProbeBudget
end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
