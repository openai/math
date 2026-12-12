module

public import OAI.AlgebraicGeometry.ZilberPink.Interpretation

/-!
# Reading lemma: analytic quotient

The requirements `hol` and `stalk` in `Space` just ask for part of the
analytic quotient structure. Here is a check that they follow from *full*
agreement of the analytification with the analytic quotient. For this we
express agreement of the structure sheaves by identifying them as sheaves
of scalar functions, by the natural map taking values. Compare Pink's
dissertation §§3, 9.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open _root_.AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Analytic AG

variable {D : Datum} {S : Type} [Var S] (p : D.P.af → D.X → S)

namespace SheafAgreement

variable (h : SheafAgreement p)
  (quot : IsQuotientMap (Function.uncurry p))

include h quot

theorem hol (a x) : HolAt (points S ∘ p a) x := by
  have ct : Continuous (points S ∘ p a) :=
    (continuous_iff_continuousAt.mpr fun _ => (Var.hol_points _).continuousAt).comp
      (quot.continuous.comp (continuous_const.prodMk continuous_id))
  apply Scheme.Hom.regAt_an_iff.mpr
  apply Eventually.of_forall
  intro z
  let y := points S (p a z)
  refine ⟨(((model S).π.anSupport _).continuous.comp ct).continuousAt, ?_⟩
  intro v hv
  apply ((h.im y (fun w => w.val.eval v)).mp ?_).self_of_nhds a z rfl
  refine ⟨(model S).π.anRaw _ v y, ?_⟩
  rw [(model S).π.anHolOs_anRaw (x:=y) hv]
  exact rep_holGerm ((model S).π.regAt_eval hv)

theorem stalk (K : D.Level)
    (hmul : ∀ (g : D.plus) (x : D.X), HolAt (fun z => g • z) x)
    (eqn : ∀ (x y : D.X) a b, p a x = p b y ↔
      ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧ b⁻¹ * D.P.diag g * a ∈ K.val)
    (a x) (hl : IsLocalHomeomorphOn (p a) ({x} : Set D.X)) :
    Function.Bijective
      ((HolOs.pull _ (hol p h quot a x)).comp ((model S).π.anHolOs _)) := by
  let q := points S ∘ p a
  let y := q x
  have hq : HolAt q x := hol p h quot a x
  obtain ⟨e,he,r⟩ : ∃ e : OpenPartialHomeomorph D.X (model S).ratPt,
      x ∈ e.source ∧ q = e := by
    obtain ⟨e₀,he₀,r₀⟩ := hl x (Set.mem_singleton _)
    let e₁ : S ≃ₜ (model S).ratPt := {
      toEquiv := points S
      continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (Var.hol_points _).continuousAt
      continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (Var.hol_points_symm _).continuousAt
    }
    exact ⟨e₀.trans e₁.toOpenPartialHomeomorph, ⟨he₀,trivial⟩, congrArg (points S ∘ ·) r₀⟩
  have em : e x = y := congrFun r.symm x
  have ht : y ∈ e.target := em ▸ e.map_source he
  have inv : Tendsto e.symm (𝓝 y) (𝓝 x) := by
    have t := (e.continuousAt_symm ht).tendsto
    rwa [show e.symm y = x from em ▸ e.left_inv he] at t
  let A := (model S).π.anHolOs y
  constructor
  · intro b c eq
    change (HolOs.pull q hq) (A b) = (HolOs.pull q hq) (A c) at eq
    have eq' : (A b).rep ∘ q =ᶠ[𝓝 x] (A c).rep ∘ q := by
      apply (HolOs.rep_pull _ hq _).symm.trans
      rw [eq]
      exact HolOs.rep_pull _ hq _
    apply h.inj y
    apply HolOs.ext_rep
    filter_upwards [eq'.comp_tendsto inv, e.eventually_right_inverse ht] with z h₁ h₂
    change (A b).rep (q (e.symm z)) = (A c).rep (q (e.symm z)) at h₁
    rw [show q (e.symm z) = z from (congrFun r _).trans h₂] at h₁
    exact h₁
  · intro b
    let f := b.rep ∘ e.symm
    obtain ⟨g,hg⟩ : ∃ g, (A g).rep =ᶠ[𝓝 y] f := by
      apply (h.im y f).mpr
      filter_upwards [inv.eventually b.holAt_rep.eventually, e.open_target.mem_nhds ht]
        with z hz hz' c t eq
      -- The transition is by a group element.
      obtain ⟨g,hg,hk⟩ := (eqn t (e.symm z) c a).mp ((points S).injective
        (eq.trans (((congrFun r _).trans (e.right_inv hz')).symm)))
      let u := fun t : D.X => D.rationalLift g • t
      have hu : HolAt u t := hmul _ _
      change u t = _ at hg
      rw [← hg] at hz
      apply (hz.comp hu).congr
      have us : u t ∈ e.source := hg ▸ e.map_target hz'
      filter_upwards [hu.continuousAt.tendsto.eventually (e.eventually_left_inverse us)]
        with t' ht'
      have e' := (congrArg (points S)
        ((eqn t' (u t') c a).mpr ⟨g, rfl, hk⟩)).trans (congrFun r _)
      change b.rep (u t') = b.rep (e.symm (points S (p c t')))
      rw [e', ht']
    refine ⟨g, HolOs.ext_rep ((HolOs.rep_pull q hq (A g)).trans ?_)⟩
    apply (hg.comp_tendsto hq.continuousAt).trans
    filter_upwards [e.eventually_left_inverse he] with z hz
    exact congrArg b.rep ((congrArg e.symm (congrFun r _)).trans hz)

end SheafAgreement
end OAI.AlgebraicGeometry.ZilberPink.Pink
