module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Reed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.View

/-!
# Vertical persistence on the vine
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology


namespace Coupon
open Esis Edge Polar Garden
open scoped Common.Analytic

@[instance_reducible] def lawn (X : Sch ℚ) [X.Aff] : X.AffChart :=
  ⟨X.Func,algebraMap _ _,X.gpt, by
    have h : IsIso (X.ofPt X.gpt) := by
      apply (isIso_iff_app _).mpr
      intro S _ f
      constructor
      · rintro ⟨i,h⟩ ⟨j,k⟩ e
        apply Subtype.ext
        change X.map i h X.gpt = X.map j k X.gpt at e
        have e' := congrArg X.eval e
        rw [eval_map,eval_map,eval_gpt] at e'
        exact e'
      · exact fun x => ⟨⟨X.eval x,eval_over x⟩,map_eval_gpt x⟩
    have := (isIso_scheme_iff _).mpr h
    exact (prop_probe_iff (@AlgebraicGeometry.IsOpenImmersion) _).mpr inferInstance⟩

variable {X : Sch ℚ} [X.Aff]

theorem lawn_full (x : X.All) : x ∈ (lawn X).region := by
  rw [AffChart.mem_region, AffChart.contains_iff_range]
  exact ⟨⟨X.eval x.pt, eval_over x.pt⟩, map_eval_gpt _⟩

theorem lawn_eval (x : X.All) (a : X.Func) :
    (lawn X).value a x = X.eval x.pt a := by
  rw [AffChart.value_eq _ (lawn_full x)]
  refine DFunLike.congr_fun ((lawn X).map_inj (hi := (lawn X).lift_a (lawn_full x))
    (hj := eval_over x.pt) ?_) a
  exact ((lawn X).map_lift (lawn_full x)).trans (map_eval_gpt x.pt).symm

variable (D t : ℕ) [Tall D]

def stem : (vine D 0).space.AffChart := lawn _

theorem vine_mobile :
    MobileBook (book D t here) (foot D t) (stem D) := by
  intro S hS a ha x hx
  obtain ⟨x,rfl⟩ := surj_all x
  obtain ⟨M,⟨τ,u⟩,hτ,rfl⟩ := (book D t here).onto x
  let fl (σ : ℂ) := overPt ((book D t here).ch M (σ,u))
  have hf : Tendsto fl (𝓝[≠] τ) (𝓝 (fl τ)) := by
    apply (All.continuous_mk here).continuousAt.tendsto.comp
    exact Tendsto.comp ((book D t here).map_nhds M hτ).le
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  refine hf.frequently (Eventually.frequently ?_)
  change ∀ᶠ σ in 𝓝[≠] τ, fl σ ∈ S ∧ _
  filter_upwards [
    nhdsWithin_le_nhds (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hτ)),
    avoid_rootPt here ha M hτ]
    with σ hσ hm
  refine ⟨hS M τ σ u hτ hσ hx, ?_⟩
  change (lawn _).value a _ ≠ 0
  rw [lawn_eval]
  change (vine D 0).space.eval ((foot D t).hom.app here ((book D t here).ch M (σ,u))) a ≠ 0
  rw [book_ch, foot_ch _ _ hσ]
  exact hm

theorem vine_base : Fabric.Base (foot D t) (stem D) :=
  (vine_mobile D t).base lawn_full (inferInstanceAs (IsDedekindDomain (vine D 0).space.Func))

end Coupon


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
