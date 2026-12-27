module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Branches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Form
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Air

/-!
# Certification by lifting

Through `L.air`, match our coordinates on the cubic with the
integral `L.F`. The lifts have the same derivative. Their limits at the cusp
∞ determine the integration constant.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X
namespace Relay

open Lift Filter UpperHalfPlane Function.Periodic
open scoped MatrixGroups Topology ModularForm

private def a (t : ℂ) := Star.x (L.air t)
private def b (t : ℂ) := Star.y (L.air t)

private lemma pair_air (t) : Pair (a t) (b t) :=
  ⟨Star.eqnE4 _⟩

private lemma pull_branch {x y : ℂ → ℂ} {w : ℂ} (h : Branch x y w) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v w ∧ deriv v w ≠ 0 ∧
      ∀ᶠ u in 𝓝 w, a (v u) = x u ∧ b (v u) = y u := by
  obtain ⟨t,e⟩ := L.air_surjective (Star.pt4 _ _ h.near.self_of_nhds.eqn)
  have ne : L.air t ≠ 0 := by simp [e]
  have hx := L.air_x ne
  have hy := L.air_y ne
  obtain ⟨v,av,_,hv⟩ := h.pull_pair (X := a) (Y := b) hx.1 hy.1
    (Eventually.of_forall pair_air) (by simp [a,e]) (by simp [b,e])
    (by rw [neg_mul]; exact hx.2.deriv) hy.2.deriv
  exact ⟨v,av,h.pull_ne av hv,hv⟩

private structure Above (z : ℍ) (t : ℂ) : Prop where
  first : a t = xx z
  second : b t = yy z

variable {z : ℍ} {t : ℂ}

private lemma Above.ne (h : Above z t) : L.air t ≠ 0 := by
  intro e
  exact yy_ne z (by rw [← h.second,b,e,Star.y_zero])

private def target (z : ℍ) := Star.pt4 (xx z) (yy z) (cubic z)

private lemma Above.target (h : Above z t) : L.air t = Relay.target z :=
  Star.xy_ext h.ne (Star.pt4_ne _)
    (by simpa [a,Relay.target] using h.first)
    (by simpa [b,Relay.target] using h.second)

private lemma velocity {f : ℂ → ℍ} {v : ℂ → ℂ} {w d : ℂ}
    (dv : DifferentiableAt ℂ v w)
    (above : ∀ᶠ u in 𝓝 w, Above (f u) (v u))
    (dx : HasDerivAt (xx ∘ f) ((-2 * yy (f w)) * d) w) :
    HasDerivAt v d w := by
  have h := above.self_of_nhds
  have da : HasDerivAt a (-2 * yy (f w)) (v w) := by
    rw [← h.second,neg_mul]
    exact (L.air_x h.ne).2
  have e : a ∘ v =ᶠ[𝓝 w] xx ∘ f := above.mono fun _ p => p.first
  rw [← mul_left_cancel₀ (denom_ne _) ((da.comp _ dv.hasDerivAt).unique
    (dx.congr_of_eventuallyEq e))]
  exact dv.hasDerivAt

private lemma interior (z : ℍ) :
    ∃ v : ℂ → ℂ, deriv v z ≠ 0 ∧
      ∀ᶠ w : ℍ in 𝓝 z, Above w (v w) ∧ HasDerivAt v (speed w) w := by
  obtain ⟨v,av,d,h⟩ := pull_branch (branch z)
  have hv : ∀ᶠ u in 𝓝 (z:ℂ), Above (ofComplex u) (v u) :=
    h.mono fun _ h => ⟨h.1,h.2⟩
  have tc := continuous_coe.tendsto z
  refine ⟨v,d,?_⟩
  filter_upwards [tc.eventually hv.eventually_nhds,
    tc.eventually av.eventually_analyticAt] with w hvw aw
  refine ⟨by simpa using hvw.self_of_nhds, velocity aw.differentiableAt hvw ?_⟩
  simpa using speed_deriv w

private lemma fresh (z) : speed z ≠ 0 := by
  obtain ⟨v,d,h⟩ := interior z
  rwa [← h.self_of_nhds.2.deriv]

variable {γ : SL(2,ℤ)}

private lemma lift_tail {c : ℝ} (hc : 0 < c) {v : ℂ → ℂ}
    (av : AnalyticAt ℂ v 0)
    (h : ∀ᶠ z : ℍ in atImInfty, Above (γ • z) (v (qParam c z))) :
    Tail γ c speed v := by
  refine ⟨av,?_⟩
  filter_upwards [cap_near (P := fun z u => Above (γ • z) (v (qParam c u))) h,
    (qParam_tendsto_atImInfty hc).eventually av.eventually_analyticAt] with z hz az
  exact velocity (f := fun u => γ • ofComplex u)
    (az.differentiableAt.comp _ (differentiable_qParam _)) hz (by simpa using! speed_smul γ z)

private lemma finite_tails (γ : SL(2,ℤ)) (hγ : γ ∉ grp) :
    ∃ v, Tail γ (capWidth γ) speed v ∧ deriv v 0 ≠ 0 := by
  obtain ⟨x,y,p,e⟩ := branch_cap hγ
  obtain ⟨v,av,d,h⟩ := pull_branch p
  refine ⟨v,lift_tail (capWidth_pos γ) av ?_,d⟩
  filter_upwards [(qParam_tendsto_atImInfty (capWidth_pos γ)).eventually h] with z h
  exact ⟨h.1.trans (e z).1, h.2.trans (e z).2⟩

private lemma huge (M : ℝ) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), M < ‖a t‖ := by
  have h : Tendsto (fun t : ℂ => ‖t^2‖ * M) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0:ℂ))).pow 2 |>.norm |>.mul_const M)
  filter_upwards [(h.mono_left nhdsWithin_le_nhds).eventually_lt L.air_poles.1.norm
    (by simp)] with t ht
  rw [norm_mul] at ht
  exact lt_of_mul_lt_mul_left ht (norm_nonneg _)

private def slope (t : ℂ) := -Star.t (L.air t)

private lemma infinity :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 = 0 ∧ deriv v 0 = 1 ∧
      ∀ᶠ z : ℍ in atImInfty, Above z (v (qParam 1 z)) := by
  have an : AnalyticAt ℂ slope 0 := L.air_t.1.neg
  have ds : HasDerivAt slope 1 0 := by simpa using! L.air_t.2.neg
  have s0 : slope 0 = 0 := by simp [slope]
  obtain ⟨u,au,u0,du,h⟩ := ratio_q
  obtain ⟨v,av,v0,e⟩ := pull au an (by rw [ds.deriv]; exact one_ne_zero)
    (s0.trans u0.symm)
  refine ⟨v,av,v0,?_,?_⟩
  · have d := ds.comp_of_eq 0 av.differentiableAt.hasDerivAt v0.symm
    simpa using d.unique (du.congr_of_eventuallyEq e)
  have q := qParam_tendsto_atImInfty zero_lt_one
  have tv : Tendsto v (𝓝 0) (𝓝 0) := by simpa [v0] using av.continuousAt.tendsto
  filter_upwards [q.eventually e, eventually_big,
    (tv.comp q).eventually (eventually_nhdsWithin_iff.mp (huge 2))] with z e big large
  let t := v (qParam 1 z)
  have r : slope t = xx z / yy z := e.trans (h z).symm
  have tn : t ≠ 0 := fun h0 =>
    div_ne_zero (xx_not_zero z) (yy_ne z) (by rw [← r,h0,s0])
  have p := (pair_air t).large_unique (pair z) (large tn) big
    (by simpa [slope,Star.t,a,b, neg_div] using r)
  exact ⟨p.1,p.2⟩

private lemma primitive : Modular.IsPrimitive L.f L.F :=
  (Star.E 1).primitive_spool

private lemma equal : diffForm L.f = speed := by
  obtain ⟨w,aw,hw,_,dw⟩ := L.F_cap_inf
  apply recognize primitive L.f_cusp fresh finite_tails _ aw dw.deriv (Eventually.of_forall hw)
  obtain ⟨v,av,_,dv,h⟩ := infinity
  exact ⟨v,lift_tail zero_lt_one av (by simpa),dv⟩

public lemma nonvanishing (z) : L.f z ≠ 0 :=
  right_ne_zero_of_mul (show diffForm L.f z ≠ 0 from equal ▸ fresh z)

private def offset (z : ℍ) := target z - L.air (L.F z)

private lemma locally_constant : IsLocallyConstant offset := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  obtain ⟨v,_,h⟩ := interior z
  filter_upwards [h,X.compare primitive equal (h.mono fun _ p => p.2)]
    with w pw e
  rw [offset,offset,← pw.1.target,← h.self_of_nhds.1.target,← map_sub,e,map_sub]

private lemma no_offset (z : ℍ) : offset z = 0 := by
  obtain ⟨w,aw,hw,w0,_⟩ := L.F_cap_inf
  obtain ⟨v,av,v0,_,h⟩ := infinity
  let r (z : ℍ) := v (qParam 1 z) - w (qParam 1 z)
  have t : Tendsto r atImInfty (𝓝 0) := by
    have q := qParam_tendsto_atImInfty zero_lt_one
    simpa [v0,w0] using! (av.continuousAt.tendsto.comp q).sub
      (aw.continuousAt.tendsto.comp q)
  obtain ⟨z',hz,hb⟩ := (h.and (t.eventually
    (eventually_nhdsWithin_iff.mp (huge ‖Star.x (offset z)‖)))).exists
  have e : offset z = L.air (r z') := by
    rw [locally_constant.apply_eq_of_preconnectedSpace z z', offset, ← hz.target, hw, ← map_sub]
  rw [e] at hb ⊢
  by_cases n : r z' = 0
  · rw [n,map_zero]
  · exact (lt_irrefl _ (hb n)).elim

private lemma visit (z : ℍ) : L.air (L.F z) = target z :=
  (sub_eq_zero.mp (no_offset z)).symm

public lemma ne (z) : L.air (L.F z) ≠ 0 := by simp [visit,target]

public lemma x_coord (z) : Star.x (L.air (L.F z)) = xx z := by simp [visit,target]
public lemma y_coord (z) : Star.y (L.air (L.F z)) = yy z := by simp [visit,target]

public lemma iff_lands {z z' : ℍ} :
    L.air (L.F z) = L.air (L.F z') ↔ Lands z z' := by
  rw [← xy_lands, ← x_coord, ← y_coord, ← x_coord, ← y_coord]
  exact ⟨fun h => ⟨by rw [h], by rw [h]⟩, fun h => Star.xy_ext (ne z) (ne z') h.1 h.2⟩

public lemma cap (hγ : γ ∉ grp) {C : ℂ}
    (h : Tendsto (fun z : ℍ => L.F (γ • z)) atImInfty (𝓝 C)) :
    L.air C ≠ 0 := by
  intro e
  obtain ⟨M,hM⟩ := bounded_cap.mp (finite_cap_x hγ)
  have t : Tendsto (fun z : ℍ => L.F (γ • z) - C) atImInfty (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.sub_const C, ?_⟩
    exact Eventually.of_forall fun z =>
      sub_ne_zero.mpr fun he => ne (γ • z) (by rw [he,e])
  obtain ⟨z,hz,p⟩ := (hM.and (t.eventually (huge M))).exists
  rw [a,map_sub,e,sub_zero,x_coord] at p
  exact p.not_ge hz

end Relay
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X
