module

public import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Compactification
public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.RegCharts
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Using Moser coordinates in a regularized system

Insert a Moser pair into any mode via `join`. Regularity (even across contact),
regularized energy, and symplectic forms.

Here `join i z x` uses only the non-i part of z, namely `rest i z`, and x is
a point of the punctured cotangent bundle as in `Compactification`. Its
`JoinDom` condition doesn't require positive radius, nor does it impose
the energy constraint.

* `join_eq_ofOrd`, `join_eq_write`: expressions in the two charts.
  Wherever one pole fails (e.g. ordinary chart at contact), use the
  other via `momentumFlip`; this is also how we prove regularity.
* `good_join_iff` identifies the energy constraint with `Kjoin = 0`.
* `pull2_join`: direct sum of the rest and Moser forms.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

namespace RegSys
open Kepler

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι]
variable {R : RegSys ι d Z} {i : ι} {h : ℝ}

section algebra

variable {z : Z} {x : Point d}

theorem join_eq_ofOrd (R : RegSys ι d Z) (i : ι) (z : Z) (hr : 0 < x.radius) :
    R.join i z x = R.ofOrd (R.put i z (x.q, x.p)) :=
  ite_eq_right (Ne.symm (sub_ne_zero.mp (Point.one_sub_ne_zero hr)))

section
omit [Fintype ι]

namespace Valid

variable (hR : R.Valid) (i : ι) (z : Z) (hx : x.Valid) (hr : 0 < x.momentumFlip.radius)
include hR hx hr

private theorem invert_put_flip :
    R.invert i (R.put i z (x.momentumFlip.q, x.momentumFlip.p)) =
      R.put i z (x.q, x.p) := by
  rw [invert, hR.proj_put, hx.momentumFlip.invert_q_p hr, Point.momentumFlip_momentumFlip,
    hR.put_put]

private theorem base_put_flip :
    R.base i (R.put i z (x.momentumFlip.q, x.momentumFlip.p)) =
      R.put i z (x.q, 0) := by
  rw [base, hR.proj_put, hx.momentumFlip.invert_q_p hr, Point.momentumFlip_momentumFlip,
    hR.put_put]

private theorem clock_put_flip :
    R.clock (some i) (R.put i z (x.momentumFlip.q, x.momentumFlip.p)) = x.radius := by
  rw [← hR.norm_q_invert, hR.invert_put_flip i z hx hr, q, hR.proj_put]
  exact hx.norm_q

end Valid

private theorem put_pair_eq (R : RegSys ι d Z) (i : ι) (z : Z) (q p : V d) :
    R.put i z (q, p) = R.put i z (q, 0) + R.inj i (0, p) := by
  unfold put
  vector

end

theorem Valid.join_eq_write (hR : R.Valid) (i : ι) (z : Z) (hx : x.Valid)
    (hr : 0 < x.momentumFlip.radius) :
    R.join i z x =
      R.write (some i) (R.put i z (x.momentumFlip.q, x.momentumFlip.p)) := by
  unfold join
  split
  · rfl
  · rename_i h
    rw [write_some_ne, hR.invert_put_flip i z hx hr]
    intro hp
    have he := hR.clock_put_flip i z hx hr
    simp [clock, hp, (hx.radius_pos_iff.2 h).ne] at he

namespace JoinDom

variable (hx : R.JoinDom i z x) (hR : R.Valid)
include hx hR

omit [Fintype ι] in
theorem mem_ordinary (hr : 0 < x.radius) :
    R.put i z (x.q, x.p) ∈ R.ordinary := by
  refine ⟨?_, ?_⟩
  · rw [put_pair_eq]
    exact hR.dom_add _ _ _ hx.mem
  · intro j
    by_cases hji : j = i
    · rw [hji, q, hR.proj_put]
      exact hx.valid.q_ne_zero hr
    · rw [put_pair_eq, hR.q_add_inj]
      exact hx.separated j hji

omit [Fintype ι] in
theorem mem_chartDom (hr : 0 < x.momentumFlip.radius) :
    R.put i z (x.momentumFlip.q, x.momentumFlip.p) ∈ R.chartDom (some i) := by
  rw [chartDom, mem_ofPred_eq, hR.base_put_flip i z hx.valid hr]
  refine ⟨?_, hx.mem, hx.separated⟩
  rw [q, hR.proj_put]
  exact hx.valid.momentumFlip.q_ne_zero hr

theorem Kjoin_eq (hr : 0 < x.radius) (h : ℝ) :
    R.Kjoin i h z x =
      x.radius * (R.H (R.put i z (x.q, x.p)) - h) := by
  rw [Kjoin, hx.valid.K_eq hr, H_eq R i, put_pair_eq R i z x.q x.p, hR.q_add_inj,
    hR.kinetic_Hrest hx.mem]
  simp only [energy, q, p, hR.proj_put]
  vector

theorem Kjoin_eq_K (hr : 0 < x.momentumFlip.radius) (h : ℝ) :
    R.Kjoin i h z x =
      R.K (some i) h (R.put i z (x.momentumFlip.q, x.momentumFlip.p)) := by
  rw [Kjoin, Point.K, K, hR.clock_put_flip i z hx.valid hr, hR.base_put_flip i z hx.valid hr]
  simp only [q, hR.proj_put, hx.valid.momentumFlip.norm_q, Point.radius_momentumFlip]
  vector

theorem ordinary_join_iff : (R.join i z x).Ordinary ↔ 0 < x.radius := by
  rcases hx.valid.or_radius_pos with hr | hr
  · rw [join_eq_ofOrd R i z hr]
    exact iff_of_true (ordinary_ofOrd (hx.mem_ordinary hR hr)) hr
  · rw [hR.join_eq_write i z hx.valid hr, hR.ordinary_write_iff (hx.mem_chartDom hR hr),
      hR.clock_put_flip i z hx.valid hr]

theorem contact_join_iff : (R.join i z x).Contact i ↔ x.radius = 0 := by
  rw [RegPoint.Contact, hx.ordinary_join_iff hR, not_lt]
  refine ⟨fun h => le_antisymm h.2 hx.valid.radius_nonneg, fun h => ⟨?_, h.le⟩⟩
  have hr := hx.valid.or_radius_pos.resolve_left (not_lt.mpr h.le)
  rw [hR.join_eq_write i z hx.valid hr]
  exact hR.has_write (hx.mem_chartDom hR hr)

theorem phys_join : R.phys (R.join i z x) = R.put i z (x.q, x.p) := by
  rcases hx.valid.or_radius_pos with hr | hr
  · rw [join_eq_ofOrd R i z hr, phys_ofOrd (hx.mem_ordinary hR hr)]
  · rw [hR.join_eq_write i z hx.valid hr, hR.phys_write (hx.mem_chartDom hR hr),
      hR.invert_put_flip i z hx.valid hr]

theorem read_join (hr : 0 < x.radius) :
    (R.join i z x).read none = R.put i z (x.q, x.p) := by
  rw [join_eq_ofOrd R i z hr, read_ofOrd (hx.mem_ordinary hR hr)]

theorem good_join_iff : R.Good h (R.join i z x) ↔ R.Kjoin i h z x = 0 := by
  rcases hx.valid.or_radius_pos with hr | hr
  · rw [join_eq_ofOrd R i z hr, hR.good_ofOrd_iff (hx.mem_ordinary hR hr),
      hx.Kjoin_eq hR hr, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero]
  · rw [hR.join_eq_write i z hx.valid hr, hR.good_write_iff (hx.mem_chartDom hR hr),
      hx.Kjoin_eq_K hR hr]

-- Choose a pole (ordinary or flipped) and corresponding chart for the
-- system. Bundle some properties used below to work uniformly in both cases.
private theorem choose_chart :
    ∃ T : Point d → Point d, ∃ c : Option ι,
      0 < (T x).radius ∧ R.put i z ((T x).q, (T x).p) ∈ R.chartDom c ∧
      AnalyticAt ℝ T x ∧
      Preserves (Point.form d) (Point.form d) (fderiv ℝ T x) ∧
      (∀ y : Point d, y.Valid → (T y).Valid) ∧
      ∀ S : RegSys ι d Z, S.Valid → ∀ w : Z, ∀ y : Point d, y.Valid → 0 < (T y).radius →
        S.join i w y = S.write c (S.put i w ((T y).q, (T y).p)) := by
  rcases hx.valid.or_radius_pos with hr | hr
  · refine ⟨id, none, hr, hx.mem_ordinary hR hr, analyticAt_id, ?_, fun _ h => h,
      fun S _ w _ _ h => join_eq_ofOrd S i w h⟩
    rw [fderiv_id]
    exact preserves_id _
  · exact ⟨Point.momentumFlip, some i, hr, hx.mem_chartDom hR hr,
      Point.analyticAt_momentumFlip analyticAt_id, Point.preserves_momentumFlip _,
      fun _ h => h.momentumFlip, fun _ hS w _ => hS.join_eq_write i w⟩

end JoinDom
end algebra

/-! ## Regularity -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {z : E → Z} {u : E → Point d}

namespace FamilyOn

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}
variable (hF : FamilyOn F s)
include hF

omit [Fintype ι] in
private theorem analyticAt_put_comp {p : E → A} {q : E → V d × V d}
    (hp : AnalyticAt ℝ p x) (hz : AnalyticAt ℝ z x) (hq : AnalyticAt ℝ q x)
    (ha : p x ∈ s) (i : ι) :
    AnalyticAt ℝ (fun x => (F (p x)).put i (z x) (q x)) x := by
  exact (hF.analyticAt_put ha i _ _).comp_of_eq (hp.prod (hz.prod hq)) rfl

private theorem eventually_joinDom {z₀ : Z} {u₀ : Point d}
    (ha : a ∈ s) (hd : (F a).JoinDom i z₀ u₀) :
    ∀ᶠ p in 𝓝 (a, z₀, u₀), p.1 ∈ s ∧
      (p.2.2.Valid → (F p.1).JoinDom i p.2.1 p.2.2) := by
  have h : AnalyticAt ℝ (fun p => (p.1, (F p.1).put i p.2.1 (p.2.2.q, 0))) (a, z₀, u₀) :=
    analyticAt_fst.prod (hF.analyticAt_put_comp analyticAt_fst
      (analyticAt_fst.fun_comp analyticAt_snd)
      ((Point.analyticAt_q (analyticAt_snd.fun_comp analyticAt_snd)).prod analyticAt_const) ha i)
  filter_upwards [h.continuousAt (hF.dom.mem_nhds ⟨ha, hd.mem⟩),
    eventually_all.mpr fun j => eventually_all.mpr fun hji => h.continuousAt.eventually
      ((hF.analyticAt_q ha j _).continuousAt.eventually_ne (hd.separated j hji))]
    with _ hm hj
  exact ⟨hm.1, fun hv => ⟨hv, hm.2, hj⟩⟩

/-- Local analytic extension from the Moser data to an open set. -/
theorem extension_join {z₀ : Z} {u₀ : Point d}
    (ha : a ∈ s) (hd : (F a).JoinDom i z₀ u₀) :
    ∃ f : A × Z × Point d → RegPoint ι Z,
      AnalyticAt ℝ f (a, z₀, u₀) ∧
      ∀ᶠ p in 𝓝 (a, z₀, u₀), p.2.2.Valid →
        (F p.1).JoinDom i p.2.1 p.2.2 ∧
        (F p.1).join i p.2.1 p.2.2 = f p := by
  obtain ⟨T, c, hr, hm, hT, _, _, he⟩ := hd.choose_chart (hF.valid _ ha)
  have hT' : AnalyticAt ℝ (fun p => T p.2.2) (a, z₀, u₀) :=
    hT.fun_comp_of_eq (analyticAt_snd.fun_comp analyticAt_snd) rfl
  have hQ := (Point.analyticAt_q hT').prod (Point.analyticAt_p hT' hr)
  have hp := hF.analyticAt_put_comp analyticAt_fst
    (analyticAt_fst.fun_comp analyticAt_snd) hQ ha i
  refine ⟨_, (hF.analyticAt_write ha hm).comp_of_eq (analyticAt_fst.prod hp) rfl, ?_⟩
  have hc := Point.continuous_radius.continuousAt.comp hT'.continuousAt
  filter_upwards [hF.eventually_joinDom ha hd, hc.eventually (lt_mem_nhds hr)] with p hd hr
  exact fun hv => ⟨hd.2 hv, he _ (hF.valid _ hd.1) _ _ hv hr⟩

variable {p : E → A}

theorem analyticAt_join (hp : AnalyticAt ℝ p x) (hz : AnalyticAt ℝ z x)
    (hu : AnalyticAt ℝ u x)
    (ha : p x ∈ s) (hd : (F (p x)).JoinDom i (z x) (u x))
    (hv : ∀ᶠ x in 𝓝 x, (u x).Valid) :
    AnalyticAt ℝ (fun x => (F (p x)).join i (z x) (u x)) x := by
  obtain ⟨_, hf, he⟩ := hF.extension_join ha hd
  have hp' := hp.prod (hz.prod hu)
  refine (hf.comp_of_eq hp' rfl).congr ?_
  filter_upwards [hv, hp'.continuousAt.eventually he] with y hv he
  exact (he hv).2.symm

theorem analyticAt_Kjoin {h : E → ℝ} (hp : AnalyticAt ℝ p x) (hh : AnalyticAt ℝ h x)
    (hz : AnalyticAt ℝ z x) (hu : AnalyticAt ℝ u x)
    (ha : p x ∈ s) (hd : (F (p x)).JoinDom i (z x) (u x)) :
    AnalyticAt ℝ (fun x => (F (p x)).Kjoin i (h x) (z x) (u x)) x := by
  have hp' := hF.analyticAt_put_comp hp hz
    ((Point.analyticAt_q hu).prod (analyticAt_const (v := 0))) ha i
  have hH := (hF.analyticAt_Hrest ha hd.mem hd.separated).comp_of_eq (hp.prod hp') rfl
  exact Point.analyticAt_K hu ((hF.k _ ha i).comp hp) (hh.sub hH) hd.valid.L_pos

end FamilyOn

namespace Valid

variable (hR : R.Valid)
include hR

theorem analyticAt_join (hz : AnalyticAt ℝ z x) (hu : AnalyticAt ℝ u x)
    (hd : R.JoinDom i (z x) (u x)) (hv : ∀ᶠ x in 𝓝 x, (u x).Valid) :
    AnalyticAt ℝ (fun x => R.join i (z x) (u x)) x := by
  exact hR.familyOn.analyticAt_join analyticAt_id hz hu (mem_univ _) hd hv

omit [NormedSpace ℝ E] in
theorem continuousWithinAt_join {s : Set E} (hz : ContinuousWithinAt z s x)
    (hu : ContinuousWithinAt u s x) (hd : R.JoinDom i (z x) (u x))
    (hv : ∀ᶠ x in 𝓝[s] x, (u x).Valid) :
    ContinuousWithinAt (fun x => R.join i (z x) (u x)) s x := by
  obtain ⟨f, hf, he⟩ := hR.familyOn.extension_join (mem_univ (0 : ℝ)) hd
  let p := fun x => ((0 : ℝ), z x, u x)
  have hp : ContinuousWithinAt p s x :=
    continuousWithinAt_const.prodMk (hz.prodMk hu)
  have hc : ContinuousAt f (p x) := hf.continuousAt
  refine (hc.comp_continuousWithinAt hp).congr_of_eventuallyEq ?_
    (he.self_of_nhds hd.valid).2
  filter_upwards [hv, hp.tendsto.eventually he] with y hv he
  exact (he hv).2

theorem differentiableAt_join (hz : DifferentiableAt ℝ z x) (hu : DifferentiableAt ℝ u x)
    (hd : R.JoinDom i (z x) (u x)) (hv : ∀ᶠ x in 𝓝 x, (u x).Valid) :
    DifferentiableAt ℝ (fun x => R.join i (z x) (u x)) x := by
  obtain ⟨f, hf, he⟩ := hR.familyOn.extension_join (mem_univ (0 : ℝ)) hd
  let p := fun x => ((0 : ℝ), z x, u x)
  have hp : DifferentiableAt ℝ p x := (differentiableAt_const _).prodMk (hz.prodMk hu)
  have hc : DifferentiableAt ℝ f (p x) := hf.differentiableAt
  refine (hc.comp x hp).congr_of_eventuallyEq ?_
  filter_upwards [hv, hp.continuousAt.eventually he] with y hv he
  exact (he hv).2

omit [Fintype ι] in
private theorem pull_put [FiniteDimensional ℝ Z] {Ω : Bil Z} (hΩ : R.Compatible Ω)
    (i : ι) {w : E → V d × V d} (hz : DifferentiableAt ℝ z x) (hw : DifferentiableAt ℝ w x) :
    pull Ω (fderiv ℝ (fun x => R.put i (z x) (w x)) x) =
      pull Ω (fderiv ℝ (fun x => R.rest i (z x)) x) +
      pull (canon (V d)) (fderiv ℝ w x) := by
  ext v v'
  simp only [add_apply, pull_apply]
  unfold put rest
  fd [hz, hw]
  exact hR.apply_put hΩ i _ _ _ _

theorem pull2_join [FiniteDimensional ℝ Z] {Ω : Bil Z} (hΩ : R.Compatible Ω)
    (hz : DifferentiableAt ℝ z x) (hu : DifferentiableAt ℝ u x)
    (hd : R.JoinDom i (z x) (u x)) (hv : ∀ᶠ x in 𝓝 x, (u x).Valid) :
    pull2 (RegPoint.form Ω) (fun x => R.join i (z x) (u x)) x =
      pull Ω (fderiv ℝ (fun x => R.rest i (z x)) x) +
      pull (Point.form d) (fderiv ℝ u x) := by
  obtain ⟨T, c, hr, hm, hT, hs, hv', he⟩ := hd.choose_chart hR
  let w := fun y => ((T (u y)).q, (T (u y)).p)
  let f := fun y => R.put i (z y) (w y)
  have hm' : f x ∈ R.chartDom c := hm
  have hu' := hT.differentiableAt.comp x hu
  have hc := Point.continuous_radius.continuousAt.comp hu'.continuousAt
  have he' : (fun y => R.join i (z y) (u y)) =ᶠ[𝓝 x] R.write c ∘ f := by
    filter_upwards [hv, hc.eventually (lt_mem_nhds hr)] with y hv hr
    exact he R hR _ _ hv hr
  have hw : DifferentiableAt ℝ w x := Point.differentiableAt_q_p hu' hr
  have hf : DifferentiableAt ℝ f x := by
    unfold f put rest
    cd [hz, hw]
  have hwrt := (hR.analyticAt_write hm').differentiableAt
  have hp := hR.pull2_write hΩ hm'
  dsimp only [pull2] at hp ⊢
  rw [he'.fderiv_eq, he'.eq_of_nhds, fderiv_comp x hwrt hf, Function.comp_apply,
    pull_comp, hp]
  have hpw : pull (canon (V d)) (fderiv ℝ w x) = pull (Point.form d) (fderiv ℝ (T ∘ u) x) :=
    Point.pull_q_p hu' (hv.mono fun _ => hv' _) hr
  unfold f
  rw [hR.pull_put hΩ i hz hw, hpw, fderiv_comp x hT.differentiableAt hu, pull_comp, hs.pull_eq]

end Valid

/-! ## Equivariance

Applies to rotations, reflections, embeddings and time reversal.
The hypotheses on writing charts are used only on ordinary and i charts;
for such equivariance in general, see also `ModeMap.write_slot`.
-/

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {M : RegPoint ι Z → RegPoint ι W} {F : Z → W}

theorem map_join {e : ℕ} {f : V d →L[ℝ] V e} {S : RegSys ι e W} {z : Z} {w : W}
    (hw : ∀ c u, M (R.write c u) = S.write c (F u))
    (hp : ∀ q p, F (R.put i z (q, p)) = S.put i w (f q, f p))
    (x : Point d) :
    M (R.join i z x) = S.join i w (x.map f) := by
  have he : (x.map f).momentumFlip = x.momentumFlip.map f := rfl
  unfold join
  rw [show (x.map f).1.1 = x.1.1 from rfl]
  split
  · rw [he, Point.q_map, Point.p_map, hw, hp]
  · rw [Point.q_map, Point.p_map, ← write_none, hw, hp, write_none]

theorem rev_join {S : RegSys ι d W} {z : Z} {w : W}
    (hw : ∀ c u, M (R.write c u) = S.write c (F u))
    (hp : ∀ q p, F (R.put i z (q, p)) = S.put i w (q, -p))
    (x : Point d) :
    M (R.join i z x) = S.join i w x.rev := by
  have he : x.rev.momentumFlip = x.momentumFlip.rev := rfl
  unfold join
  rw [show x.rev.1.1 = x.1.1 from rfl]
  split
  · rw [he, Point.q_rev, Point.p_rev, hw, hp]
  · rw [Point.q_rev, Point.p_rev, ← write_none, hw, hp, write_none]

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
