module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegPass
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegNCDefs
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegTrace
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.Derivative
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic

/-!
# NC local continuation through regularized collisions

For the algorithms of Papers I–III. The system parameters, such as masses,
should be included in the input. No computability of base points is assumed.

Main results, for a system depending NC analytically on parameters
(`RegSys.NCFamilyOn`):

* `ncAt_flowOrd`: analytic NC at every point of the domain of the
  regularized flow with ordinary endpoints (in ordinary coordinates).
* `exists_continues`: local analytic NC continuation of a passage
  between arbitrary regularized points, with free final chart time.
  Useful in particular to produce section maps via IFT.

We compute the continuations constructed in `RegTrace` (the itinerary
prefix can *always* be chosen with rational durations). A passage
stays locally describable by this same finite composition: steps
with rational durations and then a step with the free input time
(or ending at a requested physical time, for ordinary output).
This is a germ result; no algorithm for selecting itineraries at
arbitrary points is needed here.

Each step uses a chart flow including the clock
(`VF.ncAt_flow_param`) and chart operations. For NC of
these operations and the chart field, we mirror the closure proofs
of analyticity in `RegAnalytic`.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter NC
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

-- Cache this frequent coordinate instance in proofs.
private noncomputable local instance (priority := 1001) : Coord (V d) := inferInstance

-- Local AutoDiff rules so we can lift the analytic closure arguments to NCAt.
attribute [local ad_prop 2 1] NCAt
attribute [local ad_rule] NCAt.id NCAt.zero NCAt.one NCAt.add NCAt.sub NCAt.mul NCAt.inv
  NCAt.div NCAt.smul NCAt.sum NCAt.prod NCAt.pair NCAt.fst NCAt.snd NCAt.pow NCAt.inner
  NCAt.norm NCAt.clm_apply
attribute [local ad_rule 2000] NCAt.norm_sq

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
variable {x : E}

private theorem nc_comp {y : F} {f : F → G} {g : E → F}
    (hf : NCAt f y) (hg : NCAt g x) (hy : g x = y) :
    NCAt (fun a => f (g a)) x := by
  subst y; exact hf.comp hg

private theorem nc_two : NCAt (fun _ => (2 : ℝ)) x := by nc

private theorem nc_partial {f : E → F → G} {g : E → F}
    (hf : NCAt (fun p : E × F => f p.1 p.2) (x, g x)) (hg : NCAt g x) :
    NCAt (fun y => fderiv ℝ (f y) (g y)) x := by
  have hp := NCAt.id.pair hg
  have hi : NCAt (fun _ => ContinuousLinearMap.inr ℝ E F) x := by nc
  apply ((nc_comp hf.fderiv hp rfl).clm_comp hi).congr
  filter_upwards [hp.continuousAt.eventually hf.eventually] with y hy
  exact (hy.analyticAt.differentiableAt.hasFDerivAt.comp (g y)
    (hasFDerivAt_prodMk_right y (g y))).fderiv.symm

end

attribute [local ad_rule lift hf g] nc_comp
attribute [local ad_rule] nc_two nc_partial

/-! ### Operations -/

namespace Kepler

theorem ncAt_invert_fst (u : V d × V d) :
    NCAt (fun v => (invert v).1) u := by
  dsimp only [invert]
  cd

theorem ncAt_invert {u : V d × V d} (h : u.2 ≠ 0) :
    NCAt invert u := by
  apply (ncAt_invert_fst u).pair
  cd
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)

end Kepler

namespace RegPoint

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z] [Fintype ι]

theorem ncAt_read {c : Option ι} {x : RegPoint ι Z} (hc : x.Has c) :
    NCAt (read c) x := by
  unfold read wt
  nc
  exact ne_of_gt hc

end RegPoint

namespace RegSys.NCFamilyOn

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Coord Z]
variable {h : ℝ}
variable {i : ι} {c : Option ι} {x y : RegPoint ι Z} {z : Z}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [Coord A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}

variable (hF : NCFamilyOn F s)
include hF

theorem comp {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Coord B]
    {u : Set B} {g : B → A} (hu : IsOpen u) (hg : ∀ b ∈ u, NCAt g b)
    (hm : MapsTo g u s) :
    NCFamilyOn (fun b => F (g b)) u := by
  exact {
    isOpen := hu
    valid := fun _ hb => hF.valid _ (hm hb)
    proj := fun b hb i => (hF.proj _ (hm hb) i).comp (hg b hb)
    inj := fun b hb i => (hF.inj _ (hm hb) i).comp (hg b hb)
    k := fun b hb i => (hF.k _ (hm hb) i).comp (hg b hb)
    pois := fun b hb => (hF.pois _ (hm hb)).comp (hg b hb)
    h0 := fun b hb z hz => by cd [hF.h0 _ (hm hb) _ hz, hg b hb]
    dom := (hF.familyOn.comp hu (fun b hb => (hg b hb).analyticAt) hm).dom }

theorem ncAt_q (ha : a ∈ s) (i : ι) (z : Z) :
    NCAt (fun x : A × Z => (F x.1).q i x.2) (a, z) := by
  unfold q
  cd [hF.proj _ ha i]

theorem ncAt_p (ha : a ∈ s) (i : ι) (z : Z) :
    NCAt (fun x : A × Z => (F x.1).p i x.2) (a, z) := by
  unfold p
  cd [hF.proj _ ha i]

theorem ncAt_rest (ha : a ∈ s) (i : ι) (z : Z) :
    NCAt (fun x : A × Z => (F x.1).rest i x.2) (a, z) := by
  unfold rest
  cd [hF.proj _ ha i, hF.inj _ ha i]

theorem ncAt_base (ha : a ∈ s) (i : ι) (z : Z) :
    NCAt (fun x : A × Z => (F x.1).base i x.2) (a, z) := by
  unfold base put
  cd [@Kepler.ncAt_invert_fst, hF.proj _ ha i, hF.inj _ ha i, hF.ncAt_rest ha i z]

theorem ncAt_put (ha : a ∈ s) (i : ι) (z : Z) (u : V d × V d) :
    NCAt (fun x : A × Z × V d × V d => (F x.1).put i x.2.1 x.2.2) (a, z, u) := by
  unfold put
  cd [hF.ncAt_rest ha i z, hF.inj _ ha i]

theorem ncAt_invert (ha : a ∈ s) (hp : (F a).p i z ≠ 0) :
    NCAt (fun x : A × Z => (F x.1).invert i x.2) (a, z) := by
  unfold invert
  cd [Kepler.ncAt_invert hp, hF.ncAt_put ha i z, hF.proj _ ha i]

variable [Fintype ι]

theorem ncAt_Hrest (ha : a ∈ s) (hz : z ∈ (F a).dom)
    (hsep : ∀ j, j ≠ i → (F a).q j z ≠ 0) :
    NCAt (fun x : A × Z => (F x.1).Hrest i x.2) (a, z) := by
  classical
  unfold Hrest
  cd [hF.h0 _ ha _ hz, hF.k _ ha, hF.ncAt_q ha]
  · rename_i hj; exact hsep _ (Finset.mem_erase.mp hj).1
  · rename_i hj; exact norm_ne_zero_iff.mpr (hsep _ (Finset.mem_erase.mp hj).1)

theorem ncAt_H (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    NCAt (fun x : A × Z => (F x.1).H x.2) (a, z) := by
  unfold H
  cd [hF.h0 _ ha _ hz.1, hF.k _ ha, hF.ncAt_q ha]
  · exact hz.2 _
  · exact norm_ne_zero_iff.mpr (hz.2 _)

theorem ncAt_vec (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    NCAt (fun x : A × Z => (F x.1).vec x.2) (a, z) := by
  unfold vec
  cd [hF.pois _ ha, hF.ncAt_H ha hz]

omit [Fintype ι] in
theorem ncAt_clock (ha : a ∈ s) (hz : z ∈ (F a).chartDom c) :
    NCAt (fun x : A × Z => (F x.1).clock c x.2) (a, z) := by
  cases c with
  | none => exact NCAt.one
  | some i =>
    simp only [clock]
    cd [hF.ncAt_q ha i z, hF.ncAt_p ha i z]
    exact hz.1

theorem ncAt_K (ha : a ∈ s) (h : ℝ) (hz : z ∈ (F a).chartDom c) :
    NCAt (fun x : A × ℝ × Z => (F x.1).K c x.2.1 x.2.2) (a, h, z) := by
  cases c with
  | none =>
    simp only [K]
    cd [hF.ncAt_H ha hz]
  | some i =>
    simp only [K]
    cd [hF.ncAt_Hrest ha hz.2.1 hz.2.2, hF.ncAt_base ha i z,
      hF.ncAt_q ha i z, hF.k _ ha i, hF.ncAt_clock ha hz]
    · exact hz.1
    · exact two_ne_zero

theorem ncAt_XK (ha : a ∈ s) (h : ℝ) (hz : z ∈ (F a).chartDom c) :
    NCAt (fun x : A × ℝ × Z => (F x.1).XK c x.2.1 x.2.2) (a, h, z) := by
  unfold XK
  cd [hF.pois _ ha, hF.ncAt_K ha h hz]

omit [Fintype ι] in
private theorem ncAt_homogenize (ha : a ∈ s) (i : ι) (r : ℝ) (W : ℝ × Z)
    (hr : r ≠ 0) :
    NCAt (fun x : A × ℝ × ℝ × Z => (F x.1).homogenize i x.2.1 x.2.2)
      (a, r, W) := by
  unfold homogenize
  cd [@Kepler.ncAt_invert_fst, hF.ncAt_p ha i, hF.ncAt_rest ha i,
    hF.proj _ ha i, hF.inj _ ha i]
  exact pow_ne_zero _ hr

theorem ncAt_ofOrd (ha : a ∈ s) (hz : z ∈ (F a).ordinary) :
    NCAt (fun x : A × Z => (F x.1).ofOrd x.2) (a, z) := by
  have hw : NCAt (fun x : A × Z => (F x.1).ofOrd x.2 none) (a, z) := by
    simp only [ofOrd_none]
    cd [hF.ncAt_q ha]
    exact hz.2 _
  apply NCAt.pi
  rintro (_ | i)
  · exact hw
  · simp only [ofOrd_homogenize]
    cd [hF.ncAt_homogenize ha i, hw, hF.ncAt_q ha i]
    · exact hz.2 i
    · exact norm_ne_zero_iff.mpr (hz.2 i)

theorem ncAt_write (ha : a ∈ s) (hz : z ∈ (F a).chartDom c) :
    NCAt (fun x : A × Z => (F x.1).write c x.2) (a, z) := by
  classical
  rcases c with _ | i
  · exact hF.ncAt_ofOrd ha hz
  have aux {j} {g : A × Z → ℝ × Z}
      (he : ∀ x : A × Z, (F x.1).Valid → (F x.1).write (some i) x.2 j = g x)
      (hg : NCAt g (a, z)) :
      NCAt (fun x : A × Z => (F x.1).write (some i) x.2 j) (a, z) := by
    apply hg.congr
    filter_upwards [continuousAt_fst (hF.isOpen.mem_nhds ha)] with x hx
    exact (he x (hF.valid _ hx)).symm
  have hb := hF.ncAt_base ha i z
  have hq := hF.ncAt_q ha
  have hr : NCAt
      (fun x : A × Z => (F x.1).prodRest i ((F x.1).base i x.2)) (a, z) := by
    unfold prodRest
    cd [hq, hb]
    rename_i hj; exact hz.2.2 _ (Finset.mem_erase.mp hj).1
  have hw : NCAt (fun x : A × Z => (F x.1).write (some i) x.2 none)
      (a, z) := by
    refine aux (fun _ hv => hv.write_leading i _) ?_
    cd [hq, hr, hb, hF.inj _ ha i, hF.ncAt_p ha i z]
    exact hz.1
  apply NCAt.pi
  rintro (_ | j)
  · exact hw
  by_cases hji : j = i
  · subst j
    refine aux (fun _ hv => hv.write_self i _) ?_
    cd [hq, hr]
    exact hz.1
  · refine aux (fun _ hv => hv.write_homogenize hji _) ?_
    cd [hF.ncAt_homogenize ha j, hq, hb, hw]
    · exact hz.2.2 _ hji
    · exact norm_ne_zero_iff.mpr (hz.2.2 _ hji)

/-! ### Passage -/

section

variable [FiniteDimensional ℝ Z] {σ : ℝ}

private theorem ncAt_chartSol {z : Z × ℝ × ℝ}
    (ha : a ∈ s) (hσ : σ ∈ ((F a).chartVF c).times z) :
    NCAt (fun p : A × ℝ × Z × ℝ × ℝ => (F p.1).chartSol c p.2.2 p.2.1) (a, σ, z) := by
  have hf (y) (hy : y ∈ ((F a).chartVF c).dom) :
      NCAt (fun p : A × Z × ℝ × ℝ => ((F p.1).chartVF c).vec p.2) (a, y) := by
    simp only [chartVF]
    cd [hF.ncAt_XK ha y.2.1 hy.2, hF.ncAt_clock ha hy.2]
  let X := fun b => (F b).chartVF c
  have hm (r) (hr : r ∈ uIcc 0 σ) := (X a).flow_mem ((X a).uIcc_subset_times hσ hr)
  refine (VF.ncAt_flow_param X hσ ?_ (fun r hr => hf _ (hm r hr))).2
  exact fun r hr =>
    ((hF.familyOn.isOpen_chartVF c).eventually_mem ⟨ha, hm r hr⟩).mono fun _ hp => hp.2

private theorem ncAt_step {u : ExtPt ι Z} (ha : a ∈ s) (hs : (F a).StepOK c σ u) :
    NCAt (fun p : A × ℝ × ExtPt ι Z => (F p.1).step c p.2.1 p.2.2) (a, σ, u) := by
  have hr : NCAt (extRead c) u := by
    unfold extRead
    cd [RegPoint.ncAt_read hs.1]
  unfold step extWrite
  cd [hF.ncAt_write ha (chartSol_mem hs.2), hF.ncAt_chartSol ha hs.2, hr]

private theorem ncAt_run {L : Itinerary ι} {u : ExtPt ι Z}
    (ha : a ∈ s) (hr : (F a).RunOK L u) :
    NCAt (fun p : A × ExtPt ι Z => (F p.1).run L p.2) (a, u) := by
  induction L with
  | nil => exact NCAt.id.snd
  | cons q L ih =>
    obtain ⟨hr, hs⟩ := hr
    have hc : NCAt (fun _ => (q.2 : ℝ)) (a, u) := by nc
    exact nc_comp (hF.ncAt_step ha hs) (NCAt.id.fst.pair (hc.pair (ih hr))) rfl

end

variable {t : ℝ} {w : Z}

/-- NC continuation. Note the base value `σ` of the free time parameter need
not be computable (just as the given physical time `t` need not be). -/
theorem exists_continues (ha : a ∈ s) (hp : (F a).Pass h x y t) (hc : y.Has c) :
    ∃ σ f, Continues F a h x y t c σ f ∧ NCAt f ((a, h, x), σ) := by
  have := Coord.finiteDimensional Z
  have := Coord.finiteDimensional A
  obtain ⟨L, σ, hr, hs, he⟩ := (extPass_iff.mpr hp).itinerary (hF.valid a ha) hc
  refine ⟨σ, _, hF.familyOn.continues ha hp.good_left hr hs he, ?_⟩
  unfold contFun
  cd [hF.ncAt_step ha hs, hF.ncAt_run ha hr]

/-- Local NC extension of the flow near a passage with ordinary final point. -/
theorem exists_ncAt_flow (ha : a ∈ s) (hp : (F a).Pass h x y t) (ho : y.Ordinary) :
    ∃ f, NCAt f (a, h, t, x) ∧ f (a, h, t, x) = y ∧
      ∀ᶠ p in 𝓝 (a, h, t, x), (F p.1).Good p.2.1 p.2.2.2 →
        (F p.1).Pass p.2.1 p.2.2.2 (f p) p.2.2.1 := by
  have := Coord.finiteDimensional Z
  have := Coord.finiteDimensional A
  obtain ⟨L, hs, he⟩ := (extPass_iff.mpr hp).exists_advance (hF.valid a ha) ho
  refine ⟨extFun F L, ?_, congrArg Prod.fst he, hF.familyOn.pass_extFun ha hs⟩
  unfold extFun advance
  cd [hF.ncAt_step ha hs.2, hF.ncAt_run ha hs.1]

theorem ncAt_flowOrd (ha : a ∈ s) (hp : (F a).PassOrd z w t) :
    NCAt (fun p : A × ℝ × Z => (F p.1).flowOrd p.2.1 p.2.2) (a, t, z) := by
  have := Coord.finiteDimensional Z
  have hw := ordinary_ofOrd hp.right_mem
  obtain ⟨f, hf, hy, hm⟩ := hF.exists_ncAt_flow ha hp.pass hw
  have ho : (f (ordInput F (a, t, z))).Ordinary := hy ▸ hw
  have hi : NCAt (ordInput F) (a, t, z) := by
    unfold ordInput
    cd [hF.ncAt_H ha hp.left_mem, hF.ncAt_ofOrd ha hp.left_mem]
  apply NCAt.congr (f := fun p => (f (ordInput F p)).read none)
  · cd [RegPoint.ncAt_read ho, hf, hi]
    rfl
  · exact (hF.familyOn.eventually_flowOrd_ext ha hp.left_mem hf.continuousAt ho hm).mono
      fun _ h => h.2

end RegSys.NCFamilyOn
end OAI.MathematicalPhysics.NewtonianGravity
