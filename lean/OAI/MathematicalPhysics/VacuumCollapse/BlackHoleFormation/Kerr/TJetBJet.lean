module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.TJetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Conormal comparisons: transport and differentiation

See `BJet.transport` and `BJet.upgrade`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set
open scoped Topology ContDiff
open SmoothBranching.Ultra SmoothBranching.Ultra.Budget
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

/-!
## Moving centers

Given bounds on comparisons at *equal* centers available in a neighborhood,
we can upgrade to comparisons at differing centers there, for the price
of one derivative.
-/

section

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : Hy (ι → ι → ℝ)} {ρ σ : Rate ι} {j k : ℕ} {w : Hy ℝ}
  {f : Hy (ι → E → F)} {z : Hy (ι → E)}

theorem iter_move {x y : Hy E} {D : Hy ℝ} {f : Hy (E → F)}
    (hf : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt base (k+1) w f z)
    (h : ‖x - y‖ ≲ D) (hj : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j f y‖ ≲ D*w := by
  -- as in `PairAt.of_segment`, with a weight
  obtain ⟨C, hC, _, hb⟩ := jetAt_uniform base (· ∈ segment ℝ x y)
    (fun _ => k+1) (fun _ => w) (fun _ => f) (fun z => z) hf
  have hc : C * |w| * ‖x-y‖ ≲ D*w := by
    have : C * |w| ≲ w := by
      simpa only [one_mul] using (bound_base.mp hC).mul (show |w| ≲ w from .abs .rfl)
    exact .trans (this.mul h) (.of_ev_eq (.of_forall (mul_comm ..)))
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hc
  filter_upwards [hb] with _ hb
  refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    ?_ ?_ (right_mem_segment ..) (left_mem_segment ..)
  · exact fun z hz => (hb z hz).1.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_of_le hj)
  · intro z hz
    have h₁ : ‖iteratedFDeriv ℝ (j+1) f z‖ ≤ C * |w| :=
      (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hj)).trans (hb z hz).2
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.norm_map] at h₁

theorem near_of_segment {x y v : Hy E} {p : E} (hx : Near (𝓝 p) x)
    (hy : Near (𝓝 p) y) (hv : Ev (v ∈ segment ℝ x y)) : Near (𝓝 p) v := by
  intro s hs
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  have h₁ := hx.ev (p := fun z => z ∈ Metric.ball p r) (Metric.ball_mem_nhds p hr)
  have h₂ := hy.ev (p := fun z => z ∈ Metric.ball p r) (Metric.ball_mem_nhds p hr)
  exact ((((h₁.and h₂).and hv).mono fun hg =>
    hrs ((convex_ball p r).segment_subset hg.1.1 hg.1.2 hg.2)) : Ev (v ∈ s))

theorem FJet.move {p : E}
    (hf : ∀ y : Hy E, Near (𝓝 p) y → FJet d (k+1) w f (fun _ => y))
    (hz : TVal d 1 z) (hp : ∀ i, Near (𝓝 p) (z i)) : FJet d k w f z := by
  have hj (i : ι) := (hf _ (hp i)).of_le (Nat.le_succ k)
  refine of_iter (fun i => (hj i).cd i) fun j hjk => ⟨fun i => ((hj i).iter hjk).val i, ?_⟩
  intro i l
  have hs := iter_move (fun y hy => (hf y (near_of_segment (hp i) (hp l) hy)).each i)
    (hz.diff_one i l) hjk
  exact .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))) (hs.add (((hj l).iter hjk).diff i l))

theorem TJet.move {p : E} (hr : ρ.Full) (hw : ρ.Allows σ)
    (hf : ∀ y : Hy E, Near (𝓝 p) y → TJet ρ w f (fun _ => y))
    (hz : TVal σ.d 1 z) (hp : ∀ i, Near (𝓝 p) (z i)) : TJet σ w f z :=
  ⟨fun i => (hf _ (hp i)).cd i, fun _ _ =>
    .move (fun _ hy => ((hf _ hy).finite (hr _)).weaken hw) hz hp⟩

end

/-!
## Conormal comparisons and transport

`BJet` asks for `TJet` bounds after pullback by the scaled chart
`recenter`, centered at a point shared between labels.
`BJet.transport` allows moving to more general tests that are based
at different nearby centers and have good scaling.
-/

section

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ σ : Rate ι} {a : Hy ℝ} {f g : Hy (ι → V 4 → F)}
  {Y : Hy (ι → E → V 4)} {y : Hy (ι → E)}
  {p : V 4} {z : Hy (V 4)} {v : Hy BCoord}

abbrev BJet (ρ : Rate ι) (a : Hy ℝ) (f : Hy (ι → V 4 → F)) (z : Hy (V 4)) :=
  TJet ρ a (fun i v => f i (recenter z v)) (fun _ => 0)

theorem near_same_order {c : ℝ} {y : Hy ℝ} (hy : Near (𝓝 c) y) (hc : c ≠ 0) :
    y ≐ 1 :=
  ⟨(abs_same y).2.trans (near_bound hy),
    by_contra fun h => hc (hy.unique (near_zero_iff.mpr h))⟩

theorem smooth_near_of_analytic {z : E} {f : E → F} (hf : ContDiffAt ℝ ω f z) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y :=
  (hf.eventually (by simp)).mono fun _ h => h.of_le le_top

theorem near_recenter (hz : Near (𝓝 p) z) (hp : x p < 2) (hv : Near (𝓝 0) v) :
    Near (𝓝 p) (recenter z v) := by
  simpa only [Function.uncurry, recenter_zero] using (hz.prodMk hv).map_nhds
    (contDiffAt_uncurry_recenter (n := 0) hp).continuousAt

theorem order_recenter_x (hz : Near (𝓝 p) z) (hp : x p < 2) (hv : Near (𝓝 0) v) :
    x (recenter z v) ≐ x z := by
  refine .trans (.of_ev_eq ((hz.prodMk hv).ev (recenter_x_joint hp))) ?_
  have hnear : Near (𝓝 1) (1 + v.2.1) := by
    simpa using (Near.const 1).add hv.snd.fst
  exact .trans (.mul .rfl (near_same_order hnear one_ne_zero))
    (.of_ev_eq (.of_forall (mul_one _)))

namespace TJet

theorem weight (w : Hy ℝ) : TJet ρ w (fun _ _ => w) y :=
  .const (.same (.abs .rfl))

theorem chart (hz : Near (𝓝 p) z) (hp : x p < 2) (hv : Near (𝓝 0) v) :
    TJet ρ 1 (fun _ => recenter z) (fun _ => v) := by
  have hc : TJet ρ 1 (fun _ _ => z) (fun _ => v) := .const (.same (near_bound hz))
  exact (hc.prodMk (TJet.id (.same (near_bound hv)))).map_near'
    (fun _ => hz.prodMk hv) (smooth_near_of_analytic (contDiffAt_uncurry_recenter hp))

theorem chart_x (hz : Near (𝓝 p) z) (hp : x p < 2) (hv : Near (𝓝 0) v) :
    TJet ρ (x z) (fun _ u => x (recenter z u)) (fun _ => v) := by
  have hu : TJet ρ 1 (fun _ u => u) (fun _ => v) := .id (.same (near_bound hv))
  refine ((weight (x z)).mul ((fixed 1).add hu.snd.fst)).of_mul_one.congr fun _ => ?_
  filter_upwards [(hz.prodMk hv).ev (eventually_eventually_nhds.mpr (recenter_x_joint hp))]
    with _ h
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h

theorem to_chart (hY : TJet ρ 1 Y y) (hz : Near (𝓝 p) z) (hp : x p < 2)
    (hx : Ev (x z ≠ 0)) (hYx : TJet ρ (x z) (fun i u => x (Y i u)) y)
    (hYn : ∀ i, Near (𝓝 p) (Y i (y i))) :
    TJet ρ 1 (fun i u => decenter z (Y i u)) y := by
  have hc : TJet ρ 1 (fun _ _ => z) y := .const (.same (near_bound hz))
  have ha := smooth_near_of_analytic (contDiffAt_ang hp)
  refine ((hY.apply 0).sub (hc.apply 0)).prodMk (.prodMk ?_
    ((hY.map_near' hYn ha).sub (hc.map_near' (fun _ => hz) ha)))
  simp only [div_eq_mul_inv]
  exact ((hYx.sub (weight (x z))).mul (weight (x z)⁻¹)).mono
    (.of_ev_eq (hx.mono fun h => mul_inv_cancel₀ h))

end TJet

namespace BJet

theorem congr_at (hf : BJet ρ a f z) (he : ∀ i, Ev (g i =ᶠ[𝓝 z] f i)) :
    BJet ρ a g z :=
  hf.congr fun i => (he i).mono fun h => h.comp_tendsto (tendsto_recenter z)

theorem smooth_at (hf : BJet ρ a f z) (hx : Ev (x z ≠ 0)) (hz : Ev (x z < 2))
    (i : ι) : Ev (ContDiffAt ℝ ∞ (f i) z) := by
  filter_upwards [hx, hz, hf.cd i] with _ hx hz hf
  rw [← decenter_self z] at hf
  exact (hf.comp z (contDiffAt_decenter hz)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (congrArg (f i) (recenter_decenter hx u)).symm)

/-- Transport for paths centered on the shared point costs no derivative. -/
theorem at_path (hf : BJet ρ a f z) (hz : Near (𝓝 p) z) (hp : x p < 2)
    (hx : Ev (x z ≠ 0)) (hY : TJet ρ 1 Y y)
    (hYx : TJet ρ (x z) (fun i u => x (Y i u)) y)
    (he : ∀ i, Ev (Y i (y i) = z)) :
    TJet ρ a (fun i u => f i (Y i u)) y := by
  have h := hY.to_chart hz hp hx hYx fun i => hz.congr ((he i).mono Eq.symm)
  refine (h.comp_left (hf.congr_point ?_)).congr ?_
  · intro i
    filter_upwards [he i] with _ hi
    rw [hi, decenter_self]
  · exact fun i => hx.mono fun hx => Eventually.of_forall fun u =>
      (congrArg (f i) (recenter_decenter hx _)).symm

/-- Transport to varying centers (costs an extra derivative;
here set up for inputs controlled to arbitrary orders). The
centers don't need to be specified; only one distinguished label
is required to stay anchored at the shared point. -/
theorem transport (hr : ρ.Full) (hw : ρ.Allows σ) (hz : Near (𝓝 p) z)
    (hp : x p < 2) (hx : Ev (x z ≠ 0))
    (hf : ∀ v : Hy BCoord, Near (𝓝 0) v → BJet ρ a f (recenter z v))
    (hY : TJet σ 1 Y y) (hYx : TJet σ (x z) (fun i u => x (Y i u)) y)
    {i : ι} (he : Ev (Y i (y i) = z)) :
    TJet σ a (fun i u => f i (Y i u)) y := by
  have hb (v : Hy BCoord) (hv : Near (𝓝 0) v) :
      TJet ρ a (fun i u => f i (recenter z u)) (fun _ => v) :=
    let h := (order_recenter_x hz hp hv).2
    (hf v hv).at_path (near_recenter hz hp hv) hp (h.nz hx) (.chart hz hp hv)
      ((TJet.chart_x hz hp hv).mono h) fun _ => .of_forall rfl
  have h := hY.to_chart hz hp hx hYx (hY.near (i := i) (hz.congr (he.mono Eq.symm)))
  have hi : Near (𝓝 0) (decenter z (Y i (y i))) := by
    refine (Near.const _).congr ?_
    filter_upwards [he] with _ he
    rw [he, decenter_self]
  exact (h.comp_left (.move hr hw hb h.val (h.near hi))).congr fun j =>
    hx.mono fun hx => Eventually.of_forall fun _ =>
      (congrArg (f j) (recenter_decenter hx _)).symm

end BJet

end

/-!
## Additional algebra for compared jets
-/

section

variable {ι E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ : Rate ι} {a : Hy ℝ}
  {y : Hy (ι → E)}

namespace TJet

theorem of_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ F] {f : Hy (ι → E → F →L[ℝ] G)}
    (hf : ∀ e : F, TJet ρ a (fun i u => f i u e) y) :
    TJet ρ a f y := by
  let b := Module.finBasis ℝ F
  let L (l) := (ContinuousLinearMap.smulRightL ℝ F G)
    ((b.coord l).toContinuousLinearMap)
  refine (sum (s := Finset.univ) (f := fun l i u => L l (f i u (b l)))
    (fun l _ => (hf (b l)).map (L l))).congr' ?_
  intro _ i u
  refine ContinuousLinearMap.ext fun e => ?_
  rw [sum_apply]
  change f i u e = ∑ l, b.repr e l • f i u (b l)
  simp only [← map_smul, ← map_sum, b.sum_repr]

theorem inv_of_lower {f : Hy (ι → E → ℝ)} (hf : TJet ρ 1 f y)
    {i : ι} (hi : 1 ≲ f i (y i)) :
    TJet ρ 1 (fun i u => (f i u)⁻¹) y ∧ ∀ i, Ev (f i (y i) ≠ 0) := by
  obtain ⟨p, hp⟩ := hf.exists_near
  have h0 : p ≠ 0 := by
    rintro rfl
    exact near_zero_iff.mp (hp i) hi
  exact ⟨hf.map_near' hp (smooth_near_of_analytic (contDiffAt_id.inv h0)),
    fun j => (hp j).ev_ne (.const 0) h0⟩

end TJet

end

/-!
## Recovering full derivatives

Given conormal control of f and X(f) for one transversal vector
field X, recover conormal control of df.
-/

section

variable {ι F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ρ : Rate ι} {a : Hy ℝ} {f : Hy (ι → V 4 → F)}
  {p : V 4} {z : Hy (V 4)}

theorem fderiv_decenter {z y : V 4} (hy : x y < 2) (v : V 4) :
    fderiv ℝ (decenter z) y v =
      (v 0, (x z)⁻¹ * fderiv ℝ x y v, fderiv ℝ ang y v) := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  have ht := (L.hasFDerivAt (x := y)).sub_const (z 0)
  have hx := ((differentiableAt_x hy).hasFDerivAt.sub_const (x z)).mul_const (x z)⁻¹
  have ha := (differentiableAt_ang hy).hasFDerivAt.sub_const (ang z)
  unfold decenter
  simp only [div_eq_mul_inv]
  exact DFunLike.congr_fun (ht.prodMk (hx.prodMk ha)).fderiv v

namespace BJet

theorem of_smooth {q : V 4 → F} (hz : Near (𝓝 p) z) (hp : x p < 2)
    (hq : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ q y) :
    BJet ρ 1 (fun _ => q) z :=
  (TJet.chart hz hp (.const _)).map_near'
    (fun _ => near_recenter hz hp (.const _)) hq

theorem from_chart {q : Hy (ι → BCoord → F)} (hz : Near (𝓝 p) z)
    (hp : x p < 2) (hx : Ev (x z ≠ 0)) (hq : TJet ρ a q (fun _ => 0)) :
    BJet ρ a (fun i y => q i (decenter z y)) z :=
  ((TJet.chart hz hp (.const _)).to_chart hz hp hx (.chart_x hz hp (.const _))
    (fun _ => near_recenter hz hp (.const _))).comp_left
    (hq.congr_point fun _ => .of_forall (by intro; rw [recenter_zero, decenter_self]))

theorem directional (hf : BJet ρ a f z) (hr : ρ.Full) (hz : Near (𝓝 p) z)
    (hp : x p < 2) (hx : Ev (x z ≠ 0)) {T : Hy (ι → V 4 → V 4)}
    (hT : BJet ρ 1 T z)
    (hTx : BJet ρ (x z) (fun i y => fderiv ℝ x y (T i y)) z) :
    BJet ρ a (fun i y => fderiv ℝ (f i) y (T i y)) z := by
  have ha : BJet ρ 1 (fun _ => fderiv ℝ ang) z :=
    of_smooth hz hp ((smooth_near_of_analytic (contDiffAt_ang hp)).mono fun _ => smoothDer)
  have hV : BJet ρ 1 (fun i y =>
      (T i y 0, (x z)⁻¹ * fderiv ℝ x y (T i y), fderiv ℝ ang y (T i y))) z :=
    (hT.apply 0).prodMk ((((TJet.weight (x z)⁻¹).mul hTx).mono
      (.of_ev_eq (hx.mono inv_mul_cancel₀))).prodMk (ha.clm_apply hT).of_mul_one)
  let q : Hy (ι → BCoord → F) := fun i v => f i (recenter z v)
  have hd := from_chart hz hp hx (q := fun i => fderiv ℝ (q i)) (hf.fderiv hr)
  have hj : BJet ρ a (fun i y => fderiv ℝ (q i) (decenter z y)
      (T i y 0, (x z)⁻¹ * fderiv ℝ x y (T i y), fderiv ℝ ang y (T i y))) z :=
    (hd.clm_apply hV).of_mul_one
  refine hj.congr_at fun i => ?_
  have hz2 := (hz.map_nhds continuous_x.continuousAt).ev_lt (.const _) hp
  filter_upwards [hf.cd i, hx, hz2] with _ hi hx hz
  have ht : Tendsto (decenter z) (𝓝 z) (𝓝 0) := by
    simpa only [decenter_self] using
      (contDiffAt_decenter (z := z) (n := 0) hz).continuousAt.tendsto
  filter_upwards [ht.eventually (oftenDiff hi),
    continuous_x.continuousAt.eventually (gt_mem_nhds hz)] with y hq hy
  have he : q i ∘ decenter z = f i :=
    funext fun u => congrArg (f i) (recenter_decenter hx u)
  rw [← he, fderiv_comp y hq ((contDiffAt_decenter hy).differentiableAt one_ne_zero),
    ← fderiv_decenter hy]
  rfl

/-- Upgrade to full derivative bounds using one transversal vector field. -/
theorem upgrade (hf : BJet ρ a f z) (hr : ρ.Full) (hz : Near (𝓝 p) z)
    (hp : x p < 2) (hx : Ev (x z ≠ 0)) {X : Hy (ι → V 4 → V 4)}
    (hX : BJet ρ 1 X z) {i : ι} (ht : 1 ≲ fderiv ℝ x z (X i z))
    (hD : BJet ρ a (fun i y => fderiv ℝ (f i) y (X i y)) z) :
    BJet ρ a (fun i => fderiv ℝ (f i)) z := by
  have hdx : BJet ρ 1 (fun _ => fderiv ℝ x) z :=
    of_smooth hz hp ((smooth_near_of_analytic (contDiffAt_x hp)).mono fun _ => smoothDer)
  have hxX := (hdx.clm_apply hX).of_mul_one
  obtain ⟨hi, hn⟩ := hxX.inv_of_lower (i := i) (by simpa only [recenter_zero] using ht)
  refine TJet.of_apply fun e => ?_
  let c : Hy (ι → V 4 → ℝ) :=
    fun i y => fderiv ℝ x y e * (fderiv ℝ x y (X i y))⁻¹
  have hc : BJet ρ 1 c z := ((hdx.clm_apply (.fixed e)).of_mul_one.mul hi).of_mul_one
  let T : Hy (ι → V 4 → V 4) := fun i y => e - c i y • X i y
  have hT : BJet ρ 1 T z := (TJet.fixed e).sub (hc.smul hX).of_mul_one
  have htx : BJet ρ (x z) (fun i y => fderiv ℝ x y (T i y)) z := by
    refine TJet.zero.congr fun i => ?_
    filter_upwards [hxX.cd i, hn i] with _ hi hn
    filter_upwards [hi.continuousAt.eventually_ne hn] with v hv
    dsimp [T, c]
    rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one, sub_self]
  exact ((hf.directional hr hz hp hx hT htx).add (hc.smul hD).of_one_mul).congr'
    (by intro _ i v; simp only [T, map_sub, map_smul, sub_add_cancel])

end BJet

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
