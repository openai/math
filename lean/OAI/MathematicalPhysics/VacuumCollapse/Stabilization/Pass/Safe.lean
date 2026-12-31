module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# Tighten the source safety footprint

The kit locates the source by a search using rays in a **closed ball**
around its (fixed) seed. That seed is chosen as the exact initial
source; with metric changes small compared with a shrinking collar
the search on the moving metric is safe within the collar.

For this quantitative result it suffices to use existing plot estimates.
Scale the metric difference so the collar width itself is the parameter
of a convergent plot with constant limit. Source readings and rays are
then plots at least through order one; their secant slopes tend to zero.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Stab SmoothBranching.Cyl SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

private lemma slope_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {δ : Hy ℝ} (ht : Near (𝓝 0) δ) (hp : Ev (0 < δ))
    {v : F} {f : Hy (ℝ → F)} (hf : TendsCAt 1 uf @f (fun _ => v) 0) :
    Near (𝓝 0) (δ⁻¹ • (f δ - f 0)) := by
  have hd : Near (𝓝 1) (δ⁻¹ • (δ - 0)) :=
    tendsto_const_nhds.congr' (hp.mono fun h => by simp [ne_of_gt h])
  have h := ((tendsCAt_const (n := 0) (x := (0:ℝ)) tendsto_const_nhds).smul_sub_post
    (tendsCAt_const ht) (c := fun i => (@δ i)⁻¹) (tendsCAt_const hd)
    hf (by simp) (by simp)).tendsto_apply tendsto_const_nhds
  simpa using! h

lemma source_safe [MarkAPI] {j : Job} {k : MarkKit} {U z g} (hw : k.Works j 1)
    (ha : k.Accepts j U g z 0) (he : k.source j g = k.seed)
    {q : V 4 → ℝ} (hq : ∀ t, q (Frame.point g k.seed t) = 0)
    (hc : ∀ t, ContDiffAt ℝ 1 q (Frame.point g k.seed t))
    {G : Hy (ℝ → Met)} (hz : Ev (G 0 = g))
    (hm : MetricPlot j (1 + j.loss) (interior U) uf @G (fun _ => g) 0)
    {δ : Hy ℝ} (ht : Near (𝓝 0) δ) (hp : Ev (0 < δ)) :
    Ev (Frame.Safe j.P (G δ) k.seed (k.source j (G δ)) (interior {y | q y < δ})) := by
  have hx := MarkAPI.execute (z := fun _ _ => z) (z₀ := fun _ => z) hw ha hm
    (fun _ _ => tendsCAt_const tendsto_const_nhds) (tendsSlip_zero j uf)
  have sd : Near (𝓝 0) (δ⁻¹ • (k.source j (G δ) - k.seed)) := by
    refine (slope_zero ht hp hx.source).congr' ?_
    filter_upwards [hz] with _ h
    rw [h, he]
  refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
  have hd : Near (𝓝 0) (δ⁻¹ • (f - k.seed)) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp sd)
    filter_upwards [hf] with _ h
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using h) (norm_nonneg _)
  suffices Ev (∀ t ∈ uIcc 0 j.P,
      Frame.point (G δ) f t ∈ interior {y | q y < δ}) by
    filter_upwards [(tendsto_id.prodMk ht).eventually hx.eventually_accepts, hf, this]
      with _ ha hf h
    have hs := ha.safe _ hf
    exact ⟨⟨hs.1.lives,h⟩, hs.2⟩
  refine ev_forall.mpr fun t => ev_imp.mpr fun hu => ?_
  obtain ⟨t₀,h₀,hn⟩ := isCompact_uIcc.exists_near hu
  have hb := (ha.safe k.seed (by rw [he])).1
  have hr := (Lives.tends_param (G := fun _ => g) (hb.lives.sub h₀)
    le_rfl (by simp) fun x hx =>
      (hm.plot _ (hb.mem _ (uIcc_subset_uIcc_left h₀ hx))).of_le
        (by have := j.loss_bound; norm_cast; omega)).1
  let L : Hy (ℝ → Bichar.Phase) := fun x => k.seed + x • δ⁻¹ • (f - k.seed)
  have hl : TendsCAt 1 uf @L (fun _ => k.seed) 0 := by
    simpa using! (tendsCAt_fixed (c := k.seed)).add
      ((tendsCAt_id (x := (0:ℝ)) (n := 1)).smul (tendsCAt_const hd))
  have hpnt : TendsCAt 1 uf (fun (_:UIdx) x => Frame.point (G x) (L x) t)
      (fun _ => Frame.point g k.seed t₀) 0 :=
    ((tendsCAt_const hn).prodMk
        ((tendsCAt_id.prodMk (tendsCAt_fixed.prodMk (hl.prodMk (tendsCAt_const hn)))).andThen
          hr).fst).andThen
      (txCLE 3).contDiff.contDiffAt.tendsCAt
  have hs := slope_zero ht hp (hpnt.andThen (hc t₀).tendsCAt)
  filter_upwards [hp, hz, hs.ev (gt_mem_nhds zero_lt_one),
    (hpnt.tendsto_apply ht).eventually ((hc t₀).eventually (by simp))]
    with _ hp hz hs hc'
  have h : L δ = f := by simp [L, smul_smul, hp.ne']
  rw [← h]
  refine mem_interior_iff_mem_nhds.mpr (hc'.continuousAt (gt_mem_nhds ?_))
  rw [hz, show L 0 = k.seed by simp [L], hq, sub_zero, smul_eq_mul,
    inv_mul_lt_iff₀ hp, mul_one] at hs
  exact hs

lemma plotted {j : Job} {n U g} {G : Hy Met}
    (hn : 2 ≤ n) (hm : TendsMetric j n U uf @G g)
    {δ : Hy ℝ} (hp : Ev (0 < δ))
    (hd : TendsCOn n uf (fun _ => δ⁻¹ • (G - g)) 0 U) :
    ∃ line : Hy (ℝ → Met), Ev (line 0 = g) ∧ Ev (line δ = G) ∧
      MetricPlot j n U uf @line (fun _ => g) 0 := by
  refine ⟨fun x => g + x • δ⁻¹ • (G - g), .of_forall (by simp),
    hp.mono (fun hp => by simp [smul_smul,hp.ne']),
    ?_, .of_forall fun _ => hm.periodic, ?_⟩
  · intro y hy
    have hb := (hm.base y hy)
    have hs := (continuousAt_snd (p := ((0:ℝ),y))).eventually hb.sliced_near
    refine plotAt_of_symm ?_ (by exact_mod_cast hn) hb.sliced
      (hs.mono fun _ h => h.isSymm) ?_
    · simpa using! ((tendsCAt_snd (p := ((0:ℝ),y))).andThen
        (hm.tends y hy).contDiffAt.tendsCAt).add
          (tendsCAt_fst.smul (tendsCAt_snd.andThen (hd y hy)))
    · filter_upwards [tendsto_snd.eventually hs,
        (tendsto_id.prodMap continuousAt_snd).eventually (hm.sliced y hy)]
        with _ h h'
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
      exact h.isSymm.add (((h'.isSymm.sub h.isSymm).smul _).smul _)
  · filter_upwards [tendsto_fst.eventually hm.eventuallyPeriodic] with _ h
    exact hm.periodic.add (((h.sub hm.periodic).smul _).smul _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
