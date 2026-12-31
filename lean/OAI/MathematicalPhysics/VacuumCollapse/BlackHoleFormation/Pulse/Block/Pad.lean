module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Ease
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Margin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize

/-!
# Padding the convergence of face extensions

Sometimes a diagonal limit requires control over a **fixed** neighborhood,
although each individual evolution was only run to a possibly smaller
collar. For face data converging to a known limit with a fixed smooth
extension, one may freely modify the approximants outside the collar.

We add to the limit the error evaluated at a smoothly clamped depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

private lemma clamp {a b c : ℝ} (ha : a < 0) (hb : 0 ≤ b) (hc : b < c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g x ∈ Icc a c) ∧ EqOn g id (Icc 0 b) := by
  obtain ⟨χ, cd, bounds, one, zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_Icc isOpen_Ioo.isClosed_compl (disjoint_compl_right.mono_left
      (show Icc 0 b ⊆ Ioo a c from fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hc⟩))
  have h0 : (0 : ℝ) ∈ Icc a c := ⟨ha.le, hb.trans hc.le⟩
  refine ⟨fun x => χ x * x, cd.mul contDiff_id, fun x => ?_,
    fun x hx => by simp only [one.self_of_nhdsSet x hx, one_mul, id_eq]⟩
  by_cases hx : x ∈ Ioo a c
  · exact (convex_Icc a c).smul_mem_of_zero_mem h0 (Ioo_subset_Icc_self hx) (bounds x)
  · dsimp only
    rw [zero.self_of_nhdsSet x hx, zero_mul]
    exact h0

namespace Face
open SmoothBranching.Extensions

private lemma radial {x : Face} (h : x.Proper) :
    RadialSpin (fun z => x.pack (z.v, z.u)) := by
  intro z hz r hr
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr' : rot (r : ℂ) = 1 := by rw [rot, Complex.conj_ofReal, div_self hn]
  apply Prod.ext
  · exact h.cash.mass _ _ hn hz
  apply Prod.ext
  · exact (h.cash.third _ _ hn hz).trans (by rw [hr', one_zpow, one_mul]; rfl)
  · exact (h.spin z.v _ _ hn hz).trans (by rw [hr', one_zpow, one_mul]; rfl)

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {K : Set P} {l : Filter ι} {W : ℝ}
    {b : Shift} {X : ι → P → Face} {x : P → Face}

private def jointly (x : P → Face) (z : P × Sky) := (x z.1).pack z.2

/-- Uniformly slightly extend the depth interval of face convergence. -/
private lemma collar (h : Approximates k K W b l X x)
    (hK : IsCompact K) (hw : 0 ≤ W)
    (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper) :
    ∃ δ > (0 : ℝ), StrongNear k l (fun i => jointly (X i)) (jointly x)
      (K ×ˢ Icc (0 - δ) (W + δ) ×ˢ {u | u ≠ 0}) := by
  let B : Box := ⟨0, W, 0, 0⟩
  have hB : B.Tidy := ⟨hw, fun _ _ => .of_forall fun _ => contDiffAt_const,
    fun _ _ => .of_forall fun _ => contDiffAt_const⟩
  let pr (z : P × Pt) : P × Sky := (z.1, z.2.v, z.2.u)
  have cdpr : ContDiff ℝ k pr :=
    contDiff_fst.prodMk (contDiff_snd.fst.fst.prodMk contDiff_snd.snd)
  let lift (x : P → Face) (p : P) (z : Pt) := (x p).pack (z.v, z.u)
  have h0 : StrongNear k l (fun i => Function.uncurry (lift (X i)))
      (Function.uncurry (lift x)) (K ×ˢ B.set) := by
    intro z hz
    exact (cdpr.continuous.continuousAt.eventually
      (h.strong (pr z) ⟨hz.1, hz.2.1, hz.2.2.2⟩)).mono fun y hy =>
        (cdpr.contDiffAt (x := y)).tendsCAt.andThen hy
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hg⟩ := (hp.and (StrongNear.fatten_margin h0 hK hB
    (h.ready.mono fun _ hr => radial hr.toProper) (hx.mono fun _ hr => radial hr))).exists
  let up (z : P × Sky) : P × Pt := (z.1, (z.2.1, 0), z.2.2)
  have cdup : ContDiff ℝ k up :=
    contDiff_fst.prodMk ((contDiff_snd.fst.prodMk contDiff_const).prodMk contDiff_snd.snd)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  exact (cdup.continuous.continuousAt.eventually (hg (up z)
    ⟨hz.1, hz.2.1, ⟨sub_le_self _ hδ.le, le_add_of_nonneg_right hδ.le⟩, hz.2.2⟩)).mono
      fun y hy => (cdup.contDiffAt (x := y)).tendsCAt.andThen hy

private def patch (g : ℝ → ℝ) (x y : Face) : Face := { y with
  psi := fun z => y.psi (g z.1, z.2) - x.psi (g z.1, z.2) + x.psi z }

private lemma patch_psi {g : ℝ → ℝ} (x y : Face) {w : ℝ} (h : g w = w) (u : Q) :
    (patch g x y).psi (w, u) = y.psi (w, u) := by
  simp only [patch, h, sub_add_cancel]

private lemma patch_bill {g : ℝ → ℝ} (h : g 0 = 0) (x y : Face) :
    (patch g x y).bill = y.bill :=
  funext fun u => Prod.ext rfl (Prod.ext rfl (patch_psi x y h u))

private lemma patch_proper {g : ℝ → ℝ} (h : g 0 = 0)
    {x y : Face} (hx : x.Proper) (hy : y.Proper) :
    (patch g x y).Proper :=
  ⟨(patch_bill h x y).symm ▸ hy.cash,
    fun w => ((hy.spin (g w)).sub (hx.spin (g w))).add (hx.spin w)⟩

private lemma patch_ready {g : ℝ → ℝ} {V : ℝ} (hv : 0 < V)
    (hg : EqOn g id (Icc 0 V))
    {x y : Face} (hx : x.Proper) (hy : y.Ready k 1 b) :
    (patch g x y).Ready k 1 b := by
  have h0 := hg (left_mem_Icc.mpr hv.le)
  obtain ⟨s, hs⟩ := hy.corner
  refine ⟨patch_proper h0 hx hy.toProper, s, fun z hz => ?_⟩
  have hz0 : z.w = 0 := hz.2.2
  filter_upwards [hs z hz, continuousAt_fst.snd (ge_mem_nhds (hz0.trans_lt hv))] with p hp hw
  refine ⟨hp.1, fun hq => ⟨(hp.2 hq).full, fun he =>
    ((hp.2 hq).left he).trans (patch_psi _ _ (hg ⟨hq.2.1, hw⟩) _).symm, fun he => ?_⟩⟩
  exact ((hp.2 hq).bot he).trans (congrArg
    (fun b' => broadcast _ _ _ _ b' _) (patch_bill h0 x y).symm)

private lemma patch_valid {g : ℝ → ℝ} {V : ℝ} (hw : 0 ≤ W) (hv : W < V)
    (hg : EqOn g id (Icc 0 V))
    {x y : P → Face} (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    {c : Cell P} {d : Cue P} {f : P → Face}
    (ht : c.top d.T = W) (hy : c.Valid k K d f y) :
    c.Valid k K d f (fun p => patch g (x p) (y p)) := by
  have h0 := hg (left_mem_Icc.mpr (hw.trans hv.le))
  refine { hy with margin := ?_ }
  obtain ⟨δ, hδ, hm⟩ := hy.margin
  let ε := min δ (V - W)
  have heδ : ε ≤ δ := min_le_left _ _
  have hev : c.top d.T + ε ≤ V := by
    rw [ht, ← le_sub_iff_add_le']
    exact min_le_right _ _
  refine ⟨ε, lt_min hδ (sub_pos.mpr hv), ?_⟩
  filter_upwards [hm, hx] with p hp hx
  exact (hp.shrink heδ).change (patch_proper h0 hx hp.right).spin
    (fun u _ => (congrFun (patch_bill h0 _ _) u).symm)
    (fun _ hw _ _ => (patch_psi _ _ (hg ⟨hw.1, hw.2.trans hev⟩) _).symm)

/-- A converging approximation of a family of faces may be adjusted
to ensure convergence also on any depth set D where the limit is regular.
This can be done without breaking validity if they are output faces. -/
public lemma Approximates.pad (h : Approximates k K W b l X x)
    (hK : IsCompact K) (hw : 0 ≤ W)
    (hx : ∀ᶠ p in 𝓝ˢ K, (x p).Proper)
    {D : Set ℝ}
    (hcd : ∀ p ∈ K, ∀ z : Sky, z.1 ∈ D → z.2 ≠ 0 →
      ContDiffAt ℝ k (fun y : P × Sky => (x y.1).pack y.2) (p, z)) :
    ∃ X' : ι → P → Face,
      Approximates k K W b l X' x ∧
      StrongNear k l (fun i (y : P × Sky) => (X' i y.1).pack y.2)
        (fun y => (x y.1).pack y.2) (K ×ˢ D ×ˢ {u | u ≠ 0}) ∧
      ∀ i, ∀ {c : Cell P} {d : Cue P} {y : P → Face},
        c.top d.T = W →
        c.Valid k K d y (X i) →
        c.Valid k K d y (X' i) := by
  obtain ⟨δ, hδ, hc⟩ := collar h hK hw hx
  obtain ⟨V, hv, hv'⟩ := exists_between (lt_add_of_pos_right W hδ)
  have hv0 := hw.trans_lt hv
  obtain ⟨g, hg, hg_mem, hg_id⟩ := clamp (sub_lt_self 0 hδ) hv0.le hv'
  let X' (i : ι) (p : P) := patch g (x p) (X i p)
  let pr (z : P × Sky) : P × Sky := (z.1, g z.2.1, z.2.2)
  have hpr : ContDiff ℝ k pr :=
    contDiff_fst.prodMk
      (((hg.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  have ht (z : P × Sky) (hz : z.1 ∈ K) (hn : z.2.2 ≠ 0)
      (hd : ContDiffAt ℝ k (jointly x) z) :
      ∀ᶠ y in 𝓝 z, TendsCAt k l (fun i => jointly (X' i)) (jointly x) y := by
    filter_upwards [hd.eventually (by simp),
      hpr.continuous.continuousAt.eventually (hc (pr z) ⟨hz, hg_mem _, hn⟩)] with y hd hy
    have hp : TendsCAt k l (fun i z => jointly (X i) (pr z)) (fun z => jointly x (pr z)) y :=
      hpr.contDiffAt.tendsCAt.andThen (x := y) hy
    have hpsi := hp.snd.snd
    have hoff := (hpsi.sub hpsi.contDiffAt.tendsCAt).add (hd.tendsCAt.snd.snd)
    simp only [sub_self, zero_add] at hoff
    exact hp.fst.prodMk (hp.snd.fst.prodMk hoff)
  refine ⟨X', ⟨fun z hz => ht z hz.1 hz.2.2
    (h.strong.cd _ hz.1 _ hz.2.1 hz.2.2), ?_⟩,
    fun z hz => ht z hz.1 hz.2.2 (hcd _ hz.1 _ hz.2.1 hz.2.2),
    fun _ => patch_valid hw hv hg_id hx⟩
  filter_upwards [h.ready, tendsto_snd.eventually hx] with z hr hx
  exact patch_ready hv0 hg_id hx hr

end Face

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block
