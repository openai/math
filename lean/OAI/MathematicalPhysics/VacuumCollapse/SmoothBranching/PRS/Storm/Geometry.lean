module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabAlmanacBenchLAS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.WC.SignWaveRegion
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chamber geometry and ray decay

Here we provide `GeometryAPI` and `BoltAPI`. First, basic facts on the
geometry of the auxiliary wave in a chamber, including robustness of
the microlocal decay test (by the core renewal theory). Then prolongation
of the system, i.e., the new system for all first derivatives, and how to
pass the decay test from the original system to its prolongation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set WJ Ha Micro
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

namespace Geography

/-! ## Basic machine certificates from the chamber geometry -/

variable {I : Type} [Fintype I] {back : Bool} {r P : ℝ} {L : Ground (LC I ℝ)}

section

private theorem iso (h : Sea P L) {k : ℕ} (hc : L.Class k univ) :
    (Ground.Iso k univ).mem L := by
  have cp : Profile k L := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, fun t => h.per t trivial⟩
    rw [← tx_sp z]; exact hc _ trivial _
  exact cp.iso h.time (zero_lt_one.trans_le h.period)

variable [Ground.RegAPI]

private theorem cake (h : Sea P L) {k : ℕ} {s : ℝ} (hk : s + 1 ≤ k) (hc : L.Class k univ) :
    (Cake s).mem L := by
  rcases le_total base k with hb|hb
  · exact Iso_mem_cake (iso h hc) h.per ((show 200010 ≤ base by decide).trans hb) hk
  · exact Iso_mem_cake (iso h h.smooth) h.per (by decide) (hk.trans (Nat.cast_le.mpr hb))

private theorem est (h : Sea P L) {s : ℝ} {k : ℕ}
    (hs : Machine.threshold ≤ s) (hk : s + 1 ≤ k) (hc : L.Class k univ) :
    (mach L .off).Established P s where
  one := h.period
  level := hs
  layout := ⟨rfl, rfl, rfl, h.good, fun e => (e rfl).elim⟩
  period := ⟨h.time, fun _ => rfl, Delay.periodic_off⟩
  lc := cake h hk hc
  sensor i hi := (Nat.not_lt_zero i hi).elim
  sender i hi := (Nat.not_lt_zero i hi).elim

variable [LabelAPI]

private theorem region (h : Sea P L) : WC.Region univ 200000 (mach L .off).w :=
  (est h le_rfl (by norm_num [Machine.threshold, base]) h.smooth).region

private theorem regular (h : Sea P L) : He.Regular P (mach L .off).w :=
  ⟨univ, subset_univ _, region h⟩

private theorem post [PanelAPI] (h : Coast back r P L) {s : ℝ} {k : ℕ}
    (hs : Machine.threshold ≤ s) (hk : s + 1 ≤ k) (hc : L.Class k univ) :
    (mach L .off).Post (shop back r) P s :=
  (est h.toSea hs hk hc).post
    ⟨shop_good h.radius, h.past_out, h.past_inner,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩ shop_periodic

end

/-! ## Open geometric conditions -/

private theorem tube {X Y : Type} [TopologicalSpace X] [PseudoMetricSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {O : Set Y} (hi : ∀ x ∈ K, f x ∈ interior O) :
    ∃ ε > 0, ∀ x ∈ K, ∀ y, dist y (f x) ≤ ε → y ∈ O := by
  obtain ⟨ε,he,h⟩ := (hK.image_of_continuousOn hf).exists_cthickening_subset_open
    isOpen_interior (image_subset_iff.mpr hi)
  exact ⟨ε,he,fun x hx y hy =>
    interior_subset (h (Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨x,hx,rfl⟩ hy))⟩

private theorem rep (h : Sea P L) (t : ℝ) : ∃ s ∈ Icc 0 P, L t = L s := by
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico (zero_lt_one.trans_le h.period) t 0).exists
  rw [zero_add] at hm
  exact ⟨_, Ico_subset_Icc_self hm, (h.time.zsmul m t).symm⟩

private theorem cont (h : Sea P L) :
    Continuous (fun q : ℝ × V 3 => (L q.1 q.2).a) := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have c := ((h.smooth q.1 trivial q.2).continuousAt.comp
    (f := fun z : ℝ × V 3 => tx z.1 z.2)
    (continuous_fst.tx continuous_snd).continuousAt).fst
  simpa only [Function.comp_def, Ground.uncurry_tx] using! c

private theorem good_open (h : Sea P L) :
    ∃ ε > 0, ∀ t x (A : Mat 4 4),
      Matrix.IsSymm A → A 0 0 = -1 → ‖A - (L t x).a‖ ≤ ε → GoodA A := by
  obtain ⟨ε,he,H⟩ := tube ((isCompact_Icc (a := 0) (b := P)).prod isCompact_cube)
    (cont h).continuousOn (O := {A | Matrix.IsSymm A → Lorentz A})
    (fun q _ => mem_interior_iff_mem_nhds.mpr (h.good _ _).1.eventually_symm)
  refine ⟨ε,he,fun t x A hs ht ha => ⟨?_,ht⟩⟩
  obtain ⟨s,hs',e⟩ := rep h t
  obtain ⟨i,hi⟩ := cube_shift x
  exact H (s, x + grid i) ⟨hs',hi⟩ A (by
    dsimp; rw [h.per s trivial, ← e, dist_eq_norm]; exact ha) hs

section

variable {σ : ℝ} {J : Set ℝ}

private def normal (σ : ℝ) (x : V 3) : V 4 :=
  σ • grad (fun y => rad (sp y)) (tx 0 x)

private theorem normal_at (t : ℝ) (x : V 3) :
    σ • grad (fun y => rad (sp y)) (tx t x) = normal σ x := by
  have e := grad_translate (fun y => rad (sp y)) (tx t 0) (tx 0 x)
  simp only [sp_add, sp_tx, add_zero, ← tx_add, zero_add] at e
  exact congrArg (σ • ·) e.symm

private theorem normal_cont {x : V 3} (hx : 0 < rad x) : ContinuousAt (normal σ) x := by
  have d : ContDiffAt ℝ 1 (fun y => rad (sp y)) (tx 0 x) :=
    (contDiffAt_rad (by rw [sp_tx]; exact rad_pos_iff.mp hx)).comp _ contDiff_sp.contDiffAt
  have c : ContinuousAt (grad (fun y => rad (sp y))) (tx 0 x) :=
    continuousAt_pi.mpr fun i => (d.pd (m := 0) i (by decide)).continuousAt
  exact (c.comp (continuous_const.tx continuous_id).continuousAt).const_smul σ

private def inward : Set (Mat 4 4 × V 4) :=
  {q | bil q.1 q.2 q.2 < 0 ∧ (q.1 *ᵥ q.2) 0 < 0}

private theorem inward_open : IsOpen inward :=
  (isOpen_lt (continuous_fst.bil continuous_snd continuous_snd) continuous_const).inter
    (isOpen_lt ((continuous_apply 0).comp (continuous_fst.matrix_mulVec continuous_snd))
      continuous_const)

private theorem sliced (h : Sea P L) (z : V 4) : Sliced ((mach L .off).g z) := by
  obtain ⟨g,e⟩ := h.good (z 0) (sp z)
  exact ⟨g.inv, show (L (z 0) (sp z)).a⁻¹⁻¹ 0 0 < 0 by rw [g.inv_inv, e]; norm_num⟩

private theorem inward_iff (h : Sea P L) (z : V 4) :
    (Cone.ofSlice ((mach L .off).g z)).temporal (σ • grad (fun y => rad (sp y)) z) ↔
      ((L (z 0) (sp z)).a, normal σ (sp z)) ∈ inward := by
  rw [← normal_at (z 0), tx_sp, (sliced h z).temporal_iff]
  rw [show ((mach L .off).g z)⁻¹ = _ from (h.good (z 0) (sp z)).1.inv_inv]; rfl

private theorem flux_open (h : Sea P L) (c : IsCompact J) (p : J ⊆ Ioi 0)
    (F : Efflux (mach L .off).g σ J) :
    ∃ ε > 0, ∀ {L' : Ground (LC I ℝ)}, Sea P L' →
      (∀ t x, rad x ∈ J → ‖(L' t x).a - (L t x).a‖ ≤ ε) →
      Efflux (mach L' .off).g σ J := by
  have k : IsCompact (Icc 0 P ×ˢ {x : V 3 | rad x ∈ J}) := by
    obtain ⟨m,hm⟩ := c.bddAbove
    exact isCompact_Icc.prod ((isCompact_rad_le m).of_isClosed_subset
      (c.isClosed.preimage continuous_rad) fun _ hz => hm hz)
  obtain ⟨ε,he,H⟩ := tube k ((cont h).continuousOn.prodMk
    (show ContinuousOn (fun q => normal σ q.2) _ from fun _ hq =>
      ((normal_cont (p hq.2)).comp continuousAt_snd).continuousWithinAt))
    (O := inward) (fun q hq => by
      rw [inward_open.interior_eq]
      simpa only [tx_zero, sp_tx] using
        (inward_iff h (tx q.1 q.2)).mp (F.temporal _ (by rw [sp_tx]; exact hq.2)))
  refine ⟨ε,he,fun h' ha => ⟨fun z _ => sliced h' z, fun z hz => (inward_iff h' z).mpr ?_⟩⟩
  obtain ⟨t,ht,e⟩ := rep h (z 0)
  apply H (t, sp z) ⟨ht,hz⟩
  rw [Prod.dist_eq]
  dsimp only
  rw [dist_self, ← e, dist_eq_norm]
  exact max_le (ha _ _ hz) he.le

end

/-! ## Lifting a spatial stencil to spacetime -/

private def tail (i : Λ 4) : Λ 3 := fun j => i j.succ

private def bump (p : Patch 3) : ContDiffBump (tx 0 p.center) :=
  ⟨(p.radius/2)/2, p.radius/2, half_pos (half_pos p.pos), half_lt_self (half_pos p.pos)⟩

private def patch (p : Patch 3) : Patch 4 where
  χ := p.χ ∘ sp
  per x i := p.per (sp x) (tail i)
  nonneg x := p.nonneg (sp x)
  smooth := p.smooth.comp contDiff_sp
  center := tx 0 p.center
  radius := p.radius
  pos := p.pos
  bump := (bump p).normed MeasureTheory.volume
  bump_smooth := (bump p).contDiff_normed
  bump_support := by
    rw [ContDiffBump.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (half_lt_self p.pos)
  mass := (bump p).integral_normed

private def stencil (st : Stencil 3) : Stencil 4 :=
  ⟨st.size, patch ∘ st.patch, fun x => st.total (sp x)⟩

private theorem ball_map (x : V 4) (r : ℝ) :
    MapsTo sp (Metric.ball x r) (Metric.ball (sp x) r) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at *
  exact (norm_sp_le (y - x)).trans_lt hy

private theorem buffer (p : Patch 3) : MapsTo sp (patch p).buffer p.buffer := by
  have e : (patch p).reach = p.reach := by simp [Patch.reach, patch, norm_tx]
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp hx
  rw [e] at h
  exact mem_iUnion₂.mpr ⟨sp y, tsupport_comp_subset_preimage p.χ continuous_sp hy, ball_map _ _ h⟩

private theorem cone (p : Patch 3) (x : V 4) :
    MapsTo sp ((patch p).cone x 1) (p.cone (sp x) 1) := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  refine ⟨sp y, ?_, t, ht, rfl⟩
  have m := ball_map (tx 0 p.center) p.radius hy
  rw [sp_tx] at m
  exact m

private theorem cylinder {st : Stencil 3} {O : Set (V 3)} (h : st.Inward O) :
    (stencil st).Inward (sp ⁻¹' O) where
  torOpen :=
    ⟨h.torOpen.isOpen.preimage continuous_sp, fun x i => h.torOpen.shift (sp x) (tail i)⟩
  sub i _ h1 h2 _ h3 :=
    h.sub i ((show MapsTo sp (sp ⁻¹' O) O from fun _ => id).closure continuous_sp h1)
      (buffer _ h2) (cone _ _ h3)

private theorem rim [PanelAPI] (hr : r ∈ Icc 0.11 0.14) :
    ∃ st : Stencil 4, st.Inward {q | sp q ∈ outer r} :=
  ⟨_, cylinder (PanelAPI.forOuter.2 _ (radius_range hr))⟩

/-! ## Persistence by qualitative microlocal renewal -/

section

private abbrev field (L : Ground (LC I ℝ)) := (mach L .off).w

private theorem delta_bound (L' : Ground (LC I ℝ)) (t : ℝ) (x : V 3) (ε : ℝ)
    (ha : ‖(topA L').j1 t x - (topA L).j1 t x‖ ≤ ε)
    (hb : ‖(L' t x).b - (L t x).b‖ ≤ ε) :
    |He.delta (field L) (field L') t x| ≤ 6 * ε := by
  have hp := (norm_nonneg _).trans ha
  rw [Prod.norm_def, max_le_iff] at ha
  rw [He.delta, abs_of_nonneg (by positivity), show 6 * ε = ε + 4 * ε + ε by ring]
  refine add_le_add (add_le_add ha.1 ?_) ?_
  · apply (norm_clm_le_sum _).trans
    refine (Finset.sum_le_sum (g := fun _ => ε) (fun i _ =>
      (pi_norm_le_iff_of_nonneg hp).mp ha.2 i)).trans ?_
    simp
  · refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => (Matrix.norm_le_iff hp).mpr fun r s => ?_
    change ‖(↑((L' t x).b i r s) : ℂ) - ↑((L t x).b i r s)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (Matrix.norm_le_iff hp).mp ((pi_norm_le_iff_of_nonneg hp).mp hb i) r s

open Ultra
open scoped Topology

private theorem ice_open [Ground.RegAPI] [LabelAPI] [He.RenewalAPI] [DecidableEq I]
    {j α : ℝ} (h : Coast back r P L) (hc : Icicle back r P L j α) :
    ∃ ε > 0, ∀ {L' : Ground (LC I ℝ)}, Coast back r P L' →
      (∀ t x, ‖(topA L').j1 t x - (topA L).j1 t x‖ ≤ ε) →
      (∀ t x, ‖(L' t x).b - (L t x).b‖ ≤ ε) →
      Icicle back r P L' j α := by
  obtain ⟨β,hβ,W,_,sub,G⟩ := He.RenewalAPI.persist h.period (regular h.toSea) hc
  obtain ⟨ε,he⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hp : Ev (0 < ε) := he.mem_of_within
  suffices g : Ev (∀ L' : Ground (LC I ℝ), Coast back r P L' →
      (∀ t x, ‖(topA L').j1 t x - (topA L).j1 t x‖ ≤ ε) →
      (∀ t x, ‖(L' t x).b - (L t x).b‖ ≤ ε) →
      Icicle back r P L' j α) by
    obtain ⟨i,e,f⟩ := (hp.and g).exists
    exact ⟨_,e,fun {L'} => f L'⟩
  refine ev_forall.mpr fun L' => ev_imp.mpr fun h' =>
    ev_imp.mpr fun ha => ev_imp.mpr fun hb => ?_
  have close : He.Close P (field L) (field L') := by
    intro t _ x
    refine Bound.trans_strict (Bound.of_at 6 ?_) (near_zero_iff.mp he.of_within)
    filter_upwards [ha, hb, hp] with i a b p
    rw [abs_of_pos p]; exact delta_bound _ t x ε (a ..) (b ..)
  have cold := G _ close (h'.mono fun e => regular e.toSea)
  exact cold.mono fun f =>
    (f.subset hc.compact.isClosed (sub.trans subset_closure)).mono hβ.le

end

end Geography

public theorem geometryAPI [Ground.RegAPI] [LabelAPI] [He.RenewalAPI] [PanelAPI] :
    GeometryAPI where
  rim := Geography.rim
  post_high h := Geography.post h
  good_open := Geography.good_open
  flux_open := Geography.flux_open
  ice_open := Geography.ice_open

/-!
# Prolonging and inheriting chamber decay

We verify the wave identity used to prolong solutions to one derivative,
then show the strict ray test is inherited, at energy order reduced by
one, when prolonging with a suitable curl term. Thus the stabilized method
at basic regularity may be iterated on higher jets (variation on PRS III.G1).

The directional amplitude equation for the new system separates into a
Kronecker sum: the original generator at order j+1 and an extra real
4-vector equation at order zero. The curl term strongly damps this extra
equation modulo the pure-gradient line (full characteristic covector
normalized by spatial length), which itself has an exact neutral mode.
This gives bounded transport over arbitrarily many periods, enough to
carry over per-ray decay.
-/

namespace Prolong
open Micro.Extensions

open scoped Kronecker

local notation "D" => Fin 4

variable {I : Type} [Fintype I]

/-! ## Algebra for the differentiated wave -/

section

open Stab.Laser

private def row (r : D) : (D × I → ℂ) →L[ℝ] (I → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun v i := v (r, i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

private theorem row_left [DecidableEq I] (r : D) (a : Mat 4 4) (v : D × I → ℂ) :
    row r ((a ⊗ₖ 1).map Complex.ofReal *ᵥ v) = ∑ s, a r s • row s v := by
  funext i
  change (∑ j : D × I, (↑(a r j.1 * (1 : Matrix I I ℝ) i j.2) : ℂ) * v j) = _
  simp [Fintype.sum_prod_type, Matrix.one_apply, apply_ite Complex.ofReal]
  rfl

private theorem row_right (r : D) (b : Matrix I I ℝ) (v : D × I → ℂ) :
    row r ((1 ⊗ₖ b).map Complex.ofReal *ᵥ v) =
      b.map Complex.ofReal *ᵥ row r v := by
  funext i
  change (∑ j : D × I, (↑((1 : Mat 4 4) r j.1 * b i j.2) : ℂ) * v j) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rfl

private theorem row_resid [DecidableEq I] (M : ℝ) (a : LC I ℝ) (j : Jet1 (Mat 4 4))
    {v : V 4 → D × I → ℂ} {x : V 4} (hv : ContDiffAt ℝ 2 v x) (r : D) :
    row r ((boltMap M (a, j)).toComplex.resid (j2 v x)) =
      a.toComplex.resid (j2 (row r ∘ v) x) -
        ∑ i, ∑ s, fork M j i r s • row s (grad v x i) := by
  rw [boltMap_apply]
  simp only [LC.resid, LC.lower, LC.toComplex, LC.a, LC.b, LC.c, j2, j1, Function.comp_apply,
    hess_clm _ hv, Stab.Laser.grad_clm _ (hv.differentiableAt (by decide)), boxJet, map_neg, map_add,
    map_sum, map_smul, Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec, row_left,
    row_right, Finset.sum_add_distrib]
  exact shuffle _ _ _ _
where
  shuffle (p q r s : I → ℂ) : -(p + (q + r + s)) = -(p + (q + s)) - r := by abel

omit [Fintype I] in
private theorem fork_contract (M : ℝ) (j : Jet1 (Mat 4 4)) (r : D)
    {g : Hess (I → ℂ)} (h : ∀ i s, g i s = g s i) :
    ∑ i, ∑ s, fork M j i r s • g i s = boxJet (j.2 r) g := by
  simp only [fork, Matrix.of_apply, add_smul, mul_sub, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, boxJet]
  rw [add_eq_left, sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [h, mul_comm (j.1 ..)]

private theorem row_prolong [DecidableEq I] (M : ℝ) {a : V 4 → LC I ℝ}
    {u : V 4 → I → ℂ} {v : V 4 → D × I → ℂ} {x : V 4}
    (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 2 v x)
    (hr : ∀ r, row r ∘ v = pd r u) (r : D) :
    row r ((boltMap M (a x, j1 (fun y => (a y).a) x)).toComplex.resid (j2 v x)) =
      pd r (wc (toComplexL ∘ a) u) x + row r (spar (j1 a x) (j1 u x)) := by
  have g (s i : D) : row s (grad v x i) = hess u x i s := by
    rewrite [show hess u x i s = pd i (pd s u) x from rfl, ← hr]
    exact (pd_clm_comp _ (hv.differentiableAt (by decide))).symm
  have h : (j1 (fun y => (a y).a) x).2 r = (pd r a x).a := pd_fst ha
  rewrite [row_resid M _ _ hv, hr]
  simp only [g]
  rewrite [fork_contract _ _ _ (g := hess u x) (pd_comm (hu.of_le (by decide))), h,
    pd_wc ((toComplexL (I := I)).differentiableAt.comp x ha) hu,
    wc, show pd r (toComplexL ∘ a) x = _ from pd_clm_comp _ ha]
  exact alg _ _ _
where
  alg (p q r : I → ℂ) : p - q = -(q + r) + p + r := by abel

private theorem row_rod (u : Ground (I → ℂ)) (r : D) :
    row r ∘ (rod u).uncurry = pd r u.uncurry := by
  funext x
  exact congrArg (pd r u.uncurry) (tx_sp x)

private theorem un_wc (L : Ground (LC I ℝ)) (u : Ground (I → ℂ)) :
    wc (toComplexL ∘ L.uncurry) u.uncurry = (wcC L u).uncurry := by
  funext x
  rw [wc, ← Ground.uncurry_j2]; rfl

private theorem wave [DecidableEq I] {L : Ground (LC I ℝ)} {u : Ground (I → ℂ)} (M : ℝ)
    (hL : L.Class 1 univ) (hu : u.Class 3 univ) :
    wcC (bolt M L) (rod u) =
      rod (wcC L u) + fun t x => spar (L.j1 t x) (u.j1 t x) := by
  funext t x
  have ht := mem_univ t
  refine funext fun ⟨r,i⟩ => ?_
  have h := row_prolong M ((hL t ht x).differentiableAt (by decide))
    (hu t ht x) (class_rod (s := 2) hu t ht x) (row_rod u) r
  rw [show (fun y => (L.uncurry y).a) = (topA L).uncurry from rfl, un_wc] at h
  simp only [← Ground.uncurry_j1, ← Ground.uncurry_j2, Ground.uncurry_tx] at h
  exact congrFun h i

end

/-! ## Kronecker structure of the prolonged transport equation -/

private abbrev w (L : Ground (LC I ℝ)) := (mach L .off).w

private def k (L : Ground (LC I ℝ)) (t : ℝ) (z : PS 3) : V 4 :=
  tx (-He.ham (w L) t z) z.2

private def face (L : Ground (LC I ℝ)) (t : ℝ) (z : PS 3) : ℝ :=
  2 * (w L t).H z

private def rr (L : Ground (LC I ℝ)) (t : ℝ) : PS 3 → ℝ :=
  radialRate (He.ham (w L) t)

/-- Generator of the extra transport in a prolonged system. -/
private def halo (M : ℝ) (L : Ground (LC I ℝ)) (t : ℝ) (z : PS 3) : Mat 4 4 :=
  (face L t z)⁻¹ • (∑ i, k L t z i • fork M ((topA L).j1 t z.1) i)
    - rr L t z • 1

section

variable [DecidableEq I]

private def core (L : Ground (LC I ℝ)) (t : ℝ) (x : V 3) : D → Matrix I I ℂ :=
  Fin.cons ((w L t).correctedTime x)
    ((w L t).correctedSpace (Ground.dt (w L) t) x)

private theorem rate (L : Ground (LC I ℝ)) (j t : ℝ) (z : PS 3) :
    He.rate (w L) j t z =
      (face L t z)⁻¹ • (∑ i, k L t z i • core L t z.1 i)
        + ((j - 1/2) * rr L t z) • 1 := by
  rw [Fin.sum_univ_succ, He.rate, WC.rate, sobShift, freqRad_rate, WC.rayRate, pol_false, one_mul]
  simp only [core, Fin.cons_zero, Fin.cons_succ, k, tx_zero, tx_succ, neg_smul]
  rw [sub_eq_add_neg, add_comm (∑ _, _)]
  rfl

private def right : Matrix I I ℂ →ₗ[ℝ] Matrix (D × I) (D × I) ℂ :=
  Matrix.kroneckerBilinear 1

private def castMat : Mat 4 4 →ₗ[ℝ] Matrix D D ℂ where
  toFun x := x.map Complex.ofReal
  map_add' := Matrix.map_add _ Complex.ofReal_add
  map_smul' c := Matrix.map_smul _ c (by simp)

private def left : Mat 4 4 →ₗ[ℝ] Matrix (D × I) (D × I) ℂ :=
  (Matrix.kroneckerBilinear.flip 1).comp castMat

omit [Fintype I] in
private theorem right_one : right (1 : Matrix I I ℂ) = 1 := Matrix.one_kronecker_one

omit [Fintype I] in
private theorem left_one : left (I := I) 1 = 1 := by
  change (1 : Mat 4 4).map Complex.ofReal ⊗ₖ 1 = _
  rw [Matrix.map_one, Matrix.one_kronecker_one] <;> simp

omit [Fintype I] in
private theorem blocks (a : Mat 4 4) (b : Matrix I I ℝ) (c : ℝ) :
    (1 ⊗ₖ b + a ⊗ₖ 1).map Complex.ofReal - c • 1 =
      right (b.map Complex.ofReal - c • 1) + left a := by
  rw [map_sub, map_smul, right_one, Matrix.map_add _ Complex.ofReal_add,
    add_sub_right_comm]
  refine congrArg₂ (· + ·) (congrArg (· - c • 1) ?_) ?_
  · change _ = (1 : Matrix D D ℂ) ⊗ₖ b.map Complex.ofReal
    ext; simp [Matrix.one_apply, Matrix.kroneckerMap_apply, apply_ite Complex.ofReal]
  · change _ = (a.map Complex.ofReal) ⊗ₖ (1 : Matrix I I ℂ)
    ext; simp [Matrix.one_apply, Matrix.kroneckerMap_apply, apply_ite Complex.ofReal]

variable {L : Ground (LC I ℝ)} {P : ℝ}

omit [DecidableEq I] in
private theorem d_eq (h : Sea P L) (t : ℝ) (x : V 3) (i : Fin 3) :
    WC.d (Ground.dt (w L) t) x i =
      deriv (fun s => topA L s x) t 0 i.succ := by
  have d := hasDerivAt_tx_left ((h.smooth t (mem_univ _) x).differentiableAt (by decide))
  simp only [Ground.uncurry_tx] at d
  have h' := ((toComplexL (I := I)).hasFDerivAt.comp_hasDerivAt t d)
  have e := (((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t d))
  exact congrArg (fun m : Mat 4 4 => m 0 i.succ)
    ((congrArg Prod.fst h'.deriv).trans e.deriv.symm)

private theorem core_bolt (h : Sea P L) (M t : ℝ) (x : V 3) (i : D) :
    core (bolt M L) t x i =
      right (core L t x i) + left (fork M ((topA L).j1 t x) i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [core, Fin.cons_zero, WC.correctedTime]
    exact blocks _ ((L t x).b 0) _
  · simp only [core, Fin.cons_succ, WC.correctedSpace, d_eq h, d_eq (h.bolt M)]
    exact blocks _ ((L t x).b i.succ) _

private theorem transport (h : Sea P L) (M j t : ℝ) (z : PS 3) :
    He.rate (w (bolt M L)) j t z =
      (halo M L t z).map Complex.ofReal ⊗ₖ 1 + 1 ⊗ₖ He.rate (w L) (j + 1) t z := by
  change _ = left (halo M L t z) + right (He.rate (w L) (j + 1) t z)
  rw [rate, rate, halo, show rr (bolt M L) = rr L from rfl,
    show face (bolt M L) = face L from rfl, show k (bolt M L) = k L from rfl]
  simp only [map_sub, map_add, map_sum, map_smul, left_one, right_one, core_bolt h, smul_add,
    Finset.sum_add_distrib]
  exact alg _ _ _
where
  alg (r : ℝ) (x y : Matrix (D × I) (D × I) ℂ) :
      x + y + ((j - 1/2) * r) • 1 =
        y - r • 1 + (x + ((j + 1 - 1/2) * r) • 1) := by
    rw [add_sub_right_comm j, add_mul, one_mul, add_smul]
    abel

end

/-! ## The undamped line in the extra transport

Along a bicharacteristic, `k` differentiates to the full negative
Hamiltonian gradient in the spacetime variables. We express that gradient
by differentiating the null identity at fixed spatial covector.
-/

variable {L : Ground (LC I ℝ)} {t : ℝ} {z : PS 3}

section

variable (hw : ∀ t, ∃ C, (w L t).Hyp C)

include hw

omit [Fintype I] in
private theorem zero_k :
    ((topA L t z.1) *ᵥ k L t z) 0 = -(w L t).H z := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [k, tx_zero, tx_succ, He.ham, WC.p, pol_false]
  change (w L t).a z.1 0 0 * _ + (w L t).D z = _
  rw [(hw t).choose_spec.time]
  ring

omit [Fintype I] in
private theorem null_k :
    bil (topA L t z.1) (k L t z) (k L t z) = 0 := by
  obtain ⟨C, h⟩ := hw t
  have e (i : Fin 3) :
      (topA L t z.1 *ᵥ k L t z) i.succ =
        k L t z 0 * (w L t).d z.1 i + ((w L t).c z.1 *ᵥ z.2) i := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm _ (k L t z 0),
      show topA L t z.1 i.succ 0 = _ from (h.symm _).apply 0 i.succ]
    simp only [k, tx_succ]
    rfl
  rw [bil, dotProduct, Fin.sum_univ_succ, zero_k hw]
  simp only [e, mul_add, Finset.sum_add_distrib]
  simp only [k, tx_zero, tx_succ, He.ham, WC.p, pol_false, one_mul]
  simp_rw [mul_left_comm (z.2 _) (-_), ← Finset.mul_sum]
  rw [show ∑ i, z.2 i * (w L t).d z.1 i = (w L t).D z from dotProduct_comm ..]
  exact alg _ _ _ (h.H_sq z)
where
  alg (a b c : ℝ) (h : b ^ 2 = a ^ 2 + c) :
      -(-a - b) * -b + (-(-a - b) * a + c) = 0 := by
    linear_combination -h

omit [Fintype I] in
private theorem null_deriv {τ : ℝ → ℝ} {x : ℝ → V 3} {ξ : V 3} {s : ℝ}
    {a : Mat 4 4} {p : ℝ}
    (ha : HasDerivAt (fun u => topA L (τ u) (x u)) a s)
    (hp : HasDerivAt (fun u => He.ham (w L) (τ u) (x u, ξ)) p s) :
    bil a (k L (τ s) (x s, ξ)) (k L (τ s) (x s, ξ)) =
      -p * face L (τ s) (x s, ξ) := by
  let κ := k L (τ s) (x s, ξ)
  have dk : HasDerivAt (fun u => k L (τ u) (x u, ξ)) (Pi.single 0 (-p)) s :=
    tx_single_zero (n := 3) (-p) ▸ hp.neg.tx (hasDerivAt_const _ _)
  have e := ha.bil dk dk
  rw [show (fun u => bil (topA L (τ u) (x u)) _ _) = fun _ => 0 from
    funext fun u => null_k (z := (x u, ξ)) hw] at e
  have e := e.unique (hasDerivAt_const ..)
  have h : (topA L (τ s) (x s)).IsSymm := (hw _).choose_spec.symm _
  rw [bil_comm h κ, bil, bil, single_dotProduct, zero_k (z := (x s, ξ)) hw] at e
  exact alg _ _ _ e
where
  alg (u p h : ℝ) (e : u + -p * -h + -p * -h = 0) :
      u = -p * (2 * h) := by linear_combination e

variable (hp : DifferentiableAt ℝ (Function.uncurry (He.ham (w L))) (t,z))
  (ha : DifferentiableAt ℝ (topA L).uncurry (tx t z.1))

include hp ha

omit [Fintype I] in
private theorem null_time :
    bil (pd 0 (topA L).uncurry (tx t z.1)) (k L t z) (k L t z) =
      -hTime (He.ham (w L)) t z * face L t z := by
  apply null_deriv hw (τ := id) (x := fun _ => z.1) (ξ := z.2)
  · simpa only [Ground.uncurry_tx, id_eq] using hasDerivAt_tx_left ha
  · have d : DifferentiableAt ℝ (fun s => He.ham (w L) s z) t :=
      hp.comp (f := fun s => (s,z)) t (differentiableAt_id.prodMk (differentiableAt_const z))
    exact d.hasDerivAt

omit [Fintype I] in
private theorem null_space (i : Fin 3) :
    bil (pd i.succ (topA L).uncurry (tx t z.1)) (k L t z) (k L t z) =
      (hamVF (He.ham (w L) t) z).2 i * face L t z := by
  let x (s : ℝ) := z.1 + s • (Pi.single i 1 : V 3)
  have e : x 0 = z.1 := by simp [x]
  have d : HasDerivAt x (Pi.single i 1) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single i 1 : V 3)).const_add z.1)
  have h := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 t).tx d) (by rw [e])
  simp only [tx_single_succ, Function.comp_def, Ground.uncurry_tx] at h
  have diff : DifferentiableAt ℝ (He.ham (w L) t) z :=
    hp.comp (f := fun y => (t,y)) z ((differentiableAt_const t).prodMk differentiableAt_id)
  have g := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d.prodMk (hasDerivAt_const _ z.2)) (by rw [e])
  simpa only [e] using! null_deriv hw (τ := fun _ => t) (ξ := z.2) h g

end

omit [Fintype I] in
private theorem symplectic (p : PS 3 → ℝ) (z : PS 3) :
    fderiv ℝ p z (hamVF p z) = 0 := by
  rw [hamVF_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sub, map_smul, map_smul]
  exact sub_eq_zero.mpr (mul_comm _ _)

omit [Fintype I] in
private theorem k_dot (hw : ∀ t, ∃ C, (w L t).Hyp C)
    {ζ : ℝ → PS 3}
    (hz : HasDerivAt ζ (hamVF (He.ham (w L) t) (ζ t)) t)
    (hne : (ζ t).2 ≠ 0)
    (hp : DifferentiableAt ℝ (Function.uncurry (He.ham (w L))) (t, ζ t))
    (ha : DifferentiableAt ℝ (topA L).uncurry (tx t (ζ t).1)) :
    HasDerivAt (fun s => k L s (ζ s))
      (fun i => bil (((topA L).j1 t (ζ t).1).2 i) (k L t (ζ t)) (k L t (ζ t)) /
        face L t (ζ t)) t := by
  let z := ζ t
  let p := He.ham (w L)
  let v := hamVF (p t) z
  have d := advect hp hz
  rw [hamApply, symplectic, add_zero] at d
  have ds : HasDerivAt (fun s => (ζ s).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ (V 3) (V 3)).hasFDerivAt.comp_hasDerivAt t hz
  have f : 0 < face L t z := mul_pos (by norm_num) ((hw t).choose_spec.H_pos hne)
  apply (d.neg.tx ds).congr_deriv
  refine funext (Fin.cases ?_ (fun i => ?_))
  · rw [tx_zero, eq_div_iff f.ne']
    exact (null_time hw hp ha).symm
  · rw [tx_succ, eq_div_iff f.ne']
    exact (null_space hw hp ha i).symm

private theorem fork_mul (M : ℝ) (j : Jet1 (Mat 4 4)) (i r : D) (v : V 4) :
    (fork M j i *ᵥ v) r =
      (j.2 r *ᵥ v) i + M * (j.1 0 i * v r -
        (1 : Mat 4 4) r i * (j.1 *ᵥ v) 0) := by
  simp only [Matrix.mulVec, dotProduct, fork, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show ∑ s, (1 : Mat 4 4) r s * v s = v r from congrFun (Matrix.one_mulVec v) r]

private theorem fork_sum (M : ℝ) (j : Jet1 (Mat 4 4)) (r : D) (k v : V 4) :
    ((∑ i, k i • fork M j i) *ᵥ v) r =
      bil (j.2 r) k v +
        M * ((j.1 *ᵥ k) 0 * v r - k r * (j.1 *ᵥ v) 0) := by
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
    fork_mul, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ M, ← Finset.mul_sum]
  simp only [mul_sub (k _), ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ i, k i * j.1 0 i = (j.1 *ᵥ k) 0 from dotProduct_comm ..,
    show ∑ i, k i * (1 : Mat 4 4) r i = k r by simp [Matrix.one_apply]]
  rfl

omit [Fintype I] in
private theorem halo_apply (M : ℝ) (r : D) (v : V 4) :
    (halo M L t z *ᵥ v) r =
      (bil (((topA L).j1 t z.1).2 r) (k L t z) v +
        M * ((topA L t z.1 *ᵥ k L t z) 0 * v r - k L t z r * (topA L t z.1 *ᵥ v) 0))
      / face L t z - rr L t z * v r := by
  rw [halo, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, fork_sum, smul_eq_mul, ← div_eq_inv_mul]
  rfl

omit [Fintype I] in
private theorem halo_k (M : ℝ) :
    halo M L t z *ᵥ k L t z =
      (fun r => bil (((topA L).j1 t z.1).2 r) (k L t z) (k L t z) / face L t z) -
        rr L t z • k L t z := by
  funext r
  rw [halo_apply, mul_comm (k L t z r), sub_self, mul_zero, add_zero]; rfl

/-- Distinguished line vector. -/
private def spike (L : Ground (LC I ℝ)) (t : ℝ) (z : PS 3) : V 4 :=
  (freqRad (-1) z) • k L t z

omit [Fintype I] in
private theorem spike_dot (hw : ∀ t, ∃ C, (w L t).Hyp C)
    {ζ : ℝ → PS 3}
    (hz : HasDerivAt ζ (hamVF (He.ham (w L) t) (ζ t)) t)
    (hne : (ζ t).2 ≠ 0)
    (hp : DifferentiableAt ℝ (Function.uncurry (He.ham (w L))) (t, ζ t))
    (ha : DifferentiableAt ℝ (topA L).uncurry (tx t (ζ t).1)) (M : ℝ) :
    HasDerivAt (fun s => spike L s (ζ s)) (halo M L t (ζ t) *ᵥ spike L t (ζ t)) t := by
  have d : HasDerivAt (fun s => freqRad (-1) (ζ s))
      (-rr L t (ζ t) * freqRad (-1) (ζ t)) t := by
    have g : HasDerivAt (fun s => freqRad (-1) (ζ s))
        (hamApply (He.ham (w L) t) (freqRad (-1)) (ζ t)) t :=
      ((contDiffAt_freqRad (k := 1) hne (-1)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        t hz
    apply g.congr_deriv
    rw [← div_eq_iff (freqRad_pos hne (-1)).ne', freqRad_rate, neg_one_mul]; rfl
  apply (d.smul (k_dot hw hz hne hp ha)).congr_deriv
  rw [spike, Matrix.mulVec_smul, halo_k, smul_sub, smul_smul,
    neg_mul, mul_comm (rr ..), neg_smul, sub_eq_add_neg]

private def spill (M : ℝ) (L : Ground (LC I ℝ)) (t : ℝ) (z : PS 3) (v : V 4) : ℝ :=
  (-M * (topA L t z.1 *ᵥ v) 0 / face L t z) / freqRad (-1) z

omit [Fintype I] in
private theorem halo_diff (hw : ∀ t, ∃ C, (w L t).Hyp C) (hne : z.2 ≠ 0)
    (M : ℝ) (v : V 4) :
    halo M L t z *ᵥ v =
      (halo 0 L t z *ᵥ v - (M/2) • v) + spill M L t z v • spike L t z := by
  rw [spill, spike, smul_smul, div_mul_cancel₀ _ (freqRad_pos hne (-1)).ne']
  funext r
  rw [Pi.add_apply, Pi.sub_apply, halo_apply, halo_apply, zero_k hw, zero_mul, add_zero]
  exact alg _ _ _ _ _ _ _ ((hw t).choose_spec.H_pos hne).ne'
where
  alg (b M h v x y r : ℝ) (hh : h ≠ 0) :
      (b + M * (-h * v - x * y)) / (2*h) - r =
        b / (2*h) - r - (M/2) * v + -M * y / (2*h) * x := by
    field_simp; ring

/-! ## Symbol bounds and regularity along rays -/

variable {back : Bool} {r P : ℝ}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem unif {a : ℝ → PS 3 → E} (ha : HPath univ 1 0 a) (P : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ t ∈ Icc 0 P, ∀ z : PS 3, z.2 ≠ 0 → ‖a t z‖ ≤ C := by
  have hh : ContinuousOn (Function.uncurry a) (Icc 0 P ×ˢ phaseCell 3) :=
    fun _ hx => (ha.cd (mem_univ _) (nonzero_phaseCell hx.2)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_phaseCell).exists_bound_of_continuousOn hh
  refine ⟨max 1 C, le_max_left .., fun t ht z hz => ?_⟩
  obtain ⟨y, hy, i, e⟩ := exists_phaseCell hz
  have h := nonzero_phaseCell hy
  have p := norm_pos_iff.mpr hz
  rw [← e, ha.deck (mem_univ _) (dilPhase_nonzero p.ne' h), ha.dil (mem_univ _) h p,
    Real.rpow_zero, one_smul]
  exact (hC (t,y) ⟨ht,hy⟩).trans (le_max_right ..)

private theorem ground_path {u : Ground E} (hu : u.Class 1 univ) (hp : u.Per univ) :
    HPath univ 1 0 (fun t (z : PS 3) => u t z.1) where
  cd {t} ht z _ := by
    have h := (hu t ht z.1).comp (t,z) (contDiffAt_fst.tx contDiffAt_snd.fst)
    simpa only [Function.comp_def, Ground.uncurry_tx] using! h
  dil _ _ _ _ _ := by rw [Real.rpow_zero, one_smul]; rfl
  deck ht _ _ i := hp _ ht _ i

private theorem path_inv {m : ℝ} {a : ℝ → PS 3 → ℝ}
    (ha : HPath univ 1 m a) (hp : ∀ t (z : PS 3), z.2 ≠ 0 → 0 < a t z) :
    HPath univ 1 (-m) (fun t z => (a t z)⁻¹) where
  cd ht _ hz := (ha.cd ht hz).inv (hp _ _ hz).ne'
  dil ht _ hz _ hr := by rw [ha.dil ht hz hr, Real.rpow_neg hr.le, smul_eq_mul, mul_inv, smul_eq_mul]
  deck ht _ hz _ := by rw [ha.deck ht hz]

private def forkL (M : ℝ) (i : D) : Jet1 (Mat 4 4) →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun j => fork M j i, fun _ _ => fork_add ..⟩, fun _ _ => fork_smul ..⟩

private theorem jet_path (h : Sea P L) :
    HPath univ 1 0 (fun t (z : PS 3) => (topA L).j1 t z.1) :=
  ground_path (h.high.j1.of_le (by decide))
    (per_j1 fun t ht x i => congrArg LC.a (h.per t ht x i))

end

variable [Ground.RegAPI] [LabelAPI] (h : Sea P L)
include h

private theorem region : WC.Region univ 2 (w L) :=
  (Geography.region h).of_le (by decide)

private theorem ham : Hamilton univ 1 (He.ham (w L)) :=
  (region h).hamilton le_rfl false

private theorem face_inv : HPath univ 1 (-1) (fun t z => (face L t z)⁻¹) :=
  path_inv (((region h).path_H.of_le (by decide)).const_smul (2 : ℝ))
    (fun _ _ hz => mul_pos (by norm_num) ((region h).H_pos (mem_univ _) hz))

private theorem k_path : HPath univ 1 1 (k L) where
  cd ht _ hz :=
    (((ham h).path.cd ht hz).of_le (by decide)).neg.tx contDiffAt_snd.snd
  dil ht z hz r hr := by
    rw [k, k, (ham h).path.dil ht hz hr, Real.rpow_one, smul_eq_mul, ← mul_neg]
    exact tx_smul ..
  deck ht _ hz _ := by rw [k, (ham h).path.deck ht hz]; rfl

private theorem spike_path : HPath univ 1 0 (spike L) :=
  ((HClass.freqRad (-1)).path.smul (k_path h)).order (neg_add_cancel _)

private theorem halo_path (M : ℝ) : HPath univ 1 0 (halo M L) := by
  have step (i : D) : HPath univ 1 (1 + 0)
      (fun t z => k L t z i • fork M ((topA L).j1 t z.1) i) :=
    ((k_path h).map (ContinuousLinearMap.proj i)).smul ((jet_path h).map (forkL M i))
  exact (((face_inv h).smul (HPath.sum fun i _ => step i)).order (by norm_num)).sub
    (((ham h).path.radialRate.smul (HPath.const 1)).order (add_zero _))

open ContinuousLinearMap in
private theorem spill_path (M : ℝ) :
    ∃ S : ℝ → PS 3 → (V 4 →L[ℝ] ℝ),
      HPath univ 1 0 S ∧ ∀ t z v, S t z v = spill M L t z v := by
  have hr : HPath univ 1 (- -1) (fun _ (z : PS 3) => (freqRad (-1) z)⁻¹) :=
    path_inv (HClass.freqRad (-1)).path (fun _ _ hz => freqRad_pos hz _)
  have ha : HPath univ 1 0 (fun t (z : PS 3) => topA L t z.1) :=
    (jet_path h).map (fst ℝ _ _)
  have hf := ((ha.map cmatVecL).map (compL ℝ _ _ ℝ (ContinuousLinearMap.proj 0))).const_smul (-M)
  refine ⟨_, (hr.smul ((face_inv h).smul hf)).order (by norm_num), fun t z v => ?_⟩
  rw [spill, div_eq_inv_mul, div_eq_inv_mul]; rfl

private abbrev R (L : Ground (LC I ℝ)) (z : PS 3) : ℝ → PS 3 :=
  ray (He.ham (w L)) 0 z

private theorem ray_ne (hz : z.2 ≠ 0) (t : ℝ) : (R L z t).2 ≠ 0 :=
  (ham h).ray_ne (mem_univ _) hz (mem_univ _)

private theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → PS 3 → E} (ha : HPath univ 1 0 a) (hz : z.2 ≠ 0) :
    Continuous fun t => a t (R L z t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (ha.cd (mem_univ _) (ray_ne h hz t)).continuousAt.comp (f := fun s => (s,R L z s))
      (continuousAt_id.prodMk ((ham h).ray_deriv trivial hz trivial).continuousAt)

/-! ## Real transport on the four extra components -/

private theorem spike_deriv (hz : z.2 ≠ 0) (M t : ℝ) :
    HasDerivAt (fun s => spike L s (R L z s))
      (halo M L t (R L z t) *ᵥ spike L t (R L z t)) t :=
  spike_dot (fun _ => (region h).hyp trivial)
    ((ham h).ray_deriv trivial hz trivial) (ray_ne h hz t)
    ((ham h).path.diff (by decide) trivial (ray_ne h hz t))
    ((h.high t trivial _).differentiableAt (by decide)) M

omit [Ground.RegAPI] [LabelAPI] in
private theorem spike_seam : spike L P = spike L 0 := by
  have e : w L P = w L 0 :=
    funext fun x => congrArg toComplexL (congrFun h.time.eq x)
  funext z
  simp only [spike, k, He.ham, e]

private def fund (L : Ground (LC I ℝ)) (M : ℝ) (z : PS 3) (t : ℝ) : Mat 4 4 :=
  ampAlong (fun s => halo M L s (R L z s)) 0 t

omit [Fintype I] [Ground.RegAPI] [LabelAPI] h in
private theorem fund_zero (M : ℝ) : fund L M z 0 = 1 := ampAlong_self ..

private theorem fund_deriv (hz : z.2 ≠ 0) (M t : ℝ) :
    HasDerivAt (fund L M z) (halo M L t (R L z t) * fund L M z t) t :=
  hasDerivWithinAt_univ.mp (ampAlong_hasDerivWithinAt isPreconnected_univ
    (along h (halo_path h M) hz).continuousOn trivial trivial)

/-- Using a sufficiently strong damping rate, the equation without
spillover is a strict contraction from seam to seam. -/
private theorem contract :
    ∃ M : ℝ, ∀ z : PS 3, z.2 ≠ 0 → ∀ v : V 4, ∃ y : ℝ → V 4, y 0 = v ∧
      (∀ t, HasDerivAt y
        (halo 0 L t (R L z t) *ᵥ y t - (M/2) • y t) t) ∧
      (∀ t ∈ Icc 0 P, ‖y t‖ ≤ ‖v‖) ∧
      ‖y P‖ ≤ 2⁻¹ * ‖v‖ := by
  obtain ⟨C,-,hc⟩ := unif ((halo_path h 0).map cmatVecL) P
  refine ⟨2 * (C + 1), fun z hz v => ?_⟩
  let f (t : ℝ) := fund L 0 z t *ᵥ v
  have f0 : f 0 = v := by unfold f; rw [fund_zero, Matrix.one_mulVec]
  have df (t : ℝ) : HasDerivAt f (halo 0 L t (R L z t) *ᵥ f t) t := by
    apply ((fund_deriv h hz 0 t).cmat_vec (hasDerivAt_const t v)).congr_deriv
    rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec]
  have bd (t : ℝ) (ht : t ∈ Icc 0 P) : ‖f t‖ ≤ ‖v‖ * Real.exp (C*t) := by
    rw [← gronwallBound_ε0]
    nth_rw 2 [← sub_zero t]
    refine norm_le_gronwallBound_of_norm_deriv_right_le (K := C) (ε := 0)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).hasDerivWithinAt) (congrArg norm f0).le ?_ t ht
    intro t ht
    rw [add_zero]
    exact (cmatVecL (halo 0 L t (R L z t))).le_of_opNorm_le
      (hc t ⟨ht.1, ht.2.le⟩ _ (ray_ne h hz t)) (f t)
  let y (t : ℝ) := Real.exp (-(C+1)*t) • f t
  have ybd (t : ℝ) (ht : t ∈ Icc 0 P) : ‖y t‖ ≤ Real.exp (-t)*‖v‖ := by
    rw [show -t = -(C+1)*t + C*t by ring, Real.exp_add, mul_assoc]
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (Real.exp (C*t))]
    exact mul_le_mul_of_nonneg_left (bd t ht) (Real.exp_pos _).le
  refine ⟨y, by simp [y, f0], fun t => ?_, fun t ht => ?_, ?_⟩
  · apply ((((hasDerivAt_id' t).const_mul (-(C+1))).exp).smul (df t)).congr_deriv
    unfold y
    rw [mul_one, mul_neg, neg_smul, Matrix.mulVec_smul, smul_smul, sub_eq_add_neg,
      mul_div_cancel_left₀ _ (by norm_num), mul_comm (C+1)]
  · exact (ybd t ht).trans (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)))
  · apply (ybd P ⟨zero_le_one.trans h.period, le_rfl⟩).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num)
      ((show (2:ℝ) ≤ P + 1 from one_add_one_eq_two.symm.le.trans
        (add_le_add_left h.period 1)).trans (Real.add_one_le_exp P))

/-- Superpose the homogeneous evolution of a distinguished line component
with the damped evolution. Its spillover into that line only changes the
component by quadrature. -/
private theorem recombine (hz : z.2 ≠ 0) (M : ℝ) (a : ℝ → ℝ) (y : ℝ → V 4)
    (ha : ∀ t, HasDerivAt a (spill M L t (R L z t) (y t)) t)
    (hy : ∀ t, HasDerivAt y
      (halo 0 L t (R L z t) *ᵥ y t - (M/2) • y t) t) :
    fund L M z P *ᵥ (y 0 + a 0 • spike L 0 z) =
      y P + a P • spike L 0 (R L z P) := by
  let g (t : ℝ) := y t + a t • spike L t (R L z t)
  have dg (t : ℝ) : HasDerivAt g (halo M L t (R L z t) *ᵥ g t) t := by
    apply ((hy t).add ((ha t).smul (spike_deriv h hz M t))).congr_deriv
    unfold g
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      halo_diff (fun _ => (region h).hyp trivial) (ray_ne h hz t) M (y t), add_assoc,
      add_comm _ (a t • _)]
  have e : fund L M z P *ᵥ g 0 = g P :=
    ampAlong_mulVec isPreconnected_univ (along h (halo_path h M) hz).continuousOn
      (fun t _ => (dg t).hasDerivWithinAt) trivial trivial
  simpa only [g, R, ray_self, spike_seam h] using e

/-- One-period seam update: `‖a‖ + B‖v‖` need not increase. -/
private theorem step :
    ∃ M B : ℝ, 1 ≤ B ∧ ∀ z : PS 3, z.2 ≠ 0 → ∀ (u : ℝ) (v : V 4),
      ∃ (u' : ℝ) (v' : V 4), ‖u'‖ + B * ‖v'‖ ≤ ‖u‖ + B * ‖v‖ ∧
        fund L M z P *ᵥ (v + u • spike L 0 z) = v' + u' • spike L 0 (R L z P) := by
  obtain ⟨M,hM⟩ := contract h
  obtain ⟨S,hS,e⟩ := spill_path h M
  obtain ⟨C,hC,bd⟩ := unif hS P
  have Cp := zero_le_one.trans hC
  have Pp := zero_le_one.trans h.period
  have Bp := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ 2 by norm_num) (one_le_mul_of_one_le_of_one_le hC h.period)
  refine ⟨M, 2 * (C * P), Bp, fun z hz u v => ?_⟩
  obtain ⟨y,y0,dy,by',yP⟩ := hM z hz v
  let f (t : ℝ) := S t (R L z t) (y t)
  let a (t : ℝ) := u + ∫ s in (0:ℝ)..t, f s
  have hf : Continuous f :=
    (along h hS hz).clm_apply (continuous_iff_continuousAt.mpr fun t => (dy t).continuousAt)
  have da (t : ℝ) : HasDerivAt a (spill M L t (R L z t) (y t)) t := by
    rw [← e]
    exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter ..) hf.continuousAt).const_add u
  have bf (t : ℝ) (ht : t ∈ uIoc 0 P) : ‖f t‖ ≤ C * ‖v‖ := by
    rw [uIoc_of_le Pp] at ht
    have ht' := Ioc_subset_Icc_self ht
    exact ((S t _).le_of_opNorm_le (bd t ht' _ (ray_ne h hz t)) (y t)).trans
      (mul_le_mul_of_nonneg_left (by' t ht') Cp)
  have ba : ‖a P‖ ≤ ‖u‖ + C * ‖v‖ * P := by
    apply (norm_add_le ..).trans
    simpa only [sub_zero, abs_of_nonneg Pp] using
      add_le_add_right (intervalIntegral.norm_integral_le_of_norm_le_const bf) ‖u‖
  have g := recombine h hz M a y da dy
  rw [y0, show a 0 = u from by simp [a]] at g
  refine ⟨_, _, ?_, g⟩
  exact (add_le_add ba (mul_le_mul_of_nonneg_left yP (zero_le_one.trans Bp))).trans
    (le_of_eq (by ring))

private abbrev seam (L : Ground (LC I ℝ)) (P : ℝ) (z : PS 3) (n : ℕ) : PS 3 :=
  (He.hop P (He.ham (w L)))^[n] z

omit [Fintype I] [Ground.RegAPI] [LabelAPI] h in
private theorem seam_step (n : ℕ) : seam L P z (n+1) = R L (seam L P z n) P :=
  Function.iterate_succ_apply' ..

private theorem seam_ne (hz : z.2 ≠ 0) (n : ℕ) : (seam L P z n).2 ≠ 0 := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [seam_step]; exact ray_ne h ih _

private def wire (L : Ground (LC I ℝ)) (M P : ℝ) (z : PS 3) : ℕ → Mat 4 4
  | 0 => 1
  | n+1 => fund L M (seam L P z n) P * wire L M P z n

/-- Uniform boundedness of the extra transport. -/
private theorem wire_bound :
    ∃ M C : ℝ, 0 ≤ C ∧ ∀ z : PS 3, z.2 ≠ 0 → ∀ n, ‖wire L M P z n‖ ≤ C := by
  obtain ⟨M,B,hB,E⟩ := step h
  obtain ⟨S,hS,bd⟩ := unif (spike_path h) P
  have sp := zero_le_one.trans hS
  have sb := one_le_mul_of_one_le_of_one_le hS hB
  refine ⟨M, S*B, zero_le_one.trans sb, fun z hz n =>
    (Matrix.norm_le_iff (zero_le_one.trans sb)).mpr fun i j => ?_⟩
  have ind : ∃ (u : ℝ) (v : V 4), ‖u‖ + B * ‖v‖ ≤ B ∧
      wire L M P z n *ᵥ Pi.single j 1 = v + u • spike L 0 (seam L P z n) := by
    induction n with
    | zero =>
      exact ⟨0, Pi.single j 1, by simp [Pi.norm_single],
        by rw [wire, Matrix.one_mulVec, zero_smul, add_zero]⟩
    | succ n ih =>
      obtain ⟨u,v,b,e⟩ := ih
      obtain ⟨u',v',b',e'⟩ := E _ (seam_ne h hz n) u v
      exact ⟨u', v', b'.trans b, by rw [wire, ← Matrix.mulVec_mulVec, e, e', seam_step]⟩
  obtain ⟨u,v,b,e⟩ := ind
  rw [Matrix.mulVec_single_one] at e
  apply (norm_le_pi_norm ((wire L M P z n).col j) i).trans
  rw [e]
  refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left b sp))
  rw [norm_smul, mul_add, ← mul_assoc S, add_comm, mul_comm S ‖u‖]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (bd 0 ⟨le_rfl, zero_le_one.trans h.period⟩ _ (seam_ne h hz n)) (norm_nonneg _))
    (le_mul_of_one_le_left (norm_nonneg _) sb)

/-! ## Transport and decay for the prolonged system -/

section

omit [Ground.RegAPI] [LabelAPI] h

private def cross :
    Mat 4 4 →L[ℝ] Matrix I I ℂ →L[ℝ] Matrix (D × I) (D × I) ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.kroneckerBilinear.comp castMat))

private theorem cross_apply (A : Mat 4 4) (B : Matrix I I ℂ) :
    cross A B = A.map Complex.ofReal ⊗ₖ B := rfl

private theorem cross_le (A : Mat 4 4) (B : Matrix I I ℂ) :
    ‖cross A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun i j => ?_
  change ‖(↑(A i.1 j.1) : ℂ) * B i.2 j.2‖ ≤ _
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul A.norm_entry_le_entrywise_sup_norm B.norm_entry_le_entrywise_sup_norm
    (norm_nonneg _) (norm_nonneg _)

private theorem cross_mul (A A' : Mat 4 4) (B B' : Matrix I I ℂ) :
    cross (A * A') (B * B') = cross A B * cross A' B' := by
  have e : (A * A').map Complex.ofReal = A.map Complex.ofReal * A'.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [cross_apply, e]
  exact Matrix.mul_kronecker_mul ..

variable [DecidableEq I]

omit [DecidableEq I] in
private theorem cross_right (B : Matrix I I ℂ) : 1 ⊗ₖ B = cross 1 B := by
  rw [cross_apply, Matrix.map_one] <;> simp

private theorem cross_one : cross 1 (1 : Matrix I I ℂ) = 1 := left_one

private theorem cross_deriv {a : ℝ → Mat 4 4} {b : ℝ → Matrix I I ℂ}
    {A : Mat 4 4} {B : Matrix I I ℂ}
    (ha : HasDerivAt a (A * a t) t) (hb : HasDerivAt b (B * b t) t) :
    HasDerivAt (fun s => cross (a s) (b s))
      ((cross A 1 + cross 1 B) * cross (a t) (b t)) t := by
  rw [add_mul, ← cross_mul, ← cross_mul, one_mul, one_mul]
  exact ((cross (I := I)).hasFDerivAt.comp_hasDerivAt t ha).clm_apply hb

end

variable [DecidableEq I]

private theorem rate_path (j : ℝ) : HPath univ 1 0 (He.rate (w L) j) :=
  (region h).path_rate j false

private theorem pay (hz : z.2 ≠ 0) (M j : ℝ) :
    He.pay P (He.ham (w L)) (He.rate (w (bolt M L)) j) z =
      cross (fund L M z P) (He.pay P (He.ham (w L)) (He.rate (w L) (j+1)) z) := by
  let b := rayAmp (He.ham (w L)) (He.rate (w L) (j+1)) 0 z
  refine (ham h).amp_eq (rate_path (h.bolt M) j) (g := fun t => cross (fund L M z t) (b t))
    trivial hz trivial (fun t _ => ?_) ?_
  · rw [transport h, cross_right]
    rw [← cross_apply]
    exact (cross_deriv (fund_deriv h hz M t)
      ((ham h).amp_deriv (rate_path h _) trivial hz trivial)).hasDerivWithinAt
  · unfold b; rw [fund_zero, rayAmp_self, cross_one]

private theorem haul (hz : z.2 ≠ 0) (M j : ℝ) (n : ℕ) :
    He.haul P (He.ham (w L)) (He.rate (w (bolt M L)) j) z n =
      cross (wire L M P z n)
        (He.haul P (He.ham (w L)) (He.rate (w L) (j+1)) z n) := by
  induction n with
  | zero => rw [He.haul_zero, He.haul_zero, wire, cross_one]
  | succ n ih =>
    rw [He.haul_succ, He.haul_succ, wire, ih, pay h (seam_ne h hz n), cross_mul]

private theorem ice :
    ∃ M, ∀ j α : ℝ,
      Icicle back r P L (j + 1) α → Icicle back r P (bolt M L) j α := by
  obtain ⟨M,C,hC,b⟩ := wire_bound h
  refine ⟨M, fun j α hj => ⟨hj.compact, fun {z} hz => ?_⟩⟩
  obtain ⟨α',hα,B,b'⟩ := hj.decay hz
  refine ⟨α', hα, C * B, fun n => ?_⟩
  change ‖He.haul P (He.ham (w L)) (He.rate (w (bolt M L)) j) z n‖ ≤ _
  rw [haul h hz.nz, mul_assoc]
  exact (cross_le ..).trans (mul_le_mul (b _ hz.nz n) (b' n) (norm_nonneg _) hC)

end Prolong

public theorem boltAPI [Ground.RegAPI] [LabelAPI] : BoltAPI where
  wc := Prolong.wave
  ice h := Prolong.ice h.toSea
  region := Geography.region

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.boltAPI SmoothBranching.PRS.Storm.geometryAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
