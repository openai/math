module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsRCE
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade.RawAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI

import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Disk
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
-- Reuse CE equivalence and divided Weyl formulas.
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsRCE
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Base

/-!
# Vacuum through a regular vertex

A valid incoming collar satisfies the regular conformal equations (CE) on the
closed physical side, in particular at the vertex (`NewsCEAPI`). In fact it
admits a CE solution on an **open** neighborhood of the vertex.

Indeed, in the given collar chart, take a short closed truncated cone. Its
base is a spatial disk. Work in reversed coordinates (so evolving from the
base toward the tip). The cone is `Safe`: at positive coordinate times,
every past timelike direction allows a small step within it, by the cone
barrier inequality and strictness for timelike vectors.

* As input we have conformal vacuum in the interior, with metric, scale and
  divided Weyl **fields** smooth on a neighborhood, but not necessarily a
  solution on a neighborhood.
* `Disk.extend` gives a solution of the conformal vacuum **constraints** on a
  neighborhood of the base, agreeing with the old solution on the base.
* `Upgrade.RawAPI` then suffices: it gives a full conformal vacuum solution on
  a neighborhood of the cone, agreeing on the cone. No quantitative buffer
  on the base, or bounds on the extension outside the base, are needed.
* Turn back to the collar coordinates. Vacuum here is in the through sense
  of `Cap.Vacuum` (incorporating divided curvature); CE follows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open Set Filter Topology SmoothBranching.NP
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Smooth conformal equations through the vertex of the past cone.
The exterior is not part of the marked solution and we may change it
(the closed-side metric and scale are unchanged). -/
@[expose] public def SmoothBranching.News.Collar.VertexCE (X : News.Collar) : Prop :=
  ∃ (g : V 4 → Mat 4 4) (Ω s : V 4 → ℝ) (W : V 4 → T4 4),
    ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x ∧ ContDiffAt ℝ ∞ Ω x ∧
      ContDiffAt ℝ ∞ s x ∧ ContDiffAt ℝ ∞ W x ∧ Sliced (g x) ∧
      News.CEAt g Ω s W x ∧ (x ∈ cone → g x = X.g x ∧ Ω x = X.Ω x)

namespace NullInfinity.Tip

public class VertexAPI : Prop where
  through {f : News} {X : News.Collar} (h : X.Valid f) : X.VertexCE

namespace Vertex
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Cartan SmoothBranching.Coord SmoothBranching.PDE SmoothBranching.Quiet
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix
variable {f : News} {X : News.Collar} {p : V 4} {c : Cap} {r : ℝ}

/-! ## Output: through vacuum gives CE. -/

lemma of_vac [CurvatureAPI] [BianchiAPI] [WeylAPI]
    (vac : ∀ᶠ p in 𝓝 (0 : V 4), c.Vacuum ∞ p)
    (eq : ∀ᶠ p in 𝓝 (0 : V 4), p ∈ cone → c.g p = X.g p ∧ c.Ω p = X.Ω p) :
    X.VertexCE := by
  refine ⟨c.g, c.Ω, scaleS c.g c.Ω, c.d, ?_⟩
  filter_upwards [vac, vac.eventually_nhds, eq] with p v vn e
  have m := v.toRegular.isMetricAt
  have s := cd_scaleS m v.cd_Ω (m := ∞) le_rfl
  refine ⟨v.cd_g, v.cd_Ω, s, v.cd_d, v.sliced.self_of_nhds, ?_, e⟩
  apply News.CEAt.limit m v.cd_Ω s v.cd_d
  apply ((mem_closure_iff_frequently.mp v.dense.self_of_nhds).and_eventually
    vn.eventually_nhds).mono
  rintro q ⟨ne, h⟩
  apply News.CEAt.physical h.self_of_nhds.cd_d
  filter_upwards [h, h.self_of_nhds.cd_Ω.continuousAt.eventually_ne ne] with z vz nz
  exact ⟨RegVac.cap vz, nz, WeylAPI.divided vz (by decide)⟩

/-! ## Work with reversed coordinates. -/

def rev (r : ℝ) (p : V 4) := tx r 0 - p
def turn (c : Cap) (r : ℝ) : Cap :=
  ⟨c.g ∘ rev r, c.Ω ∘ rev r, fun p => pull4 (c.d (rev r p)) (-1)⟩

lemma invol : rev r (rev r p) = p := sub_sub_cancel _ _
lemma cd : ContDiffAt ℝ ∞ (rev r) p := contDiffAt_const.sub contDiffAt_id

lemma turn_vac [CurvatureAPI] (vac : c.Vacuum ∞ (rev r p)) : (turn c r).Vacuum ∞ p := by
  have J (z) : jacmat (rev r) z = -1 := by
    rw [← jacmat_id (z := z)]
    ext
    simp only [jacmat, Matrix.of_apply, Matrix.neg_apply, pd]
    rw [show fderiv ℝ (rev r) z = -fderiv ℝ id z from fderiv_const_sub (f := id) _]
    rfl
  have T : turn c r = c.pull (rev r) (fun _ => 1) := by
    simp [turn, Cap.pull, Coord.pullback, J, pull, Function.comp_def]
  rw [T]
  refine vac.pull (by decide) cd ?_ contDiffAt_const one_ne_zero ?_
  · simp [J, Matrix.det_neg]
  · rw [← T]
    exact vac.sliced.self_of_nhds

/-! ## Truncated cone -/

def K (r : ℝ) := {p : V 4 | 0 ≤ p 0 ∧ rev r p ∈ cone}

lemma mem : p ∈ K r ↔ 0 ≤ p 0 ∧ rad (sp p) ≤ r - p 0 := by
  simp [K, rev, cone, sp_sub]

lemma base {x} : tx 0 x ∈ K r ↔ rad x ≤ r := by simp [mem]

lemma bound (hp : p ∈ K r) : rev r p ∈ Metric.closedBall (0 : V 4) r := by
  have hx : rad (sp (rev r p)) ≤ rev r p 0 := hp.2
  have t : rev r p 0 ≤ r := by simpa [rev] using hp.1
  rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp (rev r p), norm_tx,
    Real.norm_of_nonneg ((rad_nonneg _).trans hx)]
  exact max_le t ((norm_le_rad _).trans (hx.trans t))

lemma compact : IsCompact (K r) := by
  have cr : Continuous (rev r) := continuous_const.sub continuous_id
  refine ((isCompact_closedBall _ r).image cr).of_isClosed_subset ?_
    (fun p hp => ⟨_, bound hp, invol⟩)
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0)).preimage cr)

lemma inside (hp : p ∈ interior (K r)) : rad (sp (rev r p)) < rev r p 0 := by
  have t : Tendsto (fun s => rev r (tx s (sp (rev r p)))) (𝓝[<] (rev r p 0)) (𝓝 p) := by
    have cr : Continuous (rev r) := continuous_const.sub continuous_id
    simpa [invol, Function.comp_def] using ((cr.comp
      (continuous_id.tx (continuous_const (y := sp (rev r p))))).tendsto
      (rev r p 0)).mono_left (nhdsWithin_le_nhds (s := Iio (rev r p 0)))
  obtain ⟨s, hs, q⟩ := (eventually_mem_nhdsWithin.and
    (t.eventually (mem_interior_iff_mem_nhds.mp hp))).exists
  refine lt_of_le_of_lt ?_ hs
  simpa [invol, cone] using q.2

/-! Past-step on K follows from the marking barrier sign and flat tip. -/

lemma cone_iff (ht : 0 ≤ p 0) : p ∈ cone ↔ bil (eta 4) p p ≤ 0 := by
  change rad _ ≤ _ ↔ _
  rw [bil_eta, add_comm, ← sub_eq_add_neg, sub_nonpos, ← rad_sq, ← sq, sq_le_sq₀ (rad_nonneg _) ht]

lemma step (h : X.Valid f) (hp : p ∈ cone) (ht : p 0 < topTime) : FutureStep X.g cone p := by
  rcases lt_or_eq_of_le (show rad (sp p) ≤ p 0 from hp) with hp' | hp'
  · exact FutureStep.of_mem_nhds (mem_of_superset ((isOpen_lt
      (continuous_rad.comp continuous_sp) (continuous_apply 0)).mem_nhds hp')
      fun x (h : rad (sp x) < x 0) => le_of_lt h)
  intro v hv hb
  let m := eta 4
  have pw : 0 ≤ p 0 := (rad_nonneg _).trans hp
  suffices ∀ᶠ t in 𝓝[>] (0 : ℝ), bil m p v ≤ 0 ∧ bil m v p + t * bil m v v ≤ 0 by
    filter_upwards [this, eventually_mem_nhdsWithin] with t h ht
    rw [cone_iff (add_nonneg pw (mul_nonneg (le_of_lt ht) hv.le)), bil_add_left, bil_smul_left,
      bil_add_right, bil_smul_right, bil_add_right, bil_smul_right]
    exact add_nonpos (add_nonpos ((cone_iff pw).mp hp)
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) h.1)) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) h.2)
  by_cases hp0 : p 0 = 0
  · have hpv : p = 0 := by
      rw [← tx_sp p, hp0, rad_eq_zero.mp (hp'.trans hp0)]; simp
    subst p
    rw [h.flat] at hb
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [bil_zero_left, bil_zero_right, zero_add]
    exact ⟨le_rfl, mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hb.le⟩
  have b := h.barrier_geometry h.isOpen h.sub (Subset.refl _)
  have s : p ∈ scri := ⟨hp', ht⟩
  have pos : 0 < nu p ⬝ᵥ v := by
    refine (b.sliced _ (b.cover s)).good.time_iff_forall_mono.mp ⟨hb, hv⟩ _ (fun w hw => ?_) (fun he => ?_)
    · rw [nu_dot]; exact sub_nonneg.mpr (b.sign p s _ hw)
    · apply hp0
      simpa [he] using (nu_dot p (tx 1 0)).symm
  rw [nu_dot] at pos
  have neg : bil m p v < 0 := by
    rw [bil_eta, add_comm, ← sub_eq_add_neg]
    exact sub_neg.mpr (sub_pos.mp pos)
  have nd : bil m v p < 0 := by
    simpa only [m, bil_eta, dotProduct_comm (sp p), mul_comm (p 0)] using neg
  have cm : Continuous (fun t : ℝ => bil m v p + t * bil m v v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt cm continuous_const).mem_nhds
    (show bil m v p + 0 * bil m v v < 0 by rwa [zero_mul, add_zero]))] with t ht
  exact ⟨neg.le, le_of_lt ht⟩

lemma safe (h : X.Valid f) (hr : r < topTime) : Buffer.Safe (X.g ∘ rev r) (K r) where
  compact := compact
  time hp := hp.1
  step {p} hp pos v hv hb := by
    have tr : rev r p 0 ≤ r := by simpa [rev] using hp.1
    have cm : Continuous (fun t : ℝ => t * v 0) := continuous_id.mul continuous_const
    filter_upwards [step h hp.2 (tr.trans_lt hr) v hv hb,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt cm continuous_const).mem_nhds
        (show 0 * v 0 < p 0 by rwa [zero_mul]))] with t hx ht
    exact ⟨sub_nonneg.mpr (le_of_lt ht), by simpa [rev, sub_sub_eq_add_sub, sub_add_eq_add_sub] using hx⟩

/-! Both cone and disk are thick by convexity. -/

open Upgrade

lemma convex : Convex ℝ (K r) := by
  intro x hx y hy a b ha hb hab
  rw [mem] at hx hy ⊢
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
  rw [sp_add, sp_smul, sp_smul]
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)).trans
  rw [mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, hab, one_mul]
  exact le_rfl

lemma foot_convex : Convex ℝ (Upgrade.base (K r)) := by
  intro x hx y hy a b ha hb hab
  change tx 0 _ ∈ K r
  simpa only [← tx_smul, ← tx_add, mul_zero, add_zero] using
    (convex (x := tx 0 x) (y := tx 0 y) hx hy ha hb hab)

lemma thick_convex {n : ℕ} {S : Set (V n)} (conv : Convex ℝ S)
    {m : V n} (hm : S ∈ 𝓝 m) : Thick S := by
  intro p _
  refine ⟨p - m, ?_⟩
  have w : p - (p - m) ∈ interior S := by
    rw [sub_sub_cancel, mem_interior_iff_mem_nhds]; exact hm
  filter_upwards [(continuous_snd.fst.sub continuous_snd.snd).continuousAt
      (isOpen_interior.mem_nhds w),
    continuous_fst.continuousAt (ge_mem_nhds zero_lt_one)] with z h ht pos hz
  change z.2.1 - z.2.2 ∈ interior S at h
  have e := conv.combo_self_interior_mem_interior hz h (sub_nonneg.mpr ht) pos (sub_add_cancel ..)
  rwa [sub_smul, one_smul, smul_sub, ← add_sub_assoc, sub_add_cancel] at e

lemma room (h : X.Valid f) (hr : r ∈ Ioo 0 topTime) : Room (X.g ∘ rev r) (K r) where
  toSafe := safe h hr.2
  thick := by
    obtain ⟨t, t0, tr⟩ := exists_between hr.1
    apply thick_convex convex (m := tx t 0)
    have a : 0 < (tx t (0 : V 3)) 0 := t0
    have b : rad (sp (tx t (0 : V 3))) < r - (tx t (0 : V 3)) 0 := by simp [sub_pos, tr]
    filter_upwards [(continuous_apply 0).continuousAt.eventually (le_mem_nhds a),
      (isOpen_lt (continuous_rad.comp continuous_sp)
        (continuous_const.sub (continuous_apply 0))).mem_nhds b] with z ha hb
    exact mem.mpr ⟨ha, le_of_lt hb⟩
  foot := by
    apply thick_convex foot_convex (m := 0)
    have b : rad (0 : V 3) < r := by simpa using hr.1
    exact mem_of_superset (continuous_rad.continuousAt (ge_mem_nhds b)) (fun _ => base.mpr)

/-! ## Input: one-sided CE gives through-regular fields, vacuum inside. -/

lemma to_vac [ConformalAPI]
    (u : ∀ᶠ q in 𝓝 p, Upgrade.Regular ∞ c q)
    (v : ∀ᶠ q in 𝓝 p, c.Ω q ≠ 0 ∧ ricci c.physical q = 0 ∧
      weyl c.g q = c.Ω q • c.d q) :
    c.Vacuum ∞ p := by
  have s := u.self_of_nhds
  refine ⟨⟨s.cd_g, s.cd_Ω, s.cd_d, u.mono fun _ w => w.slice,
    v.mono fun _ w => subset_closure w.1, ?_⟩, v.mono fun _ w _ => w.2.1⟩
  filter_upwards [u, v, u.eventually_nhds] with q a b near ne
  have m : IsMetricAt ∞ c.g q :=
    ⟨a.cd_g, near.mono (fun _ w => w.slice.isSymm), a.slice.det_ne⟩
  have rv : RegVac c.g c.Ω q :=
    ⟨m, a.slice.toLorentz, a.cd_Ω, subset_closure ne, fun _ => b.2.1⟩
  have k : (2 : ℕ∞ω) ≤ ∞ := by decide
  exact (smul_right_inj ne).mp (b.2.2.symm.trans (conformal_defect (m.of_le k)
    ((rv.phys ne).of_le k) (a.cd_Ω.of_le k) ne b.2.1))

lemma fields [CurvatureAPI] [ConformalAPI] [NewsCEAPI] (h : X.Valid f) :
    ∃ r ∈ Ioo 0 topTime, ∃ W, Fields ∞ (turn ⟨X.g, X.Ω, W⟩ r) (K r) := by
  obtain ⟨U, o, inc, sub, s, W, _, d, ce⟩ := NewsCEAPI.equations h
  let c : Cap := ⟨X.g, X.Ω, W⟩
  have regular (q) (hq : q ∈ U) : Upgrade.Regular ∞ c q :=
    let y := h.isOpen.mem_nhds (sub hq)
    ⟨h.cdG.contDiffAt y, h.cdΩ.contDiffAt y, d.contDiffAt (o.mem_nhds hq), h.sliced _ (sub hq)⟩
  have t : 0 < topTime := by unfold topTime; positivity
  have z : (0 : V 4) ∈ scri := ⟨by simp, t⟩
  obtain ⟨a, a0, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (inc z))
  obtain ⟨r, r0, hr⟩ := exists_between (lt_min a0 t)
  obtain ⟨ra, rt⟩ := lt_min_iff.mp hr
  have u {p} (hp : p ∈ K r) : rev r p ∈ U :=
    ball (Metric.closedBall_subset_closedBall ra.le (bound hp))
  refine ⟨r, ⟨r0, rt⟩, W, ?_, ?_⟩
  · intro p hp
    filter_upwards [cd.continuousAt.eventually (o.eventually_mem (u hp))] with q hq
    have w := regular _ hq
    exact ⟨w.cd_g.comp q cd, w.cd_Ω.comp q cd,
      Cap.cd_pull4 (w.cd_d.comp q cd) contDiffAt_const, w.slice⟩
  · intro p hp
    have up := o.eventually_mem (u (interior_subset hp))
    have tr : rev r p 0 ≤ r := by simpa [rev] using (interior_subset hp).1
    refine (turn_vac (to_vac (up.mono regular) ?_)).of_le (by decide)
    filter_upwards [up, (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (tr.trans_lt rt)),
      (isOpen_lt (continuous_rad.comp continuous_sp)
        (continuous_apply 0)).eventually_mem (inside hp)] with q uq tq iq
    have qb : q ∈ X.body := ⟨sub uq, iq, tq⟩
    exact ⟨(h.positive _ qb).ne', h.vacuum _ qb, (ce q ⟨uq, qb.2.1.le⟩).weyl_eq⟩

/-! ## Extension and conclusion -/

lemma through [CEFE.DivAPI] [VarSymAPI] [RawAPI] (hr : 0 < r) (w : Fields ∞ c (K r)) (rm : Room c.g (K r)) :
    ∃ c', Through ∞ c c' (K r) := by
  obtain ⟨ready, extend⟩ := RawAPI.extend (k := ∞) (by decide) le_rfl w rm
  have disk : Upgrade.base (K r) = {x | rad x ≤ r} := Set.ext fun _ => base
  rw [Ready, disk] at ready
  obtain ⟨D, ok⟩ := Disk.extend hr ready
  obtain ⟨c', harvest⟩ := extend D (by rw [Plant, disk]; exact ok)
  exact ⟨c', harvest.toThrough⟩

public theorem provider [CurvatureAPI] [BianchiAPI] [ConformalAPI] [WeylAPI] [NewsCEAPI]
    [CEFE.DivAPI] [VarSymAPI] [RawAPI] : VertexAPI where
  through {f X} h := by
    obtain ⟨r, hr, W, w⟩ := fields h
    obtain ⟨c, e⟩ := through hr.1 w (room h hr)
    have v : rev r 0 ∈ K r := by simpa [mem, rev] using hr.1.le
    apply of_vac (c := turn c r)
    · exact (cd.continuousAt.eventually (e.vacuum v)).mono fun _ => turn_vac
    · have pos : (0 : V 4) 0 < r := hr.1
      filter_upwards [(continuous_apply 0).continuousAt.eventually (ge_mem_nhds pos)] with p t hp
      have k : rev r p ∈ K r := ⟨sub_nonneg.mpr t, by rw [invol]; exact hp⟩
      have tr := e.trace (by decide) w k
      exact ⟨tr.metric.trans (congrArg X.g invol), tr.scale.trans (congrArg X.Ω invol)⟩

end Vertex
end NullInfinity.Tip
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Assembly] attribute [instance] NullInfinity.Tip.Vertex.provider

end

end OAI.MathematicalPhysics.VacuumCollapse
