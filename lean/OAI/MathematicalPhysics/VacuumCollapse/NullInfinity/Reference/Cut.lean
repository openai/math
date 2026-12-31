module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Upgrade.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorReset
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Recut in bent coordinates

The `Quiet` calculus of SB uses a compact bent cap, with a sliced
coordinate system. Here we pass to this setup from II-reference
hypotheses.

1. Time zero describes our desired cut (shelf). Check the geometry,
   e.g., it is spacelike through closure.
2. Re-clock higher up, so also there the coordinate slices are spacelike.
3. Cut. Transfer fields, equations, bottom; set up for buffer upgrade.

This is common to past and future.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference

set_option autoImplicit false
noncomputable section

open SmoothBranching
open scoped SmoothBranching.RealArith

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

variable {L : Reference} {k : ℕ∞ω} {S : Set (V 3)} {d : Data} {p q : V 4} {x : V 3}

/-! ## Shelf -/

namespace Common
public section
variable (h : L.Common k S d)
include h

lemma reg (hp : p ∈ L.K) : Regular L.c k p := (h.fields hp).self_of_nhds

lemma R_pos : 0 < L.R := by rarith [h.size]

lemma twice (hx : rad x ≤ L.R) : rad x < 2 * L.R := by rarith [hx, h.R_pos]

lemma half (hx : L.R ≤ rad x) : L.R / 2 ≤ rad x := by rarith [hx, h.R_pos]

lemma lower {p : V 4} (hp : p ∈ L.K) (ht : p 0 < 0) : L.R ≤ rad (sp p) := by
  have hb := (h.depth hp).trans_lt ht
  unfold b at hb
  split at hb
  · assumption
  exact (lt_irrefl _ hb).elim

lemma inner_b (hx : rad x ≤ L.R) : L.b x = 0 := by
  rw [b]; split
  · rename_i hx'
    rw [Static.B_eq_F (h.R_pos.trans_le hx') (h.twice hx).le, sub_self]
  rfl

lemma inner_bottom (hx : rad x ≤ L.R) : tx 0 x ∈ L.K ↔ x ∈ S := by
  rw [← h.bottom, h.inner_b hx]

private lemma model (hx : L.R / 2 ≤ rad x) : Static.Outer L.m x :=
  ⟨h.mass.le, h.radius.trans_le hx⟩

variable [Static.API]

private lemma facts (hx : L.R / 2 ≤ rad x) : Static.OuterFacts L.m x :=
  Static.API.outerFacts (h.model hx)

private lemma nonpos (x) : L.b x ≤ 0 := by
  rw [b]; split
  · exact sub_nonpos.mpr ((h.facts (h.half ‹_›)).B_le_F _)
  exact le_rfl

private lemma edge_shelf (hx : L.R / 2 ≤ rad x) :
    tx 0 x ∈ L.K ↔ rad x ≤ 10 * L.R := by
  rw [h.outer (by simpa)]
  simp [h.nonpos, bent, (h.facts hx).B_nonneg]

private lemma shelf (x) : tx 0 x ∈ L.K ↔ rad x ≤ 10 * L.R ∧ x ∈ S := by
  rcases le_total (rad x) L.R with hx | hx
  · rw [h.inner_bottom hx, and_iff_right (by rarith [hx, h.R_pos])]
  rw [h.edge_shelf (h.half hx), and_iff_left]
  rw [← h.bottom, h.outer (by simpa using h.half hx)]
  simp [b, bent, hx]
  rarith [(h.facts (h.half hx)).F_lower]

private lemma compact_above : IsCompact (L.K ∩ {p | 0 ≤ p 0}) := by
  suffices L.K ∩ {p | 0 ≤ p 0} ⊆ {p | rad (sp p) ≤ 10 * L.R} by
    rw [← inter_eq_left.mpr this, inter_right_comm]
    exact (h.compact _).inter_right (isClosed_le continuous_const (continuous_apply _))
  rintro p ⟨hp, ht : 0 ≤ p 0⟩
  change rad (sp p) ≤ _
  rcases le_total (rad (sp p)) L.R with hx | hx
  · rarith [hx, h.R_pos]
  rw [← (h.facts (h.half hx)).B_nonneg]
  exact ht.trans (sub_nonneg.mp ((h.outer (h.half hx)).mp hp).2)

variable [Quiet.EdgeAPI]

lemma low (hp : p ∈ L.K) (ht : p 0 ≤ 0) :
    Sliced (L.c.g p) ∧ (L.c.Ω p = 0 → fderiv ℝ L.c.Ω p ≠ 0) := by
  rcases le_total (rad (sp p)) L.R with hx | hx
  · have e := h.depth hp
    rw [h.inner_b hx] at e
    rw [← tx_sp p, ht.antisymm e] at hp ⊢
    have hs := (h.inner_bottom hx).mp hp
    rw [(h.inner hs hx).self_of_nhds]
    exact ⟨h.spacelike hs hx, fun h => (one_ne_zero h).elim⟩
  have hh := h.half hx
  obtain ⟨hb, hy⟩ := (h.outer hh).mp hp
  have hz : Static.Zone L.m (L.bent p) := by
    refine ⟨by simpa [bent] using h.model hh, by rarith [hy], ?_⟩
    rw [b, ite_eq_left hx] at hb
    rw [bent, Static.bend_zero]
    rarith [hb, (h.facts hh).F_upper]
  have hs := Static.API.sliced_bend hz h.R_pos hy ht
  obtain ⟨g, _⟩ := (h.far hp hh).self_of_nhds
  have e : L.c.Ω =ᶠ[𝓝 p] L.edge.Ω := (h.far hp hh).mono fun _ => And.right
  rw [g, e.eq_of_nhds, e.fderiv_eq]
  refine ⟨hs.smul (sq_pos_of_pos (Quiet.EdgeAPI.edgeWeight_pos h.R_pos _)), fun hu hc => ?_⟩
  have hn : 0 < Coord.gradUp L.edge.g L.edge.Ω p 0 :=
    (Quiet.EdgeAPI.outflow h.R_pos hz hs hu).1
  rw [Coord.gradUp, show (fun i => pd i L.edge.Ω p) = 0 by ext; simp [pd, hc],
    Matrix.mulVec_zero] at hn
  exact lt_irrefl _ hn

end
end Common

/-! ## Re-clock the leg

Pick global temporal coordinate gauge unchanged on and below the
bent shelf. Add a large multiple of the given positive temporal function,
switched on over a thin slab; positive combinations work on the changeover.
Vertical monotonicity gives a global diffeomorphism even on junk values.
-/

/-- Add new coordinates `q = P p` with temporal time. -/
public structure Cut (L : Reference) (k : ℕ∞ω) (S : Set (V 3)) (d : Data) (P : V 4 ≃ₜ V 4)
    : Prop extends L.Common (k + 1) S d where
  hk : 2 ≤ k
  cd : ContDiff ℝ (k + 1) P
  cd_inv : ContDiff ℝ (k + 1) P.symm
  below {q : V 4} : q 0 ≤ 0 → P.symm =ᶠ[𝓝 q] id
  temp {p : V 4} : p ∈ L.K → ∀ᶠ q in 𝓝 p,
    (L.cone q).Good ∧ (L.cone q).temporal (grad (fun y => P y 0) q)

local notation "dt" => Pi.single 0 (1 : ℝ)

namespace Common
open SmoothBranching.Cone.Extensions

public lemma continuous_grad {f : V 4 → ℝ} (hf : ContDiff ℝ (k + 1) f) :
    Continuous (grad f) :=
  Reset.grad_cont le_add_self hf

variable (h : L.Common (k + 1) S d)
include h

lemma good (hp : p ∈ L.K) : (L.cone p).Good :=
  (h.reg hp).lor.good_ofTemporal (h.temporal hp)

lemma t_tau (hp : p ∈ L.K) : (L.cone p).temporal (grad L.τ p) :=
  Cone.ofTemporal_self (h.reg hp).lor (h.temporal hp)

lemma cone_cont (hp : p ∈ L.K) : ContinuousAt L.cone p :=
  (h.reg hp).metric.continuousAt.tendsto.cone_ofTemporal
    ((continuous_grad h.cd_τ).tendsto p) (h.reg hp).lor (h.temporal hp)
    ((h.fields hp).mono fun _ hq => hq.lor.1)

variable [Static.API] [Quiet.EdgeAPI]

lemma low_time (hp : p ∈ L.K) (ht : p 0 ≤ 0) : (L.cone p).temporal dt := by
  have s := (h.low hp ht).1
  have k := (h.good hp).temporal_or_neg (s.good.temporal_bil_neg s.temporal)
  refine k.resolve_right fun n => ?_
  have he : (L.cone p).causal dt :=
    (Cone.ofTemporal_causal (h.reg hp).lor (h.temporal hp)).mpr
      ⟨h.vertical hp, by simpa using (h.increasing p).le⟩
  have := n.mono _ he
  norm_num at this

lemma late :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ L.K, (L.cone p).temporal (dt + b • grad L.τ p) := by
  have ev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ L.K ∩ {p | 0 ≤ p 0},
      (L.cone p).temporal (a • dt + grad L.τ p) := by
    refine h.compact_above.eventually_forall_of_forall_eventually fun p hp => ?_
    have t := continuous_snd.tendsto ((0 : ℝ), p)
    have s := continuous_fst.tendsto ((0 : ℝ), p)
    have td := ((continuous_grad h.cd_τ).tendsto p).comp t
    have big := ((h.cone_cont hp.1).tendsto.comp t).eventually_temporal
      ((s.smul (tendsto_const_nhds (x := dt))).add td) (by simpa using h.t_tau hp.1)
    exact big
  obtain ⟨a, ha, ht⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
    (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, inv_pos.mpr ha, fun p hp => ?_⟩
  rcases le_total 0 (p 0) with e | e
  · simpa [smul_add, inv_smul_smul₀ ha.ne'] using (ht p ⟨hp, e⟩).smul (inv_pos.mpr ha)
  · exact (h.low_time hp e).add_mono ((h.t_tau hp).mono.smul (by positivity))

public lemma clock (hk : 2 ≤ k) (hf : k + 1 ≤ ∞) : ∃ P, L.Cut k S d P := by
  obtain ⟨δ, hd, band⟩ := widen_compact h.compact_above
    (continuous_apply 0).continuousOn (fun p hp ht =>
      (h.cone_cont hp.1).tendsto.eventually_temporal tendsto_const_nhds (h.low_time hp.1 ht))
  obtain ⟨b, hb, temp⟩ := h.late
  let u (p : V 4) := p 0 + b • L.τ p
  have cu : ContDiff ℝ (k + 1) u := (contDiff_apply ..).add (contDiff_const.mul h.cd_τ)
  have ug p : grad u p = dt + b • grad L.τ p := by
    unfold u
    rw [grad_add (differentiableAt_apply ..)
      (show DifferentiableAt ℝ (fun q => b • L.τ q) p from
        (differentiableAt_const b).mul (h.cd_τ.differentiable (by simp) p)),
      Reset.grad_time, grad_const_smul]
  have uv p : 1 ≤ grad u p 0 := by
    simpa [ug] using mul_nonneg hb.le (h.increasing p).le
  have low p (hp : p ∈ L.K) (t : p 0 ≤ δ) :
      (L.cone p).temporal (grad (fun q => q 0) p) := by
    rw [Reset.grad_time]
    exact (le_total 0 _).elim (fun e => band p ⟨hp, e⟩ t) (h.low_time hp)
  obtain ⟨P, f, -⟩ := Reset.reset le_add_self hf (contDiff_apply ..) cu
    (fun p => le_add_of_nonneg_right (mul_pos hb (h.positive p)).le)
    (fun p => by simp [Reset.grad_time]) uv hd low (fun p hp => ug p ▸ temp p hp)
  refine ⟨P, h, hk, f.cd, f.inv, ?_, ?_⟩
  · intro q hq
    filter_upwards [f.low hq] with z hz
    apply P.injective
    rw [P.apply_symm_apply, id_eq, ← tx_sp (P z), hz, f.sp_eq, tx_sp]
  · intro p hp
    have tc := (h.cone_cont hp).tendsto
    exact (tc.eventually_good (h.good hp)).and
      (Reset.eventually_temp tc le_add_self ((contDiff_pi.mp f.cd) _) (f.temp hp))

end Common

/-! ## Change and cut -/

variable {P : V 4 ≃ₜ V 4}

@[expose] public section

variable (L P)

def cap : Cartan.Cap where
  g := Coord.pullback P.symm L.c.g
  Ω := L.c.Ω ∘ P.symm
  d q := pull4 (L.c.d (P.symm q)) (jacmat P.symm q)

def piece : Set (V 4) := {q | 0 ≤ q 0 ∧ P.symm q ∈ L.K}

end

namespace Cut
open SmoothBranching.Extensions
variable (h : L.Cut k S d P)
include h

public lemma hk3 : 3 ≤ k + 1 := add_le_add_left h.hk 1

public lemma diff (p) : DifferentiableAt ℝ P p :=
  h.cd.differentiable (by simp) p

public lemma diff_inv (q) : DifferentiableAt ℝ P.symm q :=
  h.cd_inv.differentiable (by simp) q

public lemma det_inv (q) : (jacmat P.symm q).det ≠ 0 := by
  apply right_ne_zero_of_mul (a := (jacmat P (P.symm q)).det)
  rw [← Matrix.det_mul, ← jacmat_comp (h.diff _) (h.diff_inv _),
    show P ∘ P.symm = id from funext P.apply_symm_apply, jacmat_id, Matrix.det_one]
  exact one_ne_zero

public lemma metric (hp : p ∈ L.K) : Coord.IsMetricAt (k + 1) L.c.g p :=
  ⟨(h.reg hp).metric, (h.fields hp).mono fun _ hq => hq.lor.1, (h.reg hp).lor.det_ne⟩

public lemma diff_Ω (hp : p ∈ L.K) : DifferentiableAt ℝ L.c.Ω p :=
  (h.reg hp).omega.differentiableAt (by simp)

/-! ## Orientation and faces -/

lemma df_comp {g : V 4 → ℝ} (hg : DifferentiableAt ℝ g (P.symm q)) :
    grad (g ∘ P.symm) q = (jacmat P.symm q)ᵀ *ᵥ grad g (P.symm q) := by
  ext; rw [grad, pd_comp hg (h.diff_inv q), fderiv_apply_eq_sum_pd]; rfl

public lemma time (q) :
    (jacmat P.symm q)ᵀ *ᵥ grad (fun y => P y 0) (P.symm q) = dt := by
  rw [← h.df_comp (g := fun y => P y 0) (differentiableAt_pi.mp (h.diff _) 0),
    show (fun y => P y 0) ∘ P.symm = fun x => x 0 by ext; simp, Reset.grad_time]

lemma oriented (hq : P.symm q ∈ L.K) : ∀ᶠ z in 𝓝 q,
    Sliced ((L.cap P).g z) ∧
    Cone.ofSlice ((L.cap P).g z) = (L.cone (P.symm z)).pull (jacmat P.symm z) := by
  filter_upwards [P.symm.continuous.continuousAt.eventually (h.temp hq)] with z hz
  have hd := h.det_inv z
  have g := hz.1.pull hd
  have t := (Cone.pull_temporal _ hd).mpr hz.2
  rw [h.time] at t
  exact ⟨g.sliced t, g.slice_eq t⟩

variable {f : V 4 → ℝ}

public lemma grad_eq (hf : DifferentiableAt ℝ f (P.symm q)) :
    jacmat P.symm q *ᵥ Coord.gradUp (L.cap P).g (f ∘ P.symm) q =
      Coord.gradUp L.c.g f (P.symm q) := by
  change _ *ᵥ ((pull _ _)⁻¹ *ᵥ grad _ q) = _
  rw [h.df_comp hf, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    push_inv_pull _ (h.det_inv q)]
  rfl

public lemma pair {f' : V 4 → ℝ}
    (hf : DifferentiableAt ℝ f (P.symm q))
    (hf' : DifferentiableAt ℝ f' (P.symm q)) :
    bil ((L.cap P).g q)
      (Coord.gradUp (L.cap P).g (f ∘ P.symm) q) (Coord.gradUp (L.cap P).g (f' ∘ P.symm) q) =
    bil (L.c.g (P.symm q)) (Coord.gradUp L.c.g f (P.symm q)) (Coord.gradUp L.c.g f' (P.symm q)) :=
  (bil_pull ..).trans (congrArg₂ _ (h.grad_eq hf) (h.grad_eq hf'))

public lemma outflow (hq : P.symm q ∈ L.K)
    (hf : DifferentiableAt ℝ f (P.symm q)) (ho : L.Outflow f (P.symm q)) :
    Quiet.Outflow (L.cap P) (f ∘ P.symm) q := by
  obtain ⟨s, c⟩ := (h.oriented hq).self_of_nhds
  refine ⟨s.causal_pos ?_ ?_, (h.pair hf hf).trans ho.2⟩
  · rw [c, Cone.pull_causal _ (h.det_inv q), h.grad_eq hf]
    exact (Cone.ofTemporal_causal (h.reg hq).lor (h.temporal hq)).mpr ⟨ho.2.le, ho.1.le⟩
  · intro he
    have hn := ho.1
    rw [← h.grad_eq hf, he, Matrix.mulVec_zero, dotProduct_zero] at hn
    exact lt_irrefl _ hn

/-! ## Equations -/

open SmoothBranching.Cartan SmoothBranching.Cartan.Cap

omit h in
lemma physical_eq : (L.cap P).physical = Coord.pullback P.symm L.c.physical := by
  funext q; simp [physical, cap, Coord.pullback, smul_pull]

lemma regular (hq : P.symm q ∈ L.K) :
    ∀ᶠ z in 𝓝 q, Upgrade.Regular k (L.cap P) z := by
  filter_upwards [P.symm.continuous.continuousAt.eventually (h.fields hq),
    h.oriented hq] with z hz ho
  have hc := h.cd_inv.contDiffAt (x := z)
  have hl : k ≤ k + 1 := le_self_add
  exact ⟨Coord.contDiffAt_pullback (hz.metric.of_le hl) hc,
    (hz.omega.comp _ hc).of_le hl,
    cd_pull4 ((hz.divided.comp _ hc).of_le hl) (hc.jacmat le_rfl),
    ho.1⟩

section
variable [CurvatureAPI]

lemma solves_cap (hq : P.symm q ∈ L.K)
    (hs : ∀ᶠ p in 𝓝 (P.symm q), Solves L.c p) :
    ∀ᶠ z in 𝓝 q, Solves (L.cap P) z := by
  have ht := P.symm.continuous.tendsto q
  filter_upwards [ht.eventually hs,
      ht.eventually (h.fields hq).eventually_nhds] with z hs hz
  constructor
  · change z ∈ closure (P.symm ⁻¹' {p | L.c.Ω p ≠ 0})
    rw [← Homeomorph.preimage_closure]
    exact hs.1
  intro hn
  change L.c.Ω (P.symm z) ≠ 0 at hn
  have r := hz.self_of_nhds
  have hm : Coord.IsMetricAt 2 L.c.physical (P.symm z) :=
    ⟨(((r.omega.inv hn).pow 2).smul r.metric).of_le (h.hk.trans le_self_add),
      hz.mono fun _ hp => hp.lor.1.smul _,
      (r.lor.smul (sq_pos_of_ne_zero (inv_ne_zero hn))).det_ne⟩
  have hc := (h.cd_inv.contDiffAt (x := z)).of_le h.hk3
  have hd := h.det_inv z
  obtain ⟨hr, hw⟩ := hs.2 hn
  rw [physical_eq, hm.ricci_pullback hc hd, Coord.pullback, hr, zero_pull]
  refine ⟨rfl, ?_⟩
  change pull4 _ _ = L.c.Ω _ • _
  rw [hw, hm.riemann_pullback hc hd]
  funext l m i j
  simp only [pull4, eval4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma vacuum (hq : P.symm q ∈ L.K)
    (hs : ∀ᶠ p in 𝓝 (P.symm q), Solves L.c p) :
    (L.cap P).Vacuum k q := by
  have hs := h.solves_cap hq hs
  have hr := h.regular hq
  obtain ⟨g, u, d, _⟩ := hr.self_of_nhds
  exact ⟨⟨g, u, d, hr.mono fun _ a => a.slice, hs.mono fun _ => And.left,
    hs.mono fun _ hp hn => by
      rw [(hp.2 hn).2]
      congr 1
      ext; simp [defect]⟩, hs.mono fun _ hp hn => (hp.2 hn).1⟩

lemma vacuum_interior (hq : q ∈ interior (L.piece P)) : (L.cap P).Vacuum k q := by
  have hs : P.symm q ∈ interior L.K := by
    change q ∈ P.symm ⁻¹' interior L.K
    rw [P.symm.preimage_interior]
    exact interior_mono (show L.piece P ⊆ _ from fun _ => And.right) hq
  exact h.vacuum (interior_subset hs)
    ((isOpen_interior.eventually_mem hs).mono fun _ => h.solves)

end

/-! ## Cut and bottom -/

public lemma fixed (ht : q 0 ≤ 0) : P.symm q = q := (h.below ht).eq_of_nhds

lemma nonneg : 0 ≤ P.symm q 0 ↔ 0 ≤ q 0 := by
  rw [← not_lt, ← not_lt, not_iff_not]
  constructor
  · intro ht
    rwa [P.symm.injective (h.fixed ht.le)] at ht
  · intro ht; rwa [h.fixed ht.le]

public lemma shelf_map (x : V 3) : P.symm (tx 0 x) = tx 0 x := h.fixed le_rfl

public lemma seam (hp : q ∈ L.K) (ht : q 0 ≤ 0) (hx : L.R ≤ rad (sp q)) :
    (L.cap P).g =ᶠ[𝓝 q] L.edge.g ∧ (L.cap P).Ω =ᶠ[𝓝 q] L.edge.Ω := by
  have he := h.far hp (h.half hx)
  have g := Coord.pullback_congr (h.below ht) L.c.g
  rw [Coord.pullback_id] at g
  exact ⟨g.trans (he.mono fun _ => And.left),
    ((h.below ht).fun_comp L.c.Ω).trans (he.mono fun _ => And.right)⟩

variable [Static.API]

public lemma over_base (ht : 0 ≤ q 0) : L.b (sp (P.symm q)) ≤ P.symm q 0 :=
  (h.nonpos _).trans (h.nonneg.mpr ht)

public lemma compact_piece : IsCompact (L.piece P) := by
  have e : L.piece P = P.symm ⁻¹' (L.K ∩ {p | 0 ≤ p 0}) := by
    ext q
    exact and_comm.trans (and_congr Iff.rfl h.nonneg.symm)
  rw [e]
  exact P.symm.isCompact_preimage.mpr h.compact_above

public lemma bottom_piece (x) : tx 0 x ∈ L.piece P ↔ rad x ≤ 10 * L.R ∧ x ∈ S := by
  change 0 ≤ (0 : ℝ) ∧ _ ↔ _
  rw [and_iff_right le_rfl, h.shelf_map, h.shelf]

lemma edge_piece (hx : L.R / 2 ≤ rad x) (hr : rad x ≤ 10 * L.R) :
    tx 0 x ∈ L.piece P :=
  ⟨le_rfl, (h.shelf_map _).symm ▸ (h.edge_shelf hx).mpr hr⟩

/-! ## For the upgraded cap -/

public lemma input [CurvatureAPI] [SecondAPI] (hk : 6 ≤ k)
    (margin : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, d.VacAt y) :
    Upgrade.Input k (L.cap P) (L.piece P) L.R d where
  reg hq := h.regular hq.2
  inside hq := (h.vacuum_interior hq).of_le hk
  inner {x} hq hx := by
    have hs := ((h.bottom_piece x).mp hq).2
    have hi := h.below (q := tx 0 x) le_rfl
    refine ⟨(hi.fun_comp L.c.Ω).trans (h.inner hs hx), ?_⟩
    filter_upwards [margin _ hs,
      continuous_rad.continuousAt.eventually (gt_mem_nhds (h.twice hx))] with y m hr
    have e : (L.cap P).physical =ᶠ[𝓝 (tx 0 y)] L.c.physical := by
      rw [physical_eq]
      exact (Coord.pullback_congr (h.below le_rfl) _).trans (by rw [Coord.pullback_id])
    exact ⟨h.cd_data.contDiffAt.of_le le_self_add, m, fun hy =>
      (Coord.sliceData_congr e).trans (h.initial ((h.bottom_piece y).mp hy).2 hr)⟩
  seam {x} _ hx := by
    have hi : rad x ∈ Ioo (L.R / 2) (10 * L.R) := by rw [hx]; constructor <;> rarith [h.R_pos]
    filter_upwards [continuous_rad.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)]
      with y hy using h.edge_piece hy.1.le hy.2.le
  outer hq hx := (h.vacuum hq.2 (h.solves_outer hq.2 (by
    rw [h.shelf_map, sp_tx]; exact h.half hx))).of_le hk

variable {c : Cap} {n : ℕ∞ω} (u : Upgrade.Upgraded n (L.cap P) c (L.piece P) L.R d)
include u

omit [Static.API] in
lemma edge_upgraded (hp : tx 0 x ∈ L.piece P) (hx : L.R ≤ rad x) :
    c.g =ᶠ[𝓝 (tx 0 x)] L.edge.g ∧ c.Ω =ᶠ[𝓝 (tx 0 x)] L.edge.Ω :=
  let e := h.seam (h.shelf_map x ▸ hp.2) le_rfl (by simpa)
  ⟨(u.outer hp hx).1.trans e.1, (u.outer hp hx).2.trans e.2⟩

public lemma aligned : Quiet.Aligned L.m L.R c := by
  intro x hx hr
  obtain ⟨g, o⟩ := h.edge_upgraded u (h.edge_piece (h.half hx) hr) hx
  exact g.and o

omit [Static.API] in
public lemma leg [SecondAPI] : Quiet.Leg n L.m L.R d c (L.piece P) where
  vacuum := u.vacuum
  mass := h.mass.le
  radius := h.radius.trans (half_lt_self h.R_pos)
  inner := u.inner
  outer {x} hp hx := by
    obtain ⟨hg, hu⟩ := h.edge_upgraded u hp hx
    have ht := ((continuous_const (y := (0 : ℝ))).tx continuous_id').tendsto x
    filter_upwards [ht.eventually hu, ht.eventually (physical_congr hg hu).eventuallyEq_nhds]
      with y hy he using ⟨hy, fun _ => Coord.sliceData_congr he⟩

end Cut

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Reference
