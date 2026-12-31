module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP.Front
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase

/-!
# A smooth solution on the entire leg

Putting together characteristic preparation, the modified wave system,
the conormal estimate and smooth wave existence.

Given a small seed (prepared jets), we prove interior bounds for every
smooth solution through short times with those full jets on the cone.
Only the *low* prepared jets have estimates. The conormal estimate
applies first on the vertex chamber (through any time strictly short of
spatial infinity) then uniformly in the tail on a sector.

This gives continuation to the entire leg; also, for that solution, we
can switch back to the geometric system on the body.

In addition to the uniform perturbative estimates of `Solved.recovery`,
`Solved.back_full` will be used to prove persistence through all orders
for individual solutions from suitable seeds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Ultra CE Cartan Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Buffer

variable {r : Rig} {P : Buffer r} {σ : Hy Seed} {b d : Hy ℝ} {u : Hy WField} {x : Hy (V 4)}

def Estimate (c : Chamber) (ε d : Hy ℝ) (u : Hy WField) (x : Hy (V 4)) : Prop :=
  ∀ n : ℕ, (n ≤ 1 ∨ c.edge x ≐ 1) → JetAt .base n (ε * d ^ c.p) (zoomW d u) x

lemma back_est {ε : Hy ℝ} (out : Output (.tail r.a) (P.back σ b u) ε)
    (hx : Ev (d • x ∈ P.sectorP ∧ gap (d • x) = d ∧ r.YZ (d • x) 0 ≤ b)) :
    Estimate (.tail r.a) ε d (u ∘ r.YZ) x := by
  have h : Point (.tail r.a) (P.back σ b u) d x := by
    unfold Point
    filter_upwards [hx] with _ h
    obtain ⟨hm, he, ht⟩ := h
    have hd := (gap_pos (outer_lt P.rig) hm.1).trans_eq he
    rw [back_region, Chamber.tail_depth]
    rw [gap_smul hd.le] at he
    exact ⟨hd, ⟨hm, ht⟩, (mul_eq_left₀ hd.ne').mp he⟩
  exact out d x h

end Buffer

/-! ## Interior continuation criterion -/

lemma first_bound {u : WField} {x : V 4} {C : ℝ} :
    ‖firstJet u x‖ ≤ C ↔ ‖u x‖ ≤ C ∧ ‖grad u x‖ ≤ C := max_le_iff

lemma unscale {d C : ℝ} (hd : d ∈ Ioc 0 1) (hc : 0 ≤ C) {w : WVal}
    (hw : ‖scaleW d w‖ ≤ C * d ^ 2) :
    ‖w‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  have h := (norm_le_pi_norm _ i).trans hw
  rw [scaleW, norm_mul, Real.norm_of_nonneg (pow_nonneg hd.1.le _)] at h
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hd.1.le hd.2 (show (grade i).val ≤ 2 by omega))
      (norm_nonneg _)).trans (h.trans_eq (mul_comm _ _)))
    (pow_pos hd.1 _)

lemma unscale_bound {d C : ℝ} (hd : d ∈ Ioc 0 1) (hc : 0 ≤ C)
    {u : WField} {x : V 4} (hu : DifferentiableAt ℝ u (d • x))
    (h : ‖firstJet (zoomW d u) x‖ ≤ C * d ^ 3) :
    ‖firstJet u (d • x)‖ ≤ C := by
  rw [first_bound] at h ⊢
  constructor
  · exact unscale hd hc (h.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hd.1.le hd.2 (by decide)) hc))
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => unscale hd hc ?_
  have h' : ‖pd i (zoomW d u) x‖ ≤ _ := (norm_le_pi_norm (grad _ _) i).trans h.2
  rw [Reduction.pd_zoomW hu, norm_smul_of_nonneg hd.1.le] at h'
  exact le_of_mul_le_mul_left (h'.trans_eq (by ring)) hd.1

namespace Buffer
open SmoothBranching.Extensions

lemma Estimate.first {c : Chamber} {ε d : Hy ℝ} {u : Hy WField} {x : Hy (V 4)}
    (h : Estimate c ε d u x) :
    ‖firstJet (zoomW d u) x‖ ≲ ε * d ^ c.p := by
  have hg : JetAt .base 0 (ε * d ^ c.p) (grad (zoomW d u)) x :=
    JetAt.pi fun i => JetAt.pd (k := 0) i (h 1 (.inl le_rfl))
  exact Budget.bound_base.mp ((h 0 (.inl (by decide))).prodMk hg).val

lemma small_one {a : Hy ℝ} (h : a ≺ 1) : Ev (a ≤ 1) :=
  h.lt.mono fun h => (le_abs_self _).trans (by simpa using h.le)

lemma left_first {u : Hy WField} {x : Hy (V 4)} {ε : Hy ℝ}
    (h : ‖firstJet u x‖ ≲ ε) : ‖u x‖ ≲ ε :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_max_left ..))).trans h

namespace EarlyRun

variable {v : Hy Run} {ε : Hy ℝ} (h : EarlyRun v ε) {z : Hy (V 4)}
    (hz : Ev (z ∈ cone)) (ht : Ev (z 0 ≤ v.hi))
include h

lemma bound : v.hi ≲ 1 := Bound.of_le (h.start.mono fun h => h.2.1.le) h.short

include hz ht

lemma point (hp : Ev (0 < z 0)) :
    Ev (z ∈ v.region .vertex) := by
  filter_upwards [hz, ht, hp, h.start] with _ hz ht hp hv
  rw [Run.region, mem_inter_iff, mem_ofPred, Chamber.vertex_time, hv.1]
  exact ⟨⟨hz, hp⟩, hp.le, ht⟩

lemma cd : Ev (ContDiffAt ℝ ∞ v.u z) := by
  by_cases he : Ev (z = 0)
  · exact (he.and h.start).mono fun h => h.1.symm ▸ h.2.2.2.1
  have hp := (hz.and (ev_not.mpr he)).mono fun h => time_cone_pos h.1 h.2
  exact (h.input.good.and (h.point hz ht hp)).mono fun h => (h.1.smooth _ h.2).1

variable [CE.API]

lemma estimate (hp : Ev (0 < z 0)) :
    Estimate .vertex ε (z 0) v.u ((z 0)⁻¹ • z) := by
  refine API.vertex h.tiny h.input h.start h.bound _ _ ?_
  unfold Point
  filter_upwards [hp, h.point hz ht hp] with _ hp hz
  rw [smul_inv_smul₀ hp.ne', Chamber.vertex_depth]
  exact ⟨hp, hz, inv_mul_cancel₀ hp.ne'⟩

lemma first : ‖firstJet v.u z‖ ≲ ε := by
  by_cases he : Ev (z = 0)
  · refine (Bound.of_ev_eq ?_).trans Bound.zero
    filter_upwards [he, h.start] with _ he hv
    have hv := hv.2.2.2.2.2
    have u : v.u 0 = 0 := funext fun i => hv [] i (by simp; omega)
    have g : grad v.u 0 = 0 := funext fun j => funext fun i => hv [j] i (by simp; omega)
    rw [firstJet, he, u, g]; exact norm_zero
  have hp := (hz.and (ev_not.mpr he)).mono fun h => time_cone_pos h.1 h.2
  obtain ⟨C, hC, est⟩ := (h.estimate hz ht hp).first
  apply Bound.of_at C
  filter_upwards [est, hp, h.cd hz ht, ht, h.short] with _ est hp cd ht hb
  rw [abs_of_nonneg (norm_nonneg _), abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _),
    ← mul_assoc] at est
  rw [abs_of_nonneg (norm_nonneg _)]
  have h1 := ht.trans hb
  rw [← smul_inv_smul₀ hp.ne' z] at cd ⊢
  apply unscale_bound ⟨hp, h1⟩ (by positivity) (cd.differentiableAt (by simp))
  rw [← Real.rpow_natCast]
  exact est.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp h1 (by norm_num [Chamber.p])) (by positivity))

end EarlyRun

variable {r : Rig} {P : Buffer r}

lemma norm_jacmat (u : WField) (x) : ‖jacmat u x‖ = ‖grad u x‖ :=
  (Matrix.norm_transpose (jacmat u x)).symm

lemma gap_size {y : Hy (V 4)} (hy : Ev (y ∈ P.sectorP)) {d : Hy ℝ} (hd : Ev (0 < d))
    (ed : Ev (gap y = d)) : Ev (d ≤ 1) ∧ d ^ (0.62:ℝ) ≲ 1 := by
  have h1 : Ev (d ≤ 1) := (hy.and ed).mono fun h => h.2.ge.trans (le_trans h.1.2
    (P.cap.trans (P.rig.cap_lt.le.trans (by norm_num [topTime]))))
  exact ⟨h1, Bound.of_le (hd.mono fun h => by positivity)
    ((hd.and h1).mono fun h => Real.rpow_le_one h.1.le h.2 (by norm_num))⟩

def penalty (y : V 4) : ℝ := ((gap y) ^ 3)⁻¹

def loss (r : Rig) (y : V 4) : ℝ :=
  max (penalty y) (4 * penalty y * ‖(jacmat r.YZ y)⁻¹‖)

lemma cont_loss {y} (hy : y ∈ P.sectorP) : ContinuousAt (loss r) y := by
  have hp : ContinuousAt penalty y :=
    (continuous_gap.continuousAt.pow _).inv₀
      (pow_pos (gap_pos (outer_lt P.rig) hy.1) 3).ne'
  have hf := YZ_chart P.rig (P.sector_buffer hy)
  have hj : ContinuousAt (jacmat r.YZ) y :=
    (hf.cd.jacmat (r := ∞) (by simp)).continuousAt
  exact hp.max ((continuousAt_const.mul hp).mul (hj.matrix_inv hf.det).norm)

lemma transfer_loss {y} (hy : y ∈ P.sectorP) {u : WField}
    (hu : DifferentiableAt ℝ u (r.YZ y))
    (h : ‖firstJet (u ∘ r.YZ) y‖ ≤ penalty y) :
    ‖firstJet u (r.YZ y)‖ ≤ loss r y := by
  rw [first_bound] at h ⊢
  have hf := YZ_chart P.rig (P.sector_buffer hy)
  refine ⟨h.1.trans (le_max_left _ _), le_trans ?_ (le_max_right ..)⟩
  have eq : jacmat u (r.YZ y) = jacmat (u ∘ r.YZ) y * (jacmat r.YZ y)⁻¹ := by
    rw [jacmat_comp hu (hf.cd.differentiableAt (by simp)), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf.det), Matrix.mul_one]
  rw [← norm_jacmat, eq]
  refine (norm_mat_mul_le_card ..).trans ?_
  rw [norm_jacmat, Fintype.card_fin, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (by norm_num))
    (norm_nonneg _)

def Controlled (P : Buffer r) (b : ℝ) (u : WField) : Prop :=
  (∀ z ∈ cone, z 0 ≤ b → z 0 ≤ P.seam → ‖firstJet u z‖ ≤ 1) ∧
  (P.seam < b → ∀ y ∈ P.sectorP, r.YZ y 0 ≤ b → ‖firstJet u (r.YZ y)‖ ≤ loss r y)

variable [Profile]

lemma criterion {σ : Seed}
    (h : ∀ b ∈ Ioo 0 topTime, ∀ u, P.Short σ b u → P.Controlled b u) :
    (P.wave σ).Bound := by
  intro B hB
  have hc : IsCompact (P.sectorP ∩ {y | late y ≤ B}) := tailCompact P.rig hB.2
  obtain ⟨C, hC⟩ := hc.bddAbove_image (f := loss r)
    (fun y hy => (cont_loss hy.1).continuousWithinAt)
  refine ⟨max 1 C, fun b hb u hu z hz ht hne => ?_⟩
  have h' := h b ⟨hb.1, hb.2.trans_lt hB.2⟩ u hu
  apply first_bound.mp
  rcases le_or_gt (z 0) P.seam with hs | hs
  · exact (h'.1 _ hz ht hs).trans (le_max_left ..)
  · obtain ⟨y, hy, rfl⟩ := P.c_sector ((ht.trans hb.2).trans_lt hB.2) hne hs.le hz
    have hle : loss r y ≤ max 1 C :=
      (hC ⟨y, ⟨hy, ht.trans hb.2⟩, rfl⟩).trans (le_max_right _ _)
    exact (h'.2 (hs.trans_le ht) y hy ht).trans hle

lemma truncate {σ : Seed} {b b' : ℝ} {u : WField} (hu : P.Short σ b u) (hb : b' ≤ b) :
    P.Short σ b' u :=
  ⟨fun z hz ht => hu.sm z hz (ht.trans hb),
   fun z hz ht => hu.eqn z hz (ht.trans hb),
   fun z hz ht => hu.trace z hz (ht.trans hb)⟩

variable [ProfileAPI] [RefAPI] [ReducedAPI] [SampleAPI] [CE.API]
    {σ : Hy Seed} {u : Hy WField} {b ε : Hy ℝ}

lemma late_bound (hs : Small r σ ε) (hu : Ev (P.Reached σ b u))
    (hb : Ev (b ∈ Ioc P.seam topTime))
    {y : Hy (V 4)} (hy : Ev (y ∈ P.sectorP)) (ht : Ev (r.YZ y 0 ≤ b)) :
    Ev (‖firstJet u (r.YZ y)‖ ≤ loss r y) := by
  obtain ⟨d, x, hl, eq, ed⟩ := Late.exists_scale (P := P) hy
  have est := back_est (back_output hs hu hb).1 (d := d) (x := x)
    ((eq.and (hy.and (ed.and ht))).mono fun h => h.1 ▸ h.2)
  obtain ⟨h1, h2⟩ := gap_size hy hl.pos ed
  have small := small_one (est.first.trans_strict (hs.cost_tiny h2))
  filter_upwards [small, hu, hy, ht, eq, ed, hl.pos, h1] with _ est hu hy ht eq ed hp hd
  have du := (hu.cd (P.inside_sector hy ht)).differentiableAt (by simp)
  have dv := du.comp y ((P.rig.cd_YZ _ (P.sector_buffer hy)).differentiableAt (by simp))
  apply transfer_loss hy du
  rw [penalty, ed]
  rw [eq] at dv ⊢
  apply unscale_bound ⟨hp, hd⟩ (by positivity) dv
  rw [inv_mul_cancel₀ (by positivity)]
  exact est

lemma bound (P : Buffer r) (hs : Small r σ ε) (hspec : Ev (σ.Spec r)) :
    Ev ((P.wave σ).Bound) := by
  refine Ev.mono ?_ criterion
  refine ev_forall.mpr fun b => ev_imp.mpr fun hb => ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  replace hu : Ev (P.Reached σ b u) := by
    filter_upwards [hu, hspec, hs.good P hspec] with _ hu hs hg
    exact ⟨hs, hg, fun ht _ => truncate hu ht⟩
  unfold Controlled
  refine Ev.and ?_ ?_
  · have H := front_base hs (hu.mono fun hu => hu.mono (min_le_left b P.seam))
      (hb.mono fun hb => ⟨lt_min hb.1 P.seam_mem.1, min_le_right ..⟩) P.seam_mem.2
    exact ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun ht => ev_imp.mpr fun he =>
      small_one ((H.first hz ((ht.and he).mono fun h => le_min h.1 h.2)).trans_strict hs.tiny)
  · exact ev_imp.mpr fun he => ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ht =>
      late_bound hs hu (he.and (hb.mono fun h => h.2.le)) hy ht

theorem solve [ConeWaveAPI] (P : Buffer r) (hs : Small r σ ε) (hspec : Ev (σ.Spec r)) :
    ∃ u : Hy WField, Ev (P.Reached σ topTime u) := by
  apply ev_exists.mp
  filter_upwards [hspec, hs.good P hspec, P.bound hs hspec] with _ hs hg hb
  obtain ⟨u, hu⟩ := ConeWaveAPI.solve _ hg hb
  refine ⟨u, hs, hg, fun {t} _ ht => truncate (hu (max t P.seam) ?_) (le_max_left ..)⟩
  exact ⟨P.seam_mem.1.trans_le (le_max_right ..), max_lt ht P.seam_mem.2⟩

end Buffer

/-! ## Transport of estimates to recovery norms -/

namespace Buffer

section
open NP.Extensions

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {ε : Hy ℝ} {x : Hy (V 4)} {u : Hy (V 4 → F)}

lemma act [FiniteDimensional ℝ E] (L : E → F →L[ℝ] G)
    (hL : ContDiff ℝ ∞ (fun p : E × F => L p.1 p.2))
    (h : JetAt .base n ε u x) {a : Hy (V 4 → E)} (ha : AllJetAt .base 1 a x) :
    JetAt .base n ε (fun y => L (a y) (u y)) x := by
  have cd := ContDiff.fderiv (f := fun e v => L e v) hL
    (contDiff_const (c := (0 : F))) (by simp : ∞ + 1 ≤ ∞)
  have cdL : ContDiff ℝ ∞ L := by simpa using cd
  obtain ⟨a₀, hn⟩ := (Budget.bound_base.mp ha.val).shadowOne_norm
  have hj := ha.comp_left (.of_near cdL.contDiffAt hn)
  simpa only [one_mul] using (hj n).clm_apply h (.const n)

lemma decode_jet {u : Hy WField} (h : JetAt .base n ε u x)
    {b : Hy BField} (hb : AllJetAt .base 1 b x) :
    JetAt .base n ε (cx b u) x :=
  act (fun b => (lin_decode b).realCLM)
    (contDiff_iff_contDiffAt.mpr fun _ => cd_decode contDiffAt_fst contDiffAt_snd) h hb

lemma scale_jet {u : Hy WField} (h : JetAt .base n ε u x) {d : Hy ℝ} (hd : d ≲ 1) :
    JetAt .base n ε (fun y => scaleW d (u y)) x :=
  act (fun d => (lin_scaleW d).realCLM)
    (contDiff_iff_contDiffAt.mpr fun _ => cd_scaleW contDiffAt_fst contDiffAt_snd)
    h (.const (Budget.bound_base.mpr ((Bound.of_abs_le (.of_forall (by simp))).trans hd)))

end

lemma Estimate.change {c : Chamber} {ε d : Hy ℝ} {u : Hy WField}
    {x : Hy (V 4)} {x₀ : V 4} {a : Hy ℝ} {a₀ : ℝ}
    (hd : Ev (0 < d)) (hn : Near (𝓝 x₀) x) (ha : Near (𝓝 a₀) a) (hp : 0 < a₀)
    (est : Estimate c ε (d * a) u (a⁻¹ • x))
    (n : ℕ) (hc : n ≤ 1 ∨ 0 < c.edge x₀) :
    JetAt .base n (ε * d ^ c.p) (zoomW d u) x := by
  have hi := ha.inv hp.ne'
  have pos := ha.ev (lt_mem_nhds hp)
  have cost : ε * (d * a) ^ c.p ≲ ε * d ^ c.p := by
    have h := (same_rpow_bound (ha.orderOne hp.ne') pos c.p).1
    have h' := (Bound.refl (ε * d ^ c.p)).mul h
    simp only [mul_one] at h'
    apply Bound.trans _ h'
    apply Bound.of_ev_eq
    filter_upwards [hd, pos] with _ hd hp
    rw [Real.mul_rpow hd.le hp.le, mul_assoc]
  have ny := hi.smul hn
  have hj := est n (hc.imp id fun he =>
    (ny.map_nhds c.continuous_edge.continuousAt).orderOne
      (by rw [c.edge_smul (by positivity)]; positivity))
  have h := (dilJet ny hi.boundOne n).comp_left
    (hj.mono (Budget.bound_base.mpr cost)) (.const n)
  apply (scale_jet h hi.boundOne).congr
  filter_upwards [pos] with _ hp
  exact Eventually.of_forall fun y => by
    simp only [zoomW, zoom]
    rw [mul_smul, smul_inv_smul₀ hp.ne', ← scaleW_mul,
      mul_comm _ a, inv_mul_cancel_left₀ hp.ne']

lemma stop {r : Rig} (hr : r.Good) {x : Hy (V 4)} {z : V 4}
    (hz : z ∈ r.K) (hn : Near (𝓝 z) x) :
    ∃ b ∈ Ioo 0 topTime, Ev (x 0 ≤ b) :=
  let ⟨_, hl, hh⟩ := exists_between (hr.time_lt _ (hr.sub hz))
  ⟨_, ⟨lt_of_le_of_lt ((rad_nonneg _).trans (hr.upper hz)) hl, hh⟩,
    (hn.apply 0).ev (ge_mem_nhds hl)⟩

lemma AllEarly.bulk {r : Rig} [CE.API] {u : Hy WField} {ε : Hy ℝ}
    {x : Hy (V 4)} {z₀} (H : AllEarly u ε) (hr : r.Good) (hx : CapPoint r x z₀)
    (n : ℕ) (hi : n = 0 ∨ z₀ ∈ interior r.K) :
    JetAt .base n ε u x := by
  obtain ⟨b, hb, ht⟩ := stop hr hx.shadow hx.near
  obtain ⟨_, _, h⟩ := H b hb
  have hm := hx.mem.mono fun h => hr.upper h
  rcases hi with rfl | hi
  · exact .of_order_zero ((h.cd hm ht).mono fun hc => hc.of_le (by simp))
      (Budget.bound_base.mpr (left_first (h.first hm ht)))
  have he := (hr.interior_iff.mp hi).2.1.1
  have hp := (rad_nonneg _).trans_lt he
  have hn := hx.near.apply 0
  have est : Estimate .vertex ε (1 * x 0) u ((x 0)⁻¹ • x) := by
    simpa only [one_mul] using h.estimate hm ht (hn.ev (lt_mem_nhds hp))
  have s := Estimate.change (.of_forall zero_lt_one) hx.near hn hp est
  have eq (v : WField) : zoomW 1 v = v := by funext z; simp [zoomW, zoom, scaleW_one]
  simp only [Real.one_rpow, mul_one, eq] at s
  exact s n (.inr (by simpa [Chamber.edge, Chamber.sign] using he))

variable {r : Rig} {P : Buffer r} [Profile] {ε : Hy ℝ}

/-- We have obtained a smooth solution throughout the cone. -/
structure Solved (P : Buffer r) (σ : Hy Seed) (u : Hy WField) (ε : Hy ℝ) : Prop where
  small : Small r σ ε
  reached : Ev (P.Reached σ topTime u)

namespace Solved

variable {σ : Hy Seed} {u : Hy WField} (h : P.Solved σ u ε)
include h

variable [ProfileAPI] [RefAPI] [ReducedAPI] [SampleAPI] [CE.API]

omit [CE.API] in
lemma early : AllEarly u ε :=
  fun _ hb => ⟨_, _, front_base h.small (h.reached.mono fun h => h.mono hb.2.le)
    (.of_forall ⟨hb.1, le_rfl⟩) hb.2⟩

lemma back_full :
    Output (.tail r.a) (P.back σ topTime u) ε ∧
    Ev (Persists (.tail r.a) (P.back σ topTime u)) :=
  back_output h.small h.reached (.of_forall (right_mem_Ioc.mpr P.seam_mem.2))

lemma low : Ev (∀ z ∈ r.K, P.Low (u z)) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  by_cases ht : Ev (z 0 ≤ P.seam)
  · obtain ⟨_, _, hv⟩ := h.early _ P.seam_mem
    have hn := (left_first (hv.first (hz.mono fun h => P.rig.upper h) ht)).trans_strict hv.tiny
    apply P.low_of_near
    rw [near_nhds_iff]; simpa only [dist_zero_right] using hn
  obtain ⟨y, hy⟩ := ev_exists.mp ((hz.and (ev_not.mpr ht)).mono fun h =>
    target_tail P.rig P.cap (.inl h.1) (le_of_not_ge h.2))
  obtain ⟨d, x, hl, eq, ed⟩ := Late.exists_scale (P := P) (hy.mono fun h => h.1)
  have est := back_est h.back_full.1 (x := x) (d := d) (by
    filter_upwards [hl.sector, eq, ed] with _ hs eq ed using
      ⟨hs, eq ▸ ed, (P.sector_lt hs).le⟩)
  have hd := (gap_size (hy.mono fun h => h.1) hl.pos ed).2
  have hn : Near (𝓝 0) (zoomW d (u ∘ r.YZ) x) := by
    rw [near_nhds_iff]; simp only [dist_zero_right]
    exact (left_first est.first).trans_strict (h.small.cost_tiny hd)
  filter_upwards [P.low_of_near hn, hy, eq] with _ hn hy eq
  rw [← hy.2, eq]
  exact (P.low_scale _ _).mp hn

end Solved

def total (r : Rig) (u : WField) : Conn := cx r.b (r.w0 + u)

variable [ProfileAPI] [RefAPI] [ReducedAPI]

structure Restored (r : Rig) (σ : Seed) (u : WField) : Prop where
  fields : ∀ z ∈ r.K, ∀ᶠ y in 𝓝 z, FieldsAt r.b (r.w0 + u) σ.h y
  reduced : ∀ z ∈ r.K, residual r.b (r.w0 + u) σ.h z = 0
  trace : ∀ z ∈ scri, (r.w0 + u) z = σ.w z ∧ grad (r.w0 + u) z = grad σ.w z

omit [ReducedAPI] in
lemma geometric {σ : Seed} {u : WField}
    (hu : P.Reached σ topTime u) (hl : ∀ z ∈ r.K, P.Low (u z)) :
    Restored r σ u := by
  have H z (hz : z ∈ r.K) :
      (∀ᶠ y in 𝓝 z, FieldsAt r.b (r.w0 + u) σ.h y) ∧
      residual r.b (r.w0 + u) σ.h z = 0 := by
    have ht := P.rig.time_lt _ (P.rig.sub hz)
    have m : z ∈ inside topTime := ⟨P.rig.upper hz, ht.le, ht⟩
    have e := P.restore hu.spec hz (hu.sm m) (hl z hz)
    exact ⟨e.mono fun _ h => h.1, e.self_of_nhds.2.1.symm.trans (hu.eqn m)⟩
  refine ⟨(fun z hz => (H z hz).1), (fun z hz => (H z hz).2), ?_⟩
  intro z hz
  have hm := P.rig.lower hz
  have hv := hu.cd (P.inside_scri hz hz.2.le)
  have eq (l) : pds l (r.w0 + u) z = pds l σ.w z := by
    have h0 := (RefAPI.fields P.rig _ (P.rig.sub hm)).1.cdW
    rw [pds_add (h0.of_le top_order) (hv.of_le top_order), hu.trace' hz hz.2.le, add_sub_cancel]
  exact ⟨eq [], funext fun i => eq [i]⟩

omit [Profile] [ProfileAPI] [ReducedAPI] in
lemma total_sub (hr : r.Good) (u : WField) {z} (hz : z ∈ r.S) :
    total r u z - r.A0 z = cx r.b u z := by
  rw [← (RefAPI.fields hr z hz).2.1]
  unfold total cx
  rw [Pi.add_apply, (lin_decode _).map_add, add_sub_cancel_left]

omit [Profile] [ProfileAPI] in
lemma tail_sub (hr : r.Good) {d : ℝ} (hd : 0 < d) (u : WField) {x}
    (hx : r.YZ (d • x) ∈ r.S) :
    r.tailA (total r u) d x - r.tailA r.A0 d x =
      cx (r.bAt d r.YZ) (zoomW d (u ∘ r.YZ)) x := by
  rw [Rig.bAt, ReducedAPI.cx_zoom hd, ReducedAPI.cx_pull, Rig.tailA, Rig.tailA,
    ← (lin_boostA d).map_sub]
  congr 1
  funext i
  rw [Pi.sub_apply, pullback, pullback, pullback, ← total_sub hr u hx]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

variable [SampleAPI]

omit [Profile] [ProfileAPI] in
lemma late_total {σ : Hy Seed} {u : Hy WField} {ε d : Hy ℝ} {x : Hy (V 4)}
    (out : Output (.tail r.a) (P.back σ topTime u) ε)
    {y₀} (hx : TailPoint r d x y₀)
    (n : ℕ) (he : n ≤ 1 ∨ -rad (sp y₀) < y₀ 0) :
    JetAt .base n (ε * d ^ (0.62:ℝ)) (r.tailA (total r u) d - r.tailA r.A0 d) x := by
  have hp := gap_pos (outer_lt P.rig) (zone_mono P.rig.wall_lt.le hx.shadow)
  have hn := hx.near.map_nhds continuous_gap.continuousAt
  have pos := hn.ev (lt_mem_nhds hp)
  have hm : Ev (d • x ∈ P.sectorP) := by
    have ht : Near (𝓝 0) d := near_zero_iff.mpr hx.tiny
    have ht' := ht.mul hn
    rw [zero_mul] at ht'
    filter_upwards [hx.pos, hx.mem, ht'.ev (ge_mem_nhds P.s_pos)] with _ hd hm ht
    exact ⟨smul_mem_zone hd (zone_mono P.rig.wall_lt.le hm), (gap_smul hd.le x).trans_le ht⟩
  have hl : Late P d x := ⟨hx.pos, hm, hn.orderOne hp.ne'⟩
  have est := back_est out (d := d * gap x) (x := (gap x)⁻¹ • x) (by
    filter_upwards [hx.pos, hm, pos] with _ hd hm hp
    rw [mul_smul, smul_inv_smul₀ hp.ne']
    exact ⟨hm, gap_smul hd.le x, (P.sector_lt hm).le⟩)
  have s := Estimate.change hx.pos hx.near hn hp est n (by
    rwa [Chamber.edge, Chamber.sign, neg_one_mul, sub_pos])
  obtain ⟨_, _, _, _, hb, _⟩ := hl.probe.anchors P.rig
  apply (decode_jet s hb.bound).congr
  filter_upwards [hl.pos, hl.probe.local_ref P.rig] with _ hd href
  exact href.mono fun _ h => tail_sub P.rig hd u h.1

variable [CE.API]

lemma Solved.restored {σ : Hy Seed} {u : Hy WField} (h : P.Solved σ u ε) :
    Ev (Restored r σ u) :=
  (h.reached.and h.low).mono fun h => geometric h.1 h.2

lemma Solved.recovery {σ : Hy Seed} {u : Hy WField} (h : P.Solved σ u ε) :
    RecoveryIn r (total r u) ε := by
  refine ⟨P.rig, ?_, h.small.pos, h.small.tiny, ?_, ?_⟩
  · filter_upwards [h.restored] with _ H
    intro z hz
    filter_upwards [H.fields z hz] with y hy
    have hr := ReducedAPI.regular_cx hy
    exact ⟨hr.cd, hr.eventually_good.self_of_nhds.sk⟩
  · intro z z₀ hz
    have hb := (RefAPI.fields P.rig _ (P.rig.sub hz.shadow)).1.cdB
    have hj (n : ℕ) (hi : n = 0 ∨ z₀ ∈ interior r.K) :
        JetAt .base n ε (total r u - r.A0) z := by
      apply (decode_jet (h.early.bulk P.rig hz n hi) (.of_near hb hz.near)).congr
      filter_upwards [hz.mem] with _ hz
      exact (P.rig.isOpen.eventually_mem (P.rig.sub hz)).mono fun _ => total_sub P.rig u
    exact ⟨Budget.bound_base.mp (hj 0 (.inl rfl)).val, fun hi n => hj n (.inr hi)⟩
  · intro d x x₀ hx
    have hj := late_total h.back_full.1 hx
    exact ⟨Budget.bound_base.mp (hj 1 (.inl le_rfl)).val, fun hi _ n => hj n (.inr hi)⟩

end Buffer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP
