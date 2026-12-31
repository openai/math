module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Intrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GentleWindows
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Fixed bridge graphs

Here we give the elementary dynamical properties of the bridge graphs
and of marks in a graph, without perturbing the configuration (Hb5 and
Hc3.2). This includes localization to a smaller disk and invariance
under repetition of the period.

First we relate the geometric asymptotics at a ray end to sampling on
time seams, and thus to tail addresses in a pinned cell.

Implements `EndAPI`, `SeamAPI`, `DAGAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar hiding Phase
open Code Geometry Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "Dir" => Bichar.Phase

section

/-! ## Periodic orbits -/

variable {P R : ℝ} {g : Met} {s : End} {t u : ℝ} {b e : Dir}

lemma disk {x} : tx t x ∈ shell 0 R ↔ rad x ≤ R := by
  simp only [shell, mem_ofPred, sp_tx, mem_Icc, rad_nonneg, true_and]

lemma echo_tx {X : Type*} {f : V 4 → X} (per : Function.Periodic f (tx P 0)) (i : ℤ) :
    Function.Periodic f (tx (i * P) 0) := by
  simpa only [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero] using per.zsmul i

section
variable (per : Function.Periodic g (tx P 0))
include per

lemma per_lives : Lives g (t + P) e (u + P) ↔ Lives g t e u := by
  rw [← lives_shift, show shift P g = g from funext per]

lemma per_pRay : pRay g (t + P) e (u + P) = pRay g t e u := by
  rw [← pRay_shift, show shift P g = g from funext per]

lemma echo_lives (i : ℤ) : Lives g (t + i * P) e (u + i * P) ↔ Lives g t e u :=
  per_lives (echo_tx per i)

lemma echo_pRay (i : ℤ) : pRay g (t + i * P) e (u + i * P) = pRay g t e u :=
  per_pRay (echo_tx per i)

lemma echo_through (i : ℤ) :
    Through g (shell 0 R) (t + i * P) e (u + i * P) ↔ Through g (shell 0 R) t e u := by
  rw [← through_shift (U := shell 0 R), show shift _ g = g from funext (echo_tx per i)]
  simp only [shell, mem_ofPred, sp_add, sp_tx, add_zero, implies_true]

end

/-- Projective closed ray; here the period may be negative. -/
structure Loop (P : ℝ) (g : Met) (t : ℝ) (e : Dir) : Prop where
  ne : P ≠ 0
  per : Function.Periodic g (tx P 0)
  lives : Lives g t e (t + P)
  fixed : pRay g t e (t + P) = e

lemma Loop.all (h : Loop P g t e) (u : ℝ) : Lives g t e u := by
  have hl : Function.Periodic (Lives g t e) P := by
    intro v
    rw [← h.lives.p_iff, h.fixed, per_lives h.per]
  obtain ⟨v, hv, he⟩ := (hl.image_uIcc h.ne t).symm.subset (mem_range_self u)
  exact he ▸ h.lives.sub hv

lemma Loop.periodic (h : Loop P g t e) : Function.Periodic (pRay g t e) P := by
  intro u
  rw [← h.lives.p_comp (h.all (u + P)), h.fixed, per_pRay h.per]

private lemma loop (h : ClosedRay P g b) : Loop P g 0 b :=
  ⟨h.pos.ne', h.per, by rw [zero_add]; exact h.lives,
    by rw [zero_add, pRay, h.fixed, normed_eq h.unit]⟩

private lemma periodic (h : ClosedRay P g b) : Function.Periodic (ray g 0 b) P := by
  intro u
  have he := ray_shift P g 0 b u
  rw [show shift _ g = g from funext h.per, zero_add] at he
  rw [← h.lives.comp ((loop h).all (u + P)), h.fixed]
  exact he.symm

private lemma at_zero (h : ClosedRay P g b) : pRay g 0 b 0 = b := by
  rw [pRay_self, normed_eq h.unit]

private lemma seam (h : ClosedRay P g b) (i : ℤ) : pRay g 0 b (i * P) = b := by
  simpa only [zero_add, at_zero h] using (loop h).periodic.int_mul i 0

/-! ## End invariances -/

scoped instance (s : End) : s.limit.NeBot := by
  cases s <;> unfold End.limit <;> infer_instance

lemma late (s : End) (t : ℝ) : ∀ᶠ u in s.limit, signed s t ≤ signed s u := by
  cases s
  · exact eventually_ge_atTop t
  · exact (eventually_le_atBot t).mono fun _ hu => neg_le_neg hu

lemma between {v : ℝ} (h : signed s t ≤ signed s u) (h' : signed s u ≤ signed s v) :
    u ∈ uIcc t v := by
  cases s
  · exact mem_uIcc.mpr (.inl ⟨h, h'⟩)
  · exact mem_uIcc.mpr (.inr ⟨neg_le_neg_iff.mp h', neg_le_neg_iff.mp h⟩)

lemma long_life {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    (hf : Tendsto f l s.limit) (h : ∀ᶠ i in l, Lives g t e (f i))
    (u : ℝ) (hu : signed s t ≤ signed s u) : Lives g t e u := by
  obtain ⟨_, hi, hi'⟩ := (h.and (hf.eventually (late s u))).exists
  exact hi.sub (between hu hi')

lemma alive (h : EndsAt g s b t e) : ∀ᶠ u in s.limit, Lives g t e u :=
  (late s t).mono h.lives

lemma rename_end {g' t' e'} (h : EndsAt g s b t e)
    (he : ∀ᶠ u in s.limit,
      Lives g' t' e' u ∧ pRay g' t' e' u = pRay g t e u ∧ pRay g' 0 b u = pRay g 0 b u) :
    EndsAt g' s b t' e' ∧ (Peeled g s b t e → Peeled g' s b t' e') := by
  have h' : EndsAt g' s b t' e' :=
    ⟨long_life tendsto_id (he.mono fun _ h => h.1), h.tends.congr' (he.mono fun _ h => by
      beta_reduce; rw [h.2.1, h.2.2])⟩
  exact ⟨h', fun hp => ⟨h', fun hzero => hp.slow (hzero.congr' (he.mono fun _ h => by
    rw [h.2.1, h.2.2]))⟩⟩

private lemma same_end {u e'}
    (hl : ∀ v, Lives g u e' v ↔ Lives g t e v)
    (hr : ∀ v, Lives g t e v → pRay g u e' v = pRay g t e v) :
    (EndsAt g s b u e' ↔ EndsAt g s b t e) ∧ (Peeled g s b u e' ↔ Peeled g s b t e) := by
  have fwd (h : EndsAt g s b u e') :=
    rename_end h ((alive h).mono fun v hv => ⟨(hl v).mp hv, (hr v ((hl v).mp hv)).symm, rfl⟩)
  have fr (h : EndsAt g s b t e) :=
    rename_end h ((alive h).mono fun v hv => ⟨(hl v).mpr hv, hr v hv, rfl⟩)
  exact ⟨⟨fun h => (fwd h).1, fun h => (fr h).1⟩,
    fun h => (fwd h.toEndsAt).2 h, fun h => (fr h.toEndsAt).2 h⟩

private lemma same_normed :
    (EndsAt g s b t (normed e) ↔ EndsAt g s b t e) ∧
    (Peeled g s b t (normed e) ↔ Peeled g s b t e) :=
  same_end (fun _ => lives_normed) (fun _ _ => pRay_normed ..)

private lemma same_rescale {r : ℝ} (hr : 0 < r) :
    (EndsAt g s b t (rescale r e) ↔ EndsAt g s b t e) ∧
    (Peeled g s b t (rescale r e) ↔ Peeled g s b t e) :=
  same_end (fun _ => lives_rescale hr) (fun _ _ => pRay_rescale hr)

private lemma same_pRay (h : Lives g t e u) :
    (EndsAt g s b u (pRay g t e u) ↔ EndsAt g s b t e) ∧
    (Peeled g s b u (pRay g t e u) ↔ Peeled g s b t e) :=
  same_end (fun _ => h.p_iff) (fun _ hv => h.p_comp hv)

private lemma same_ray (h : Lives g t e u) :
    (EndsAt g s b u (ray g t e u) ↔ EndsAt g s b t e) ∧
    (Peeled g s b u (ray g t e u) ↔ Peeled g s b t e) := by
  rw [← same_normed.1, ← same_normed.2]
  exact same_pRay h

private lemma end_self (h : ClosedRay P g b) (s : End) (t : ℝ) :
    EndsAt g s b t (pRay g 0 b t) := by
  apply (same_pRay ((loop h).all t)).1.mpr
  exact ⟨fun _ _ => (loop h).all _, by simp only [dist_self]; exact tendsto_const_nhds⟩

private lemma differs (he : Peeled g s b t e) (h : ClosedRay P g b) :
    normed e ≠ pRay g 0 b t := by
  intro heq
  have hself := same_normed.2.mpr he
  rw [heq, (same_pRay ((loop h).all t)).2] at hself
  apply hself.slow
  simp only [dist_self, mul_zero]
  exact tendsto_const_nhds

/-! ## Sampling

Both convergence and fast convergence can be checked on an arithmetic progression.
Interpolate on one period; the flow has a Lipschitz constant there, in a neighborhood
of the reference ray.
-/

lemma tendsto_seams (s : End) (hp : 0 < P) :
    Tendsto (fun i : ℤ => i * P) s.towards s.limit := by
  cases s
  · exact tendsto_intCast_atTop_atTop.atTop_mul_const' hp
  · exact (tendsto_neg_atTop_iff.mp End.unstable.tendsto_signed).atBot_mul_const' hp

lemma tendsto_sample (s : End) (hp : 0 < P) (a : ℝ) :
    Tendsto (fun i : ℤ => a + i * P) s.towards s.limit := by
  cases s
  · exact tendsto_atTop_add_const_left _ a (tendsto_seams .stable hp)
  · exact tendsto_atBot_add_const_left _ a (tendsto_seams .unstable hp)

def idx (a P u : ℝ) : ℤ := ⌊(u - a) / P⌋

lemma idx_mem (hp : 0 < P) (a u : ℝ) :
    u - idx a P u * P ∈ Icc a (a + P) := by
  have h₂ := (div_le_iff₀ hp).mp (Int.lt_floor_add_one ((u - a) / P)).le
  refine ⟨?_, ?_⟩
  · exact le_sub_comm.mp ((le_div_iff₀ hp).mp (Int.floor_le _))
  · unfold idx
    rw [add_mul, one_mul] at h₂
    linarith only [h₂]

lemma tendsto_idx (s : End) (hp : 0 < P) (a : ℝ) :
    Tendsto (idx a P) s.limit s.towards := by
  cases s
  · refine tendsto_atTop.2 fun i => (eventually_ge_atTop (a + i * P)).mono fun _ h => ?_
    exact Int.le_floor.mpr ((le_div_iff₀ hp).mpr (le_sub_iff_add_le'.mpr h))
  · refine tendsto_atBot.2 fun i => (eventually_le_atBot (a + i * P)).mono fun _ h => ?_
    exact (Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans
      ((div_le_iff₀ hp).mpr (sub_le_iff_le_add'.mpr h)))

open Metric in
private lemma lip {a v : ℝ} (h : Lives g a b v) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 b, ∀ u ∈ Icc a v,
      dist (pRay g a y u) (pRay g a b u) ≤ C * dist y b := by
  have he : ∀ᶠ y in 𝓝 b, Lives g a y v :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
      h.eventually
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp he
  have hc : ContDiffOn ℝ 1 (fun z : Dir × ℝ => pRay g a z.1 z.2)
      (closedBall b r ×ˢ Icc a v) := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    have hl : Lives g a y u := (hb hy).sub (Icc_subset_uIcc hu)
    exact (hl.p_cd1.comp (y, u) (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall ..).prod (convex_Icc ..))
    ((isCompact_closedBall ..).prod isCompact_Icc)
  refine ⟨C, ?_⟩
  filter_upwards [closedBall_mem_nhds b hr] with y hy u hu
  have hh := hC.dist_le_mul (y, u) ⟨hy, hu⟩ (b, u) ⟨mem_closedBall_self hr.le, hu⟩
  rwa [Prod.dist_eq (x := (y, u)), dist_self, max_eq_left dist_nonneg] at hh

private lemma interp (h : ClosedRay P g b) (a : ℝ)
    (hl : ∀ᶠ u in s.limit, Lives g t e u)
    (ht : Tendsto (fun i : ℤ => pRay g t e (a + i * P)) s.towards (𝓝 (pRay g 0 b a))) :
    ∃ C : ℝ, ∀ᶠ u in s.limit,
      dist (pRay g t e u) (pRay g 0 b u) ≤
        C * dist (pRay g t e (a + idx a P u * P)) (pRay g 0 b a) := by
  have hb := loop h
  obtain ⟨C, hC⟩ := lip (((hb.all a).p_iff).mpr (hb.all (a+P)))
  refine ⟨C, ?_⟩
  have hi := tendsto_idx s h.pos a
  filter_upwards [hi.eventually (ht.eventually hC), hl,
    hi.eventually ((tendsto_sample s h.pos a).eventually hl)] with u hu hlu hli
  have hbound := hu _ (idx_mem h.pos a u)
  have he := hb.periodic.int_mul (idx a P u) (u - idx a P u * P)
  rw [sub_add_cancel] at he
  rwa [(hb.all a).p_comp (hb.all _), ← he, ← echo_pRay hb.per (idx a P u), sub_add_cancel,
    hli.p_comp hlu] at hbound

private lemma ends_sample (h : ClosedRay P g b) (a : ℝ) :
    EndsAt g s b t e ↔
      (∀ᶠ (i : ℤ) in s.towards, Lives g t e (a + i * P)) ∧
      Tendsto (fun i : ℤ => pRay g t e (a + i * P)) s.towards (𝓝 (pRay g 0 b a)) := by
  have hf := tendsto_sample s h.pos a
  constructor
  · intro he
    refine ⟨hf.eventually (alive he), tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    exact (he.tends.comp hf).congr (fun i => by
      rw [Function.comp_apply, (loop h).periodic.int_mul i])
  · rintro ⟨hl, ht⟩
    have hl' := long_life hf hl
    obtain ⟨C, hC⟩ := interp h a ((late s t).mono hl') ht
    refine ⟨hl', squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hC ?_⟩
    have hd := tendsto_iff_dist_tendsto_zero.mp ht
    simpa only [mul_zero, Function.comp_apply] using (hd.comp (tendsto_idx s h.pos a)).const_mul C

private lemma weighted {a : ℝ} (hp : 0 < P) {D : ℝ → ℝ} {d : ℤ → ℝ}
    (hD : ∀ u, 0 ≤ D u) (hd : ∀ i, 0 ≤ d i)
    (h₀ : Tendsto D s.limit (𝓝 0))
    (h₁ : Tendsto (fun i : ℤ => (i : ℝ) * d i) s.towards (𝓝 0))
    (hb : ∃ C : ℝ, ∀ᶠ u in s.limit, D u ≤ C * d (idx a P u)) :
    Tendsto (fun u => u * D u) s.limit (𝓝 0) := by
  obtain ⟨C, hb⟩ := hb
  have hx : Tendsto (fun u => (idx a P u : ℝ) * D u) s.limit (𝓝 0) := by
    have hy := ((tendsto_zero_iff_norm_tendsto_zero.mp h₁).const_mul C).comp
      (tendsto_idx s hp a)
    rw [mul_zero] at hy
    refine squeeze_zero_norm' ?_ hy
    filter_upwards [hb] with u hu
    rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (hD _), abs_of_nonneg (hd _), mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have ht (v : ℝ) : Tendsto (fun u => (v + idx a P u * P) * D u) s.limit (𝓝 0) := by
    simpa only [add_mul, mul_comm _ P, mul_assoc, mul_zero, zero_add] using
      (h₀.const_mul v).add (hx.const_mul P)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ht a) (ht (a+P))
    (fun u => mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp (idx_mem hp a u).1) (hD _))
    (fun u => mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (idx_mem hp a u).2) (hD _))

private lemma peeled_sample (h : ClosedRay P g b) (a : ℝ) :
    Peeled g s b t e ↔ EndsAt g s b t e ∧
      ¬ Tendsto (fun i : ℤ => (i : ℝ) * dist (pRay g t e (a + i * P)) (pRay g 0 b a))
        s.towards (𝓝 0) := by
  constructor
  · rintro hp
    refine ⟨hp.toEndsAt, fun hd => hp.slow ?_⟩
    exact weighted (d := fun i => dist (pRay g t e (a + i * P)) (pRay g 0 b a))
      h.pos (fun _ => dist_nonneg) (fun _ => dist_nonneg) hp.tends hd
      (interp h a (alive hp.toEndsAt) ((ends_sample h a).mp hp.toEndsAt).2)
  · rintro ⟨he, hn⟩
    refine ⟨he, fun ht => hn ?_⟩
    have hs := ((ht.sub (he.tends.const_mul a)).div_const P).comp (tendsto_sample s h.pos a)
    rw [mul_zero, sub_zero, zero_div] at hs
    exact hs.congr fun i => by
      rw [Function.comp_apply, ← sub_mul, add_sub_cancel_left, mul_right_comm _ P,
        mul_div_cancel_right₀ _ h.pos.ne', (loop h).periodic.int_mul i]

private lemma unique {b'} (h : EndsAt g s b t e) (h' : EndsAt g s b' t e)
    (hb : ClosedRay P g b) (hb' : ClosedRay P g b') : b = b' := by
  simpa only [at_zero hb, at_zero hb'] using tendsto_nhds_unique
    ((ends_sample hb 0).mp h).2 ((ends_sample hb' 0).mp h').2

private lemma ends_echo (h : ClosedRay P g b) (i : ℤ) :
    EndsAt g s b (t + i * P) e ↔ EndsAt g s b t e := by
  rw [ends_sample h (i * P), ends_sample h 0]
  simp only [zero_add, seam h, at_zero h, add_comm (i * P), echo_lives h.per, echo_pRay h.per]

private lemma peeled_echo (h : ClosedRay P g b) (i : ℤ) :
    Peeled g s b (t + i * P) e ↔ Peeled g s b t e := by
  rw [peeled_sample h (i * P), peeled_sample h 0, ends_echo h]
  simp only [zero_add, seam h, at_zero h, add_comm (i * P), echo_pRay h.per]

/-! ## Addresses -/

section

variable {c : Cell} {a : Address}

private lemma closed [BridgeAPI] (hc : Cell.About c P g b) : ClosedRay P g b := by
  rw [← hc.center]
  exact ⟨(hc.valid.bridge hc.zero).roundTrip, hc.valid.pos, hc.per⟩

lemma center_inside [CellAPI] (hc : Cell.About c P g b) : c.inside b := by
  rw [← hc.center]
  exact hc.valid.facts.inside_dir (by rw [norm_zero]; exact hc.valid.chart.pos)

private lemma toEnds [BridgeAPI] [TailAPI] (ha : a.Stays c P g s) (hc : Cell.About c P g b) :
    EndsAt g s b a.x.1 (a.direction c P g s) := by
  have ht := hc.toPinned.tail.stays ha
  rw [ends_sample (closed hc) 0, at_zero (closed hc), ← hc.center]
  simp only [zero_add]
  exact ⟨(s.eventually_later a.i).mono (fun j hj => (ht.remains j hj).1), ht.samples⟩

private lemma fast_iff (f : ℤ → Dir) :
    Tendsto (fun j : ℤ => (j : ℝ) * dist (f j) b) s.towards (𝓝 0) ↔
      Tendsto (fun j : ℤ => (j : ℝ) • (f j - b)) s.towards (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [dist_eq_norm_sub, norm_mul, norm_norm, norm_smul]

private lemma tangent_ne [CellAPI] (hc : Cell.About c P g b) :
    fderiv ℝ c.dir 0 longitudinal ≠ 0 := by
  have hp := hc.valid.facts.pitch_pos (u := 0)
    (by rw [norm_zero]; exact hc.valid.chart.pos.le)
  intro he
  rw [Cell.pitch, taut, he, Prod.fst_zero, dotProduct_zero] at hp
  exact hp.false

variable [BridgeAPI] [CellAPI] [TailAPI]

private lemma peel_iff (ha : a.Stays c P g s) (hc : Cell.About c P g b) :
    Peeled g s b a.x.1 (a.direction c P g s) ↔ a.Valid c P g s := by
  have ht := hc.toPinned.tail
  rw [peeled_sample (closed hc) 0, and_iff_right (toEnds ha hc), at_zero (closed hc),
    ← hc.center]
  simp only [zero_add]
  rw [fast_iff]
  constructor
  · intro hn
    refine ⟨ha.good, ha.sign.lt_of_ne fun he => hn ((ht.stays ha).central ?_)⟩
    exact abs_eq_zero.mp (by rw [← abs_signed s, ← he, abs_zero])
  · intro hv hd
    exact tangent_ne hc (tendsto_nhds_unique (ht.peeled hv).samples hd)

private lemma late_stays (h : EndsAt g s b t e) (hc : Cell.About c P g b) :
    ∀ᶠ (i : ℤ) in s.towards, let a := c.decode P g s i t e
      a.Stays c P g s ∧ a.direction c P g s = normed e := by
  rw [ends_sample (closed hc) 0, at_zero (closed hc)] at h
  simp only [zero_add] at h
  obtain ⟨k, hk⟩ := End.eventually_towards.mp (h.1.and (h.2.eventually
    (hc.valid.facts.isOpen_inside.eventually_mem (center_inside hc))))
  exact (s.eventually_later k).mono fun _ hi =>
    hc.toPinned.tail.decode (fun j hj => hk j (hi.trans hj))

private lemma late_valid (h : Peeled g s b t e) (hc : Cell.About c P g b) :
    ∀ᶠ (i : ℤ) in s.towards, let a := c.decode P g s i t e
      a.Valid c P g s ∧ a.direction c P g s = normed e := by
  refine (late_stays h.toEndsAt hc).mono fun _ hi => ⟨(peel_iff hi.1 hc).mp ?_, hi.2⟩
  rw [hi.2]
  exact same_normed.2.mpr h

private lemma of_stuck {i} (hc : Cell.About c P g b)
    (h : Address.Remains c P g s i t e) :
    EndsAt g s b t e ∧
      (Peeled g s b t e ↔ 0 < signed s (c.coords (pRay g t e (i * P))).1.1) := by
  obtain ⟨ha, hd⟩ := hc.toPinned.tail.decode h
  rw [← same_normed.1, ← same_normed.2, ← hd]
  exact ⟨toEnds ha hc, (peel_iff ha hc).trans ⟨fun hv => hv.sign, fun hv => ⟨ha.good, hv⟩⟩⟩

end

section
variable {c : Cell} [CellAPI] [TailAPI]

lemma remains_side {i} (hc : Cell.About c P g b)
    (h : Address.Remains c P g s i t e) :
    let z := c.coords (pRay g t e (i * P))
    0 ≤ signed s z.1.1 ∧ side s.other z = 0 := by
  let a := c.decode P g s i t e
  obtain ⟨ha, hd⟩ := hc.toPinned.tail.decode h
  refine ⟨ha.sign, (s.embed_project_iff _).mp ?_⟩
  have hs := (hc.valid.facts.good ha.good).seam
  rw [hd, pRay_normed] at hs
  have hb : ‖s.embed a.x.2‖ ≤ c.win.outer := by
    rw [End.norm_embed]
    exact le_of_lt (ha.good.bound.trans hc.valid.chart.larger)
  exact (hc.valid.facts.coords_dir hb).symm.trans (congrArg c.coords hs.symm)

private lemma eq_of_stuck (hc : Cell.About c P g b)
    (h : ∀ j : ℤ, Lives g t e (j * P) ∧ c.inside (pRay g t e (j * P))) :
    normed e = pRay g 0 b t := by
  have hwing (s) := remains_side (s := s) (i := 0) hc (fun j _ => h j)
  have h₀ := h 0
  simp only [Int.cast_zero, zero_mul] at hwing h₀
  have hs := hwing .stable
  have hu := hwing .unstable
  have hc₀ : c.coords (pRay g t e 0) = 0 :=
    Prod.ext (Prod.ext (le_antisymm (neg_nonneg.mp hu.1) hs.1) hu.2) hs.2
  have he := hc.valid.facts.dir_coords h₀.2
  rw [hc₀, hc.center, normed_eq h₀.1.rad_pRay] at he
  rw [he, h₀.1.p_back]

end

theorem makeEndAPI [BridgeAPI] [CellAPI] [TailAPI] : EndAPI where
  complete h := (loop h).all
  periodic_ray := periodic
  periodic_pRay h := (loop h).periodic
  seam := seam
  end_self := end_self
  endsAt_normed := same_normed.1
  endsAt_rescale hr := (same_rescale hr).1
  endsAt_pRay h := (same_pRay h).1
  endsAt_ray h := (same_ray h).1
  endsAt_echo := ends_echo
  peeled_normed := same_normed.2
  peeled_rescale hr := (same_rescale hr).2
  peeled_pRay h := (same_pRay h).2
  peeled_ray h := (same_ray h).2
  peeled_echo := peeled_echo
  unique := unique
  differs := differs
  endsAt_sample := ends_sample
  peeled_sample := peeled_sample
  closedRay := closed
  toEnds := toEnds
  toPeel ha hc := (peel_iff ha.stays hc).mpr ha
  peel_iff := peel_iff
  late_stays h _ hc := late_stays h hc
  late_valid h _ hc := late_valid h hc
  of_stuck := of_stuck
  eq_of_stuck := eq_of_stuck

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Graf.makeEndAPI

/-! ## Seam chains

For chains we use actual propagation between all sampled times with
the metric on a common lift.
-/

/-- Normalized orbit segment in the disk. -/
structure Arc (R : ℝ) (g : Met) (t : ℝ) (e : Dir) (u : ℝ) (f : Dir) : Prop where
  unit : rad e.2 = 1
  through : Through g (shell 0 R) t e u
  eq : pRay g t e u = f

lemma state_finish (h : Through g (shell 0 R) t e u) :
    pRay g t e u ∈ seamSet R :=
  ⟨disk.mp h.finish, h.lives.rad_pRay⟩

namespace Arc
variable {v : ℝ} {f : Dir} (h : Arc R g t e u f)

lemma refl (setup : Setup g 0 R) (t : ℝ) (he : e ∈ seamSet R) : Arc R g t e t e := by
  have h₀ := (disk (t := t)).mpr he.1
  have hne := rad_pos_iff.mp (he.2.symm ▸ one_pos)
  exact ⟨he.2, through_refl ⟨setup.regular _ h₀, hne⟩ h₀, by rw [pRay_self, normed_eq he.2]⟩

lemma of_pair (hu : Through g (shell 0 R) t e u) (hv : Through g (shell 0 R) t e v) :
    Arc R g u (pRay g t e u) v (pRay g t e v) :=
  ⟨hu.lives.rad_pRay, hu.p_iff.mpr hv, hu.lives.p_comp hv.lives⟩

include h

lemma lives : Lives g t e u := h.through.lives

lemma start : e ∈ seamSet R := ⟨disk.mp h.through.start, h.unit⟩

lemma finish : f ∈ seamSet R := h.eq ▸ state_finish h.through

lemma symm : Arc R g u f t e := by
  rw [← h.eq]
  exact ⟨h.lives.rad_pRay, h.through.p_rev, h.lives.p_back.trans (normed_eq h.unit)⟩

lemma trans (h' : Arc R g u f v b) : Arc R g t e v b := by
  rw [← h.eq] at h'
  have hv := h.through.p_iff.mp h'.through
  exact ⟨h.unit, hv, (h.lives.p_comp hv.lives).symm.trans h'.eq⟩

end Arc

lemma echo_arc {f : Dir} (per : Function.Periodic g (tx P 0)) (i : ℤ) :
    Arc R g (t + i * P) e (u + i * P) f ↔ Arc R g t e u f := by
  constructor
  · intro h
    exact ⟨h.unit, (echo_through per i).mp h.through, (echo_pRay per i).symm.trans h.eq⟩
  · intro h
    exact ⟨h.unit, (echo_through per i).mpr h.through, (echo_pRay per i).trans h.eq⟩

lemma seam_arc {f : Dir} (per : Function.Periodic g (tx P 0)) (i j : ℤ) :
    Arc R g (i * P) e (j * P) f ↔ Arc R g 0 e (((j : ℝ) - i) * P) f := by
  rw [← echo_arc per i (t := 0), zero_add, sub_mul, sub_add_cancel]

variable {I : Set ℤ} {v : ℤ → Dir} {i j : ℤ}

lemma arc (h : SeamChain P R g I v) (per : Function.Periodic g (tx P 0))
    (hi : i ∈ I) (hj : j ∈ I) : Arc R g (i * P) (v i) (j * P) (v j) :=
  (seam_arc per i j).mpr ⟨(h.state hi).2, h.go hi hj, h.arrive hi hj⟩

lemma chain (per : Function.Periodic g (tx P 0))
    (h : ∀ i ∈ I, ∀ j ∈ I, Arc R g (i * P) (v i) (j * P) (v j)) :
    SeamChain P R g I v :=
  ⟨fun hi => (h _ hi _ hi).start,
    fun hi hj => ((seam_arc per _ _).mp (h _ hi _ hj)).through,
    fun hi hj => ((seam_arc per _ _).mp (h _ hi _ hj)).eq⟩

private lemma of_step (per : Function.Periodic g (tx P 0)) (setup : Setup g 0 R)
    (hI : I.OrdConnected) (state : ∀ i ∈ I, v i ∈ seamSet R)
    (step : ∀ i ∈ I, i+1 ∈ I →
      Through g (shell 0 R) 0 (v i) P ∧ pRay g 0 (v i) P = v (i+1)) :
    SeamChain P R g I v := by
  have fw (i j) (hij : i ≤ j) (hi : i ∈ I) (hj : j ∈ I) :
      Arc R g (i * P) (v i) (j * P) (v j) := by
    induction j, hij using Int.leInduction with
    | base => exact Arc.refl setup _ (state _ hi)
    | succ j hij ih =>
      have hj₀ := hI.out hi hj ⟨hij, le_add_of_nonneg_right zero_le_one⟩
      apply (ih hj₀).trans
      rw [seam_arc per, Int.cast_add, Int.cast_one, add_sub_cancel_left, one_mul]
      obtain ⟨h₁, h₂⟩ := step j hj₀ hj
      exact ⟨(state _ hj₀).2, h₁, h₂⟩
  apply chain per
  intro i hi j hj
  rcases le_total i j with hij | hij
  · exact fw i j hij hi hj
  · exact (fw j i hij hj hi).symm

section
variable [EndAPI] (h : SeamChain P R g I v) (hi : i ∈ I)
  (hall : I ∈ s.towards) (hb : ClosedRay P g b)
include h hi hall hb

private lemma ends_iff :
    EndsAt g s b 0 (v i) ↔ Tendsto v s.towards (𝓝 b) := by
  have ha := (eventually_mem_set.mpr hall).mono fun _ hj => arc h hb.per hi hj
  rw [← hb.endsAt_echo i, zero_add, hb.endsAt_seam,
    and_iff_right (ha.mono fun _ hj => hj.lives)]
  exact tendsto_congr' (ha.mono fun _ hj => hj.eq)

private lemma peeled_iff :
    Peeled g s b 0 (v i) ↔ Tendsto v s.towards (𝓝 b) ∧
      ¬ Tendsto (fun j : ℤ => (j : ℝ) * dist (v j) b) s.towards (𝓝 0) := by
  rw [← hb.peeled_echo i, hb.peeled_seam, hb.endsAt_echo, zero_add, ends_iff h hi hall hb]
  refine and_congr Iff.rfl (not_congr (tendsto_congr' ?_))
  filter_upwards [hall] with j hj
  rw [(arc h hb.per hi hj).eq]

end

theorem makeSeamAPI [EndAPI] : SeamAPI where
  isCompact_seamSet R := (isCompact_rad_le R).prod (isCompact_rad_eq 1)
  of_step := of_step
  of_ray per h := chain per fun _ hi _ hj => Arc.of_pair (h _ hi) (h _ hj)
  endsAt_iff h hi _ hall hb := ends_iff h hi hall hb
  peeled_iff h hi _ hall hb := peeled_iff h hi hall hb

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Graf.makeSeamAPI

end

/-! ## Disk and sheet -/

variable {c : Circuit} {P R : ℝ} {g : Met} {h : Sheet}
  {t u : ℝ} {e : Dir}

/-- Endpoint in the past of a disk direction, as viewed from the
past endpoint. -/
lemma of_last [DiskPastAPI] (s : Setup g 0 R)
    (hl : Lives g t e u) (hr : rad (pRay g t e u).1 ≤ R) (hu : t ≤ u) :
    Through g (shell 0 R) t e u := by
  have hf := DiskPastAPI.disk_past s hr hl.p_finish.2 hu
  have hb := hf.p_rev
  rwa [hl.p_back, through_normed] at hb

lemma gap_position (s : h.Setting g P 0 R) {z}
    (hz : h.gap (tx t z) ≤ 0) : rad z < R := by
  rw [Sheet.gap, RadGraph.gap_tx] at hz
  exact (sub_nonpos.mp hz).trans_lt (s.inside _ _).2

lemma gap_of_defect (hz : h.defect t e = 0) : h.gap (tx t e.1) = 0 := by
  rw [← Sheet.defect_fst, hz]
  rfl

lemma metric_periodic (s : h.Setting g P 0 R) : Function.Periodic g (tx P 0) :=
  congrFun s.periodic.metric

lemma echo_sheet (s : h.Periodic g P) (i : ℤ) : h.shift (i * P) = h := by
  simpa only [zsmul_eq_mul] using Sheet.shift_zsmul s.sheet i

lemma echo_defect (s : h.Periodic g P) (i : ℤ) :
    h.defect (t + i * P) e = h.defect t e :=
  congrArg (fun h' => Sheet.defect h' t e) (echo_sheet s i)

lemma echo_gap (s : h.Periodic g P) (i : ℤ) {x} :
    h.gap (tx (t + i * P) x) = h.gap (tx t x) := by
  simpa only [Sheet.defect_fst] using
    congrArg Prod.fst (echo_defect (e := (x, 0)) (t := t) s i)

lemma phase_dist (h : Sheet) (t : ℝ) (e : Dir) :
    dist e (h.phase t (angle e.1)) ≤ ‖h.defect t e‖ := by
  rw [Prod.dist_eq, dist_eq_norm_sub, dist_eq_norm_sub]
  refine max_le ?_ (norm_snd_le (h.defect t e))
  have he : e.1 - (h.phase t (angle e.1)).1 = (h.defect t e).1 • angle e.1 := by
    rw [Sheet.phase_fst, angle_angle]
    change _ = (rad e.1 - h.r t (angle e.1)) • angle e.1
    rw [sub_smul, rad_smul_angle]
  rw [he, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_rad _).trans (rad_angle _).le)).trans
    (norm_fst_le _)

lemma compact_sheet (hv : h.Valid g) (t : ℝ) : IsCompact {e | h.defect t e = 0} := by
  have he : {e | h.defect t e = 0} = h.phase t '' {x | rad x = 1} := by
    ext e
    constructor
    · exact fun he => ⟨_, rad_angle _, ((hv.defect_eq_zero t e).mp he).symm⟩
    · rintro ⟨_, -, rfl⟩; exact hv.defect_phase ..
  rw [he]
  exact (isCompact_rad_eq 1).image_of_continuousOn fun x hx =>
    ((hv.reg.phase t hx).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

lemma limit_sheet (hv : h.Valid g) {ι : Type*} {l : Filter ι} [l.NeBot] {E : ι → Dir}
    (he : Tendsto E l (𝓝 e)) (hd : Tendsto (fun i => h.defect t (E i)) l (𝓝 0)) :
    h.defect t e = 0 := by
  have hf : Tendsto (fun i => h.phase t (angle (E i).1)) l (𝓝 e) :=
    he.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => phase_dist ..)
      (tendsto_zero_iff_norm_tendsto_zero.mp hd))
  exact (compact_sheet hv t).isClosed.mem_of_tendsto hf
    (Eventually.of_forall fun _ => hv.defect_phase ..)

lemma crosses (hv : h.Valid g) {u v : ℝ} (huv : u ≤ v)
    (hu : Lives g t e u) (hv' : Lives g t e v)
    (hn : h.gap (event g t e u) < 0) (hp : 0 < h.gap (event g t e v)) :
    ∃ w ∈ Icc u v, Lives g t e w ∧ h.gap (event g t e w) = 0 := by
  have hl {w} (hw : w ∈ Icc u v) :=
    hu.trans ((hu.changeStart hv').sub (Icc_subset_uIcc hw))
  have hc := isPreconnected_Icc.image (event g t e)
    (fun _ hw => (hl hw).base_deriv.continuousAt.continuousWithinAt)
  by_contra! hbad
  have ho : IsOpen {z | h.gap z < 0} :=
    isOpen_iff_mem_nhds.mpr fun _ => hv.radGraph_reg.eventually_neg (mem_univ _)
  have ho' : IsOpen {z | 0 < h.gap z} :=
    isOpen_iff_mem_nhds.mpr fun _ => hv.radGraph_reg.eventually_pos (mem_univ _)
  obtain ⟨_, _, hn', hp'⟩ := hc _ _ ho ho'
    (by rintro _ ⟨w, hw, rfl⟩; exact lt_or_gt_of_ne (hbad w hw (hl hw)))
    ⟨_, ⟨_, left_mem_Icc.mpr huv, rfl⟩, hn⟩ ⟨_, ⟨_, right_mem_Icc.mpr huv, rfl⟩, hp⟩
  change h.gap _ < 0 at hn'
  exact lt_asymm hn' hp'

/-! ## Anchor list

For statements to be reused at perturbations, we avoid assuming
the full trapping classification.
-/

structure Road (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet) (B : Node → Dir) : Prop where
  setup : GraphSetup P R g h
  bridge : ∀ x ∈ c.nodes, RoundTrip P g (B x)
  distinct : InjOn B c.nodes
  inside : ∀ x ∈ c.nodes, ∀ t, h.gap (event g 0 (B x) t) < 0

variable {B : Node → Dir} {x : Node} {s : End}

lemma road (d : DAG c P R g h B) : Road c P R g h B :=
  ⟨d.setup, d.bridge, d.distinct, d.inside⟩

namespace Road
open SmoothBranching.Extensions

variable (d : Road c P R g h B)
include d

lemma env : h.Setting g P 0 R := d.setup.setting

lemma closedRay (hx : x ∈ c.nodes) : ClosedRay P g (B x) :=
  ⟨d.bridge x hx, d.env.periodic.pos, metric_periodic d.env⟩

lemma gap (hx : x ∈ c.nodes) : h.gap (tx 0 (B x).1) < 0 :=
  event_self g 0 (B x) ▸ d.inside x hx 0

lemma state (hx : x ∈ c.nodes) : B x ∈ seamSet R :=
  ⟨(gap_position d.env (d.gap hx).le).le, (d.bridge x hx).unit⟩

variable [EndAPI]

lemma through (hx : x ∈ c.nodes) (t : ℝ) : Through g (shell 0 R) 0 (B x) t :=
  ⟨(d.closedRay hx).complete t, fun u _ => disk.mpr
    (gap_position d.env (d.inside x hx u).le).le⟩

lemma negative (hx : x ∈ c.nodes) (he : EndsAt g s (B x) t e) :
    ∃ u, signed s t ≤ signed s u ∧ Lives g t e u ∧ h.gap (event g t e u) < 0 := by
  have hc : ContinuousAt (fun b : Dir => tx 0 b.1) (B x) :=
    continuousAt_const.tx continuousAt_fst
  have hg := (he.seam (d.closedRay hx)).eventually (hc.eventually
    (d.env.valid.radGraph_reg.eventually_neg (mem_univ _) (d.gap hx)))
  obtain ⟨i, hi, hil⟩ := (hg.and
    ((tendsto_seams s d.env.periodic.pos).eventually (late s t))).exists
  refine ⟨_, hil, he.lives _ hil, ?_⟩
  change h.gap _ < 0 at hi
  rw [← echo_gap d.env.periodic i, zero_add] at hi
  exact hi

lemma not_defect (hx : x ∈ c.nodes) (he : EndsAt g s (B x) t e)
    (hl : Lives g t e u) : h.defect u (pRay g t e u) ≠ 0 := by
  obtain ⟨_, _, hv, hg⟩ := d.negative hx he
  exact fun hz => hg.ne (Sheet.gap_zero_of_defect (d.env.valid.defect_pRay_of hl hv hz))

lemma not_sheet (hx : x ∈ c.nodes) (he : EndsAt g s (B x) t e) :
    h.defect t (normed e) ≠ 0 := by
  rw [← pRay_self g t]
  exact d.not_defect hx he (he.lives t le_rfl)

lemma within (hx : x ∈ c.nodes) (he : EndsAt g .stable (B x) t e) :
    h.gap (tx t e.1) < 0 := by
  obtain ⟨_, htv, hv, hg⟩ := d.negative hx he
  rw [← event_self g]
  exact d.env.valid.neg_before d.env.facing hv (he.lives t le_rfl) htv hg

lemma whole [DiskPastAPI] (hx : x ∈ c.nodes) (he : EndsAt g .stable (B x) t e)
    (u : ℝ) : Through g (shell 0 R) t e u := by
  rcases le_total u t with hu | hu
  · exact DiskPastAPI.disk_past d.env.setup (gap_position d.env (d.within hx he).le).le
      (he.lives t le_rfl).start.2 hu
  · have hl := he.lives u hu
    exact of_last d.env.setup hl (gap_position d.env (d.within hx (he.along hl)).le).le hu

lemma not_approaches (hx : x ∈ c.nodes) (he : EndsAt g .unstable (B x) t e)
    (ha : h.Approaches g t e) : False := by
  apply (d.gap hx).ne
  apply gap_of_defect
  apply limit_sheet d.env.valid (he.seam (d.closedRay hx))
  exact (ha.defect.comp (tendsto_seams .unstable d.env.periodic.pos)).congr fun i => by
    symm
    rw [← echo_defect d.env.periodic i, zero_add]
    rfl

lemma not_bridge {y} (hx : x ∈ c.nodes) (hy : y ∈ c.nodes) (he : Peeled g s (B x) t e) :
    normed e ≠ pRay g 0 (B y) t := by
  intro eq
  have h' : EndsAt g s (B y) t (normed e) := eq.symm ▸ (d.closedRay hy).end_self s t
  have hb := he.toEndsAt.normalized.unique h' (d.closedRay hx) (d.closedRay hy)
  rw [← hb] at eq
  exact he.differs (d.closedRay hx) eq

end Road

private lemma escapes [EndAPI] [DiskPastAPI] (d : DAG c P R g h B)
    (hx : x ∈ c.nodes) (he : EndsAt g .unstable (B x) t e) (hr : rad e.1 ≤ R) :
    (∃ y ∈ c.nodes, EndsAt g .stable (B y) t e) ∨
    ∃ T ≥ t, Through g (shell 0 R) t e T ∧ rad (ray g t e T).1 = R ∧
      ∃ u < T, let f := fun v => h.gap (tx v (ray g t e v).1)
        Through g (shell 0 R) t e u ∧ f u = 0 ∧ 0 < deriv f u := by
  have ne := (he.lives t le_rfl).start.2
  by_cases hf : ∀ u ≥ t, Through g (shell 0 R) t e u
  · obtain ⟨y, hy, h⟩ := (d.future t (normed e) (rad_normed ne)
      fun u hu => through_normed.mpr (hf u hu)).resolve_left ((road d).not_sheet hx he)
    exact .inl ⟨y, hy, endsAt_normed.mp h⟩
  push Not at hf
  obtain ⟨T, ht, hT, heq, -⟩ := DiskPastAPI.disk_exit d.setting.setup hr ne hf
  have hp : 0 < h.gap (event g t e T) := lt_of_not_ge fun h =>
    (gap_position d.setting h).ne heq
  obtain ⟨v, hv, hl, hn⟩ := (road d).negative hx he
  obtain ⟨u, hu, hlu, hz⟩ := crosses d.setting.valid
    ((neg_le_neg_iff.mp hv).trans ht) hl hT.lives hn hp
  have huT : u < T := hu.2.lt_of_ne (by rintro rfl; exact hp.ne' hz)
  have hd := d.setting.valid.gap_deriv_pos hlu hz (d.setting.facing ..)
    ((road d).not_defect hx he hlu)
  refine .inr ⟨T, ht, hT, heq, u, huT, ?_, hz, hd⟩
  rcases le_total u t with hut | hut
  · exact DiskPastAPI.disk_past d.setting.setup hr ne hut
  · exact hT.sub (mem_uIcc_of_le hut hu.2)

private lemma only_exterior [EndAPI] (d : DAG c P R g h B) :
    h.Only g (shell 0 R ∩ {z | 0 ≤ -(-1:ℝ) * h.gap z}) := by
  intro t e he
  rcases d.future t (normed e) (rad_normed (he t).lives.start.2)
    (fun u _ => through_normed.mpr ((he u).mono inter_subset_left)) with hz | ⟨_, hx, hx'⟩
  · exact hz
  · have hp : 0 ≤ h.gap (tx t e.1) := by
      simpa only [mem_ofPred, neg_neg, one_mul] using (he t).start.2
    exact False.elim (((road d).within hx hx').not_ge hp)

/-! ## Locality through the closed disk -/

lemma disk_unique (hR : 0 < R) : UniqueDiffOn ℝ (shell 0 R) := by
  apply uniqueDiffOn_convex
  · intro x hx y hy a b ha hb hab
    refine ⟨rad_nonneg _, ?_⟩
    rw [sp_add, sp_smul, sp_smul]
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans ?_
    rw [← add_mul, hab, one_mul]
  · have hf : Continuous (fun z : V 4 => rad (sp z)) := continuous_rad.comp continuous_sp
    have h₀ : rad (sp (0 : V 4)) < R := by simpa only [sp_zero, rad_zero] using hR
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (((hf.tendsto 0).eventually
      (ge_mem_nhds h₀)).mono fun _ hz => ⟨rad_nonneg _, hz⟩)⟩

variable {g' : Met}

private lemma field_eq (hR : 0 < R) (he : EqOn g' g (shell 0 R))
    (hz : tx t e.1 ∈ shell 0 R)
    (hg : Regular g (tx t e.1)) (hg' : Regular g' (tx t e.1)) (hp : e.2 ≠ 0) :
    field g' (t, e) = field g (t, e) := by
  have diff {f} (hf : Regular f (tx t e.1)) :
      DifferentiableAt ℝ (fun z => ham (f z) e.2) (tx t e.1) :=
    ((cd_ham hf.sliced hp).comp (tx t e.1) (f := fun z => (f z, e.2))
      (hf.cd.prodMk contDiffAt_const)).differentiableAt (by decide)
  have heq : EqOn (fun z => ham (g' z) e.2) (fun z => ham (g z) e.2) (shell 0 R) :=
    fun _ ha => congrArg (ham · e.2) (he ha)
  have hu := disk_unique hR _ hz
  have hd := fderivWithin_congr (𝕜 := ℝ) heq (heq hz)
  rw [(diff hg).fderivWithin hu, (diff hg').fderivWithin hu] at hd
  refine Prod.ext (congrArg (Bichar.vel · e.2) (he hz)) ?_
  change force g' _ _ = force g _ _
  unfold force grad pd
  rw [hd]

lemma disk_change (hR : 0 < R) (he : EqOn g' g (shell 0 R))
    (hg' : ∀ z ∈ shell 0 R, Regular g' z) (ht : Through g (shell 0 R) t e u) :
    Through g' (shell 0 R) t e u ∧ ray g' t e u = ray g t e u := by
  refine followsThrough ?_ (ray_self ..) ht.mem
  intro v hv
  have hl := ht.lives.sub hv
  have hr := hg' _ (ht.mem _ hv)
  refine ⟨⟨hr, hl.finish.2⟩, ?_⟩
  rw [field_eq hR he (ht.mem _ hv) hl.finish.1 hr hl.finish.2]
  exact hl.deriv.hasDerivWithinAt

private lemma restrict [EndAPI] [DiskPastAPI] {R'}
    (d : DAG c P R g h B)
    (hr : R' ≤ R) (he : EqOn g' g (shell 0 R'))
    (hs : h.Setting g' P 0 R') (hg : ∃ ξ, h.Gentle g' (-1) ξ) :
    DAG c P R' g' h B := by
  have sub : shell 0 R' ⊆ shell 0 R := fun _ hz => ⟨hz.1, hz.2.trans hr⟩
  have tr {t e u} (hu : Through g' (shell 0 R') t e u) :
      Through g (shell 0 R) t e u ∧ pRay g' t e u = pRay g t e u := by
    have hh := disk_change hs.setup.lt he.symm (fun z hz => d.setting.setup.regular z (sub hz)) hu
    exact ⟨hh.1.mono sub, congrArg normed hh.2.symm⟩
  -- Bridges are interior even by the standards of the new disk.
  have br {x} (hx : x ∈ c.nodes) (t) :
      Through g' (shell 0 R') 0 (B x) t ∧ ray g' 0 (B x) t = ray g 0 (B x) t :=
    disk_change hs.setup.lt he hs.setup.regular ⟨(d.closedRay hx).complete t, fun u _ =>
      disk.mpr (gap_position hs (d.inside x hx u).le).le⟩
  have eqn {x} (hx : x ∈ c.nodes) (t) : pRay g' 0 (B x) t = pRay g 0 (B x) t :=
    congrArg normed (br hx t).2
  have inside x (hx : x ∈ c.nodes) (t) : h.gap (tx t (pRay g' 0 (B x) t).1) < 0 := by
    rw [eqn hx]; exact d.inside x hx t
  have road' : Road c P R' g' h B :=
    ⟨⟨hs, hg⟩, fun x hx => ⟨(d.bridge x hx).unit, (br hx P).1.lives,
      (br hx P).2.trans (d.bridge x hx).fixed⟩, d.distinct, inside⟩
  have carry {t e x s} (hx : x ∈ c.nodes)
      (hl : ∀ᶠ u in End.limit s, Through g' (shell 0 R') t e u)
      (ha : EndsAt g s (B x) t e) :=
    rename_end ha (hl.mono fun u hu => ⟨hu.lives, (tr hu).2, eqn hx u⟩)
  refine ⟨hs, hg, road'.bridge, d.distinct, inside, ?_, ?_, ?_⟩
  · intro t e he hl
    rcases d.past t e he (fun u hu => (tr (hl u hu)).1) with ha | ⟨x, hx, ha⟩
    · exact .inl ⟨fun u hu => (hl u hu).lives, ha.defect.congr'
        ((eventually_le_atBot t).mono fun u hu =>
          congrArg (h.defect u) (tr (hl u hu)).2.symm)⟩
    · exact .inr ⟨x, hx, (carry hx ((eventually_le_atBot t).mono hl) ha).1⟩
  · intro t e he hl
    rcases d.future t e he (fun u hu => (tr (hl u hu)).1) with hz | ⟨x, hx, ha⟩
    · exact .inl hz
    · exact .inr ⟨x, hx, (carry hx ((eventually_ge_atTop t).mono hl) ha).1⟩
  · intro t e he x hx y hy ha hb
    have hl := road'.whole hy hb
    have back {x s} (hx : x ∈ c.nodes) (ha : EndsAt g' s (B x) t e) : EndsAt g s (B x) t e :=
      (rename_end ha (Eventually.of_forall fun u =>
        ⟨(tr (hl u)).1.lives, (tr (hl u)).2.symm, (eqn hx u).symm⟩)).1
    have ha' := back hx ha
    have hb' := back hy hb
    rcases d.links t e he x hx y hy ha' hb' with ⟨heq, hx'⟩ | ⟨heq, hx', hy'⟩
    · exact .inl ⟨heq, hx'.trans (eqn hx t).symm⟩
    · exact .inr ⟨heq, (carry hx (Eventually.of_forall hl) ha').2 hx',
        (carry hy (Eventually.of_forall hl) hb').2 hy'⟩

/-! ## Echoes of marks -/

variable {p : Program} {src sink : ℝ → V 3} {w w' : Cord} {i : Terminal} {k : Gate}

def Same (P : ℝ) (g : Met) (p : Program) (n : ℤ) (w w' : Cord) : Prop :=
  ∀ t, p.followsTo g w t →
    p.followsTo g w' (t + n * P) ∧ p.along g w t = p.along g w' (t + n * P)

lemma same (per : Function.Periodic g (tx P 0)) {n : ℤ}
    (ht : p.followsTo g w t) (ht' : p.followsTo g w' (t + n * P))
    (eq : p.along g w t = p.along g w' (t + n * P)) :
    Same P g p n w w' := by
  intro u hu
  have hl := (echo_lives per n).mpr (ht.p_iff.mpr hu)
  unfold Program.along at eq ⊢
  rw [eq] at hl
  have hu' := ht'.p_iff.mp hl
  exact ⟨hu', by rw [← ht.p_comp hu, ← ht'.p_comp hu', echo_pRay per, eq]⟩

lemma periodic_limit {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ → X} (hp : Function.Periodic f P) (hne : P ≠ 0)
    {x : X} (h : Tendsto f s.limit (𝓝 x)) (t : ℝ) : f t = x := by
  obtain ⟨p, hpos, hp⟩ : ∃ p > 0, Function.Periodic f p :=
    (lt_or_gt_of_ne hne).elim (fun h => ⟨_, neg_pos.mpr h, hp.neg⟩) (fun h => ⟨_, h, hp⟩)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (hp.int_mul i t).symm)
    (h.comp (tendsto_sample s hpos t))

/-! ## Consequences of calibration -/

/-- First consequences of calibration: these will apply to a perturbed
configuration before all the isolation conditions are known there. The
target ray lands; hence it stays inside. In particular a logic gate event
is inside; the corresponding input cord thus starts inside, and for
a write gate it starts on the sheet by design. This controls the
input cords before the events. Crossings are automatically unique and
transverse since these are not sheet rays.
-/
structure Etch (c : Circuit) (P R : ℝ) (g : Met) (h : Sheet)
    (src sink : ℝ → V 3) (p : Program) : Prop where
  valid : c.Valid
  dag : DAG c P R g h p.bridge
  poles : TwoPoles P g h src sink
  source : p.source = h.phase 0 (src 0)
  marks : RayMarks c P g p

lemma etch (d : MarkedGeo c P R g h src sink p) : Etch c P R g h src sink p :=
  ⟨d.valid, d.dag, d.poles, d.source, d.marks⟩

abbrev inSock (i : Terminal) : Socket := .arm (.into i)
abbrev outSock (k : Gate) : Socket := .arm (.away k)

lemma in_socket (hi : i ∈ c.terms) : inSock i ∈ c.sockets :=
  c.arm_mem_sockets.mpr (c.into_mem_arms.mpr hi)

lemma out_socket (hk : k ∈ c.emitters) : outSock k ∈ c.sockets :=
  c.arm_mem_sockets.mpr (c.away_mem_arms.mpr hk)

lemma in_cord (hi : i ∈ c.terms) : inCord i ∈ c.cords :=
  c.mem_sockets.mp (in_socket hi)

lemma out_cord (hk : k ∈ c.emitters) : outCord k ∈ c.cords :=
  c.mem_sockets.mp (out_socket hk)

lemma emitter (hi : i ∈ c.terms) (he : i.gate.Emits) : i.gate ∈ c.emitters :=
  c.mem_emitters.mpr ⟨c.mem_terms.mp hi, he⟩

def Lands (c : Circuit) (w : Cord) : Prop :=
  ∃ x ∈ c.sockets, x.side = .stable ∧ x.cord = w

lemma lands_out (hk : k ∈ c.emitters) : Lands c (outCord k) :=
  ⟨_, out_socket hk, rfl, rfl⟩

lemma lands_link {w} (hw : w ∈ c.links) : Lands c (.link w) :=
  ⟨.link w .stable, c.link_mem_sockets.mpr hw, rfl, rfl⟩

lemma cord_split (hw : w ∈ c.cords) : (∃ i ∈ c.terms, w = inCord i) ∨ Lands c w := by
  rcases w with ((_ | _) | _)
  · exact .inl ⟨_, c.into_mem_arms.mp (c.arm_mem_cords.mp hw), rfl⟩
  · exact .inr (lands_out (c.away_mem_arms.mp (c.arm_mem_cords.mp hw)))
  · exact .inr (lands_link (c.link_mem_cords.mp hw))

namespace Etch
variable (d : Etch c P R g h src sink p)
include d

lemma sheet : h.Valid g := d.dag.setting.valid

lemma red (t : ℝ) : Lives g 0 p.source t ∧ pRay g 0 p.source t = h.phase t (src t) := by
  rw [d.source, d.sheet.invariant, d.poles.ns.sourcePole.orbit.step]
  exact ⟨d.sheet.lives .., rfl⟩

lemma unit (hw : w ∈ c.cords) : rad (p.ray w).2 = 1 := d.marks.ray_unit _ hw

lemma self (hw : w ∈ c.cords) : p.along g w (p.time w) = p.ray w :=
  (pRay_self ..).trans (normed_eq (d.unit hw))

lemma peeled (hw : w ∈ c.cords) :
    ∃ x ∈ c.nodes, ∃ s, Peeled g s (p.bridge x) (p.time w) (p.ray w) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ c.sockets, y.cord = w := by
    rcases cord_split hw with ⟨_, hi, rfl⟩ | ⟨y, hy, -, rfl⟩
    · exact ⟨_, in_socket hi, rfl⟩
    · exact ⟨_, hy, rfl⟩
  exact ⟨_, d.valid.socket_bridge hy, _, d.marks.socket y hy⟩

lemma lives (hw : w ∈ c.cords) : p.followsTo g w (p.time w) := by
  obtain ⟨_, -, _, hp⟩ := d.peeled hw
  exact hp.lives _ le_rfl

lemma coincides (hi : i ∈ c.terms) (he : i.gate.Emits) :
    (p.ray (inCord i)).1 = (p.ray (outCord i.gate)).1 := by
  have hg := d.marks.gate _ (c.into_mem_arms.mpr hi) _
    (c.away_mem_arms.mpr (emitter hi he)) rfl
  simpa only [Program.event, sp_tx] using congrArg sp hg

lemma write (hi : i ∈ c.terms) (he : i.gate.kind = .write) :
    p.OnSheet g h (inCord i) (p.gateTime i.gate) := by
  refine ⟨d.lives (in_cord hi), ?_⟩
  have hs : p.along g (inCord i) (p.gateTime i.gate) = _ := d.self (in_cord hi)
  rw [hs, d.marks.write i hi he, (d.red _).2]
  exact d.sheet.gap_pt ..

variable [EndAPI]

lemma defect (hw : w ∈ c.cords) (ht : p.followsTo g w t) :
    h.defect t (p.along g w t) ≠ 0 := by
  obtain ⟨_, hx, _, hp⟩ := d.peeled hw
  exact (road d.dag).not_defect hx hp.toEndsAt ht

lemma not_bridge (hw : w ∈ c.cords) (ht : p.followsTo g w t) (hx : x ∈ c.nodes) :
    p.along g w t ≠ pRay g 0 (p.bridge x) t := by
  obtain ⟨_, hy, _, hp⟩ := d.peeled hw
  have hne := (road d.dag).not_bridge hy hx (hp.along ht)
  rw [normed_eq ht.rad_pRay] at hne
  exact hne

lemma no_echo (hw : w ∈ c.cords) {n : ℤ} (h : Same P g p n w w) : n = 0 := by
  by_contra hn
  obtain ⟨x, hx, s, hp⟩ := d.peeled hw
  obtain ⟨hl, he⟩ := h _ (d.lives hw)
  have hloop : Loop (n * P) g (p.time w) (p.ray w) :=
    ⟨mul_ne_zero (by exact_mod_cast hn) d.dag.pos.ne', echo_tx d.dag.per n, hl,
      he.symm.trans (d.self hw)⟩
  have hb := d.dag.closedRay hx
  have hper : Function.Periodic
      (fun t => dist (pRay g (p.time w) (p.ray w) t) (pRay g 0 (p.bridge x) t)) (n * P) := by
    intro t
    dsimp only
    rw [hloop.periodic, hb.periodic_pRay.int_mul n]
  have heq := periodic_limit hper hloop.ne hp.tends (p.time w)
  exact hp.differs hb ((pRay_self ..).symm.trans (dist_eq_zero.mp heq))

lemma after (hw : w ∈ c.cords) (ht : p.OnSheet g h w t)
    (hu : p.followsTo g w u) (hlt : t < u) : 0 < h.gap (tx u (p.along g w u).1) :=
  d.sheet.gap_after d.dag.setting.facing ht.lives hu hlt ht.gap.ge (d.defect hw ht.lives)

lemma unique_sheet (hw : w ∈ c.cords) (ht : p.OnSheet g h w t) (hu : p.OnSheet g h w u) :
    t = u := by
  rcases lt_trichotomy t u with hlt | he | hlt
  · exact ((d.after hw ht hu.lives hlt).ne' hu.gap).elim
  · exact he
  · exact ((d.after hw hu ht.lives hlt).ne' ht.gap).elim

lemma crossing_eq (hi : i ∈ c.terms) (ht : p.OnSheet g h (inCord i) t) :
    p.crossTime g h i = t :=
  d.unique_sheet (in_cord hi) (Classical.epsilon_spec ⟨t, ht⟩) ht

variable [DiskPastAPI]

lemma lands (hw : Lands c w) (t : ℝ) :
    Through g (shell 0 R) (p.time w) (p.ray w) t ∧ h.gap (tx t (p.along g w t).1) < 0 := by
  obtain ⟨x, hx, hs, rfl⟩ := hw
  have hb := d.valid.socket_bridge hx
  have he := (d.marks.socket x hx).toEndsAt
  rw [hs] at he
  have ht := (road d.dag).whole hb he t
  exact ⟨ht, (road d.dag).within hb (he.along ht.lives)⟩

lemma logic (hi : i ∈ c.terms) (he : i.gate.Emits) :
    h.gap (tx (p.gateTime i.gate) (p.along g (inCord i) (p.gateTime i.gate)).1) < 0 := by
  have hk := emitter hi he
  have hf := (d.lands (lands_out hk) (p.time (outCord i.gate))).2
  rw [d.self (out_cord hk)] at hf
  have hs : p.along g (inCord i) (p.gateTime i.gate) = _ := d.self (in_cord hi)
  rw [hs, d.coincides hi he]
  exact hf

lemma launch (hi : i ∈ c.terms) :
    h.gap (tx (p.gateTime i.gate) (p.along g (inCord i) (p.gateTime i.gate)).1) ≤ 0 :=
  if he : i.gate.kind = .write then (d.write hi he).gap.le else (d.logic hi he).le

lemma before (hi : i ∈ c.terms) (ht : p.followsTo g (inCord i) t)
    (ht' : p.gateTime i.gate ≤ t) (hg : h.gap (tx t (p.along g (inCord i) t).1) ≤ 0)
    (hu : u ≤ t) :
    Through g (shell 0 R) (p.gateTime i.gate) (p.ray (inCord i)) u ∧
      (u < t → h.gap (tx u (p.along g (inCord i) u).1) < 0) := by
  have ha := of_last d.dag.setting.setup ht (gap_position d.dag.setting hg).le ht'
  have hb : Through g (shell 0 R) (p.time (inCord i)) (p.ray (inCord i)) u :=
    ha.p_iff.mp (DiskPastAPI.disk_past d.dag.setting.setup
      (e := p.along g (inCord i) t) (disk.mp ha.finish) ht.p_finish.2 hu)
  exact ⟨hb, fun hut => d.sheet.gap_before d.dag.setting.facing ht hb.lives hut hg
    (d.defect (in_cord hi) ht)⟩

lemma input_socket (hi : i ∈ c.terms) : p.SocketPath g h R (inSock i) := by
  have hu : p.followsTo g (inCord i) (p.gateTime i.gate) := d.lives (in_cord hi)
  have hp (t : ℝ) := d.before (u := t) hi hu le_rfl (d.launch hi)
  refine ⟨fun ht => (hp _ (neg_le_neg_iff.mp ht)).1, ?_, ?_⟩
  · intro t ht
    have ht' : t ≤ p.gateTime i.gate := neg_le_neg_iff.mp ht
    rcases ht'.lt_or_eq with hlt | rfl
    · exact ((hp t ht').2 hlt).le
    · exact d.launch hi
  · intro t ht hg
    have ht' : t ≤ p.gateTime i.gate := neg_le_neg_iff.mp ht
    rcases ht'.lt_or_eq with hlt | rfl
    · exact (((hp t ht').2 hlt).ne hg).elim
    · exact ⟨rfl, i, rfl, by_contra fun he => (d.logic hi he).ne hg⟩

lemma socket {x : Socket} (hx : x ∈ c.sockets) : p.SocketPath g h R x := by
  have other {x : Socket} (hw : Lands c x.cord) : p.SocketPath g h R x :=
    ⟨fun _ => (d.lands hw _).1, fun _ => (d.lands hw _).2.le,
      fun _ he => ((d.lands hw _).2.ne he).elim⟩
  rcases x with ((_ | _) | _)
  · exact d.input_socket (c.into_mem_arms.mp (c.arm_mem_sockets.mp hx))
  · exact other (lands_out (c.away_mem_arms.mp (c.arm_mem_sockets.mp hx)))
  · exact other (lands_link (c.link_mem_sockets.mp hx))

lemma input (hi : i ∈ c.terms) (ht : p.OnSheet g h (inCord i) t)
    (ha : i.gate.Emits → (p.along g (inCord i) t).1 ≠ (h.phase t (src t)).1) :
    p.InputPath g h src R i := by
  obtain rfl := (d.crossing_eq hi ht).symm
  have hw := in_cord hi
  have hle : p.gateTime i.gate ≤ p.crossTime g h i :=
    le_of_not_gt fun hlt => (d.launch hi).not_gt (d.after hw ht (d.lives hw) hlt)
  have hne := d.defect hw ht.lives
  exact {
    le := hle
    logic := fun he => hle.lt_of_ne fun heq => (d.logic hi he).ne (by rw [heq]; exact ht.gap)
    write := fun he => d.crossing_eq hi (d.write hi he)
    through := fun hu => (d.before hi ht.lives hle ht.gap.le hu).1
    onSheet := ⟨fun hu => d.unique_sheet hw hu ht, fun hu => hu.symm ▸ ht⟩
    gap_before := fun hu => (d.before hi ht.lives hle ht.gap.le hu.le).2 hu
    gap_after := d.after hw ht
    transverse := d.sheet.gap_deriv_pos ht.lives ht.gap (d.dag.setting.facing ..) hne
    avoids := by
      intro u he hu hpos
      have hc : p.OnSheet g h (inCord i) u := ⟨hu, by rw [hpos]; exact d.sheet.gap_pt ..⟩
      obtain rfl := d.unique_sheet hw hc ht
      exact ha he hpos }

end Etch

private lemma cord [EndAPI] (d : MarkedGeo c P R g h src sink p)
    (hw : w ∈ c.cords) : p.CordPath c P g h w := by
  have f := etch d
  refine ⟨f.unit hw, f.self hw, f.lives hw, ?_, f.defect hw, fun hx ht => f.not_bridge hw ht hx⟩
  intro _ w' n hw' ht ht' he
  have hs := same d.dag.per ht ht' he
  obtain ⟨hl, heq⟩ := hs _ (f.lives hw)
  have hew := d.distinct w' hw' w hw n hl (heq.symm.trans (f.self hw))
  subst w'
  exact ⟨rfl, f.no_echo hw hs⟩

/-! ## Repetition -/

private lemma rep [EndAPI] (d : DAG c P R g h B) {m : ℕ} (hm : 0 < m) :
    DAG c (m * P) R g h B :=
  { d with
    setting := { d.setting with
      periodic := by simpa only [nsmul_eq_mul] using d.setting.periodic.nsmul hm }
    bridge := fun x hx =>
      let hc := d.closedRay hx
      ⟨hc.unit, hc.complete _, by
        simpa only [zero_add, ray_self] using hc.periodic_ray.nat_mul m 0⟩ }

private lemma repMarks [EndAPI] (d : MarkedGeo c P R g h src sink p) {m : ℕ}
    (hm : 0 < m) : MarkedGeo c (m * P) R g h src sink p := by
  have d' := rep d.dag hm
  have hp := d.poles.periodic_src.nat_mul m
  have hmark : RayMarks c (m * P) g p :=
    { d.marks with
      trip := d'.bridge
      red_lives := ((etch d).red _).1
      red_fixed := by
        rw [← zero_add (↑m * P), ((etch d).red _).2, hp,
          d'.setting.periodic.phase_period, ← d.source] }
  have eq (n : ℤ) : n * (m * P) = ((n * m : ℤ) : ℝ) * P := by
    rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
  exact { d with
    dag := d'
    poles := ⟨d.poles.ns, hp, d.poles.periodic_sink.nat_mul m⟩
    marks := hmark
    distinct_crossing := by
      intro _ hi _ hj n t
      rw [eq]
      exact d.distinct_crossing _ hi _ hj _ t
    distinct := by
      intro _ hw _ hw' n
      rw [eq]
      exact d.distinct _ hw _ hw' _
    isolated_gate := by
      intro _ hi _ hk n t
      rw [eq]
      intro hl hl' he
      obtain ⟨hg, ht, hn⟩ := d.isolated_gate _ hi _ hk _ _ hl hl' he
      exact ⟨hg, ht, (mul_eq_zero.mp hn).resolve_right (Int.natCast_pos.mpr hm).ne'⟩ }

theorem makeDAGAPI [EndAPI] [DiskPastAPI] : DAGAPI where
  within d := (road d).within
  whole d := (road d).whole
  not_approaches d := (road d).not_approaches
  not_sheet d := (road d).not_sheet
  escapes := escapes
  only_exterior := only_exterior
  restrict := restrict
  rep d _ hm := rep d hm
  repMarks d _ hm := repMarks d hm
  red_all d := (etch d).red
  cord := cord
  socket d := (etch d).socket
  behavior d hi := by
    obtain ⟨_, ht, ha⟩ := d.input _ hi
    exact (etch d).input hi ht ha

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Hb.Graf.makeDAGAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf
