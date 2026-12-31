module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.GridProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Seam recurrence and whole-line solutions

Matching the phase across each period seam suffices for a genuine
solution, including when there is lag on a compatible grid.
Also solve forced twisted systems when the past spectral space
is zero.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I] {x : Return I} {r s : ℝ}

section

open Stabilization.Branching.Ha.GridProof

/-! ## Matching -/

section

variable (x)

abbrev Inputs (I : Type) := (ℤ → StateV I) × FieldV I

def piece (i : ℤ) : Inputs I →ₗ[ℝ] FieldV I :=
  x.m.solve x.c (edge x.P i) (edge x.P (i+1)) ∘ₗ
    (LinearMap.proj i).prodMap LinearMap.id

def join : Inputs I →ₗ[ℝ] FieldV I where
  toFun vf := sew x.P (fun i => piece x i vf)
  map_add' vf wg := funext fun t =>
    congrFun ((piece x _).map_add vf wg) t
  map_smul' a vf := funext fun t =>
    congrFun ((piece x _).map_smul a vf) t

variable {x}

theorem wave_local (hp : 0 < x.P) {u : FieldV I}
    (hu : u.Class 2 univ) {w : ℤ → FieldV I}
    (hw : ∀ i, (Wave s (slit x.P i)).mem (w i))
    (he : ∀ i, EqOn u.pair (w i).pair (slit x.P i))
    {a b : ℝ} (hab : a < b) :
    (Wave s (Icc a b)).mem u := by
  choose C hC using hw
  let p := slabNo x.P a
  let q := slabNo x.P b + 1
  have hp' : edge x.P p ≤ a := (under hp a).1
  have hq : b ≤ edge x.P q := (under hp b).2
  have hpq : p < q := (edges hp).lt_iff_lt.mp ((hp'.trans_lt hab).trans_le hq)
  obtain ⟨M, hm⟩ := ((finite_Ico p q).image C).bddAbove
  refine ⟨max M 0, le_max_right ..,
    (hu.of_le (by decide)).mono (subset_univ _), fun t ht => ?_⟩
  obtain ⟨i, hi, hit⟩ := cover hp hpq ⟨hp'.trans ht.1, ht.2.trans hq⟩
  rw [he i hit]
  exact Phase.gauge_valid.mono ((hC i).pair t hit)
    ((hm (mem_image_of_mem C hi)).trans (le_max_left ..))

end

variable [LabelAPI] [RunAPI]

theorem matching (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1)
    {v : ℤ → StateV I} {f : FieldV I} (hf : x.Force s f)
    (hv : ∀ i, (x.X s).mem (v i))
    (e : ∀ i, x.A (v i) + x.kick (advance (i*x.P) f) = v (i+1)) :
    x.Global s f (join x (v, f)) ∧ x.path (join x (v, f)) = v := by
  let w i := piece x i (v, f)
  have hw i : x.m.Sol x.c s (slit x.P i) f (w i) ∧ (w i).pair (edge x.P i) = v i :=
    (h.can hi).solve (apart h.pos i) (h.est.period.aligned.int_mul i) lo
      (show (x.c.state s (i*x.P)).mem (v i) from h.state_i s i ▸ hv i)
      (hf _ _ (apart h.pos i))
  have hm i : (w i).pair (edge x.P (i+1)) = (w (i+1)).pair (edge x.P (i+1)) := by
    have maps : MapsTo (· + edge x.P i) x.slab (slit x.P i) := by
      rw [slit, edge_next, add_comm (edge ..)]
      exact fun _ ht => ⟨le_add_of_nonneg_left ht.1, add_le_add_left ht.2 _⟩
    have hp : x.m.Periodic (edge x.P i) := h.est.period.int_mul i
    have hstep := h.step lo ((hw i).1.advance_period h.ready hp
      (h.periodic.int_mul i) maps (Delay.window_Icc Machine.aligned_zero))
    rw [pair_advance, pair_advance, zero_add, (hw i).2] at hstep
    rw [(hw _).2, edge_next, add_comm]
    exact hstep.trans (e i)
  obtain ⟨hu, hfit, he, hp⟩ := stitch_local h.ready h.pos h.est.period.aligned
    (hf.of_le lo) (fun i => (hw i).1.of_le lo) hm
  refine ⟨fun a b hab => ?_, funext fun i => (hp i (left h.pos i)).trans (hw i).2⟩
  exact ⟨wave_local h.pos hu (fun i => (hw i).1.wave) hp hab,
    hfit.mono (subset_univ _), hu.mono (subset_univ _), fun t _ => he t (mem_univ _)⟩

theorem match_next (h : x.Base r) (lo : 20 ≤ s) {u u' f f' : FieldV I}
    (hu : x.Global s f u) (hu' : x.Global s f' u')
    (hf : advance x.P f = f')
    (hp : ∀ i, x.path u (i+1) = x.path u' i) :
    advance x.P u = u' := by
  have hg := hu.shift h 1
  rw [Int.cast_one, one_mul, hf] at hg
  refine hg.ext_path h lo hu' (funext fun i => ?_)
  rw [← hp, path, path, pair_advance, Int.cast_add, Int.cast_one, add_mul, one_mul]

theorem glue_twist (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1)
    {Z : Type} [AddCommGroup Z] [Module ℝ Z] {S : Z ≃ₗ[ℝ] Z}
    {f : Z →ₗ[ℝ] FieldV I} {v : Z →ₗ[ℝ] StateV I}
    (hf : ∀ z, x.Force s (f z)) (ht : x.twists S f)
    (hv : ∀ z, (x.X s).mem (v z)) (he : ∀ z, x.A (v z) + x.kick (f z) = v (S z)) :
    ∃ u : Z →ₗ[ℝ] FieldV I, x.twists S u ∧
      ∀ z, x.Global s (f z) (u z) ∧ (u z).pair 0 = v z := by
  let w := LinearMap.pi (fun i : ℤ => v.comp (S ^ i).toLinearMap)
  let u := (join x).comp (w.prod f)
  have hw z i : w z i = v ((S ^ i) z) := rfl
  have hu z : x.Global s (f z) (u z) ∧ x.path (u z) = w z :=
    matching h lo hi (hf z) (v := w z) (fun _ => hv _) fun i => by
      rw [hw, hw, ht.shift_i, he, add_comm i, zpow_add, zpow_one]; rfl
  refine ⟨u, fun z t => congrFun (match_next h lo (hu z).1 (hu (S z)).1
    (ht.shift z) (fun i => ?_)) t, fun z => ⟨(hu z).1, ?_⟩⟩
  · rw [(hu z).2, (hu (S z)).2, hw, hw, zpow_add, zpow_one]; rfl
  · rw [← path_zero x, (hu z).2, hw, zpow_zero]; rfl

omit [LabelAPI] [RunAPI] in
theorem periodic_sol {f u : FieldV I} (hp : 0 < x.P)
    (hu : x.Global s f u) (ht : Function.Periodic u x.P) :
    x.m.Sol x.c s univ f u := by
  obtain ⟨C, hC⟩ := (hu.slab hp).wave
  have hw : Wave s univ u C := by
    refine ⟨hC.nonneg, hu.smooth.of_le (by decide), fun t _ => ?_⟩
    obtain ⟨i, hi⟩ := (existsUnique_sub_zsmul_mem_Ico hp t 0).exists
    rw [zero_add, zsmul_eq_mul] at hi
    have ha : advance (i*x.P) u = u := funext (ht.int_mul i)
    have he := pair_advance (i*x.P) u (t - i*x.P)
    rw [ha, sub_add_cancel] at he
    rw [← he]
    exact hC.pair _ (Ico_subset_Icc_self hi)
  exact ⟨⟨_, hw⟩,
    fun t _ => (hu _ _ (lt_add_one t)).fits t (left_mem_Icc.mpr (lt_add_one t).le),
    hu.smooth,
    fun t _ => (hu _ _ (lt_add_one t)).eqn t (left_mem_Icc.mpr (lt_add_one t).le)⟩

theorem glue_periodic (h : x.Base r) (lo : 20 ≤ s) (hi : s ≤ r+1)
    {f : FieldV I} {v} (hf : (x.c.force s univ).mem f) (ht : Function.Periodic f x.P)
    (hv : (x.X s).mem v) (he : x.A v + x.kick f = v) :
    ∃ u : FieldV I, Function.Periodic u x.P ∧ x.m.Sol x.c s univ f u ∧ u.pair 0 = v := by
  let u := join x ((fun _ => v), f)
  obtain ⟨hu, hp⟩ : x.Global s f u ∧ x.path u = (fun _ => v) :=
    matching h lo hi (fun _ _ _ => Shop.force_mem_mono hf (subset_univ _)) (fun _ => hv)
      fun i => by rw [show advance _ f = f from funext (ht.int_mul i), he]
  have hu' : Function.Periodic u x.P :=
    congrFun (match_next h lo hu hu (funext ht) (by rw [hp]; exact fun _ => rfl))
  exact ⟨u, hu', periodic_sol h.pos hu hu', by rw [← path_zero x, hp]⟩

/-! ## Global past trajectories -/

theorem past_iff (h : x.Base r) {v} : v ∈ x.past ↔
    ∃ u : FieldV I, x.Global 32 0 u ∧ u.pair 0 = v ∧
      (Green.past (x.X 32) x.rate).mem (x.path u) := by
  have lo : (20 : ℝ) ≤ 32 := by norm_num
  rw [past, Green.mem_past Shop.state_valid]
  constructor
  · rintro ⟨w, hw, he, rfl⟩
    have hr := Green.homogeneous_iff.mp he
    have hm i : (x.X 32).mem (w i) := by
      induction i using Int.inductionOn' with
      | b => exact 0
      | zero => exact ⟨_, hw.choose_spec.2 _ self_mem_Iic⟩
      | succ i _ hi => rw [hr]; exact h.A_mem lo h.high hi
      | pred i hi _ => exact ⟨_, hw.choose_spec.2 _ (sub_nonpos.mpr (hi.trans zero_le_one))⟩
    obtain ⟨hu, hp⟩ := matching h lo h.high Force.zero hm fun i => by
      rw [hr, show advance _ (0 : FieldV I) = 0 from rfl, map_zero, add_zero]
    exact ⟨_, hu, by rw [← path_zero x, hp], hp.symm ▸ hw⟩
  · rintro ⟨u, hu, rfl, hp⟩
    exact ⟨_, hp, hu.defect h lo, path_zero _ _⟩

public theorem glue (h : x.Base r) : x.Glue r where
  step _ := h.step le_rfl
  twisted := glue_twist h
  periodic := glue_periodic h
  past_iff := past_iff h
  path_iff := by
    have lo : (20 : ℝ) ≤ 32 := by norm_num
    constructor
    · intro hn
      obtain ⟨v, hv, hs, ne⟩ : ∃ v ∈ x.past, v ∈ x.stable ∧ v ≠ 0 :=
        Classical.byContradiction fun e =>
          hn (Submodule.disjoint_def.mpr fun v hv hs =>
            Classical.byContradiction fun ne => e ⟨v, hv, hs, ne⟩)
      obtain ⟨u, hu, rfl, hp⟩ := (past_iff h).mp hv
      exact ⟨u, hu, ne, (Green.full_stable Shop.state_valid hp (hu.defect h lo)).mpr
        (by rw [path_zero]; exact hs)⟩
    · rintro ⟨u, hu, ne, hp⟩ hg
      apply ne
      rw [← path_zero x, (Green.gap_iff Shop.state_valid).mp hg _ hp (hu.defect h lo)]
      rfl

/-! ## Depleted systems

To solve the twisted seam recurrence take the full Green solver
with the kick history truncated after index zero. Shifting the
truncation by one gives an impulse; its Green response at zero
equals the kick itself because the projection vanishes.
-/

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {S : Z ≃ₗ[ℝ] Z} {α : ℝ}

open SmoothBranching.Green in
omit [LabelAPI] [RunAPI] in
theorem seam
    {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {A : Module.End ℝ E} {M : ℝ}
    (hp : p.Valid) (g : Green.Split p p A r M) (hz : Past p A r = ⊥)
    (ha : r ≤ α) (hS : Grows S α) (K : Z →ₗ[ℝ] E) (hk : ∀ z, p.mem (K z)) :
    ∃ v : Z →ₗ[ℝ] E, (∀ z, p.mem (v z)) ∧ ∀ z, A (v z) + K z = v (S z) := by
  let f : Z →ₗ[ℝ] (ℤ → E) := LinearMap.pi fun i =>
    if i ≤ 0 then K.comp ((S ^ i).toLinearMap.comp S.symm.toLinearMap) else 0
  have neg z i (hi : i ≤ 0) : f z i = K ((S ^ i) (S.symm z)) := by
    simp only [f, LinearMap.pi_apply, ite_eq_left hi]; rfl
  have pos z i (hi : ¬i ≤ 0) : f z i = 0 := by
    simp only [f, LinearMap.pi_apply, ite_eq_right hi]; rfl

  have hf z : (full p r).mem (f z) := by
    obtain ⟨C, hc⟩ := hS.orbit hp K hk (S.symm z)
    have hb := past_mono hp ha hc
    refine ⟨C, hb.1, fun i _ => ?_⟩
    by_cases h : i ≤ 0
    · rw [neg z i h]; exact hb.2 i h
    · rw [pos z i h]; exact hp.zero_of_nonneg (mul_nonneg hb.1 (w_nn ..))
  let u := (green p A r).comp f
  have hu z : (full p r).mem (u z) := ⟨_, g.green_bound.2 (hf z).choose_spec⟩
  have he z : defect A (u z) = f z := g.green_solves (hf z)
  refine ⟨(LinearMap.proj 0).comp u, fun z => ⟨_, full_at (hu z).choose_spec 0⟩, fun z => ?_⟩
  let w := u (S z) - Green.advance 1 (u z)
  have hw : (full p r).mem w :=
    (full_valid hp r).sub_mem (hu _)
      ⟨_, window_advance (hu z).choose_spec _ (fun _ _ => trivial)⟩
  have hed : defect A w = impulse (K z) := by
    unfold w
    rw [map_sub, defect_advance, he, he]
    funext i
    rw [Pi.sub_apply, Green.advance_apply, impulse_eq]
    rcases lt_trichotomy i 0 with hi|rfl|hi
    · rw [neg _ _ hi.le, neg _ _ (by omega), S.symm_apply_apply,
        zpow_add, zpow_one, LinearEquiv.mul_apply, S.apply_symm_apply, sub_self, ite_eq_right hi.ne]
    · rw [neg _ _ le_rfl, S.symm_apply_apply, zpow_zero, pos _ _ (by decide),
        sub_zero, ite_eq_left rfl]; rfl
    · rw [pos _ _ hi.not_ge, pos _ _ (by omega), ite_eq_right hi.ne', sub_self]
  have proj0 : Green.proj p A r (K z) = 0 :=
    show Green.proj p A r (K z) ∈ (⊥ : Submodule ℝ E) from hz ▸ g.projects.mem _
  have eq := g.projects.impulse_eq hp hw hed (hk z)
  have he1 : u z (0+1) = A (u z 0) := by
    rw [← sub_eq_zero, ← defect_succ, he, pos _ _ (by decide)]
  unfold w at eq
  rw [proj0, Pi.sub_apply, Green.advance_apply, he1] at eq
  change A (u z 0) + K z = u (S z) 0
  rw [sub_eq_zero.mp eq.symm, add_sub_cancel]

public theorem twisted (h : x.Base r) (g : x.Split r) (hz : x.past = ⊥)
    (lo : 32 ≤ s) (hi : s ≤ r+1)
    (ha : x.rate ≤ α) (hS : Grows S α)
    {f : Z →ₗ[ℝ] FieldV I} (hf : ∀ z, x.Force s (f z)) (ht : x.twists S f) :
    ∃ u : Z →ₗ[ℝ] FieldV I, x.twists S u ∧ ∀ z, x.Global s (f z) (u z) := by
  have low : 20 ≤ s := le_trans (by norm_num) lo
  obtain ⟨M, gs⟩ := g.split_high lo hi
  obtain ⟨v, hv, he⟩ := seam Shop.state_valid gs ((g.past_high lo hi).trans hz) ha hS
    (x.kick.comp f) (fun z => h.kick_mem low hi ((hf z).slab h.pos))
  obtain ⟨u, hu, j⟩ := glue_twist h low hi hf ht hv he
  exact ⟨u, hu, fun z => (j z).1⟩

end

/-!
## Modes and period multiples

First construct a frame and all-time wave modes over the spectral
space. Then check the whole package on repeating the period (the
rate per step scales with it). This comparison does not use
microlocal estimates over the longer period.
-/

variable {M : ℝ} {n : ℕ} {R : StateV I →ₗ[ℝ] V n}

theorem stable_mem {v} (hv : v ∈ Green.Stable (x.X s) x.A x.rate) : (x.X s).mem v := by
  obtain ⟨_, b⟩ := (Green.mem_stable Shop.state_valid).mp hv
  have b0 := b 0; rw [pow_zero] at b0
  exact ⟨_, b0⟩

/-! ## Coordinates -/

public theorem reads_of
    (hs : (x.X 32).Separated)
    (g : Green.Split (x.X 32) (x.X 32) x.A x.rate M)
    {f : Green.Frame (StateV I) n} (hf : Green.Frames (x.X 32) x.A x.rate f) :
    x.Reads f.get ∧ x.emb f.get = f.emb := by
  obtain ⟨K, hk⟩ := Shop.state_valid.finite_lower hs f.emb hf.injective
  have hm a : f.emb a ∈ x.past := hf.range_emb.le ⟨a, rfl⟩
  have h : x.Reads f.get := by
    refine ⟨⟨_, mul_nonneg hk.pos.le g.nonneg, fun v D hv => ?_⟩, ?_⟩
    · rw [mul_assoc]
      exact hk.bound (by rw [g.impulse_frame hf ⟨_, hv⟩]; exact g.proj_bound.2 hv)
    · refine ⟨mapsTo_univ .., fun u hu v hv e => ?_, fun a _ => ⟨_, hm a, hf.left a⟩⟩
      rw [← hf.emb_get hu, e, hf.emb_get hv]
  refine ⟨h, LinearMap.ext fun a => ?_⟩
  rw [← h.emb_read (hm a), hf.left]

section

variable (g : x.Split r) (hR : x.Reads R)
include g hR

public theorem emb_bound (lo : 32 ≤ s) (hi : s ≤ r+1) :
    (Gauge.ofNorm.op (x.X s)).mem (x.emb R) :=
  Shop.state_valid.finite_upper _ fun a =>
    Green.past_mem Shop.state_valid ((g.past_high lo hi).ge (hR.emb_mem a))

theorem facts_bound (hi : 32 ≤ r+1) : ∃ C, x.FrameBound (r+1) R C := by
  obtain ⟨K, hk⟩ := emb_bound g hR hi le_rfl
  obtain ⟨M, hm⟩ := g.split
  obtain ⟨C, hc⟩ := hR.bound
  have hb := Gauge.op_comp hc hm.proj_bound
  exact ⟨max K (C*M),
    (Gauge.ofNorm_valid.op Shop.state_valid).mono hk (le_max_left ..),
    (Shop.state_valid.op Gauge.ofNorm_valid).mono hb
      (le_max_right ..)⟩

omit g in
theorem range : (x.emb R).range = x.past :=
  le_antisymm (by rintro _ ⟨a, rfl⟩; exact hR.emb_mem a)
    (fun _ hv => ⟨_, hR.emb_read hv⟩)

theorem auto_eq : ∀ a, x.auto R a = x.action R a := by
  have inj := Function.LeftInverse.injective hR.read_emb
  obtain ⟨_, hm⟩ := g.split
  obtain ⟨f, hf, e⟩ := hm.frame_of _ inj (range hR)
  exact auto_of_exists ⟨f.action, fun a => by
    change _ = R (x.A (x.emb R a))
    rw [← e, ← hf.action, e, hR.read_emb]⟩

theorem frame_action (a) : x.emb R (x.auto R a) = x.A (x.emb R a) := by
  rw [auto_eq g hR]
  obtain ⟨_, hm⟩ := g.split
  exact hR.emb_read (hm.bij.mapsTo (hR.emb_mem a))

theorem frames (lo : 32 ≤ s) (hi : s ≤ r+1) :
    Green.Frames (x.X s) x.A x.rate (x.frame R) := by
  obtain ⟨_, hm⟩ := g.split
  obtain ⟨_, hs⟩ := g.split_high lo hi
  refine ⟨fun a => ?_, (range hR).trans (g.past_high lo hi).symm, frame_action g hR,
    fun v hv => ?_⟩
  · change R (Green.proj _ _ _ (x.emb R a)) = a
    rw [hm.projects.fixes (hR.emb_mem a), hR.read_emb]
  · change R (x.proj v) = 0
    rw [← g.proj_high lo hi (stable_mem hv), hs.projects.kill hv, map_zero]

theorem grows (hi : 32 ≤ r+1) : Grows (x.auto R) x.rate := by
  obtain ⟨M, hm⟩ := g.split
  obtain ⟨C, hc⟩ := emb_bound g hR le_rfl hi
  obtain ⟨K, hk⟩ := hR.bound
  refine ⟨K * (M * C), fun i hi a => ?_⟩
  obtain ⟨w, hw, he, he0⟩ := (Green.mem_past Shop.state_valid).mp (hR.emb_mem a)
  have hp i (hi : i ≤ 0) : w i ∈ x.past := by
    refine (Green.mem_past Shop.state_valid).mpr ⟨Green.advance i w, ?_, ?_, ?_⟩
    · exact ⟨_, Green.window_advance hw.choose_spec i (fun _ hj => add_nonpos hj hi)⟩
    · rw [Green.defect_advance, he, map_zero]
    · rw [Green.advance_apply, zero_add]
  have eq : (x.auto R ^ i) a = R (w i) := by
    induction i, hi using Int.leInductionDown with
    | base => rw [he0, hR.read_emb, zpow_zero]; rfl
    | pred j hj ih =>
      apply (x.auto R).injective
      have pow : x.auto R * x.auto R ^ (j-1) = x.auto R ^ j := by
        simpa only [zpow_one, add_sub_cancel] using (zpow_add (x.auto R) 1 (j-1)).symm
      rw [← LinearEquiv.mul_apply, pow, ih, auto_eq g hR]
      change _ = R (x.A (x.emb R (R (w _))))
      rw [hR.emb_read (hp _ ((sub_le_self _ zero_le_one).trans hj)),
        ← Green.homogeneous_iff.mp he, sub_add_cancel]
  have hb : x.X 32 (w 0) (C * ‖a‖) := by rw [he0]; exact hc.2 le_rfl
  rw [eq, mul_right_comm, mul_assoc K, mul_assoc K, mul_assoc M C]
  exact hk.2 ((hm.backward_bound hw he hb).2 i hi)

end

/-! ## Modes -/

theorem lo20 : (20 : ℝ) ≤ 32 := by norm_num

section
variable [LabelAPI] [RunAPI]

theorem mode_eq (h : x.Base r) {S : V n ≃ₗ[ℝ] V n} (hs : ⇑(x.action R) = ⇑S)
    {u} (hu : x.Realizes R u) : x.mode R = u := by
  obtain ⟨ht, hg⟩ := mode_of_exists ⟨_, hu⟩
  have ht' := hu.1
  rw [hs] at ht ht'
  have e := ht.unique ht' h lo20 (fun a => (hg a).1) (fun a => (hu.2 a).1)
    (fun a => (hg a).2.trans (hu.2 a).2.symm)
  exact LinearMap.ext (congrFun e)

public theorem frame (h : x.Base r)
    (g : x.Split r) (hR : x.Reads R) : x.FrameFacts r R := by
  have hb := emb_bound g hR h.high le_rfl
  have e : ⇑(x.action R) = ⇑(x.auto R) := (funext (auto_eq g hR)).symm
  obtain ⟨u, ht, hg⟩ := (glue h).twisted (lo20.trans h.high) le_rfl
    (S := x.auto R) (f := 0) (v := x.emb R)
    (fun _ => Force.zero) (fun _ _ => rfl)
    (fun _ => ⟨_, hb.choose_spec.2 le_rfl⟩)
    (fun _ => by rw [LinearMap.zero_apply, map_zero, add_zero, frame_action g hR])
  have ht' : x.twists (x.action R) u := e ▸ ht
  have hg' a : x.Global 32 0 (u a) := (hg a).1.of_le h.high
  have em : x.mode R = u := mode_eq h e ⟨ht', fun a => ⟨hg' a, (hg a).2⟩⟩
  subst u
  have growth := grows g hR h.high
  refine ⟨hR.read_emb, frames g hR le_rfl h.high, frames g hR, facts_bound g hR h.high,
    auto_eq g hR, growth, ht', fun a => (hg a).1, fun a => (hg a).2, ?_⟩
  intro Z _ _ _ S hS w hw jw z
  let a := R ((w z).pair 0)
  have hp := hw.history hS jw z
  have hd := (jw z).defect h lo20
  have hm : (w z).pair 0 ∈ x.past :=
    (Green.mem_past Shop.state_valid).mpr ⟨_, hp, hd, path_zero _ _⟩
  refine (jw z).ext_path h lo20 (hg' a) (sub_eq_zero.mp ?_)
  obtain ⟨_, gs⟩ := g.split
  refine gs.unique ((Green.past_valid Shop.state_valid _).sub_mem hp
    (ht.history growth hg' a)) ?_ ?_
  · rw [map_sub, hd, (hg' a).defect h lo20, sub_self]
  · rw [Pi.sub_apply, path_zero, path_zero, (hg a).2,
      show x.emb R a = (w z).pair 0 from hR.emb_read hm, sub_self]

end

/-! ## Sampling -/

variable {k : ℕ}

open SmoothBranching.Green (weight w_add w_pos)

omit [Fintype I] in
theorem weight_rep (k : ℕ) (i : ℤ) :
    weight (x.rep k).rate i = weight x.rate (k*i) := by
  unfold weight rate rep
  dsimp
  rw [Int.cast_mul, Int.cast_natCast]
  congr 1; ring

omit [Fintype I] in
theorem path_rep (k : ℕ) (u : FieldV I) (i : ℤ) :
    (x.rep k).path u i = x.path u (k*i) := by
  unfold path rep
  dsimp
  rw [Int.cast_mul, Int.cast_natCast, mul_comm (k : ℝ) (i : ℝ), mul_assoc]

theorem remainder (hk : 0 < k) {n : ℤ} (hn : n ≤ 0) :
    ∃ i ≤ (0:ℤ), ∃ j : ℕ, j < k ∧ n = k*i + j := by
  have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
  have nn := Int.emod_nonneg n hk'.ne'
  have e := Int.mul_ediv_add_emod n k
  refine ⟨n / k, ?_, (n % k).toNat,
    (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos n hk'), ?_⟩
  · exact le_of_not_gt fun h => (not_lt_of_ge hn)
      (e ▸ add_pos_of_pos_of_nonneg (mul_pos hk' h) nn)
  · rw [Int.toNat_of_nonneg nn, e]

section

variable [LabelAPI] [RunAPI] (h : x.Base r)
include h

theorem rem_cost (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ j : ℕ, j < k → ∀ (i : ℤ) (v D), x.X 32 v (D * weight x.rate i) →
        x.X 32 ((x.A ^ j) v) (K * D * weight x.rate (i + j)) := by
  obtain ⟨C, hc⟩ := h.A_bound lo20 h.high
  have pow (j : ℕ) : (x.X 32).op (x.X 32) ⇑(x.A ^ j) (C^j) := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ⟨zero_le_one, fun _ _ hv => by rw [one_mul]; exact hv⟩
    | succ j ih =>
      rw [pow_succ', pow_succ']
      have := Gauge.op_comp hc ih
      exact this
  obtain ⟨K, hK⟩ := ((finite_Iio k).image (fun j : ℕ => C^j / weight x.rate j)).bddAbove
  refine ⟨max K 0, le_max_right .., fun j hj i v D hv => ?_⟩
  have hK' : C^j ≤ max K 0 * weight x.rate j :=
    (div_le_iff₀ (w_pos ..)).mp
      ((hK (mem_image_of_mem _ (show j ∈ Iio k from hj))).trans (le_max_left ..))
  rw [w_add]
  exact Shop.state_valid.mono ((pow j).2 hv)
    ((mul_le_mul_of_nonneg_right hK' (Shop.state_valid.nonneg hv)).trans_eq (by ring))

variable (hk : 0 < k)
include hk

theorem A_rep {v} (hv : (x.X 20).mem v) : (x.rep k).A v = (x.A ^ k) v := by
  have e := h.post.stationary.cycle_many hv (show 0 < (k : ℤ) by exact_mod_cast hk)
  rw [Int.cast_zero, zero_mul, Int.cast_natCast, sub_zero, Int.toNat_natCast] at e
  exact e

theorem A_rep_pow {v} (hv : (x.X 32).mem v) (n : ℕ) :
    ((x.rep k).A ^ n) v = (x.A ^ (k*n)) v := by
  have hv20 := Shop.state_mem_of_le hv lo20
  induction n with
  | zero => rw [mul_zero, pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      A_rep h hk (h.post.stationary.map_pow_mem hv20 _),
      Nat.mul_succ, add_comm (k*n), pow_add, Module.End.mul_apply]

theorem stable_rep : (x.rep k).stable = x.stable := by
  apply le_antisymm
  · intro v hv
    have hm := stable_mem hv
    obtain ⟨C, hC⟩ := (Green.mem_stable Shop.state_valid).mp hv
    obtain ⟨K, -, cost⟩ := rem_cost h k
    refine (Green.mem_stable Shop.state_valid).mpr ⟨K * C, fun n => ?_⟩
    obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < k ∧ n = k*i + j :=
      ⟨_, _, Nat.mod_lt n hk, (Nat.div_add_mod n k).symm⟩
    specialize hC i
    rw [A_rep_pow h hk hm, weight_rep] at hC
    rw [Nat.cast_add, Nat.cast_mul, add_comm (k*i), pow_add]
    exact cost _ hj _ _ _ hC
  · intro v hv
    obtain ⟨C, hC⟩ := (Green.mem_stable Shop.state_valid).mp hv
    refine (Green.mem_stable Shop.state_valid).mpr ⟨C, fun n => ?_⟩
    rw [A_rep_pow h hk (stable_mem hv), weight_rep, ← Nat.cast_mul]
    exact hC _

theorem past_rep (g : x.Glue r) (g' : (x.rep k).Glue r) :
    (x.rep k).past = x.past := by
  apply le_antisymm
  · intro v hv
    obtain ⟨u, hu, he, C, hC⟩ := g'.past_iff.mp hv
    change x.Global _ _ _ at hu
    obtain ⟨K, hK, cost⟩ := rem_cost h k
    refine g.past_iff.mpr ⟨_, hu, he, K * C, mul_nonneg hK hC.1, fun n hn => ?_⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := remainder hk hn
    have hb := hC.2 i hi
    rw [path_rep, weight_rep] at hb
    rw [Green.forward (hu.defect h lo20)]
    exact cost _ hj _ _ _ hb
  · intro v hv
    obtain ⟨u, hu, he, C, hC⟩ := g.past_iff.mp hv
    refine g'.past_iff.mpr ⟨u, hu, he, C, hC.1, fun i hi => ?_⟩
    rw [path_rep, weight_rep]
    exact hC.2 _ (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hi)

end

public theorem reprise [LabelAPI] [RunAPI]
    (h : x.Base r) (g : x.Split r)
    (hk : 0 < k) :
    x.Reprise r k := by
  obtain ⟨_, gs⟩ := g.split
  have st := stable_rep h hk
  have pa := past_rep h hk (glue h) (glue (h.rep hk))
  refine ⟨h.rep hk, A_rep h hk, ?_, pa, st, ?_, ?_⟩
  · change Disjoint (x.rep k).past (x.rep k).stable
    rw [pa, st]
    exact gs.gap
  · intro v hv
    have old : Green.Projects ((x.rep k).X 32) (x.rep k).A (x.rep k).rate x.proj :=
      ⟨fun v => pa.ge (gs.projects.mem v), fun _ hv => gs.projects.fixes (pa.le hv),
       fun _ hv => gs.projects.kill (st.le hv)⟩
    have new := Green.proj_of_exists ⟨_, old⟩
    have e : (x.rep k).proj (v - x.proj v) = 0 := new.kill (st.ge (gs.stable hv))
    rw [map_sub, sub_eq_zero] at e
    exact e.trans (new.fixes (old.mem v))
  · intro n R hR
    have hR' : (x.rep k).Reads R := ⟨hR.bound, by rw [pa]; exact hR.bij⟩
    have eq : (x.rep k).emb R = x.emb R := by
      refine LinearMap.ext fun a => hR.bij.injOn (pa.le (hR'.emb_mem a)) (hR.emb_mem a) ?_
      rw [hR'.read_emb, hR.read_emb]
    have f := frame h g hR
    have act : (x.rep k).action R = (x.action R)^k := by
      refine ContinuousLinearMap.ext fun a => ?_
      have pow (j : ℕ) : (x.A ^ j) (x.emb R a) = x.emb R ((x.action R ^ j) a) := by
        induction j with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ j ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, ih, ← frame_action g hR, f.auto]
          rfl
      have hm := Shop.state_mem_of_le (Green.past_mem Shop.state_valid (hR.emb_mem a)) lo20
      change R ((x.rep k).A ((x.rep k).emb R a)) = _
      rw [eq, A_rep h hk hm, pow, hR.read_emb]
    have ae : ⇑((x.rep k).action R) = ⇑(x.auto R ^ k) := by
      rw [act, FunLike.coe_pow_eq_iterate, LinearEquiv.coe_pow, funext f.auto]
    refine ⟨hR', eq, act, mode_eq (h.rep hk) ae ⟨?_, fun a => ?_⟩⟩
    · rw [act, FunLike.coe_pow_eq_iterate]
      exact f.mode_twists.iterate k
    · rw [eq]
      exact ⟨(f.mode_global a).of_le h.high, f.mode_pair a⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build
