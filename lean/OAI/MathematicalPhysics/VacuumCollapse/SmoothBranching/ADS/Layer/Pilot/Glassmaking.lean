module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley

/-!
# Glassmaking: from comparator to metric in which to shoot

Extend through the wall after a cutoff. Correct time-covector slots
near the core so the nominal radial sheet is *exactly* optical there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions Ultra.NearJet.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction
open _root_.Set _root_.Filter Ultra Canvas
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local price_def] r0

/-! ## Rim extension of masked perturbation -/

/-- Move point radially to given wall distance. -/
def walk (z : V 4 × ℝ) := tx (z.1 0) ((π/2-z.2) • angle z.1)
def rim (p : V 4) := π/2 - radius p

lemma walk_cd {p : V 4} (h : 0 < radius p) (t : ℝ) :
    ContDiffAt ℝ ∞ walk (p, t) :=
  (then_cd contDiffAt_fst (contDiff_apply ..).contDiffAt).tx
    ((contDiffAt_const.sub contDiffAt_snd).smul (then_cd contDiffAt_fst (cd_angle h)))

lemma walk_inside {p : V 4} (h : π/2 ≤ radius p)
    {t} (ht : t ∈ Seeley.touch (rim p)) :
    t ∈ Icc 0 (π/2) ∧ radius (walk (p, t)) ≤ π/2 := by
  have pos := Real.pi_div_two_pos.trans_le h
  have lo := Seeley.nonneg_of_mem ht
  have hi : t ≤ π/2 := by
    rcases lt_or_ge (rim p) 0 with n|n
    · exact (Seeley.touch_bounds n ht).2.1.trans (by linarith [Real.pi_gt_three])
    · rw [Seeley.touch_nonneg n, mem_singleton_iff, rim] at ht; linarith
  refine ⟨⟨lo, hi⟩, ?_⟩
  rw [walk, radius_tx, rad_smul, abs_of_nonneg (sub_nonneg.mpr hi), rad_angle pos]
  linarith

variable [Request] [Design]
section
variable [Moment] {p : V 4}

def wet : Set (V 4) :=
  {p | p 0 ∈ Icc (1.9*r0) (radius p + 0.05*r0)}

lemma closed_wet : IsClosed wet :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) (continuous_radius.add continuous_const))

lemma wet_radius (hp : p ∈ wet) : r0 < radius p := by
  linarith [hp.1, hp.2, r0_pos]

def step (t : ℝ) := Real.smoothTransition ((50*r0⁻¹)*t)

def mask (p : V 4) :=
  step (p 0 - 1.9*r0) * step (radius p + 0.05*r0 - p 0)

def cut (d : Rep) (p : V 4) := mask p • d p

/-- Seeley: even for radius zero, only uses original value there. -/
def glaze (d : Rep) (p : V 4) :=
  Seeley.extend (cut d ∘ walk) (p, rim p)

lemma glaze_sub (d d' : Rep) : glaze (d-d') = glaze d - glaze d' := by
  have e : cut (d-d') ∘ walk = fun z => (cut d ∘ walk) z - (cut d' ∘ walk) z :=
    funext fun z => smul_sub _ _ _
  funext p; rw [glaze, e, Seeley.extend_sub]; rfl

variable {d : Rep}

lemma glaze_inside (h : radius p ≤ π/2) : glaze d p = cut d p := by
  rw [glaze, Seeley.extend_nonneg (by exact sub_nonneg.mpr h), Function.comp_apply,
    walk, rim, sub_sub_cancel, radius_smul_angle, tx_sp]

lemma glaze_local (h : radius p < π/2) : glaze d =ᶠ[𝓝 p] cut d :=
  ((continuous_radius.tendsto p).eventually (gt_mem_nhds h)).mono
    (fun _ h => glaze_inside h.le)

lemma step_zero {t : ℝ} (h : t ≤ 0) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by have := r0_pos; positivity) h)

lemma step_one {t : ℝ} (h : 0.02*r0 ≤ t) : step t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  field_simp [r0_pos]
  linarith

lemma cut_zero (h : p ∉ wet) : cut d p = 0 := by
  rw [cut, mask]
  rcases not_and_or.mp h with l|r
  · rw [step_zero (sub_nonpos.mpr (le_of_not_ge l)), zero_mul, zero_smul]
  · rw [step_zero (sub_nonpos.mpr (le_of_not_ge r)), mul_zero, zero_smul]

lemma dry (h : p ∉ wet) : cut d =ᶠ[𝓝 p] fun _ => 0 :=
  (closed_wet.isOpen_compl.eventually_mem h).mono (fun _ h => cut_zero h)

lemma glaze_zero (h : radius p ≤ π/2) (l : radius p ≤ r0) : glaze d p = 0 :=
  (glaze_inside h).trans (cut_zero fun hp => l.not_gt (wet_radius hp))

lemma glaze_true (h : radius p ≤ π/2)
    (hp : p 0 ∈ Ioo (1.93*r0) (radius p + 0.02*r0)) :
    glaze d p = d p := by
  rw [glaze_inside h, cut, mask, step_one, step_one, mul_one, one_smul] <;>
    linarith [hp.1, hp.2, r0_pos]

structure Slip (d : Rep) : Prop where
  cd (p : V 4) (_ : p ∈ shoe) : ContDiffAt ℝ ∞ d p
  symm (p : V 4) (_ : p ∈ shoe) : (d p).IsSymm

namespace Slip
variable (s : Slip d)
include s

lemma inside (h : radius p ≤ π/2) :
    ContDiffAt ℝ ∞ (cut d) p ∧ (cut d p).IsSymm := by
  by_cases hp : p ∈ wet
  · have q : p ∈ shoe := ⟨hp, h⟩
    refine ⟨(show ContDiffAt ℝ ∞ mask p from ?_).smul (s.cd p q), (s.symm p q).smul _⟩

    have st : ContDiff ℝ ∞ step :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have a := (contDiff_apply ℝ ℝ (n := ∞) (0:Fin 4)).contDiffAt (x := p)
    have b := cd_radius (r0_pos.trans (wet_radius hp)) (k := ∞)
    exact (then_cd (a.sub contDiffAt_const) st.contDiffAt).mul
      (then_cd ((b.add contDiffAt_const).sub a) st.contDiffAt)
  rw [cut_zero hp]
  exact ⟨contDiffAt_const.congr_of_eventuallyEq (dry hp), rfl⟩

lemma glazed [Seeley.Theory] (p : V 4) :
    ContDiffAt ℝ ∞ (glaze d) p ∧ (glaze d p).IsSymm := by
  rcases lt_or_ge (radius p) (π/2) with l|g
  · obtain ⟨c, y⟩ := s.inside l.le
    rw [glaze_inside l.le]
    exact ⟨c.congr_of_eventuallyEq (glaze_local l), y⟩
  have pos := Real.pi_div_two_pos.trans_le g
  refine ⟨then_cd (g := Seeley.extend (cut d ∘ walk)) (contDiffAt_id.prodMk
    (contDiffAt_const.sub (cd_radius pos))) ?_, ?_⟩
  · exact Seeley.contDiffAt_extend le_rfl fun t ht =>
      (then_cd (walk_cd pos t) (s.inside (walk_inside g ht).2).1).contDiffWithinAt
  · exact (Seeley.extend_map (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap
        (cut d ∘ walk) (p, rim p)).symm.trans
      (Seeley.extend_congr (g := cut d ∘ walk) fun t ht => (s.inside (walk_inside g ht).2).2)

end Slip
end

section
omit [Request] [Design]
variable {b : Budget}

lemma ramp (x : Hy ℝ) : AllJetAt b 1 Real.smoothTransition x := by
  rcases ev_or.mp (.of_forall (lt_or_ge x 0)) with l|l
  · refine AllJetAt.zero.congr ?_
    filter_upwards [l] with _ h
    exact (gt_mem_nhds h).mono fun _ h => Real.smoothTransition.zero_of_nonpos h.le
  rcases ev_or.mp (.of_forall (lt_or_ge 1 x)) with g|g
  · refine (AllJetAt.const (c := 1) (.const _)).congr ?_
    filter_upwards [g] with _ h
    exact (lt_mem_nhds h).mono fun _ h => Real.smoothTransition.one_of_one_le h.le
  exact AllJetAt.of_compact isCompact_Icc
    (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) (l.and g)

lemma float [Seeley.Theory] {A : Hy ℝ} {f : Hy (V 4 × ℝ → Mat 4 4)}
    {p : Hy (V 4)} {z : Hy ℝ}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Seeley.touch z) → AllJetAt b A f (p, t)) :
    AllJetAt b A (Seeley.extend f) (p, z) := by
  intro k
  obtain ⟨C, hC, pos, lim⟩ := jetAt_uniform b (fun t => t ∈ Seeley.touch z)
    (fun _ => k) (fun _ => A) (fun _ => f) (fun t => (p, t)) fun t ht => h t ht k
  apply JetAt.of_bound ((Budget.Bound.const (Seeley.cost k)).mul_left
    (hC.mul_left ((Budget.Bound.refl A).abs)))
  filter_upwards [pos, lim] with i pos lim
  have cd : ∀ t ∈ Seeley.touch z,
      ContDiffWithinAt ℝ k f (univ ×ˢ Ici 0) (p, t) :=
    fun t ht => (lim t ht).1.contDiffWithinAt
  refine ⟨Seeley.contDiffAt_extend (WithTop.coe_le_coe.mpr le_top) cd,
    Seeley.jnorm_extend_le cd (by positivity) (fun t ht => ?_)⟩
  rw [jnormWithin_eq_jnorm _ _ (lim t ht).1]
  · exact (lim t ht).2
  · exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
  · exact ⟨mem_univ _, Seeley.nonneg_of_mem ht⟩

end

section
variable [Scene] [Sparse]

lemma step_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} {x : Hy E}
    (h : AllJetAt RP 1 f x) :
    AllJetAt RP 1 (fun y => step (f y)) x :=
  ((h.const_smul (show 50*r0⁻¹ ≲[RP] 1 by price [same_r0])).mono
    (by price [])).comp_left (ramp _)

lemma polar {y : Hy (V 3)} {c : ℝ} (h : Ev (rad y ∈ Icc r0 c)) :
    AllJetAt RP 1 (fun z => (rad z, dir z)) y :=
  fun _ => (Band.of_mem h).polar

lemma clock (a : ℝ) : ‖a*r0‖ ≲[RP] 1 := by price [same_r0]

variable {b : Budget} {A : Hy ℝ} {d : Hy Rep} {p : Hy (V 4)} {q : V 4}

lemma mask_jet (hp : Near (𝓝 q) p) (h : Ev (p ∈ shoe)) :
    AllJetAt RP 1 mask p := by
  have x : Ev (rad (sp p) ∈ Icc r0 (π/2)) :=
    h.mono fun h => ⟨(wet_radius h.1).le, h.2⟩
  have r := (AllJetAt.of_near contDiff_sp.contDiffAt hp).comp_left (polar x).fst
  have a := (AllJetAt.of_near (b := RP) contDiffAt_id hp).apply 0
  exact ((step_jet (a.sub (.const (clock 1.9)))).mul
    (step_jet ((r.add (.const (clock 0.05))).sub a))).mono (by price [])

variable (lo : RP ≤ b)
  (s : ∀ p : Hy (V 4), Ev (p ∈ shoe) → AllJetAt b A d p)
include lo s

lemma cut_jet (hp : Near (𝓝 q) p) (h : Ev (radius p ≤ π/2)) :
    AllJetAt b A (cut d) p := by
  by_cases w : Ev (p ∈ wet)
  · have a : Ev (p ∈ shoe) := w.and h
    exact (((mask_jet hp a).mono_budget lo).smul (s p a)).mono (by price [])
  · exact AllJetAt.zero.congr ((ev_not.mpr w).mono (fun h => dry h))

lemma glaze_jet [Seeley.Theory] : Small b A (glaze d) := by
  intro p z hp
  rcases ev_or.mp (.of_forall (lt_or_ge (radius p) (π/2))) with l|g
  · exact (cut_jet lo s hp (l.mono fun h => h.le)).congr
      (l.mono fun h => glaze_local h)
  have pos : 0 < radius z := Real.pi_div_two_pos.trans_le
    (hp.closed (isClosed_le continuous_const continuous_radius) g)
  have j : AllJetAt b 1 (fun x => (x, rim x)) p :=
    .of_near (contDiffAt_id.prodMk (contDiffAt_const.sub (cd_radius pos))) hp
  refine j.comp_left (g := Seeley.extend (cut d ∘ walk)) (float fun t ht => ?_)
  have w : Ev (t ∈ Icc 0 (π/2) ∧ radius (walk (p, t)) ≤ π/2) :=
    (g.and ht).mono (fun h => walk_inside h.1 h.2)
  obtain ⟨u, _, n⟩ := isCompact_Icc.exists_near w.left
  have cd := walk_cd pos u
  exact (AllJetAt.of_near cd (hp.prodMk n)).comp_left
    (cut_jet lo s ((hp.prodMk n).map cd.continuousAt) w.right)

end

/-! ## A correction making the short leg exactly radial -/

/-- Throw away conormal component using time slot. -/
def rid (θ : V 3) (w : V 4) : V 4 := w + w 0 • conormal θ

def pole : V 4 := Pi.single 0 1

/-- Symmetric bilinear form prescribing lower index of radial vector. -/
def plate (θ : V 3) (v : V 4) : Mat 4 4 :=
  Matrix.vecMulVec v pole + Matrix.vecMulVec pole v -
    (v ⬝ᵥ out θ) • Matrix.vecMulVec pole pole

section
omit [Request] [Design]
variable (θ : V 3)

lemma rid_sub (u v) : rid θ (u-v) = rid θ u - rid θ v := by
  simp only [rid, Pi.sub_apply, sub_smul]
  abel

lemma rid_smul (a : ℝ) (u) : rid θ (a • u) = a • rid θ u := by
  rw [rid, rid, Pi.smul_apply, smul_add, smul_eq_mul, mul_smul]

lemma rid_conormal : rid θ (conormal θ) = 0 := by simp [rid, conormal]

lemma plate_sub (u v) : plate θ (u-v) = plate θ u - plate θ v := by
  simp only [plate, Matrix.vecMulVec_sub, Matrix.sub_vecMulVec, sub_dotProduct, sub_smul]
  abel

lemma plate_symm (u) : (plate θ u).IsSymm := by
  simp only [Matrix.IsSymm, plate, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_vecMulVec]
  rw [add_comm]

lemma plate_ray (v) : plate θ v *ᵥ out θ = v := by
  have q : pole ⬝ᵥ out θ = 1 := by simp [pole, out]
  rw [plate, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, op_smul_eq_smul, op_smul_eq_smul, q, one_smul, one_smul, add_sub_cancel_right]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {x : Hy E} {f : Hy (E → V 3)} {w : Hy (E → V 4)}
  {b : Budget} {A : Hy ℝ}
  (hf : AllJetAt b 1 f x) (hw : AllJetAt b A w x)
include hf hw

lemma rid_jet : AllJetAt b A (fun y => rid (f y) (w y)) x := by
  unfold rid conormal
  jprice [hf, hw]

lemma plate_jet : AllJetAt b A (fun y => plate (f y) (w y)) x := by
  unfold plate out
  jprice [hf, hw]

end

-- extract smoothness of standard plate and rid via jets

lemma cd_of_all {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (h : AllJetAt .base 1 f x) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => (h k).cd.exists.choose_spec

lemma plate_cd (x : V 3 × V 4) : ContDiffAt ℝ ∞ (Function.uncurry plate) x :=
  cd_of_all (plate_jet (.fst (.id (.const _))) (.snd (.id (.const _))))

lemma rid_cd (x : V 3 × V 4) : ContDiffAt ℝ ∞ (Function.uncurry rid) x :=
  cd_of_all (rid_jet (.fst (.id (.const _))) (.snd (.id (.const _))))

end

section
variable [Moment]

def rimshot (d : Rep) (y : V 3) : V 4 :=
  rid (dir y) (glaze d (tx (rad y) y) *ᵥ out (dir y))

/-- Correction, using defect at straight ray; supported at early radii. -/
def patch (d : Rep) (y : V 3) :=
  step (3.6*r0-rad y) • plate (dir y) (rimshot d y)

def polish (d : Rep) (p : V 4) :=
  glaze d p - patch d (sp p)

/-- Metric to shoot through instead of comparator B. -/
def optic (B : Rep) (p : V 4) :=
  emptyMetric p + polish (B-emptyMetric) p

lemma polish_sub (d d' : Rep) : polish (d-d') = polish d - polish d' := by
  funext p
  simp only [polish, patch, rimshot, glaze_sub, Pi.sub_apply, Matrix.sub_mulVec,
    rid_sub, plate_sub, smul_sub]
  abel

lemma optic_sub (B B' : Rep) :
    optic B - optic B' = polish (B-B') := by
  rw [← sub_sub_sub_cancel_right B B' emptyMetric, polish_sub]
  funext p; rw [Pi.sub_apply, optic, optic, add_sub_add_left_eq_sub]; rfl

variable {d : Rep} {y : V 3} {p : V 4}

lemma patch_off (hy : 3.6*r0 ≤ rad y) : patch d y = 0 := by
  rw [patch, step_zero (sub_nonpos.mpr hy), zero_smul]

variable (hr : r0 < 1)
include hr

lemma short : r0 ≤ π/2 := by linarith [Real.pi_gt_three]

lemma patch_zero (hy : rad y ≤ r0) : patch d y = 0 := by
  have l : radius (tx (rad y) y) ≤ r0 := by rwa [radius_tx]
  rw [patch, rimshot, glaze_zero (l.trans (short hr)) l, Matrix.zero_mulVec]
  simp [rid, plate]

lemma polish_zero (hp : radius p ≤ r0) : polish d p = 0 := by
  rw [polish, glaze_zero (hp.trans (short hr)) hp, patch_zero hr hp, sub_self]

lemma unattended (hy : rad y < r0) : patch d =ᶠ[𝓝 y] fun _ => 0 :=
  ((continuous_rad.tendsto y).eventually (gt_mem_nhds hy)).mono
    (fun _ h => patch_zero hr h.le)

lemma Slip.patch_cd [Seeley.Theory] (s : Slip d) :
    ContDiffAt ℝ ∞ (patch d) y := by
  rcases lt_or_ge (rad y) r0 with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (unattended hr h)
  have p := rad_pos_iff.mp (r0_pos.trans_le h)
  have r : ContDiffAt ℝ ∞ rad y := contDiffAt_rad p
  have a : ContDiffAt ℝ ∞ dir y := contDiffAt_dir p
  have b := (then_cd (r.tx contDiffAt_id) (s.glazed _).1).matrix_mulVec
    ((contDiffAt_const (c := 1)).tx a)
  have cd : ContDiffAt ℝ ∞ (rimshot d) y :=
    then_cd (g := Function.uncurry rid) (a.prodMk b) (rid_cd _)
  have st : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact (then_cd ((contDiffAt_const (c := 3.6*r0)).sub r) st.contDiffAt).smul
    (then_cd (a.prodMk cd) (plate_cd _))

lemma polish_ray {s : ℝ} (l : -r0 < s) (u : s < 3.3*r0)
    {θ : V 3} (h : rad θ = 1) :
    ∃ c : ℝ, polish d (s • out θ) *ᵥ out θ = c • conormal θ := by
  have sp' : sp (s • out θ) = s • θ := by rw [sp_smul, out, sp_tx]
  rcases le_or_gt s 0 with p|p
  · refine ⟨0, ?_⟩
    rw [polish_zero hr, Matrix.zero_mulVec, zero_smul]
    rw [radius, sp', rad_smul, h, mul_one, abs_of_nonpos p]; linarith
  have r : rad (s • θ) = s := by rw [rad_smul, h, mul_one, abs_of_pos p]
  have a : dir (s • θ) = θ := by rw [dir_smul p]; simp [dir, h]
  have tx' : tx s (s • θ) = s • out θ := by
    simpa [out, sp_smul] using tx_sp (s • out θ)
  rw [polish, sp', patch, rimshot, a, r, tx', step_one (by linarith [r0_pos]),
    one_smul, Matrix.sub_mulVec, plate_ray, rid, sub_add_cancel_left]
  exact ⟨_, (neg_smul _ _).symm⟩

lemma ground [Seeley.Theory] [EmptyAPI] {B : Rep} (s : Slip (B-emptyMetric)) :
    Fine (optic B) where
  cd := contDiff_iff_contDiffAt.mpr fun _ => EmptyAPI.smooth.contDiffAt.add
    ((s.glazed _).1.sub (then_cd contDiff_sp.contDiffAt (s.patch_cd hr)))
  symm _ hp := (empty_law.symm hp).add ((s.glazed _).2.sub ((plate_symm ..).smul _))
  center := by
    rw [optic, polish_zero hr, add_zero, emptyMetric_zero]
    simpa [radius] using r0_pos.le

end

variable [Scene] [Sparse]

lemma short_ev : Ev (r0 < 1) := near_r0.ev (gt_mem_nhds zero_lt_one)

section
variable {b : Budget} {A : Hy ℝ} {d : Hy Rep}
  (lo : RP ≤ b) (s : Small b A (glaze d))
include lo s

lemma patch_jet {y : Hy (V 3)} {x} (hy : Near (𝓝 x) y) :
    AllJetAt b A (patch d) y := by
  rcases ev_or.mp (.of_forall (lt_or_ge (rad y) r0)) with l|g
  · exact AllJetAt.zero.congr ((short_ev.and l).mono (fun h => unattended h.1 h.2))
  have n := hy.map (continuous_rad.tendsto _)
  have pol := polar (g.and (n.ev (ge_mem_nhds (lt_add_one _))))
  have r := pol.fst
  have a := pol.snd.mono_budget lo
  have st := (step_jet ((AllJetAt.const (clock 3.6)).sub r)).mono_budget lo
  have n' := (n.prodMk hy).map ((continuous_fst.tx continuous_snd).tendsto _)

  have w : AllJetAt b A (fun z => glaze d (tx (rad z) z) *ᵥ out (dir z)) y := by
    unfold out
    jprice [s _ n', a, r.mono_budget lo, bounded_of_near hy.norm]
  exact (st.smul (plate_jet a (rid_jet a w))).mono (by price [])

lemma polish_small : Small b A (polish d) :=
  fun _ _ h => (s _ h).sub ((AllJetAt.of_near contDiff_sp.contDiffAt h).comp_left
    (patch_jet lo s (h.map (continuous_sp.tendsto _))))

end

variable {B B' : Hy Rep} (hB : Ahead B)

section
omit [Sparse]
include hB

lemma slip [EmptyAPI] : Ev (Slip (B-emptyMetric)) := by
  filter_upwards [hB.valid] with _ v
  refine ⟨fun p hp => (v p hp).near_cd.self_of_nhds.sub EmptyAPI.smooth.contDiffAt,
    fun p hp => (v p hp).near_sliced.self_of_nhds.isSymm.sub ?_⟩
  exact (EmptyAPI.sliced (hp.2.trans_lt (by linarith [Real.pi_pos]))).isSymm

lemma able {p : Hy (V 4)} (hp : Ev (p ∈ shoe)) (k : ℕ) :
    Ev (ContDiffAt ℝ k B p) := by
  filter_upwards [hp, hB.valid] with _ h v using
    (v p h).near_cd.self_of_nhds.of_le (WithTop.coe_le_coe.mpr le_top)

lemma dust [EmptyAPI] {p : Hy (V 4)} (hp : Ev (p ∈ shoe)) :
    AllJetAt .base grain (B-emptyMetric) p :=
  fun k => ⟨(able hB hp k).mono (fun c => c.sub (EmptyAPI.smooth.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top))), by price [hB.empty p hp k]⟩

end

include hB

lemma macro_jet [EmptyAPI] {p : Hy (V 4)} {q : V 4} (hp : Ev (p ∈ shoe))
    (n : Near (𝓝 q) p) (k : ℕ) :
    NearJet k B emptyMetric p q :=
  near_of_diff ((EmptyAPI.smooth.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)).nearJet n)
    (dust hB hp k) (by price [tiny_M])

lemma lens [Seeley.Theory] [EmptyAPI] : Lens (optic B) where
  fine := (short_ev.and (slip hB)).mono (fun h => ground h.1 h.2)
  straight := by
    filter_upwards [short_ev, Lens.empty.straight] with i r e s l u
    refine ⟨(e s l u).1, fun θ h => ?_⟩
    obtain ⟨a, h₁⟩ := (e s l u).2 θ h
    obtain ⟨b, h₂⟩ := polish_ray (d := B-emptyMetric) r l u h
    exact ⟨a+b, by rw [optic, Matrix.add_mulVec, h₁, h₂, add_smul]⟩
  small := by
    rw [show (fun _ : UIdx => optic B - emptyMetric) =
      (fun _ : UIdx => polish (B-emptyMetric)) by
        funext i p; rw [Pi.sub_apply, optic, add_sub_cancel_left]]
    exact polish_small le_rfl (glaze_jet le_rfl fun _ hp =>
      (dust hB hp).mono_budget (Budget.base_le _))

lemma bifocal [Seeley.Theory] (hB' : Ahead B') (t : Twins B B') :
    Small MP m (optic B - optic B') := by
  simp only [optic_sub]
  exact polish_small le_M (glaze_jet le_M fun p hp k =>
    ⟨((able hB hp k).and (able hB' hp k)).mono (fun h => h.1.sub h.2), t p hp k⟩)

omit hB

/-! ## Cost of the correction in the annulus -/

section
omit [Scene] [Sparse]
variable [Moment] {y : V 3} {g : Rep}

def focus (y : V 3) := tx (r0*rad y) (r0 • y)
def wt (y : V 3) := Real.cos (r0 * rad y) ^ 2
def brown (g : Rep) (y : V 3) := (wt y)⁻¹ • g (focus y)
/-- Conormal turned into vector using physical inverse. -/
def wand (g : Rep) (y : V 3) :=
  (brown g y)⁻¹ *ᵥ tx 1 (-dir y)

lemma radius_focus : radius (focus y) = r0*rad y := by
  rw [focus, radius_tx, rad_smul, abs_of_pos r0_pos]

lemma brown_phys : physAnn g (tx 0 y) = brown g y := by
  have e : ann (tx 0 y) = focus y := by simp [ann, focus]
  rw [physAnn, e, phys, factor, one_mul, ← radius, radius_focus]
  rfl

lemma slot :
    bad g (tx 0 y) = sp (wand g y) - wand g y 0 • dir y := by
  unfold bad
  rw [brown_phys, angle_tx]
  rfl

lemma discarded (w : wt y ≠ 0) (det : (brown g y).det ≠ 0) :
    rid (dir y) (g (focus y) *ᵥ wand g y) = 0 := by
  have e : g (focus y) = wt y • brown g y := (smul_inv_smul₀ w _).symm
  rw [e, Matrix.smul_mulVec, rid_smul, wand, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det), Matrix.one_mulVec,
    rid, tx_zero, one_smul, conormal, ←tx_add]
  simp

variable (l : 1.94 < rad y) (u : r0 * rad y < π/2)
include l u

lemma rests : focus y ∈ shoe := by
  rw [shoe, mem_ofPred_eq, radius_focus, focus, tx_zero]
  exact ⟨⟨by nlinarith [r0_pos], by linarith [r0_pos]⟩, u.le⟩

lemma actual [EmptyAPI] :
    rimshot (g-emptyMetric) (r0 • y) = rid (dir y) (g (focus y) *ᵥ out (dir y)) := by
  have pos : 0 < rad y := by linarith
  have ray : focus y = (r0*rad y) • out (dir y) := by
    rw [out, ←tx_smul, mul_one, mul_smul, rad_smul_dir]
    rfl
  obtain ⟨c, e⟩ := (empty_straight (s := r0*rad y) (by
    rw [abs_of_pos (mul_pos r0_pos pos)]
    exact u.trans (by linarith [Real.pi_lt_four]))).self_of_nhds.2 _
      (rad_dir (rad_pos_iff.mp pos))
  rw [←ray] at e
  rw [rimshot, dir_smul r0_pos, rad_smul, abs_of_pos r0_pos, ←focus,
    glaze_true (rests l u).2, Pi.sub_apply, Matrix.sub_mulVec, e, rid_sub,
    rid_smul, rid_conormal, smul_zero, sub_zero]
  rw [radius_focus, focus, tx_zero]
  exact ⟨by nlinarith [r0_pos], by linarith [r0_pos]⟩

lemma actual_cost [EmptyAPI] (w : wt y ≠ 0) (det : (brown g y).det ≠ 0)
    (h : wand g y 0 ≠ 0) :
    rimshot (g-emptyMetric) (r0 • y) =
      (wand g y 0)⁻¹ • -rid (dir y) (g (focus y) *ᵥ tx 0 (bad g (tx 0 y))) := by
  have e : tx 0 (bad g (tx 0 y)) = wand g y - wand g y 0 • out (dir y) := by
    rw [out, ←tx_smul, mul_one, slot]
    calc
      _ = tx (wand g y 0) (sp (wand g y)) - tx (wand g y 0) (wand g y 0 • dir y) := by
        rw [←tx_sub, sub_self]
      _ = _ := by rw [tx_sp]
  rw [actual l u, e, Matrix.mulVec_sub, Matrix.mulVec_smul, rid_sub,
    discarded w det, rid_smul, zero_sub, neg_neg, inv_smul_smul₀ h]

end

variable [EmptyAPI] {y : Hy (V 3)}

omit [Request] [Design] [Scene] [Sparse] in
lemma eta_det : (eta 4).det ≠ 0 := by rw [← emptyMetric_zero]; exact empty_law.det sea_zero

omit [Request] [Design] [Scene] [Sparse] in
lemma spark (θ : V 3) : ((eta 4)⁻¹ *ᵥ tx 1 (-θ)) 0 ≠ 0 := by
  rw [show tx 1 (-θ) = eta 4 *ᵥ tx (-1) (-θ) by rw [eta_tx, neg_neg],
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr eta_det),
    Matrix.one_mulVec, tx_zero]
  norm_num

include hB

section
variable (hy : Ev (rad y ∈ Icc 1.96 3.7))
include hy

lemma strike {x} (n : Near (𝓝 x) y) (nx : x ≠ 0) :
    AllJetAt P m (fun z => rimshot (B-emptyMetric) (r0 • z)) y := by
  intro k
  have r := (contDiffAt_rad nx).nearJet (n := k) n
  have a := (contDiffAt_dir nx).nearJet (n := k) n
  have c := NearJet.const (n := k) near_r0 n
  have u := c.mul r
  have l : Ev (1.94 < rad y) := hy.mono (fun h => lt_of_lt_of_le (by norm_num) h.1)
  have l' := u.near.ev (gt_mem_nhds (show _ < π/2 from by rw [zero_mul]; positivity))
  have w : NearJet k wt (fun _ => 1) y x :=
    (u.post (contDiffAt_id.cos.pow 2)).congr (.of_forall .rfl)
      (.of_forall fun _ => by simp)
  have f : NearJet k focus (fun _ => 0) y x :=
    ((u.prodMk (c.smul (.id n))).post (contDiffAt_fst.tx contDiffAt_snd)).congr
      (.of_forall .rfl) (.of_forall fun _ => by simp)
  have f' := f.andThen (macro_jet hB ((l.and l').mono (fun h => rests h.1 h.2)) f.near k)
  have b : NearJet k (brown B) (fun _ => eta 4) y x :=
    ((w.inv one_ne_zero).smul f').congr (.of_forall .rfl)
      (.of_forall fun _ => by rw [inv_one, one_smul, emptyMetric_zero])

  have v : NearJet k (wand B) (fun y => (eta 4)⁻¹ *ᵥ tx 1 (-dir y)) y x := by
    have inv := (show ContDiffAt ℝ (k:ℕ∞ω) Prod.fst (eta 4, dir x) from contDiffAt_fst).matrix_inv eta_det
    have z := inv.matrix_mulVec ((contDiffAt_const (c := (1:ℝ))).tx contDiffAt_snd.neg)
    have j := (b.prodMk a).post z
    exact j
  have d := b.post contDiffAt_id.matrix_det
  have t := v.apply 0

  have badjet : JetAt P k m (fun z => bad B (tx 0 z)) y := by
    refine ⟨?_, hB.radial y (hy.mono (fun h =>
      ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)) k⟩
    simp only [slot]
    exact ((v.post contDiff_sp.contDiffAt).sub (t.smul a)).cd

  have val : JetAt P k m (fun z => (wand B z 0)⁻¹ •
      -rid (dir z) (B (focus z) *ᵥ tx 0 (bad B (tx 0 z)))) y := by
    unfold rid conormal
    jprice [jet_of_near (b := P) a, jet_of_near (b := P) (t.inv (spark _)),
      jet_of_near (b := P) f', badjet]
  apply val.congr
  filter_upwards [l, l', u.cd, w.cd, d.cd, t.cd, w.near.ev (eventually_ne_nhds one_ne_zero),
    d.near.ev (eventually_ne_nhds eta_det), t.near.ev (eventually_ne_nhds (spark _))]
    with _ l j u w d t p q r
  filter_upwards [(continuous_rad.tendsto y).eventually (lt_mem_nhds l),
    u.continuousAt.eventually (gt_mem_nhds j), w.continuousAt.eventually_ne p,
    d.continuousAt.eventually_ne q, t.continuousAt.eventually_ne r] with z l j p q r
  exact actual_cost l j p q r

lemma toll : AllJetAt P m (fun z => patch (B-emptyMetric) (r0 • z)) y := by
  obtain ⟨x, _, n⟩ := (isCompact_rad_le _).exists_near (hy.mono fun h => h.2)
  have nx := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num)
    (n.closed (isClosed_le continuous_const continuous_rad) (hy.mono (fun h => h.1))))
  have a := AllJetAt.of_near (b := P) (contDiffAt_dir nx) n
  have r : AllJetAt P 1 (fun z => Real.smoothTransition (50 * (3.6-rad z))) y :=
    .of_near (then_cd (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_rad nx)))
      Real.smoothTransition.contDiff.contDiffAt) n
  refine ((r.smul (plate_jet a (strike hB hy n nx))).mono (by price [])).congr ?_
  exact .of_forall (.of_forall fun _ => by
    dsimp only
    rw [patch, step, rad_smul, dir_smul r0_pos, abs_of_pos r0_pos]
    rw [mul_comm 3.6 r0, ← mul_sub, mul_assoc, inv_mul_cancel_left₀ r0_pos.ne'])

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot
