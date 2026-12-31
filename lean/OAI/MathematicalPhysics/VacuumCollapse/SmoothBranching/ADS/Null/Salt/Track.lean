module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra.Basis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Transporting the phase in a tie kernel

To estimate differentiated kernels we need to deform the arguments of
the operator. This in turn requires a compatible deformation in frequency,
both preserving the phase well enough for a packet bound and matching
the change in the corresponding frame frequency.

Here we take a fixed smooth deformation on ESU starting at the
identity and commuting with 2π time shifts (`Twist`). In chart
coordinates take the cotangent lift as our frequency change
(`carry`). Taylor's theorem implies quadratic error in the phase
in terms of argument displacement; differentiating the family
doesn't cost anything (`Twist.tight`). The frame frequency relation
is exact (`Twist.transport`).

Some care is needed for the patch representatives (`draw`,
`compact_slide`); we use two periodicities (the long circle
and the shorter 2π circle). Also see the Taylor estimates
with parameters (`Taylor.difference` and `Taylor.remainder`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra RM Years Action Micro Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Taylor estimate for jets -/
namespace Taylor

open TieAlgebra

variable {E F X : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Safe locus: smooth at all points and at their limit. -/
structure Safe (f : E → F) (x : Hy E) : Prop where
  smooth : Ev (ContDiffAt ℝ ∞ f x)
  limit : ∃ a, To x a ∧ ContDiffAt ℝ ∞ f a

section

variable {f : E → F} {x : Hy E}

theorem Safe.bound (h : Safe f x) : ‖x‖ ≲ 1 :=
  let ⟨_, ha, _⟩ := h.limit
  ha.norm_bound

theorem Safe.jet (h : Safe f x) (b : Budget) : SmoothJetAt b 1 f x :=
  let ⟨_, ha, hf⟩ := h.limit
  ⟨.of_near hf ha, fun _ => h.smooth⟩

theorem Safe.of_closed [FiniteDimensional ℝ E] {s : Set E} (hs : IsClosed s)
    (hf : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) (hx : ‖x‖ ≲ 1) (hm : Ev (x ∈ s)) : Safe f x :=
  let ⟨a, ha⟩ := To.of_bound hx
  ⟨hm.mono (hf x), a, ha, hf a (hs.mem_of_tendsto ha hm)⟩

end

/-- Parameter `e`, endpoints `y` and `y + t • d`. -/
def slope (f : E × X → F) :=
  Split.step fun z : (E × X × X) × ℝ =>
    f (z.1.1, z.1.2.1 + z.2 • z.1.2.2) - f (z.1.1, z.1.2.1)

variable {f : E × X → F}

theorem slope_eq (e : E) (y d : X) (t : ℝ) :
    f (e, y + t • d) - f (e, y) = t • slope f ((e, y, d), t) :=
  Split.eqn (x := ((e, y, d), t))
    (f := fun z => f (z.1.1, z.1.2.1 + z.2 • z.1.2.2) - f (z.1.1, z.1.2.1)) (by
      rintro (rfl : t = _); simp)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [CompleteSpace F]

theorem smooth_slope {e : E} {y d : X} {t : ℝ} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hy : ContDiffAt ℝ (k + 1) f (e, y))
    (hx : ContDiffAt ℝ (k + 1) f (e, y + t • d)) :
    ContDiffAt ℝ k (slope f) ((e, y, d), t) := by
  refine Division.contDiffAt_quot hk contDiffAt_snd ?_ ?_
    (.of_forall fun z hz => by simp [hz])
  · exact (hx.comp (f := fun z => (z.1.1, z.1.2.1 + z.2 • z.1.2.2))
      ((e, y, d), t) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.fst.add (contDiffAt_snd.smul contDiffAt_fst.snd.snd)))).sub
      (hy.comp (f := fun z => (z.1.1, z.1.2.1)) ((e, y, d), t)
        (contDiffAt_fst.fst.prodMk contDiffAt_fst.snd.fst))
  · rw [fderiv_snd]
    exact fun h => one_ne_zero (DFunLike.congr_fun h (0, 1))

variable {e : Hy E} {y d : Hy X} {t : Hy ℝ}

theorem Safe.slope (hy : Safe f (e, y)) (hx : Safe f (e, y + t • d))
    (hd : ‖d‖ ≲ 1) (ht : ‖t‖ ≲ 1) :
    Safe (slope f) ((e, y, d), t) := by
  constructor
  · exact hy.smooth.mp (hx.smooth.mono fun h g =>
      smooth_slope le_rfl (by simpa using g) (by simpa using h))
  obtain ⟨⟨a, b⟩, hy, h⟩ := hy.limit
  obtain ⟨_, hx, h'⟩ := hx.limit
  obtain ⟨_, hd⟩ := To.of_bound hd
  obtain ⟨_, ht⟩ := To.of_bound ht
  have ha : To e a := hy.fst_nhds
  have hb : To y b := hy.snd_nhds
  cases tendsto_nhds_unique hx (ha.pair (hb.add (ht.smul hd)))
  exact ⟨_, (ha.pair (hb.pair hd)).pair ht,
    smooth_slope le_rfl (by simpa using h) (by simpa using h')⟩

theorem slope_zero {v : E} {y : X} (d : X) (hy : ContDiffAt ℝ 1 f (v, y)) :
    slope f ((v, y, d), 0) = fderiv ℝ (fun x => f (v, x)) y d := by
  have h₁ : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add y
  have hf := (hy.comp (f := Prod.mk v) y (contDiffAt_const.prodMk contDiffAt_id))
  have h₂ : HasDerivAt (fun t : ℝ => f (v, y + t • d))
      (fderiv ℝ (fun x => f (v, x)) y d) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x => f (v, x)) _
      (by simpa [Function.comp_def] using (hf.differentiableAt (by decide)).hasFDerivAt) h₁
  have hs : ContinuousAt (slope f) ((v, y, d), 0) :=
    (smooth_slope (k := 0) (by decide) (by simpa using hy) (by simpa using hy)).continuousAt
  rw [hasDerivAt_iff_tendsto_slope] at h₂
  refine tendsto_nhds_unique ?_ h₂
  refine (hs.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (tendsto_id.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [slope_def_module, sub_zero, zero_smul, add_zero, slope_eq, inv_smul_smul₀ ht]
  rfl

variable {x : Hy X}

theorem normalized (hx : Safe f (e, x)) (hy : Safe f (e, y)) :
    ∃ (t : Hy ℝ) (d : Hy X), @x = (fun [UIdx] => y + t • d) ∧ ‖t‖ ≲ ‖x - y‖ ∧
      Safe (slope f) ((e, y, d), t) ∧ Safe (slope f) ((e, y, d), 0) := by
  let t : Hy ℝ := ‖x - y‖
  let d : Hy X := ‖x - y‖⁻¹ • (x - y)
  have he : @x = (fun [UIdx] => y + t • d) := by
    funext i
    dsimp only [t, d]
    by_cases h : x = y
    · simp [h]
    rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), add_sub_cancel]
  have hd : ‖d‖ ≲ 1 := by
    apply bound_one_iff.mpr
    refine ⟨1, .of_forall ?_⟩
    intro i
    rw [abs_norm]
    simp only [d, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have ht : ‖t‖ ≲ 1 := by
    dsimp only [t]
    vgrow [hx.bound, hy.bound]
  refine ⟨_, _, he, by dsimp only [t]; ugrow [], ?_, ?_⟩
  · rw [he] at hx
    exact hy.slope hx hd ht
  · exact hy.slope (by simpa using hy) hd (by ugrow [])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [CompleteSpace F] in
theorem slice (h : ‖(e, x)‖ ≲ 1) (b : Budget) :
    SmoothJetAt b 1 (fun v => (v, x)) e :=
  .prodMk (.id (by vgrow [h])) (.const (by vgrow [h]))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] [CompleteSpace F] in
theorem Safe.slice (h : Safe f (e, x)) (b : Budget) :
    SmoothJetAt b 1 (fun v => f (v, x)) e :=
  (Taylor.slice h.bound b).comp_left (h.jet b)

theorem difference (hx : Safe f (e, x)) (hy : Safe f (e, y)) (b : Budget) :
    SmoothJetAt b ‖x - y‖ (fun v => f (v, x) - f (v, y)) e := by
  obtain ⟨t, d, rfl, ht, hs, _⟩ := normalized hx hy
  simp only [slope_eq]
  have h := (slice (x := (y, d)) (e := e) (by vgrow [hs.bound]) b).comp_left (hs.slice b)
  exact ((JAt.const' t).smul h).mono (by ugrow [ht])

theorem remainder (hx : Safe f (e, x)) (hy : Safe f (e, y)) (b : Budget) :
    SmoothJetAt b (‖x - y‖ ^ 2)
      (fun v => f (v, x) - f (v, y) - fderiv ℝ (fun z => f (v, z)) y (x - y)) e := by
  obtain ⟨t, d, rfl, ht, hs, hs'⟩ := normalized hx hy
  have h := (slice (x := (y, d)) (e := e) (by vgrow [hs.bound]) b).comp_left
    (difference hs hs' b)
  refine (((JAt.const' t).smul h).mono (by simp only [sub_zero]; ugrow [ht])).congr ?_
  filter_upwards [hy.smooth] with i hy
  have he := (hy.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with v hv
  rw [slope_eq, add_sub_cancel_left, map_smul, slope_zero (v := v) d hv, smul_sub]

end Taylor

/-! ## Twists -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Twist (φ : E → ESU → ESU) : Prop where
  zero (x : ESU) : φ 0 x = x
  shift (v : E) (n : ℤ) (x : ESU) :
    φ v (ESU.shift (n * (2 * Real.pi)) x) = ESU.shift (n * (2 * Real.pi)) (φ v x)
  smooth (x : ESU) :
    ContDiffAt ℝ ∞ (fun p : E × Ambient => ESU.incl (φ p.1 (retract p.2))) (0, ESU.incl x)

open TieAlgebra

variable {φ : E → ESU → ESU}

theorem safe_ESU {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × Ambient → F} (hf : ∀ x, ContDiffAt ℝ ∞ f (0, ESU.incl x))
    {x : Hy ESU} (hx : x.1 ≲ 1) :
    Taylor.Safe f (0, ESU.incl x) := by
  obtain ⟨t, ht⟩ := To.of_bound (E := ℝ) (x := x.1) (by simp only [Real.norm_eq_abs]; ugrow [hx])
  obtain ⟨q, -, hq⟩ := To.of_compact (x := x.2) isCompact_univ (.of_forall (Set.mem_univ _))
  have hz : To x ((t, q) : ESU) := ht.pair hq
  exact ⟨.of_forall (hf x), _, (To.const 0).pair
    (hz.post (ESU.cm_incl (k := ∞)).continuous.continuousAt), hf (t, q)⟩

def lap (n : ℤ) : ℝ := n * (2 * Real.pi)

theorem lap_bound (t : Hy ℝ) : ∃ n : Hy ℤ, t + lap n ≲ 1 := by
  have h (t : ℝ) : ∃ n, |t + lap n| ≤ 2 * Real.pi := by
    obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t 0).exists
    rw [zsmul_eq_mul, zero_add] at hn
    exact ⟨n, (abs_of_nonneg hn.1).trans_le hn.2.le⟩
  choose n hn using h
  exact ⟨n t, bound_one_iff.mpr ⟨_, .of_forall (hn t)⟩⟩

theorem Twist.beam (h : Twist φ) (b : Budget) (y : Hy ESU) :
    BeamPath b (fun v => φ v y) := by
  obtain ⟨n, hn⟩ := lap_bound y.1
  let x : Hy ESU := ESU.shift (lap n) y
  have j := (safe_ESU (f := fun p => ESU.incl (φ p.1 (retract p.2))) h.smooth (x := x) hn).slice b
  simp only [retract_incl, x, lap, h.shift] at j
  refine (j.fst.sub (.const j.fst.val) |>.prodMk j.snd).congr ?_
  filter_upwards with i
  exact .of_forall fun v => Prod.ext (add_sub_add_right_eq_sub ..).symm rfl

theorem norm_incl_sub (x y : ESU) : ‖ESU.incl x - ESU.incl y‖ = dist x y := by
  rw [← dist_eq_norm]; rfl

theorem incl_shift_sub (s : ℝ) (x y : ESU) :
    ESU.incl (ESU.shift s x) - ESU.incl (ESU.shift s y) = ESU.incl x - ESU.incl y :=
  Prod.ext (add_sub_add_right_eq_sub ..) rfl

theorem Twist.difference [FiniteDimensional ℝ E]
    (h : Twist φ) (b : Budget) {x y : Hy ESU} (hd : dist x y ≲ 1) :
    CapJet b (dist x y) (fun v => ESU.incl (φ v x) - ESU.incl (φ v y)) := by
  obtain ⟨n, hn⟩ := lap_bound y.1
  have hx : x.1 + lap n ≲ 1 := by
    have he : Ev (|(x.1 + lap n) - (y.1 + lap n)| ≤ dist x y) := by
      filter_upwards with i
      rw [add_sub_add_right_eq_sub, ← norm_incl_sub, Prod.norm_def]
      exact le_max_left _ _
    have aux {a c d : Hy ℝ} (hd : d ≲ 1) (he : Ev (|a - c| ≤ d)) (hc : c ≲ 1) : a ≲ 1 := by
      ugrow [hd, he, hc]
    exact aux hd he hn
  let f (p : E × Ambient) := ESU.incl (φ p.1 (retract p.2))
  have j := Taylor.difference
    (safe_ESU (f := f) h.smooth (x := ESU.shift (lap n) x) hx)
    (safe_ESU (f := f) h.smooth (x := ESU.shift (lap n) y) hn) b
  simpa only [f, retract_incl, lap, h.shift, incl_shift_sub, norm_incl_sub] using j

theorem Plot.shift {x : E → ESU} {t : E → ℝ} {e : E} (hx : Plot e x)
    (ht : ContDiffAt ℝ ∞ t e) :
    Plot e (fun w => ESU.shift (t w) (x w)) :=
  (hx.fst.add ht).prodMk hx.snd

theorem Plot.cont {x : E → ESU} {e : E} (hx : Plot e x) : ContinuousAt x e :=
  hx.continuousAt.fst.prodMk (tendsto_subtype_rng.mpr hx.continuousAt.snd)

namespace Twist
open SmoothBranching.Extensions

theorem plot {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (h : Twist φ)
    {e : G} {v : G → E} (hv : ContDiffAt ℝ ∞ v e) (hz : v e = 0) {x : G → ESU}
    (hx : Plot e x) : Plot e (fun w => φ (v w) (x w)) := by
  let f (p : E × Ambient) := ESU.incl (φ p.1 (retract p.2))
  have h₁ : ContDiffAt ℝ ∞ f (v e, ESU.incl (x e)) := hz.symm ▸ h.smooth (x e)
  exact (h₁.comp (f := fun w => (v w, ESU.incl (x w))) _ (hv.prodMk hx)).congr_of_eventuallyEq
    (.of_forall fun w => by simp [f, retract_incl])

theorem tendsto (h : Twist φ) (x : ESU) :
    Tendsto (fun v => φ v x) (𝓝 0) (𝓝 x) := by
  simpa only [id_eq, h.zero] using (h.plot contDiffAt_id rfl (plot_const _ x)).cont.tendsto

theorem cd (h : Twist φ) (x : ESU) : ∀ᶠ v in 𝓝 0, CdAt ESU ESU 1 (φ v) x := by
  have he := ((h.smooth x).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually he] with v hv
  apply ESU.cdAt_iff_cm_incl.mpr
  have h := hv.comp (f := Prod.mk v) _ (contDiffAt_const.prodMk contDiffAt_id)
  simpa only [Function.comp_def, retract_incl] using ESU.cm_incl.cmAt.postcomp h

/-! ## Twist in an unwrapped patch -/

abbrev changeBy (g : ESU → ESU) (p : Patch) (z : V 4) : V 4 :=
  p.loc (g (p.pt z))

def chart (φ : E → ESU → ESU) (s : SPatch) (q : (E × ℝ) × V 4) : V 4 :=
  changeBy (φ q.1.1) ⟨s, q.1.2⟩ q.2

def slide (p : Patch) (s : ℝ) : Patch := ⟨p.sp, p.t + s⟩

theorem pt_slide (p : Patch) (s : ℝ) (z : V 4) :
    (slide p s).pt z = ESU.shift s (p.pt z) :=
  Prod.ext (add_right_comm ..) rfl

theorem loc_slide (p : Patch) (s : ℝ) (x : ESU) :
    (slide p s).loc x = p.loc (ESU.shift (-s) x) := by
  simp only [Patch.loc, slide, ESU.shift]
  rw [← sub_eq_add_neg, sub_add_eq_sub_sub_swap]

theorem change_slide (h : Twist φ) (p : Patch) (n : ℤ) (v : E) :
    changeBy (φ v) (slide p (lap n)) = changeBy (φ v) p := by
  funext z
  simp only [changeBy, pt_slide, loc_slide, lap, h.shift]
  exact congrArg p.loc (Prod.ext (add_neg_cancel_right _ _) rfl)

variable [LocalGeoAPI]

theorem change_zero (h : Twist φ) (p : Patch) :
    changeBy (φ 0) p = id := by
  funext z
  rw [changeBy, h.zero, p.loc_pt, id_eq]

theorem chart_smooth (h : Twist φ) (s : SPatch) (t : ℝ) (z : V 4) :
    ContDiffAt ℝ ∞ (chart φ s) ((0, t), z) := by
  let p : Patch := ⟨s, 0⟩
  have hp : Plot z p.pt :=
    (cmAt_iff_contDiffAt (flat 4)).mp
      (ESU.cm_incl.cmAt.comp (M := flat 4) (p := p.pt) z (p.cd_pt z))
  let g (w : (E × ℝ) × V 4) :=
    ESU.shift (-w.1.2) (φ w.1.1 (ESU.shift w.1.2 (p.pt w.2)))
  have hg : Plot ((0, t), z) g :=
    (h.plot (e := (((0 : E), t), z)) contDiffAt_fst.fst rfl
      ((Plot.comp (a := (((0 : E), t), z)) (g := Prod.snd) (x := p.pt)
        hp contDiffAt_snd).shift contDiffAt_fst.snd)).shift
      contDiffAt_fst.snd.neg
  have hv : p.valid (g ((0, t), z)) := by
    simp only [g, h.zero]
    exact p.valid_pt z
  refine (hg.post (p.cdAt_loc hv).cmAt).congr_of_eventuallyEq (.of_forall fun w => ?_)
  rw [chart, changeBy, show (⟨s, w.1.2⟩ : Patch) = slide p w.1.2 by simp [slide, p],
    pt_slide, loc_slide]

def differential (g : ESU → ESU) (p : Patch) (z : V 4) : Mat 4 4 :=
  jac (flat 4) (flat 4) (changeBy g p) z

theorem differential_cot {g : ESU → ESU} {p : Patch} {z : V 4}
    (hg : CdAt ESU ESU 1 g (p.pt z)) (hv : p.valid (g (p.pt z))) :
    (p.cot (changeBy g p z))ᵀ * differential g p z =
      frJac ESU ESU ESU.frame ESU.coframe g (p.pt z) * (p.cot z)ᵀ := by
  have hp (w) := (p.cd_pt w).of_le (show 1 ≤ _ from by decide)
  have hg' := hg.comp (M := flat 4) (f := p.pt) z (hp z)
  have hc : CdAt (flat 4) (flat 4) 1 (changeBy g p) z :=
    ((p.cdAt_loc hv).of_le (by decide)).comp (M := flat 4) (f := g ∘ p.pt) z hg'
  have he : p.pt ∘ changeBy g p =ᶠ[𝓝 z] g ∘ p.pt :=
    (hg'.continuousAt.eventually (p.isOpen_valid.mem_nhds hv)).mono fun _ h => p.pt_loc h
  have hj := jac_congr (M := flat 4) (N := ESU) he
  rw [jac_comp _ (hp _) hc, jac_comp (M := flat 4) (f := p.pt) z hg (hp z)] at hj
  have hz : p.pt (changeBy g p z) = g (p.pt z) := p.pt_loc hv
  rw [← p.jac_pt, ← p.jac_pt, differential, Matrix.mul_assoc, hj, hz, frJac]
  rw [Matrix.mul_assoc (_ * _), ← Matrix.mul_assoc (ESU.frame _),
    ESU.frame_mul_coframe, Matrix.one_mul, Matrix.mul_assoc]

theorem differential_zero (h : Twist φ) (p : Patch) (z : V 4) :
    differential (φ 0) p z = 1 := by
  rw [differential, h.change_zero, jac_id]

theorem smooth_differential (h : Twist φ) (s : SPatch) (t : ℝ) (z : V 4) :
    ContDiffAt ℝ ∞ (fun q : (E × ℝ) × V 4 =>
      differential (φ q.1.1) ⟨s, q.1.2⟩ q.2) ((0, t), z) := by
  let f (q : (E × ℝ) × V 4) (z : V 4) := chart φ s (q.1, z)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (((0, t), z), z) :=
    (h.chart_smooth s t z).comp (f := fun q => (q.1.1, q.2)) ((((0 : E), t), z), z)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  simp only [differential, jac_flat]
  exact (matCL 4 4).symm.contDiff.comp_contDiffAt _
    (ContDiffAt.fderiv (f := f) (g := Prod.snd) hf contDiffAt_snd (by simp : ∞ + 1 ≤ ∞))

def carry (g : ESU → ESU) (p : Patch) (z : V 4) : Mat 4 4 :=
  (differential g p z)⁻¹ᵀ

theorem carry_zero (h : Twist φ) (p : Patch) (z : V 4) : carry (φ 0) p z = 1 := by
  rw [carry, h.differential_zero, inv_one, transpose_one]

theorem smooth_carry (h : Twist φ) (s : SPatch) (t : ℝ) (z : V 4) :
    ContDiffAt ℝ ∞ (fun q : (E × ℝ) × V 4 =>
      carry (φ q.1.1) ⟨s, q.1.2⟩ q.2) ((0, t), z) :=
  ((h.smooth_differential s t z).matrix_inv (by simp [h.differential_zero])).matrix_transpose

theorem carry_id (h : Twist φ) (p : Patch) (z : V 4) :
    ∀ᶠ v in 𝓝 0, (carry (φ v) p z)ᵀ * differential (φ v) p z = 1 := by
  have hd := (h.smooth_differential p.sp p.t z).matrix_det.continuousAt.eventually_ne
    (show _ ≠ 0 from by simp [h.differential_zero])
  filter_upwards [((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
    tendsto_const_nhds).eventually hd] with v hv
  rw [carry, transpose_transpose]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv)

theorem carry_freq (h : Twist φ) (p : Patch) (z : V 4) :
    ∀ᶠ v in 𝓝 0, p.freq (changeBy (φ v) p z) * carry (φ v) p z * (p.freq z)⁻¹ *
      (frJac ESU ESU ESU.frame ESU.coframe (φ v) (p.pt z))ᵀ = 1 := by
  filter_upwards [h.cd (p.pt z), (h.tendsto _).eventually
    (p.isOpen_valid.mem_nhds (p.valid_pt z)), h.carry_id p z] with v hd hv hi
  have he := congrArg transpose (differential_cot hd hv)
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose] at he
  have hi' := congrArg transpose (mul_eq_one_comm.mp hi)
  rw [transpose_mul, transpose_transpose, transpose_one] at hi'
  rw [inv_eq_right_inv (p.freq_cot z), Matrix.mul_assoc, ← he,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (differential _ _ _)ᵀ, hi', one_mul, p.freq_cot]

omit [LocalGeoAPI] in
theorem carry_slide (h : Twist φ) (p : Patch) (n : ℤ) (v : E) :
    carry (φ v) (slide p (lap n)) = carry (φ v) p := by
  funext z
  simp only [carry, differential, h.change_slide]

/-! ## Returning to wrapped coordinates -/
section
variable [Request] [Design] [Moment] {p : Patch} {x : ESU}

omit [LocalGeoAPI] in
theorem len_lap (k : ℤ) : ∃ n, lap n = k • Period.len := by
  have h : ∃ N : ℕ, Yradius = N := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := h
  exact ⟨k * N, by simp [lap, len_eq, Yperiod, hN, zsmul_eq_mul]; ring⟩

theorem draw (hx : OnDeck p x) :
    ∃ n : ℤ,
      let q := slide p (lap n)
      q.pt (p.focus x) = x ∧ p.focus =ᶠ[𝓝 x] q.loc := by
  obtain ⟨k, he⟩ := exists_fold ((x.1 : ℝ) - p.t)
  obtain ⟨n, hn⟩ := len_lap (-k)
  let q := slide p (lap n)
  have hv : q.valid x := hx.1
  have hz (y : ESU) : (y.1 : ℝ) - q.t = (y.1 : ℝ) - p.t + k • Period.len := by
    change _ - (p.t + lap n) = _
    rw [hn, neg_smul, ← sub_sub, sub_neg_eq_add]
  have hl : p.focus x = q.loc x := by
    rw [Patch.focus, Patch.loc, hz, he]
    rfl
  refine ⟨n, (congrArg q.pt hl).trans (q.pt_loc hv), ?_⟩
  have hc := (q.cdAt_loc hv).continuousAt.norm
  have hlt : ‖q.loc x‖ < 25/64 := hl ▸ hx.2.trans_lt (by norm_num)
  filter_upwards [hc.eventually (ge_mem_nhds hlt), q.isOpen_valid.mem_nhds hv] with y hy hv
  have hq : p.focus y = q.focus y := by
    rw [Patch.focus, Patch.focus, hz, fold_add_zsmul]
    rfl
  exact hq.trans (by simpa only [q.pt_loc hv] using q.focus_pt hy)

theorem focus_change (h : Twist φ) (hx : OnDeck p x) :
    ∀ᶠ v in 𝓝 0, p.focus (φ v x) = changeBy (φ v) p (p.focus x) := by
  obtain ⟨n, hz, he⟩ := draw hx
  filter_upwards [(h.tendsto x).eventually he] with v hv
  rw [← h.change_slide p n, changeBy, hz, hv]

theorem focus_carry (h : Twist φ) (hx : OnDeck p x) :
    ∀ᶠ v in 𝓝 0, p.freq (p.focus (φ v x)) * carry (φ v) p (p.focus x) * (p.freq (p.focus x))⁻¹ *
      (frJac ESU ESU ESU.frame ESU.coframe (φ v) x)ᵀ = 1 := by
  obtain ⟨n, hz, _⟩ := draw hx
  filter_upwards [h.focus_change hx, h.carry_freq (slide p (lap n)) (p.focus x)] with v hv h'
  rw [h.carry_slide, h.change_slide, hz] at h'
  rw [hv]
  exact h'

end

/-! ## Carrying the phase with bounded jets -/

variable [FiniteDimensional ℝ E]

omit [LocalGeoAPI] in
private theorem safe {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E × ℝ) × V 4 → F}
    (hf : ∀ (u : ℝ) z, ContDiffAt ℝ ∞ f ((0, u), z))
    {t : Hy ℝ} {z : Hy (V 4)} (ht : t ≲ 1) (hz : ‖z‖ ≲ 1) :
    Taylor.Safe f ((0, t), z) := by
  refine .of_closed (isClosed_eq continuous_fst.fst
    (continuous_const (y := (0 : E)))) ?_ (by vgrow [ht, hz]) (.of_forall rfl)
  rintro ⟨⟨v, u⟩, z⟩ (rfl : v = 0)
  exact hf _ _

private theorem estimate (h : Twist φ) (b : Budget) (s : SPatch)
    {t : Hy ℝ} {z w : Hy (V 4)} (ht : t ≲ 1) (hz : ‖z‖ ≲ 1) (hw : ‖w‖ ≲ 1) :
    let q : Hy Patch := ⟨s, t⟩
    CapJet b 1 (fun v => carry (φ v) q w) ∧
    CapJet b (‖z - w‖ ^ 2) (fun v =>
      (carry (φ v) q w)ᵀ *ᵥ (changeBy (φ v) q z - changeBy (φ v) q w) - (z - w)) := by
  intro q
  have j : CapJet b 1 (fun v : E => (v, t)) := Taylor.slice (by vgrow [ht]) b
  let C (q : (E × ℝ) × V 4) := carry (φ q.1.1) ⟨s, q.1.2⟩ q.2
  have jc : CapJet b 1 (fun v => carry (φ v) q w) :=
    j.comp_left ((safe (f := C) (h.smooth_carry s) ht hw).slice b)
  have jr := j.comp_left (Taylor.remainder (safe (h.chart_smooth s) ht hz)
    (safe (h.chart_smooth s) ht hw) b)
  have ht' : LinearOp (transpose : Mat 4 4 → Mat 4 4) := .mk transpose_add transpose_smul
  have hjet := bil_mv.jet (ht'.jet jc) jr
  simp only [one_mul] at hjet
  refine ⟨jc, hjet.congr (.of_forall ?_)⟩
  intro i
  filter_upwards [h.carry_id q w] with v hv
  have he : fderiv ℝ (fun u => chart φ s ((v, t), u)) w (z - w) =
      differential (φ v) q w *ᵥ (z - w) := (jac_flat_mulVec _).symm
  rw [he, mulVec_sub _ (_ - _), mulVec_mulVec, hv, one_mulVec]
  rfl

omit [LocalGeoAPI] in
private theorem compact_slide (p : Hy Patch) :
    ∃ (s : SPatch) (t : Hy ℝ), t ≲ 1 ∧ Ev (∃ n, slide p (lap n) = ⟨s, t⟩) := by
  obtain ⟨n, hn⟩ := lap_bound p.t
  have hall (s : SPatch) : s = ⟨true⟩ ∨ s = ⟨false⟩ := by
    rcases s with ⟨⟨⟩⟩ <;> simp
  obtain ⟨s, hs⟩ : ∃ s, Ev (p.sp = s) := by
    rcases ev_or.mp (.of_forall (hall p.sp)) with h | h <;> exact ⟨_, h⟩
  exact ⟨s, _, hn, hs.mono fun e => ⟨n, by rw [← e]; rfl⟩⟩

variable [Request] [Design] [Scene]
variable {b : Budget} {k : Hy ℝ} {p : Hy Patch} {x y : Hy ESU}

omit [LocalGeoAPI] in
private theorem focus_bdd (hx : Ev (OnDeck p x)) : ‖p.focus x‖ ≲ 1 :=
  bound_one_iff.mpr ⟨_, hx.mono fun h => (abs_norm _).trans_le h.2⟩

theorem tight (h : Twist φ) (hk : Ev (0 ≤ k))
    (hx : Ev (OnDeck p x)) (hy : Ev (OnDeck p y)) :
    Tight b k (fun v => carry (φ v) p (p.focus y))
      (fun v => p.focus (φ v x) - p.focus (φ v y)) := by
  obtain ⟨s, t, ht, hs⟩ := compact_slide p
  obtain ⟨hc, hd⟩ := h.estimate b s ht (focus_bdd hx) (focus_bdd hy)
  constructor
  · filter_upwards [hx, hy] with i hx hy
    rw [h.zero, h.zero]
    exact (norm_sub_le ..).trans ((add_le_add hx.2 hy.2).trans (by norm_num))
  · exact .of_forall (h.carry_zero _ _)
  · refine hc.congr ?_
    filter_upwards [hs] with i hs
    obtain ⟨n, hn⟩ := hs
    exact .of_forall fun v => by simp only [← hn, h.carry_slide]
  · simp only [h.zero]
    refine (hd.congr ?_).mono (by ugrow [hk])
    filter_upwards [hx, hy, hs] with i hx hy hs
    obtain ⟨n, hn⟩ := hs
    filter_upwards [h.focus_change hx, h.focus_change hy] with v hx hy
    rw [hx, hy, ← hn, h.carry_slide, h.change_slide]

/-- Transport with the frame-frequency relation as a germ. -/
theorem transport (h : Twist φ) (b : Budget) (hk : Ev (0 ≤ k))
    {c : Hy Patch} (hx : Ev (OnDeck c x)) (hy : Ev (OnDeck c y)) :
    ∃ L : Hy (E → Mat 4 4),
      Tight b k L (fun v => c.focus (φ v x) - c.focus (φ v y)) ∧
      Ev (∀ᶠ v in 𝓝 0,
        c.freq (c.focus (φ v y)) * L v * (c.freq (c.focus (φ 0 y)))⁻¹ *
          (frJac ESU ESU ESU.frame ESU.coframe (φ v) y)ᵀ = 1) := by
  simp only [h.zero]
  exact ⟨_, h.tight hk hx hy, hy.mono fun hy => h.focus_carry hy⟩

end Twist

theorem tight_neg {b : Budget} {k : Hy ℝ} {L : Hy (E → Mat 4 4)} {d : Hy (E → V 4)}
    (h : Tight b k L d) : Tight b k L (fun v => -d v) := by
  refine ⟨by simpa only [norm_neg] using h.small, h.starts, h.linear, ?_⟩
  simpa only [mulVec_neg, ← neg_sub', norm_neg] using h.residual.neg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt
